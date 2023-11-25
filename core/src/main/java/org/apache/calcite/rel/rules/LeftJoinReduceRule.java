/*
 * Licensed to the Apache Software Foundation (ASF) under one or more
 * contributor license agreements.  See the NOTICE file distributed with
 * this work for additional information regarding copyright ownership.
 * The ASF licenses this file to you under the Apache License, Version 2.0
 * (the "License"); you may not use this file except in compliance with
 * the License.  You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */
package org.apache.calcite.rel.rules;

import org.apache.calcite.plan.RelOptRuleCall;
import org.apache.calcite.plan.RelOptUtil;
import org.apache.calcite.plan.RelRule;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.core.Aggregate;
import org.apache.calcite.rel.core.AggregateCall;
import org.apache.calcite.rel.core.Join;
import org.apache.calcite.rel.core.JoinRelType;
import org.apache.calcite.rel.core.Project;
import org.apache.calcite.rel.logical.LogicalJoin;
import org.apache.calcite.rel.logical.LogicalProject;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeField;
import org.apache.calcite.rex.RexBuilder;
import org.apache.calcite.rex.RexNode;
import org.apache.calcite.rex.RexProgramBuilder;
import org.apache.calcite.rex.RexUtil;
import org.apache.calcite.tools.RelBuilder;

import org.apache.calcite.util.Pair;

import org.apache.calcite.util.mapping.Mappings;

import org.immutables.value.Value;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.stream.Collectors;
import java.util.stream.IntStream;

/**
 * Planner rule that matches an {@link org.apache.calcite.rel.core.Project}
 * on a {@link org.apache.calcite.rel.core.Join} and removes the left input
 * of the join provided that the left input is also a left join if possible.
 *
 * <p>For instance,
 *
 * <blockquote>
 * <pre>select s.product_id, pc.product_id
 * from sales as s
 * left join product as p
 *   on s.product_id = p.product_id
 * left join product_class pc
 *   on s.product_id = pc.product_id</pre></blockquote>
 *
 * <p>becomes
 *
 * <blockquote>
 * <pre>select s.product_id, pc.product_id
 * from sales as s
 * left join product_class pc
 *   on s.product_id = pc.product_id</pre></blockquote>
 *
 * @see CoreRules#PROJECT_JOIN_JOIN_REMOVE
 */
@Value.Enclosing
public class LeftJoinReduceRule
    extends RelRule<LeftJoinReduceRule.Config>
    implements TransformationRule {

  /** Creates a ProjectJoinJoinRemoveRule. */
  protected LeftJoinReduceRule(Config config) {
    super(config);
  }

  @Override public boolean matches(RelOptRuleCall call) {
    Config.Context ctx = config.ContextSupplier().apply(call);
    return ctx.lowerJoinAggProject.getInput() == ctx.upperJoinAggProject.getInput();
  }

  private RelNode mergeJoins(Join lj, RelNode right, RelNode left, RelBuilder builder) {
    return builder.push(left).push(right).join(lj.getJoinType(), lj.getCondition()).build();
  }

  RelNode merge(Aggregate lagg, Aggregate uagg,
      RelNode input, RelBuilder builder,
      Pair<Map<Integer, Integer>, Map<Integer, Integer>> inputMap) {
    List<AggregateCall> calls = new ArrayList<>();
    List<RexNode> projects = new ArrayList<>();
    RexBuilder rexBuilder = builder.getRexBuilder();

    //prepare lowerAgg aggregate calls list.
    prepareAggCalls(lagg, inputMap.left, calls);
    for (int i=0;i<calls.size();i++) {
      AggregateCall call = calls.get(i);
      projects.add(rexBuilder.makeInputRef(call.getType(), i + lagg.getGroupCount()));
    }
    int leftSize = calls.size();

    //prepare upperAgg aggregate calls list.
    prepareAggCalls(uagg, inputMap.right, calls);
    for (int i=0;i<lagg.getGroupCount();i++) {
      RelDataTypeField field = lagg.getRowType().getFieldList().get(i);
      projects.add(rexBuilder.makeInputRef(field.getType(), i));
    }

    for (int i=leftSize;i<calls.size();i++) {
      AggregateCall call = calls.get(i);
      projects.add(rexBuilder.makeInputRef(call.getType(), i+lagg.getGroupCount()));
    }

    RelNode joinRightChild = builder.push(input)
        .aggregate(builder.groupKey(lagg.getGroupSet().toArray()), calls)
        .build();

    RelNode project = builder.push(joinRightChild).project(projects).build();
    return joinRightChild;
  }

  private static void prepareAggCalls(Aggregate agg,
      Map<Integer, Integer> inputMap,
      List<AggregateCall> calls) {
    final Mappings.TargetMapping lowerTargetMap =
        Mappings.target(inputMap,
            inputMap.size(), agg.getRowType().getFieldCount());

    List<AggregateCall> laggAggregateCalls = agg.getAggCallList();
    for (int i=0;i<laggAggregateCalls.size();i++) {
      AggregateCall aggregateCall = laggAggregateCalls.get(i);
      calls.add(aggregateCall.transform(lowerTargetMap));
    }
  }

  Pair<Pair<Map<Integer, Integer>, Map<Integer, Integer>>, RelNode>
  merge(Project lpj, Project upj,
      RelNode input, RelBuilder builder) {
    List<RexNode> rexNodes = new ArrayList<>();
    Map<RexNode, Integer> duplicateRexNodes = new HashMap<>();
    // populate the lowerProject's rexNodes.
    Map<Integer, Integer> colLeftMap = prepareUniqueRexNodes(lpj, rexNodes, duplicateRexNodes);
    // populate the upperProject's rexNodes.
    Map<Integer, Integer> colRightMap = prepareUniqueRexNodes(upj, rexNodes, duplicateRexNodes);

    return Pair.of(Pair.of(colLeftMap, colRightMap), builder.push(input).project(rexNodes).build());
  }

  private static Map<Integer, Integer> prepareUniqueRexNodes(Project project,
      List<RexNode> rexNodes, Map<RexNode, Integer> duplicateRexNodes) {
    Map<Integer, Integer> colMap = new HashMap<>();
    List<RexNode> upjs = project.getProjects();
    for (int i=0;i<upjs.size();i++) {
      RexNode rexNode = upjs.get(i);
      if (duplicateRexNodes.containsKey(rexNode)) {
        colMap.put(i, duplicateRexNodes.get(rexNode));
        continue;
      }
      rexNodes.add(rexNode);
      duplicateRexNodes.put(rexNode, rexNodes.size() - 1);
      colMap.put(i, rexNodes.size() - 1);
    }
    return colMap;
  }

  RelNode merge(Config.Context ctx, RelNode input, RelBuilder builder) {

    Pair<Pair<Map<Integer, Integer>,
      Map<Integer, Integer>>, RelNode> mergedProjResult =
        merge(ctx.lowerJoinAggProject, ctx.upperJoinAggProject, input, builder);

    return merge(ctx.lowerJoinAgg,
        ctx.upperJoinAgg,
        mergedProjResult.right,
        builder, mergedProjResult.left);
  }

  @Override public void onMatch(RelOptRuleCall call) {
    Config.Context ctx = config.ContextSupplier().apply(call);
    RelBuilder builder = call.builder();
    RelNode result = merge(ctx, ctx.lowerJoinAggProject.getInput(), builder);

    final Pair<Join, List<RexNode>> joinAndProjections =
        RelOptUtil.pullProjectOnJoin(call, ctx.upperJoin, ctx.upperJoin.getJoinType(),
            ctx.projectBetweenJoins,
            null,
            ctx.lowerJoin, ctx.upperJoinAgg);

//    Pair<List<RexNode>, List<RexNode>> splits =
//        RexUtil.splitProjects(ctx.lowerJoin.getLeft(),
//            joinAndProjections.right);

    Map<Integer, Integer> fieldMap = new HashMap<>();
    int i=0;
    for (;i<ctx.lowerJoin.getRowType().getFieldCount();i++) {
      fieldMap.put(i, i);
    }
    for (int j=0;j < ctx.lowerJoinAgg.getGroupCount();j++,i++) {
      fieldMap.put(i, j+ctx.lowerJoin.getLeft().getRowType().getFieldCount());
    }

    for (int j=ctx.upperJoinAgg.getGroupCount();j<ctx.upperJoinAgg.getRowType().getFieldCount();j++) {
      fieldMap.put(i++, j+ctx.lowerJoin.getRowType().getFieldCount()-1);
    }

    Mappings.TargetMapping mapping =
        Mappings.target(fieldMap,
            ctx.lowerJoin.getLeft().getRowType().getFieldCount() + 2 * ctx.lowerJoinAgg.getRowType().getFieldCount(),
            ctx.lowerJoin.getLeft().getRowType().getFieldCount() + 2 * ctx.lowerJoinAgg.getRowType().getFieldCount());

    List<RexNode> projections = RexUtil.apply(mapping, joinAndProjections.right);
//    RelNode left = builder.push(ctx.projectBetweenJoins.getInput()).project(splits.left).build();
//
//    List<RexNode> rightProjs = new ArrayList<>();
//    rightProjs.addAll(splits.right.stream().map(nd -> RexUtil.shift(nd, 0, -1 * ctx.lowerJoinAgg.getGroupCount())).collect(Collectors.toList()));
//    for (int i=0;i<ctx.lowerJoinAgg.getGroupCount();i++) {
//      RelDataTypeField field = ctx.lowerJoinAgg.getRowType().getFieldList().get(i);
//      rightProjs.add(call.builder().getRexBuilder().makeInputRef(field.getType(), i));
//    }
//    for (int i=0;i<ctx.upperJoinAgg.getAggCallList().size();i++) {
//      AggregateCall c = ctx.upperJoinAgg.getAggCallList().get(i);
//      rightProjs.add(call.builder().getRexBuilder().makeInputRef(c.getType(), i+ctx.upperJoinAgg.getGroupCount()+ctx.lowerJoinAgg.getAggCallList().size()));
//    }
//
//    RelNode right = builder.push(result).project(rightProjs).build();




    // finally, create the projection on top of the join
    final RelBuilder relBuilder = call.builder();
    relBuilder.push(ctx.lowerJoin.getLeft());
    relBuilder.push(result);
    relBuilder.join(ctx.upperJoin.getJoinType(), ctx.upperJoin.getCondition());
    relBuilder.project(projections, ctx.upperJoin.getRowType().getFieldNames());
    call.transformTo(relBuilder.build());
//    RelNode mergedJoin = mergeJoins(ctx.lowerJoin, newJoinRight, ctx.upperJoin.getLeft(), call.builder());
//    List<RexNode> projects = new ArrayList<>();
//    List<RexNode> original = call.builder().getRexBuilder().identityProjects(mergedJoin.getRowType());
//    projects.add(original.get(0));
//    projects.add(original.get(2));
//    projects.add(original.get(1));
//    projects.add(original.get(3));
//    RelNode upperProj = call.builder().push(mergedJoin).project(projects).build();
//    call.transformTo(upperProj);
  }

  public interface Config extends RelRule.Config {

    class Context {
      Aggregate lowerJoinAgg;
      Aggregate upperJoinAgg;
      Join lowerJoin;
      Join upperJoin;
      Project lowerJoinAggProject;
      Project upperJoinAggProject;
      Project projectBetweenJoins;

      Context(Join lj, Join uj, Aggregate lja, Aggregate uja, Project ljap, Project ujap, Project pbjoins) {
        this.lowerJoin = lj;
        this.upperJoin = uj;
        this.lowerJoinAgg = lja;
        this.upperJoinAgg = uja;
        this.upperJoinAggProject = ujap;
        this.lowerJoinAggProject = ljap;
        this.projectBetweenJoins = pbjoins;
      }
    }
    Function<RelOptRuleCall, Context> ContextSupplier();


    Config DEFAULT = ImmutableLeftJoinReduceRule.JoinAggWithNoProjConfig.of()
        .withOperandFor(LogicalJoin.class);

    Config DEFAULT_WITH_PROJECT = ImmutableLeftJoinReduceRule.JoinAggWithOneProjConfig.of()
        .withOperandFor(LogicalProject.class, LogicalJoin.class);

    Config DEFAULT_WITH_PROJECT_PROJECT = ImmutableLeftJoinReduceRule.JoinAggWithProjectsConfig.of()
        .withOperandFor(LogicalProject.class, LogicalJoin.class);

    @Override default LeftJoinReduceRule toRule() {
      return new LeftJoinReduceRule(this);
    }
  }

  @Value.Immutable
  public interface JoinAggWithProjectsConfig extends Config {

    Function<RelOptRuleCall, Context> context =
        call -> {
          Context ctx =
              new Context(call.rel(2), call.rel(0),
              call.rel(4),
              call.rel(6),
              call.rel(5),
              call.rel(7),
              call.rel(1));
          return ctx;
        };

    @Override default Function<RelOptRuleCall, Context> ContextSupplier() {
      return context;
    }

    default LeftJoinReduceRule.Config withOperandFor(Class<? extends Project> projectClass, Class<? extends Join> joinClass) {
      return withOperandSupplier(b0 ->
          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
              .inputs(
                  bp -> bp.operand(projectClass).oneInput(b2 -> b2.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
                      .inputs(b -> b.operand(RelNode.class).anyInputs(),
                          bp1 -> bp1.operand(Aggregate.class).oneInput(bap -> bap.operand(Project.class).anyInputs()))),
                  bp1 -> bp1.operand(Aggregate.class).oneInput(bp -> bp.operand(Project.class).anyInputs())))
          .as(LeftJoinReduceRule.Config.class);
    }
  }

  @Value.Immutable
  interface JoinAggWithNoProjConfig extends Config {

    default LeftJoinReduceRule.Config withOperandFor(Class<? extends Join> joinClass) {
      return withOperandSupplier(b0 ->
          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
              .inputs(b2 -> b2.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
                      .inputs(b -> b.operand(RelNode.class).anyInputs(),
                          b -> b.operand(Aggregate.class).anyInputs()),
                  b -> b.operand(Aggregate.class).anyInputs()))
          .as(LeftJoinReduceRule.Config.class);
    }

    Function<RelOptRuleCall, Context> context =
        call -> {
          Context ctx =
              new Context(call.rel(2), call.rel(0),
              call.rel(4),
              call.rel(6),
              call.rel(5),
              call.rel(7),
              call.rel(1));
          return ctx;
        };

    @Override default Function<RelOptRuleCall, Context> ContextSupplier() {
      return context;
    }
  }

  @Value.Immutable
  interface JoinAggWithOneProjConfig extends Config {

    default LeftJoinReduceRule.Config withOperandFor(Class<? extends Project> projectClass, Class<? extends Join> joinClass) {
      return withOperandSupplier(b0 ->
          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
              .inputs(
                  bp -> bp.operand(projectClass).oneInput(b2 -> b2.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
                      .inputs(b -> b.operand(RelNode.class).anyInputs(),
                          bp1 -> bp1.operand(Aggregate.class).anyInputs())),
                  bp1 -> bp1.operand(Aggregate.class).anyInputs()))
          .as(LeftJoinReduceRule.Config.class);
    }

    Function<RelOptRuleCall, Context> context =
        call -> {
          Context ctx =
              new Context(call.rel(2), call.rel(0),
              call.rel(4),
              call.rel(6),
              call.rel(5),
              call.rel(7),
              call.rel(1));
          return ctx;
        };

    @Override default Function<RelOptRuleCall, Context> ContextSupplier() {
      return context;
    }
  }
}
