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

import org.apache.calcite.plan.RelOptRule;
import org.apache.calcite.plan.RelOptRuleCall;
import org.apache.calcite.plan.RelOptUtil;
import org.apache.calcite.plan.RelRule;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.core.Aggregate;
import org.apache.calcite.rel.core.AggregateCall;
import org.apache.calcite.rel.core.Join;
import org.apache.calcite.rel.core.JoinRelType;
import org.apache.calcite.rel.core.Project;
import org.apache.calcite.rel.core.RelFactories;
import org.apache.calcite.rel.logical.LogicalJoin;
import org.apache.calcite.rel.logical.LogicalProject;
import org.apache.calcite.rex.RexCall;
import org.apache.calcite.rex.RexInputRef;
import org.apache.calcite.rex.RexNode;
import org.apache.calcite.rex.RexUtil;
import org.apache.calcite.sql.SqlKind;
import org.apache.calcite.tools.RelBuilder;
import org.apache.calcite.util.Pair;
import org.apache.calcite.util.mapping.Mappings;

import org.immutables.value.Value;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;

/**
 * Rule to merge two aggregate nodes which are right side of the join.
 */

@Value.Enclosing
public class LeftJoinReduceRule
    extends RelRule<LeftJoinReduceRule.Config>
    implements TransformationRule {

  public static final RelOptRule LEFT_JOIN_LEFT_JOIN_AGG_RULE =
      Config.DEFAULT.toRule();

  public static final RelOptRule LEFT_JOIN_PROJECT_LEFT_JOIN_AGG_RULE =
      Config.DEFAULT_WITH_PROJECT.toRule();

  public static final RelOptRule LEFT_JOIN_PROJECT_LEFT_JOIN_PROJECT_AGG_RULE =
      Config.DEFAULT_WITH_PROJECT_PROJECT.toRule();

  public static final RelOptRule LEFT_JOIN_PROJECT_LEFT_JOIN_LOWER_PROJECT_AGG_RULE =
      Config.DEFAULT_WITH_LOWER_PROJECT_AGG.toRule();

  public static final RelOptRule LEFT_JOIN_PROJECT_LEFT_JOIN_UPPER_PROJECT_AGG_RULE =
      Config.DEFAULT_WITH_UPPER_PROJECT_AGG.toRule();


  /** Creates a ProjectJoinJoinRemoveRule. */
  protected LeftJoinReduceRule(Config config) {
    super(config);
  }

  @Override public boolean matches(RelOptRuleCall call) {
    Config.Context ctx = config.contextSupplier().apply(call);
    if (ctx.lowerJoinAggProject == null
        || ctx.upperJoinAggProject == null
        || ctx.projectBetweenJoins == null) {
      return false;
    }

    if (!checkForJoinConditions(ctx)) {
      return false;
    }
    return ctx.lowerJoinAggProject.getInput() == ctx.upperJoinAggProject.getInput();
  }

  private static boolean checkForJoinConditions(Config.Context ctx) {
    // check for the both join conditions to have a simple equality
    if (ctx.upperJoin.getCondition().getKind() != SqlKind.EQUALS
        || ctx.lowerJoin.getCondition().getKind() != SqlKind.EQUALS) {
      return false;
    }

    RexNode upperJoinCondition = ctx.upperJoin.getCondition();
    final List<RexNode> upperCondOperands = ((RexCall) upperJoinCondition).getOperands();
    RexNode op0 = upperCondOperands.get(0);
    RexNode op1 = upperCondOperands.get(1);
    RexNode lowerJoinCondition = ctx.lowerJoin.getCondition();
    final List<RexNode> lowerCondOperands = ((RexCall) lowerJoinCondition).getOperands();
    RexNode op00 = lowerCondOperands.get(0);
    RexNode op01 = lowerCondOperands.get(1);
    if (!(op0 instanceof RexInputRef
        && op1 instanceof RexInputRef
        && op00 instanceof RexInputRef
        && op01 instanceof RexInputRef)) {
      return false;
    }

    RexInputRef upperLeftCol =
        ((RexInputRef) op0).getIndex() < ctx.upperJoin.getLeft().getRowType().getFieldCount()
            ? (RexInputRef) op0
            : (RexInputRef) op1;

    RexInputRef upperRightCol =
        ((RexInputRef) op0).getIndex() < ctx.upperJoin.getLeft().getRowType().getFieldCount()
            ? (RexInputRef) op1
            : (RexInputRef) op0;

    RexInputRef lowerLeftCol =
        ((RexInputRef) op00).getIndex() < ctx.lowerJoin.getLeft().getRowType().getFieldCount()
            ? (RexInputRef) op00
            : (RexInputRef) op01;

    RexInputRef lowerRightCol =
        ((RexInputRef) op0).getIndex() < ctx.lowerJoin.getLeft().getRowType().getFieldCount()
            ? (RexInputRef) op01
            : (RexInputRef) op00;

    List<RelNode> upperLeftStream = new ArrayList<>();
    upperLeftStream.add(ctx.projectBetweenJoins);
    upperLeftStream.add(ctx.lowerJoin.getLeft());

    List<RelNode> upperRightStream = new ArrayList<>();
    upperRightStream.add(ctx.upperJoinAgg);
    upperRightStream.add(ctx.upperJoinAggProject);
    upperRightStream.add(ctx.upperJoinAggProject.getInput());

    List<RelNode> lowerLeftStream = new ArrayList<>();
    lowerLeftStream.add(ctx.lowerJoin.getLeft());

    List<RelNode> lowerRightStream = new ArrayList<>();
    lowerRightStream.add(ctx.lowerJoinAgg);
    lowerRightStream.add(ctx.lowerJoinAggProject);
    lowerRightStream.add(ctx.lowerJoinAggProject.getInput());

    int upperLeftCondIndex = visit(upperLeftCol.getIndex(), 0, upperLeftStream);
    int upperRightCondIndex = visit(upperRightCol.getIndex()
        - ctx.upperJoin.getLeft().getRowType().getFieldCount(), 0, upperRightStream);
    int lowerLeftCondIndex = visit(lowerLeftCol.getIndex(), 0, lowerLeftStream);
    int lowerRightCondIndex = visit(lowerRightCol.getIndex()
        - ctx.lowerJoin.getLeft().getRowType().getFieldCount(), 0, lowerRightStream);

    if (upperLeftCondIndex != lowerLeftCondIndex
        || upperRightCondIndex != lowerRightCondIndex
        || upperLeftCondIndex == -1
        || lowerLeftCondIndex == -1) {
      return false;
    }

    return true;
  }

  private static int visit(int index, int currIdx, List<RelNode> relNodes) {
    if (currIdx == relNodes.size() - 1) {
      return index;
    }
    RelNode curr_node = relNodes.get(currIdx);
    if (curr_node instanceof Project) {
      RexNode expr = ((Project) curr_node).getProjects().get(index);
      if (!(expr instanceof RexInputRef)) {
        return -1;
      } else {
        return visit(((RexInputRef) expr).getIndex(), currIdx + 1, relNodes);
      }
    } else if (curr_node instanceof Aggregate) {
      if (((Aggregate) curr_node).getGroupCount() > index) {
        int input_idx = ((Aggregate) curr_node).getGroupSet().toList().get(index);
        return visit(input_idx, currIdx + 1, relNodes);
      } else {
        return -1;
      }
    } else {
      return -1;
    }
  }

  RelNode merge(Aggregate lagg, Aggregate uagg,
      RelNode input, RelBuilder builder,
      Pair<Map<Integer, Integer>, Map<Integer, Integer>> inputMap) {
    List<AggregateCall> calls = new ArrayList<>();
    // prepare lowerAgg aggregate calls list.
    prepareAggCalls(lagg, inputMap.left, calls);

    // prepare upperAgg aggregate calls list.
    prepareAggCalls(uagg, inputMap.right, calls);

    RelNode joinRightChild = builder.push(input)
        .aggregate(builder.groupKey(lagg.getGroupSet().toArray()), calls)
        .build();
    return joinRightChild;
  }

  private static void prepareAggCalls(Aggregate agg,
      Map<Integer, Integer> inputMap,
      List<AggregateCall> calls) {
    final Mappings.TargetMapping lowerTargetMap =
        Mappings.target(inputMap,
            inputMap.size(), inputMap.size());

    List<AggregateCall> laggAggregateCalls = agg.getAggCallList();
    for (int i = 0; i < laggAggregateCalls.size(); i++) {
      AggregateCall aggregateCall = laggAggregateCalls.get(i);
      calls.add(aggregateCall.transform(lowerTargetMap));
    }
  }

  Pair<Pair<Map<Integer, Integer>,
      Map<Integer, Integer>>, RelNode> merge(Project lpj, Project upj,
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
    for (int i = 0; i < upjs.size(); i++) {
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
    Config.Context ctx = config.contextSupplier().apply(call);
    RelBuilder builder = call.builder();
    RelNode result = merge(ctx, ctx.lowerJoinAggProject.getInput(), builder);

    final Pair<Join, List<RexNode>> joinAndProjections =
        RelOptUtil.pullProjectOnJoin(ctx.upperJoin, ctx.upperJoin.getJoinType(),
            ctx.projectBetweenJoins,
            null,
            ctx.lowerJoin, ctx.upperJoinAgg);

    Map<Integer, Integer> fieldMap = new HashMap<>();
    int i = 0;
    for (; i < ctx.lowerJoin.getRowType().getFieldCount(); i++) {
      fieldMap.put(i, i);
    }
    for (int j = 0; j < ctx.lowerJoinAgg.getGroupCount(); j++, i++) {
      fieldMap.put(i, j + ctx.lowerJoin.getLeft().getRowType().getFieldCount());
    }

    for (int j = ctx.upperJoinAgg.getGroupCount();
         j < ctx.upperJoinAgg.getRowType().getFieldCount(); j++) {
      fieldMap.put(i++, j + ctx.lowerJoin.getRowType().getFieldCount() - 1);
    }

    Mappings.TargetMapping mapping =
        Mappings.target(fieldMap,
            ctx.lowerJoin.getLeft().getRowType().getFieldCount()
                + ctx.lowerJoinAgg.getRowType().getFieldCount()
                + ctx.upperJoinAgg.getRowType().getFieldCount(),
            ctx.lowerJoin.getLeft().getRowType().getFieldCount()
                + ctx.lowerJoinAgg.getRowType().getFieldCount()
                + ctx.upperJoinAgg.getRowType().getFieldCount());

    RexNode condition =
        RexUtil.shift(ctx.upperJoin.getCondition(),
            ctx.projectBetweenJoins.getRowType().getFieldCount(),
            ctx.lowerJoin.getRowType().getFieldCount()
                - ctx.projectBetweenJoins.getRowType().getFieldCount());

    List<RexNode> projections = RexUtil.apply(mapping, joinAndProjections.right);
    // finally, create the projection on top of the join
    final RelBuilder relBuilder = call.builder();
    relBuilder.push(ctx.lowerJoin.getLeft());
    relBuilder.push(result);
    relBuilder.join(ctx.upperJoin.getJoinType(),
        RexUtil.apply(mapping, condition));
    relBuilder.project(projections, ctx.upperJoin.getRowType().getFieldNames());
    call.transformTo(relBuilder.build());
  }

  /**
   * Config for the merge join agg rule.
   */
  public interface Config extends RelRule.Config {

    /**
     * Context class.
     */
    class Context {
      Aggregate lowerJoinAgg;
      Aggregate upperJoinAgg;
      Join lowerJoin;
      Join upperJoin;
      Project lowerJoinAggProject;
      Project upperJoinAggProject;
      Project projectBetweenJoins;

      Context(Join lj, Join uj,
          Aggregate lja, Aggregate uja,
          Project ljap, Project ujap, Project pbjoins) {
        this.lowerJoin = lj;
        this.upperJoin = uj;
        this.lowerJoinAgg = lja;
        this.upperJoinAgg = uja;
        this.upperJoinAggProject = ujap;
        this.lowerJoinAggProject = ljap;
        this.projectBetweenJoins = pbjoins;
      }
    }
    Function<RelOptRuleCall, Context> contextSupplier();


    Config DEFAULT = ImmutableLeftJoinReduceRule.JoinAggWithNoProjConfig.of()
        .withOperandFor(LogicalJoin.class);

    Config DEFAULT_WITH_PROJECT =
        ImmutableLeftJoinReduceRule.JoinAggWithOneProjConfig.of()
            .withOperandFor(LogicalProject.class, LogicalJoin.class);

    Config DEFAULT_WITH_PROJECT_PROJECT =
        ImmutableLeftJoinReduceRule.JoinAggWithProjectsConfig.of()
            .withOperandFor(LogicalProject.class, LogicalJoin.class);

    Config DEFAULT_WITH_LOWER_PROJECT_AGG =
        ImmutableLeftJoinReduceRule.JoinAggWithProjectOnLowerAggregateConfig.of()
            .withOperandFor(LogicalProject.class, LogicalJoin.class);

    Config DEFAULT_WITH_UPPER_PROJECT_AGG =
        ImmutableLeftJoinReduceRule.JoinAggWithProjectOnUpperAggregateConfig.of()
            .withOperandFor(LogicalProject.class, LogicalJoin.class);

    @Override default LeftJoinReduceRule toRule() {
      return new LeftJoinReduceRule(this);
    }

    static Project createProject(RelNode relNode) {
      return (Project) RelOptUtil.createProject(RelFactories.DEFAULT_PROJECT_FACTORY,
          relNode,
          Mappings.asListNonNull(Mappings.createIdentity(relNode.getRowType().getFieldCount())),
          true);
    }
  }

  /**
   * Config for the join agg with project.
   */
  @Value.Immutable
  public interface JoinAggWithProjectsConfig extends Config {

    Function<RelOptRuleCall, Context> CONTEXT =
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

    @Override default Function<RelOptRuleCall, Context> contextSupplier() {
      return CONTEXT;
    }

    default LeftJoinReduceRule.Config withOperandFor(Class<? extends Project> projectClass,
        Class<? extends Join> joinClass) {
      return withOperandSupplier(b0 ->
          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
              .inputs(
                  bp -> bp.operand(projectClass).oneInput(b2 ->
                      b2.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
                          .inputs(b -> b.operand(RelNode.class).anyInputs(),
                              bp1 -> bp1.operand(Aggregate.class).oneInput(bap ->
                                  bap.operand(Project.class).anyInputs()))),
                  bp1 -> bp1.operand(Aggregate.class).oneInput(bp
                      -> bp.operand(Project.class).anyInputs())))
          .withDescription("LeftJoinReduceRuleWithSingleProject")
          .as(LeftJoinReduceRule.Config.class);
    }
  }

  /**
   * Config for the join agg with lower project.
   */
  @Value.Immutable
  public interface JoinAggWithProjectOnLowerAggregateConfig extends Config {

    Function<RelOptRuleCall, Context> CONTEXT =
        call -> {
          Context ctx =
              new Context(call.rel(2), call.rel(0),
                  call.rel(4),
                  call.rel(6),
                  call.rel(5),
                  Config.createProject(call.rel(6).getInput(0)),
                  call.rel(1));
          return ctx;
        };

    @Override default Function<RelOptRuleCall, Context> contextSupplier() {
      return CONTEXT;
    }

    default LeftJoinReduceRule.Config withOperandFor(Class<? extends Project> projectClass,
        Class<? extends Join> joinClass) {
      return withOperandSupplier(b0 ->
          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
              .inputs(
                  bp -> bp.operand(projectClass).oneInput(b2 ->
                      b2.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
                          .inputs(b -> b.operand(RelNode.class).anyInputs(),
                              bp1 -> bp1.operand(Aggregate.class).oneInput(bap ->
                                  bap.operand(Project.class).anyInputs()))),
                  bp1 -> bp1.operand(Aggregate.class).anyInputs()))
          .withDescription("JoinAggWithProjectOnLowerAggregateConfig")
          .as(LeftJoinReduceRule.Config.class);
    }
  }

  /**
   * Config for the join agg with upper project.
   */
  @Value.Immutable
  public interface JoinAggWithProjectOnUpperAggregateConfig extends Config {

    Function<RelOptRuleCall, Context> CONTEXT =
        call -> {
          Context ctx =
              new Context(call.rel(2), call.rel(0),
                  call.rel(4),
                  call.rel(5),
                  Config.createProject(call.rel(4).getInput(0)),
                  call.rel(6),
                  call.rel(1));
          return ctx;
        };

    @Override default Function<RelOptRuleCall, Context> contextSupplier() {
      return CONTEXT;
    }

    default LeftJoinReduceRule.Config withOperandFor(Class<? extends Project> projectClass,
        Class<? extends Join> joinClass) {
      return withOperandSupplier(b0 ->
          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
              .inputs(
                  bp -> bp.operand(projectClass).oneInput(b2 ->
                      b2.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
                          .inputs(b -> b.operand(RelNode.class).anyInputs(),
                              bp1 -> bp1.operand(Aggregate.class).anyInputs())),
                  bp1 -> bp1.operand(Aggregate.class).oneInput(bp
                      -> bp.operand(Project.class).anyInputs())))
          .withDescription("JoinAggWithProjectOnUpperAggregateConfig")
          .as(LeftJoinReduceRule.Config.class);
    }
  }

  /**
   * Config for the join agg with no project.
   */
  @Value.Immutable
  interface JoinAggWithNoProjConfig extends Config {

    default LeftJoinReduceRule.Config withOperandFor(Class<? extends Join> joinClass) {
      return withOperandSupplier(b0 ->
          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
              .inputs(
                  b2 -> b2.operand(joinClass).predicate(j ->
                      j.getJoinType() == JoinRelType.LEFT)
                          .inputs(b -> b.operand(RelNode.class).anyInputs(),
                              b -> b.operand(Aggregate.class).anyInputs()),
                  b -> b.operand(Aggregate.class).anyInputs()))
          .withDescription("LeftJoinReduceRuleWithNoProject")
          .as(LeftJoinReduceRule.Config.class);
    }

    Function<RelOptRuleCall, Context> CONTEXT =
        call -> {
          Context ctx =
              new Context(call.rel(1), call.rel(0),
              call.rel(3),
              call.rel(4),
              Config.createProject(call.rel(3).getInput(0)),
              Config.createProject(call.rel(4).getInput(0)),
              Config.createProject(call.rel(1)));
          return ctx;
        };

    @Override default Function<RelOptRuleCall, Context> contextSupplier() {
      return CONTEXT;
    }
  }

  /**
   * Config for join agg with one project.
   */
  @Value.Immutable
  interface JoinAggWithOneProjConfig extends Config {

    default LeftJoinReduceRule.Config withOperandFor(Class<? extends Project> projectClass,
        Class<? extends Join> joinClass) {
      return withOperandSupplier(b0 ->
          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
              .inputs(
                  bp -> bp.operand(projectClass).oneInput(b2 ->
                      b2.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
                          .inputs(b -> b.operand(RelNode.class).anyInputs(),
                              bp1 -> bp1.operand(Aggregate.class).anyInputs())),
                  bp1 -> bp1.operand(Aggregate.class).anyInputs()))
          .withDescription("LeftJoinReduceRuleWithOneProj")
          .as(LeftJoinReduceRule.Config.class);
    }

    Function<RelOptRuleCall, Context> CONTEXT =
        call -> {
          Context ctx =
              new Context(call.rel(2), call.rel(0),
              call.rel(4),
              call.rel(5),
              Config.createProject(call.rel(4).getInput(0)),
              Config.createProject(call.rel(5).getInput(0)),
              call.rel(1));
          return ctx;
        };

    @Override default Function<RelOptRuleCall, Context> contextSupplier() {
      return CONTEXT;
    }
  }
}
