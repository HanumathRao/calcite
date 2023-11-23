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
import org.apache.calcite.plan.RelRule;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.core.Aggregate;
import org.apache.calcite.rel.core.AggregateCall;
import org.apache.calcite.rel.core.Join;
import org.apache.calcite.rel.core.JoinRelType;
import org.apache.calcite.rel.core.Project;
import org.apache.calcite.rel.logical.LogicalJoin;
import org.apache.calcite.rel.logical.LogicalProject;
import org.apache.calcite.rex.RexNode;
import org.apache.calcite.tools.RelBuilder;

import org.immutables.value.Value;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.function.Function;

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

  static class Context {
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

  /** Creates a ProjectJoinJoinRemoveRule. */
  protected LeftJoinReduceRule(Config config) {
    super(config);
  }

  @Override public boolean matches(RelOptRuleCall call) {
    Context ctx = config.ContextSupplier().apply(call);
    return ctx.lowerJoinAggProject.getInput() == ctx.upperJoinAggProject.getInput();
  }

  private RelNode mergeJoins(Join lj, RelNode right, RelNode left, RelBuilder builder) {
    return builder.push(left).push(right).join(lj.getJoinType(), lj.getCondition()).build();
  }

  private RelNode mergeAggs(Aggregate la, Aggregate ua, RelNode input, RelBuilder builder) {
    List<AggregateCall> calls = new ArrayList<>();
    calls.addAll(la.getAggCallList());
    calls.addAll(ua.getAggCallList());
    return builder.push(input).aggregate(builder.groupKey(la.getGroupSet().toArray()), calls).build();
  }

  private RelNode mergeProjects(Project laj, Project uaj, RelNode input, RelBuilder builder) {
    List<RexNode> rexNodes = new ArrayList<>();
    Set<RexNode> duplicateRexNodes = new HashSet<>();
    duplicateRexNodes.addAll(laj.getProjects());
    rexNodes.addAll(laj.getProjects());
    for (RexNode rexNode : uaj.getProjects()) {
      if (!duplicateRexNodes.contains(rexNode)) {
        rexNodes.add(rexNode);
      }
    }
    return builder.push(input).project(rexNodes).build();
  }

  @Override public void onMatch(RelOptRuleCall call) {
    Context ctx = config.ContextSupplier().apply(call);
    RelNode mergedProject = mergeProjects(ctx.upperJoinAggProject, ctx.lowerJoinAggProject, ctx.lowerJoinAggProject.getInput(), call.builder());
    RelNode mergedAgg = mergeAggs(ctx.lowerJoinAgg, ctx.upperJoinAgg, mergedProject, call.builder());
    RelNode mergedJoin = mergeJoins(ctx.lowerJoin, mergedAgg, ctx.upperJoin.getLeft(), call.builder());
    List<RexNode> projects = new ArrayList<>();
    List<RexNode> original = call.builder().getRexBuilder().identityProjects(mergedJoin.getRowType());
    projects.add(original.get(0));
    projects.add(original.get(2));
    projects.add(original.get(1));
    projects.add(original.get(3));
    RelNode upperProj = call.builder().push(mergedJoin).project(projects).build();
    call.transformTo(upperProj);
  }

  public interface Config extends RelRule.Config {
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
              new Context(call.rel(0), call.rel(2),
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
              new Context(call.rel(0), call.rel(2),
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
              new Context(call.rel(0), call.rel(2),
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


//  /** Rule configuration. */
//  @Value.Immutable
//  public interface Config extends RelRule.Config {
//
//    Function<RelOptRuleCall, Context> JoinAggWithSingleProj =
//        new Function<RelOptRuleCall, Context>() {
//          @Override
//          public Context apply(RelOptRuleCall call) {
//            Context ctx = new Context(call.rel(0),
//                call.rel(2),
//                call.rel(4),
//                call.rel(6),
//                call.rel(5),
//                call.rel(7),
//                call.rel(1));
//            return ctx;
//          }
//        };
//
//    Function<RelOptRuleCall, Context> JoinAggWithAllProjects =
//        new Function<RelOptRuleCall, Context>() {
//          @Override
//          public Context apply(RelOptRuleCall call) {
//            Context ctx = new Context(call.rel(0),
//                call.rel(2),
//                call.rel(4),
//                call.rel(6),
//                call.rel(5),
//                call.rel(7),
//                call.rel(1));
//            return ctx;
//          }
//        };
//
//
//
//    Config DEFAULT = ImmutableLeftJoinReduceRule.Config.of()
//        .withOperandFor(LogicalJoin.class).nor;
//
//    Config DEFAULT_WITH_PROJECT = ImmutableLeftJoinReduceRule.Config.of()
//        .withOperandFor(LogicalProject.class, LogicalJoin.class);
//
//    Config DEFAULT_WITH_PROJECT_PROJECT = ImmutableLeftJoinReduceRule.Config.of()
//        .withOperandForProject(LogicalProject.class, LogicalJoin.class);
//
//    @Override default LeftJoinReduceRule toRule() {
//      return new LeftJoinReduceRule(this);
//    }
//
//    default LeftJoinReduceRule.Config withOperandFor(Class<? extends Join> joinClass) {
//      return withOperandSupplier(b0 ->
//          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
//              .inputs(b2 -> b2.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
//                      .inputs(b -> b.operand(RelNode.class).anyInputs(),
//                              b -> b.operand(Aggregate.class).anyInputs()),
//                  b -> b.operand(Aggregate.class).anyInputs()))
//          .as(LeftJoinReduceRule.Config.class);
//    }
//
//    default LeftJoinReduceRule.Config withOperandFor(Class<? extends Project> projectClass, Class<? extends Join> joinClass) {
//      return withOperandSupplier(b0 ->
//          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
//              .inputs(bp -> bp.operand(projectClass).oneInput(b2 -> b2.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
//                      .inputs(b -> b.operand(RelNode.class).anyInputs(),
//                          bp1 -> bp1.operand(Aggregate.class).anyInputs())),
//                  bp1 -> bp1.operand(Aggregate.class).anyInputs()))
//          .as(LeftJoinReduceRule.Config.class);
//    }
//
//    default LeftJoinReduceRule.Config withOperandForProject(Class<? extends Project> projectClass, Class<? extends Join> joinClass) {
//      return withOperandSupplier(b0 ->
//          b0.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
//              .inputs(bp -> bp.operand(projectClass).oneInput(b2 -> b2.operand(joinClass).predicate(j -> j.getJoinType() == JoinRelType.LEFT)
//                      .inputs(b -> b.operand(RelNode.class).anyInputs(),
//                          bp1 -> bp1.operand(Aggregate.class).oneInput(bap -> bap.operand(Project.class).anyInputs()))),
//                  bp1 -> bp1.operand(Aggregate.class).oneInput(bp -> bp.operand(Project.class).anyInputs())))
//          .as(LeftJoinReduceRule.Config.class);
//    }
//  }
}
