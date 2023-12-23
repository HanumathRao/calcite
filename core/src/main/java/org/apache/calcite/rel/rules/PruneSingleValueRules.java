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
import org.apache.calcite.plan.RelRule;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.core.Correlate;
import org.apache.calcite.rel.core.Join;
import org.apache.calcite.rel.core.JoinRelType;
import org.apache.calcite.rel.core.Values;
import org.apache.calcite.rel.logical.LogicalValues;
import org.apache.calcite.rex.RexBuilder;
import org.apache.calcite.rex.RexInputRef;
import org.apache.calcite.rex.RexLiteral;
import org.apache.calcite.rex.RexNode;
import org.apache.calcite.rex.RexShuttle;
import org.apache.calcite.rex.RexUtil;
import org.apache.calcite.sql.fun.SqlStdOperatorTable;
import org.apache.calcite.tools.RelBuilder;

import org.immutables.value.Value;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.List;
import java.util.stream.Collectors;

/**
 * Collection of rules which simplify sections of query plan which are known to
 * produce single row.
 *
 * <p>Conventionally, the way to represent a single row relational expression is
 * with a {@link Values} that has one tuple.
 *
 * @see LogicalValues#createOneRow
 */
public abstract class PruneSingleValueRules {

  public static final RelOptRule JOIN_LEFT_INSTANCE =
      PruneSingleValueRules.JoinLeftSingleRuleConfig.DEFAULT.toRule();

  public static final RelOptRule JOIN_RIGHT_INSTANCE =
      PruneSingleValueRules.JoinRightSingleRuleConfig.DEFAULT.toRule();


  /**
   * Rule that converts a {@link Correlate} to empty if its right child is empty.
   *
   * <p>Examples:
   * <ul>
   * <li>Correlate(Scan(Emp), Empty, INNER) becomes Empty</li>
   * <li>Correlate(Scan(Emp), Empty, SEMI) becomes Empty</li>
   * <li>Correlate(Scan(Emp), Empty, ANTI) becomes Scan(Emp)</li>
   * <li>Correlate(Scan(Emp), Empty, LEFT) becomes Project(Scan(Emp)) where the Project adds
   * additional typed null columns to match the join type output.</li>
   * </ul>
   */
  public static final RelOptRule CORRELATE_RIGHT_INSTANCE =
      PruneSingleValueRules.CorrelateRightSingleValueRuleConfig.DEFAULT.toRule();

  /**
   * Rule that converts a {@link Correlate} to empty if its left child is empty.
   */
  public static final RelOptRule CORRELATE_LEFT_INSTANCE =
      PruneSingleValueRules.CorrelateLeftSingleValueRuleConfig.DEFAULT.toRule();

  /**
   * Abstract prune empty rule that implements SubstitutionRule interface.
   */
  protected abstract static class PruneSingleValueRule
      extends RelRule<PruneSingleValueRule.Config>
      implements SubstitutionRule {
    protected PruneSingleValueRule(PruneSingleValueRule.Config config) {
      super(config);
    }

    @Override public boolean autoPruneOld() {
      return true;
    }

    /** Rule configuration. */
    public interface Config extends RelRule.Config {
      @Override PruneSingleValueRule toRule();
    }
  }

  /** Configuration for a rule that simplifies join node
   *  with constant row on its right input. */
  @Value.Immutable
  public interface JoinRightSingleRuleConfig extends PruneSingleValueRule.Config {
    JoinRightSingleRuleConfig DEFAULT = ImmutableJoinRightSingleRuleConfig.of()
        .withOperandSupplier(b0 ->
            b0.operand(Join.class).inputs(
                b1 -> b1.operand(RelNode.class).anyInputs(),
                b2 -> b2.operand(Values.class).predicate(Values::isSingleValue).noInputs()))
        .withDescription("PruneJoinSingleValue(right)");

    @Override default PruneSingleValueRules.PruneSingleValueRule toRule() {
      return new PruneSingleValueRules.PruneSingleValueRule(this) {
        @Override public void onMatch(RelOptRuleCall call) {
          final Join join = call.rel(0);
          if (join.getJoinType() == JoinRelType.RIGHT
              || join.getJoinType() == JoinRelType.FULL) {
            return;
          }
          final Values values = call.rel(2);
          final RelNode right = call.rel(1);
          final RelBuilder relBuilder = call.builder();
          BitSet bitSet = new BitSet(join.getRowType().getFieldCount());
          bitSet.set(join.getLeft().getRowType().getFieldCount(),
              join.getRowType().getFieldCount());
          final RexNode condition =
              new ReplaceExprWithConstValue(bitSet,
                  values.tuples.get(0),
                  -1 * join.getLeft().getRowType().getFieldCount()).go(join.getCondition());
          RexBuilder rexBuilder = relBuilder.getRexBuilder();
          List<RexNode> rexLiterals = null;
          if (join.getJoinType() == JoinRelType.LEFT) {
            rexLiterals = values.tuples.get(0).stream().map(lit ->
                rexBuilder.makeCall(SqlStdOperatorTable.CASE, condition,
                    lit, rexBuilder.makeNullLiteral(lit.getType()))).collect(Collectors.toList());
          } else {
            rexLiterals = values.tuples.get(0).stream().collect(Collectors.toList());
          }
          List<RexNode> projects = new ArrayList<>();
          relBuilder.push(right)
              .filter(condition);
          List<RexNode> rexNodes = right
              .getRowType()
              .getFieldList()
              .stream().map(fld ->
                  relBuilder.field(fld.getIndex())).collect(Collectors.toList());
          projects.addAll(rexNodes);
          projects.addAll(rexLiterals);
          call.transformTo(relBuilder
              .project(projects).build());
        }
      };
    }
  }

  /** Configuration for a rule that simplifies correlate node
   *  with constant row on its left input. */
  @Value.Immutable
  interface CorrelateLeftSingleValueRuleConfig extends PruneSingleValueRule.Config {
    PruneSingleValueRules.CorrelateLeftSingleValueRuleConfig DEFAULT =
        ImmutableCorrelateLeftSingleValueRuleConfig.of()
        .withOperandSupplier(b0 ->
            b0.operand(Correlate.class).inputs(
                b1 -> b1.operand(Values.class).predicate(Values::isSingleValue).noInputs(),
                b2 -> b2.operand(RelNode.class).anyInputs()))
        .withDescription("PruneSingleValueCorrelate(left)");
    @Override default PruneSingleValueRules.PruneSingleValueRule toRule() {
      return new PruneSingleValueRules.PruneSingleValueRule(this) {
        @Override public void onMatch(RelOptRuleCall call) {
          final RelBuilder relBuilder = call.builder();
          final Correlate corr = call.rel(0);
          final Values values = call.rel(1);
          final RelNode right = call.rel(2);
          final RelNode newRel;
          switch (corr.getJoinType()) {
          case LEFT:
            newRel = null;
            break;
          case INNER:
          case SEMI:
            BitSet bitSet = new BitSet(corr.getRowType().getFieldCount());
            bitSet.set(0, corr.getLeft().getRowType().getFieldCount());
            List<RexNode> rexLiterals = values.tuples.get(0).stream().collect(Collectors.toList());
            List<RexNode> projects = new ArrayList<>();
            relBuilder.push(right);
            List<RexNode> rexNodes = right
                .getRowType()
                .getFieldList()
                .stream().map(fld ->
                    relBuilder.field(fld.getIndex())).collect(Collectors.toList());
            projects.addAll(rexLiterals);
            projects.addAll(rexNodes);
            newRel = relBuilder.project(projects).build();
            break;
          case ANTI:
            newRel = right;
            break;
          default:
            throw new IllegalStateException("Correlate does not support " + corr.getJoinType());
          }
          if (newRel != null) {
            call.transformTo(newRel);
          }
        }
      };
    }
  }

  /** Configuration for a rule that simplifies correlate node
   *  with constant row on its right input. */
  @Value.Immutable
  interface CorrelateRightSingleValueRuleConfig extends PruneSingleValueRule.Config {
    PruneSingleValueRules.CorrelateRightSingleValueRuleConfig DEFAULT =
        ImmutableCorrelateRightSingleValueRuleConfig.of()
        .withOperandSupplier(b0 ->
            b0.operand(Correlate.class).inputs(
                b1 -> b1.operand(RelNode.class).anyInputs(),
                b2 -> b2.operand(Values.class).predicate(Values::isSingleValue).noInputs()))
        .withDescription("PruneSingleValueCorrelate(right)");

    @Override default PruneSingleValueRules.PruneSingleValueRule toRule() {
      return new PruneSingleValueRules.PruneSingleValueRule(this) {
        @Override public void onMatch(RelOptRuleCall call) {
          final RelBuilder relBuilder = call.builder();
          final Correlate corr = call.rel(0);
          final RelNode left = call.rel(1);
          final Values values = call.rel(2);
          RelBuilder b = call.builder();
          final RelNode newRel;
          switch (corr.getJoinType()) {
          case LEFT:
            newRel = null;
            break;
          case INNER:
          case SEMI:
            BitSet bitSet = new BitSet(corr.getRowType().getFieldCount());
            bitSet.set(0, corr.getLeft().getRowType().getFieldCount());
            List<RexNode> rexLiterals = values.tuples.get(0).stream().collect(Collectors.toList());
            List<RexNode> projects = new ArrayList<>();
            relBuilder.push(left);
            List<RexNode> rexNodes = left
                .getRowType()
                .getFieldList()
                .stream().map(fld ->
                    relBuilder.field(fld.getIndex())).collect(Collectors.toList());
            projects.addAll(rexLiterals);
            projects.addAll(rexNodes);
            newRel = relBuilder.project(projects).build();
            break;
          case ANTI:
            newRel = left;
            break;
          default:
            throw new IllegalStateException("Correlate does not support " + corr.getJoinType());
          }
          if (newRel != null) {
            call.transformTo(newRel);
          }
        }
      };
    }
  }

  /**
   * A rex shuttle to replace parts of the rexNode with constant values
   * from a constant row.
   */
  private static class ReplaceExprWithConstValue extends RexShuttle {

    private final BitSet bitSet;
    private final List<RexLiteral> fieldValues;
    private final int offset;
    ReplaceExprWithConstValue(BitSet bitSet, List<RexLiteral> values, int offset) {
      this.bitSet = bitSet;
      this.fieldValues = values;
      this.offset = offset;
    }
    @Override public RexNode visitInputRef(RexInputRef inputRef) {
      if (bitSet.get(inputRef.getIndex())) {
        return this.fieldValues.get(inputRef.getIndex() + offset);
      }
      return super.visitInputRef(inputRef);
    }

    public RexNode go(RexNode condition) {
      return condition.accept(this);
    }
  }

  /** Configuration for a rule that simplifies join node
   *  with constant row on its left input. */
  @Value.Immutable
  interface JoinLeftSingleRuleConfig extends PruneSingleValueRule.Config {
    JoinLeftSingleRuleConfig DEFAULT = ImmutableJoinLeftSingleRuleConfig.of()
        .withOperandSupplier(b0 ->
            b0.operand(Join.class).inputs(
                b1 -> b1.operand(Values.class).predicate(Values::isSingleValue).noInputs(),
                b2 -> b2.operand(RelNode.class).anyInputs()))
        .withDescription("PruneJoinSingleValueRule(left)");

    @Override default PruneSingleValueRules.PruneSingleValueRule toRule() {
      return new PruneSingleValueRules.PruneSingleValueRule(this) {
        @Override public void onMatch(RelOptRuleCall call) {
          final Join join = call.rel(0);
          if (join.getJoinType() == JoinRelType.LEFT
              || join.getJoinType() == JoinRelType.FULL) {
            return;
          }
          final Values values = call.rel(1);
          final RelNode right = call.rel(2);
          final RelBuilder relBuilder = call.builder();
          RexBuilder rexBuilder = relBuilder.getRexBuilder();
          BitSet bitSet = new BitSet(join.getRowType().getFieldCount());
          bitSet.set(0, join.getLeft().getRowType().getFieldCount());
          RexNode condition =
              new ReplaceExprWithConstValue(bitSet,
                  values.tuples.get(0),
                  0).go(join.getCondition());
          final RexNode shiftedCond =
              RexUtil.shift(condition, -1 * join.getLeft().getRowType().getFieldCount());
          List<RexNode> rexLiterals = null;
          if (join.getJoinType() == JoinRelType.RIGHT) {
            rexLiterals = values.tuples.get(0).stream().map(lit ->
                rexBuilder.makeCall(SqlStdOperatorTable.CASE, shiftedCond,
                    lit, rexBuilder.makeNullLiteral(lit.getType()))).collect(Collectors.toList());
          } else {
            rexLiterals = values.tuples.get(0).stream().collect(Collectors.toList());
          }
          List<RexNode> projects = new ArrayList<>();
          relBuilder.push(right)
              .filter(shiftedCond);
          List<RexNode> rexNodes = right
              .getRowType()
              .getFieldList()
              .stream().map(fld ->
                  relBuilder.field(fld.getIndex())).collect(Collectors.toList());
          projects.addAll(rexLiterals);
          projects.addAll(rexNodes);
          call.transformTo(relBuilder
              .project(projects).build());
        }
      };
    }
  }
}
