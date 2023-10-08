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
package org.apache.calcite.sql.validate;

import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.rel.type.RelDataTypeField;
import org.apache.calcite.sql.SqlBasicCall;
import org.apache.calcite.sql.SqlIdentifier;
import org.apache.calcite.sql.SqlKind;
import org.apache.calcite.sql.SqlNode;
import org.apache.calcite.sql.SqlNodeList;
import org.apache.calcite.sql.SqlWithItem;
import org.apache.calcite.util.Pair;

import org.checkerframework.checker.initialization.qual.Initialized;
import org.checkerframework.checker.nullness.qual.NonNull;
import org.checkerframework.checker.nullness.qual.Nullable;

import java.util.Objects;

/** Very similar to {@link AliasNamespace}. */
public class WithItemNamespace extends AbstractNamespace {
  @Initialized
  @NonNull
  private final SqlWithItem withItem;
  public final boolean isRecursive;

  WithItemNamespace(SqlValidatorImpl validator, SqlWithItem withItem,
      SqlNode enclosingNode) {
    super(validator, enclosingNode);
    this.withItem = withItem;
    this.isRecursive = false;
  }

  WithItemNamespace(SqlValidatorImpl validator, SqlWithItem withItem,
      SqlNode enclosingNode, boolean isRecursive) {
    super(validator, enclosingNode);
    this.withItem = withItem;
    this.isRecursive = isRecursive;
  }

  @Override protected RelDataType validateImpl(RelDataType targetRowType) {
    final SqlValidatorNamespace childNs =
        validator.getNamespaceOrThrow(withItem.query);
    final RelDataType rowType = childNs.getRowTypeSansSystemColumns();
    SqlNodeList columnList = withItem.columnList;
    if (columnList == null) {
      return rowType;
    }
    final RelDataTypeFactory.Builder builder =
        validator.getTypeFactory().builder();
    Pair.forEach(SqlIdentifier.simpleNames(columnList),
        rowType.getFieldList(),
        (name, field) -> builder.add(name, field.getType()));
    return builder.build();
  }

  @Override public RelDataType getRowType() {
    if (!(this.withItem.query instanceof SqlBasicCall)
        || this.withItem.query.getKind() != SqlKind.UNION
        || !this.withItem.isRecursive) {
      return super.getRowType();
    }
    if (rowType == null) {
      validator.validateNamespace(
          validator.getNamespaceOrThrow(((SqlBasicCall) this.withItem.query).operand(0)),
          validator.unknownType);
      rowType = validator.getNamespaceOrThrow(((SqlBasicCall) this.withItem.query).operand(0))
          .getRowType();
      RelDataTypeFactory.Builder builder =
          new RelDataTypeFactory.Builder(this.validator.typeFactory);
      int i = 0;
      for (RelDataTypeField field : rowType.getFieldList()) {
        builder.add(((SqlIdentifier) this.withItem.columnList.get(i++)).getSimple(),
            field.getType());
      }
      rowType = builder.build();
      Objects.requireNonNull(rowType, "validate must set rowType");
    }
    return rowType;
  }

  @Override public @Nullable SqlNode getNode() {
    return withItem;
  }

  @Override public String translate(String name) {
    if (withItem.columnList == null) {
      return name;
    }
    final RelDataType underlyingRowType =
          validator.getValidatedNodeType(withItem.query);
    int i = 0;
    for (RelDataTypeField field : getRowType().getFieldList()) {
      if (field.getName().equals(name)) {
        return underlyingRowType.getFieldList().get(i).getName();
      }
      ++i;
    }
    throw new AssertionError("unknown field '" + name
        + "' in rowtype " + underlyingRowType);
  }
}
