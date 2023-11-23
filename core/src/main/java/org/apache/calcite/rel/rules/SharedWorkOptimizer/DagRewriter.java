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
package org.apache.calcite.rel.rules.SharedWorkOptimizer;

import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.RelShuttle;
import org.apache.calcite.rel.RelShuttleImpl;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

public class DagRewriter {

  public static abstract class GraphNode {
    private RelNode node;
    private int numOfChild;
    private Map<Integer, GraphNode> children;
    public GraphNode(RelNode node) {
      this.node = node;
      this.children = new HashMap<>();
      this.numOfChild = 0;
    }
    public void addChild(GraphNode graphNode) {
      children.put(numOfChild++, graphNode);
    }

    public void replaceChild(int index, GraphNode graphNode) {
      children.put(index, graphNode);
    }
  }

  public static class ScanNode extends GraphNode {
    public ScanNode(RelNode node) {
      super(node);
    }
  }

  public static class MvNode extends GraphNode {
    public MvNode(RelNode node) {
      super(node);
    }
  }

  public static abstract class GraphVisitor {
    abstract void visit();
  }



  public static class Graph {
    private Set<RelNode> roots;
    private Set<RelNode> leafs;
    private Map<RelNode, List<RelNode>> parentToChildMap;
    private Map<RelNode, List<RelNode>> childToParentMap;
    private Set<RelNode> allNodes;

    public Graph() {
      roots = new HashSet<>();
      parentToChildMap = new HashMap<>();
      childToParentMap = new HashMap<>();
      leafs = new HashSet<>();
      allNodes = new HashSet<>();
    }

    public Set<RelNode> leafs() {
      if (leafs.size() == 0) {
        for (RelNode node : allNodes) {
          if (!parentToChildMap.containsKey(node)) {
            leafs.add(node);
          }
        }
      }
      return leafs;
    }

    public Set<RelNode> roots() {
      if (roots.size() == 0) {
        for (RelNode node : allNodes) {
          if (!childToParentMap.containsKey(node)) {
            roots.add(node);
          }
        }
      }
      return roots;
    }

    public void addRelation(RelNode parent, RelNode child) {
      allNodes.add(parent);
      allNodes.add(child);
      if (parentToChildMap.containsKey(parent)) {
        parentToChildMap.get(parent).add(child);
      } else {
        parentToChildMap.put(parent, new ArrayList<>());
        parentToChildMap.get(parent).add(child);
      }
      if (childToParentMap.containsKey(child)) {
        childToParentMap.get(child).add(parent);
      } else {
        childToParentMap.put(child, new ArrayList<>());
        childToParentMap.get(child).add(parent);
      }
    }
  }

  public static Graph commonRelNodes(RelNode node) {
    // TODO: Check later if this is performant or not.
    Map<Integer, RelNode> digestToRelMap = new HashMap<>();
    Graph graph = new Graph();

    RelShuttle shuttle = new RelShuttleImpl() {

      protected RelNode visitChild(RelNode parent, int i, RelNode child) {
        if (digestToRelMap.containsKey(child.deepHashCode())) {
          graph.addRelation(child, parent);
          return parent;
        }
        super.visitChild(parent, i, child);
        graph.addRelation(child, parent);
        digestToRelMap.put(child.deepHashCode(), child);
        return parent;
      }

    };
    node.accept(shuttle);

    return graph;
  }
}
