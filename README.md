# bounded-systems

Lean 4 + `mathlib` formalization of the Bounded Systems framework from first principles.

## Axioms

In natural language, a bounded system has its definition given by 5 axioms:

1. A bounded system is the outermost isolated system containing everything and admitting no exchange across its boundary.
2. A bounded system is distinguished from the null system by the presence of nodes.
3. Every node has some intrinsic character sufficient to distinguish it from nothing, but it is always impossible to distinguish them from any other node.
4. A directed edge permits, but does not require, directed communication between nodes, with interactions between nodes occurring only in this manner.
5. Directed edges must not form directed cycles.

While the terminology here uses names like "nodes" and "edges" with the intent of making it easier for a human to understand and visualize the meaning of these rules, the combination of all these axioms (and especially A3, which is not meant to have any kind of exception at all, unlike in a DAG) makes a graph-like representation, such as an acyclic directed multigraph class up to isomorphism, not suitable as it would allow leaking a way to distingush the nodes through their roles as "source" and "target"; this pattern then also holds for other ways of leaking/obtaining a way to distinguish these "nodes"/"things" inside the bounded system, such as those shown in [AxiomNecessity.lean](BoundedSystem/AxiomNecessity.lean).

