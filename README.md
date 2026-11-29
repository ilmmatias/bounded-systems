# bounded-systems

Lean 4 + `mathlib` formalization of the Bounded Systems framework from first principles.

## Axioms

1. A bounded system is the outermost isolated system containing everything and admitting no exchange across its boundary.
2. A bounded system is distinguished from the null system by the presence of nodes.
3. Every node has some intrinsic character sufficient to distinguish it from nothing, but it is always impossible to distinguish them from any other node.
4. A directed edge permits, but does not require, directed communication between nodes, with interactions between nodes occurring only in this manner.
5. Directed edges must not form directed cycles.
