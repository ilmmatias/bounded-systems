# bounded-systems

Lean 4 + `mathlib` formalization of the Bounded Systems framework from first principles.

## Axioms

In natural language, a bounded system has its definition given by 5 axioms:

1. A bounded system is the outermost isolated system containing everything and admitting no exchange across its boundary.
2. A bounded system is distinguished from the null system by the presence of nodes.
3. Every node has some intrinsic character sufficient to distinguish it from nothing, but it is always impossible to tell their multiplicity apart from just 1.
4. A directed edge permits, but does not require, directed communication between nodes, with interactions between nodes occurring only in this manner.
5. Directed edges must not form directed cycles.

While the terminology here uses names like "nodes" and "edges" with the intent of making it easier for a human to understand and visualize the meaning of these rules, the combination of all these axioms, and especially A3, makes the choice of what is a "node" and what is an "edge" itself covariant and scale-dependent (as otherwise, coarse graining could be used to leak the multiplicity and other unique/non-observable data about the "node"); counterexamples demonstrating how other methods of representation would leak information about the "nodes" and their multiplicity are shown in [AxiomNecessity.lean](BoundedSystem/AxiomNecessity.lean), and a concrete C⋆-algebraic witness is shown in [CuntzModel.lean](BoundedSystem/CuntzModel.lean).

## Explanation of the chosen Lean representation

Inside [System.lean](BoundedSystem/System.lean), the following structure is used as the formal representation of A1-A5:

```lean
structure BoundedSystem : Type (u + 1) where
  Alg : Type u
  [cstar : CStarAlgebra Alg]
  [partialOrder : PartialOrder Alg]
  [starOrdered : StarOrderedRing Alg]
  [nontrivial : Nontrivial Alg]
  cuntz_gen :
    ∃ s₁ s₂ : Alg,
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set Alg)) = ⊤
```

The fields map to the axioms like this:
* `Alg / cstar / partialOrder / starOrdered` correspond to A1 (keeping the bounded system closed, so that nothing can enter, nothing can leave, no operations can force you out of the system, and no operations from "outside the system" can somehow force you into the system).
* `nontrivial` corresponds to A2 (keeping the bounded system distinct from the null system).
* `cuntz_gen` encodes A3 (making multiplicity indistinguishable from 1 and leaving no hidden internal fibers outside the recursion).
* A4 and A5 don't need their own fields, as any splitting `(s₁, s₂)` defines its own frame-relative directed subspace `dirOf s₁ s₂` directly inside `Alg`, with directed communication (`dirOf_mem_iff`) and acyclicity (`dirOf_acyclic`) proved as theorems rather than carried as extra data (so, `cuntz_gen` is absorbing A4+A5 through scale invariance).

Overall, as these axioms are unfriendly to natural language, the formalization in [System.lean](BoundedSystem/System.lean) serves as the intended ground truth for their mathematical content alongside the summary above.
