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

Inside [System.lean](BoundedSystem/System.lean), the following structure is used as the canonical formal representation of A1-A5:

```lean
structure BoundedSystem : Type (u + 1) where
  Alg : Type u
  [cstar : CStarAlgebra Alg]
  [partialOrder : PartialOrder Alg]
  [starOrdered : StarOrderedRing Alg]
  [nontrivial : Nontrivial Alg]
  Dir : Submodule ℂ Alg
  dir_closed : IsClosed (Dir : Set Alg)
  flipAut : Alg ≃⋆ₐ[ℂ] Alg
  flipAut_involutive : ∀ x, flipAut (flipAut x) = x
  signAut : Alg ≃⋆ₐ[ℂ] Alg
  signAut_involutive : ∀ x, signAut (signAut x) = x
  flipAut_signAut_comm : ∀ x, flipAut (signAut x) = signAut (flipAut x)
  acyclic : ∀ x ∈ Dir, (0 : Alg) ≤ x → x = 0
  dir_recursive :
    ∃ s₁ s₂ : Alg,
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      flipAut s₁ = s₂ ∧ signAut s₁ = -s₁ ∧ signAut s₂ = -s₂ ∧
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set Alg)) = ⊤ ∧
      (∀ x : Alg, x ∈ Dir ↔
        star s₁ * x * s₁ ∈ Dir ∧ star s₂ * x * s₂ ∈ Dir ∧ star s₂ * x * s₁ = 0) ∧
      (∀ S : Submodule ℂ Alg, IsClosed (S : Set Alg) →
        (∀ x ∈ S, s₁ * x * star s₁ ∈ S) →
        (∀ x ∈ S, s₂ * x * star s₂ ∈ S) →
        (∀ a : Alg, s₁ * a * star s₂ ∈ S) →
        Dir ≤ S)
```

For A1, A2, A4, and A5, the fields map directly to the axioms:
* `Alg / cstar / partialOrder / starOrdered` correspond to A1 (keeping the bounded system strictly closed, so that nothing can enter, nothing can leave, and no operations can force you out of the system, and no operations from "outside the system" can somehow force you into the system).
* `nontrivial` corresponds to A2 (keeping the bounded system distinct from the null system).
* `Dir / dir_closed` correspond to A4 (directed communication channels, encoded recursively/covariantly as to not violate A3).
* `acyclic` corresponds to A5 (keeping these directed communication channels from producing cycles).

For A3, the mapping is more complex, as A3 is intended to not have any exceptions, and as such, any way of even vaguely attributing a label that could be used/smuggled to make two nodes distinguishable, and so, to leak their multiplicity, must be plugged/gauged away:
* `flipAut / flipAut_involutive` prevents forward vs backward edge handedness from leaking node roles.
* `signAut / signAut_involutive / flipAut_signAut_comm` prevents flux sign/parity from leaking node roles.
* `dir_recursive` prevents the choice of what is a "node" and what is an "edge" from leaking node roles.

Overall, as these axioms are unfriendly to natural language, the formalization in [System.lean](BoundedSystem/System.lean) serves as the ground truth for their exact mathematical content alongside the summary above.
