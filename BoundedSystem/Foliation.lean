module

public import BoundedSystem.CausalDiamonds
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
This module proves causal foliation invariance and slice-transfer obstructions both
C⋆-algebraically on any `BoundedSystem` `B` and in the finite-dimensional matrix specialization:

- Tracial slice-transfer obstruction (`tracial_eq_of_partial_isometry`,
  `not_exists_partial_isometry_of_tracial_ne`): if `V ∈ B.Alg` is a partial isometry
  transferring slice `P` to slice `Q` (`star V * V = P` and `V * star V = Q`), then every
  `B.FaithfulTracialState` assigns `P` and `Q` equal weight.
- Exact time-reversal balance of foliation weights (`tracial_pastLayerProj_eq_futureLayerProj`,
  `tracial_pastRegionProj_eq_futureRegionProj`) and unit normalization
  (`sum_tracial_pastLayerProj`, `sum_tracial_futureLayerProj`).
- Unitary slice-compression obstruction (`pastRegion_compression_isometric_iff`,
  `pastLayer_compression_isometric_iff`): compressing an isometry `U ∈ B.Alg` to a causal
  foliation region `P_I` is isometric on `P_I` if and only if there is zero leakage
  `(1 - P_I) * U * P_I = 0`.
- Finite-dimensional matrix specialization (`eq_of_unitary_transfer`,
  `not_exists_unitary_transfer_of_ne`): any unitary transfer matrix `Fin m → Fin n` forces
  `m = n`.
-/

@[expose] public section

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Any partial isometry `V ∈ B.Alg` transferring slice `P = star V * V` to `Q = V * star V`
forces every `B.FaithfulTracialState` to assign `P` and `Q` equal weight. -/
theorem tracial_eq_of_partial_isometry (τ : B.FaithfulTracialState) {V P Q : B.Alg}
    (hsrc : star V * V = P) (htgt : V * star V = Q) :
    τ.toPosMap P = τ.toPosMap Q := by
  rw [← hsrc, ← htgt]
  exact τ.tracial (star V) V

/-- C⋆-algebraic slice-transfer obstruction: two slices with distinct tracial weights cannot
be connected by any partial-isometric transfer operator inside `B.Alg`. -/
theorem not_exists_partial_isometry_of_tracial_ne (τ : B.FaithfulTracialState) {P Q : B.Alg}
    (hne : τ.toPosMap P ≠ τ.toPosMap Q) :
    ¬ ∃ V : B.Alg, star V * V = P ∧ V * star V = Q := by
  rintro ⟨V, hsrc, htgt⟩
  exact hne (B.tracial_eq_of_partial_isometry τ hsrc htgt)

theorem tracial_sourceProj_eq_targetProj (τ : B.FaithfulTracialState) (k : ℕ) :
    τ.toPosMap (B.sourceProj k) = τ.toPosMap (B.targetProj k) := by
  rw [← B.flipAut_sourceProj k]
  exact (τ.flipAut_inv (B.sourceProj k)).symm

theorem tracial_pastLayerProj_eq_futureLayerProj (τ : B.FaithfulTracialState) (k : ℕ) :
    τ.toPosMap (B.pastLayerProj k) = τ.toPosMap (B.futureLayerProj k) := by
  rw [← B.flipAut_pastLayerProj k]
  exact (τ.flipAut_inv (B.pastLayerProj k)).symm

theorem tracial_pastRegionProj_eq_futureRegionProj (τ : B.FaithfulTracialState) (I : Finset ℕ) :
    τ.toPosMap (B.pastRegionProj I) = τ.toPosMap (B.futureRegionProj I) := by
  rw [← B.flipAut_pastRegionProj I]
  exact (τ.flipAut_inv (B.pastRegionProj I)).symm

/-- The tracial weights of the past causal-foliation slices sum to `1`. -/
theorem sum_tracial_pastLayerProj (τ : B.FaithfulTracialState) :
    ∑ k ∈ Finset.range B.causalDepth, τ.toPosMap (B.pastLayerProj k) = 1 := by
  rw [← map_sum, B.sum_pastLayerProj, τ.map_one]

/-- The tracial weights of the future causal-foliation slices sum to `1`. -/
theorem sum_tracial_futureLayerProj (τ : B.FaithfulTracialState) :
    ∑ k ∈ Finset.range B.causalDepth, τ.toPosMap (B.futureLayerProj k) = 1 := by
  rw [← map_sum, B.sum_futureLayerProj, τ.map_one]

/-- Compression of an isometry `U ∈ B.Alg` to a past causal-foliation region `P_I` is
isometric on `P_I` if and only if there is zero leakage across the region boundary. -/
theorem pastRegion_compression_isometric_iff {U : B.Alg} (hU : star U * U = 1) (I : Finset ℕ) :
    star (B.pastRegionProj I * U * B.pastRegionProj I) *
        (B.pastRegionProj I * U * B.pastRegionProj I) =
      B.pastRegionProj I ↔
    (1 - B.pastRegionProj I) * U * B.pastRegionProj I = 0 :=
  projection_compression_isometric_iff (B.isProjection_pastRegionProj I) hU

/-- Single-slice specialization of `pastRegion_compression_isometric_iff`. -/
theorem pastLayer_compression_isometric_iff {U : B.Alg} (hU : star U * U = 1) (k : ℕ) :
    star (B.pastLayerProj k * U * B.pastLayerProj k) *
        (B.pastLayerProj k * U * B.pastLayerProj k) =
      B.pastLayerProj k ↔
    (1 - B.pastLayerProj k) * U * B.pastLayerProj k = 0 :=
  projection_compression_isometric_iff (B.isProjection_pastLayerProj k) hU

end BoundedSystem

open scoped Matrix

theorem eq_of_unitary_transfer {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℂ)
    (hleft : Uᴴ * U = 1) (hright : U * Uᴴ = 1) : m = n := by
  have htr : Matrix.trace (Uᴴ * U) = Matrix.trace (U * Uᴴ) :=
    Matrix.trace_mul_comm Uᴴ U
  rw [hleft, hright, Matrix.trace_one, Matrix.trace_one, Fintype.card_fin, Fintype.card_fin] at htr
  exact Nat.cast_injective htr.symm

theorem not_exists_unitary_transfer_of_ne {m n : ℕ} (hne : m ≠ n) :
    ¬ ∃ U : Matrix (Fin m) (Fin n) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  rintro ⟨U, h1, h2⟩
  exact hne (eq_of_unitary_transfer U h1 h2)
