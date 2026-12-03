module

public import BoundedSystem.CausalDiamonds
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
This module proves foliation invariance, centralizer vs full slice-transfer contrast, and
finite-dimensional matrix transfer rigidity:

- Centralizer slice-transfer obstruction (`posMap_eq_of_centralizer_partial_isometry`,
  `not_exists_centralizer_partial_isometry_of_ne`), where a partial isometry
  `V ∈ stateCentralizer ω` transferring `P = star V * V` to `Q = V * star V` forces `ω P = ω Q`,
  contrasted on `BoundedSystem` with scale-transfer isometries mapping `1` onto a proper projection
  of weight `k⁻ᵐ ≠ 1` (`exists_scale_transfer_isometry`).
- Unit normalization of foliation partition weights (`sum_posMap_proj_partition`).
- Finite-dimensional matrix specialization (`eq_of_unitary_transfer`,
  `not_exists_unitary_transfer_of_ne`), where any unitary transfer matrix `Fin m → Fin n` forces
  `m = n`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralFoliation

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Any partial isometry `V ∈ stateCentralizer ω` transferring `P = star V * V` to `Q = V * star V`
forces equal weight `ω P = ω Q`. -/
theorem posMap_eq_of_centralizer_partial_isometry {ω : A →ₚ[ℂ] ℂ} {V P Q : A}
    (hV : V ∈ stateCentralizer ω) (hsrc : star V * V = P) (htgt : V * star V = Q) :
    ω P = ω Q := by
  rw [← hsrc, ← htgt]
  exact (star_mem hV) V

/-- Two projections of distinct `ω`-weight cannot be linked by a partial isometry inside
`stateCentralizer ω`. -/
theorem not_exists_centralizer_partial_isometry_of_ne {ω : A →ₚ[ℂ] ℂ} {P Q : A}
    (hne : ω P ≠ ω Q) :
    ¬ ∃ V : A, V ∈ stateCentralizer ω ∧ star V * V = P ∧ V * star V = Q := by
  rintro ⟨V, hV, hsrc, htgt⟩
  exact hne (posMap_eq_of_centralizer_partial_isometry hV hsrc htgt)

omit [StarOrderedRing A] in
/-- The `ω`-weights of any projection partition of `1` sum to `1` in every normalized state. -/
theorem sum_posMap_proj_partition {P : ℕ → A} {n : ℕ} {ω : A →ₚ[ℂ] ℂ}
    (hsum : ∑ i ∈ Finset.range n, P i = 1) (h1 : ω 1 = 1) :
    ∑ i ∈ Finset.range n, ω (P i) = 1 := by
  rw [← map_sum, hsum, h1]

end GeneralFoliation

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- For every `k ≥ 2` and `m ≥ 1`, `B` admits a normalized state `ω` and a scale-transfer isometry
`V : B.Alg` mapping `1` onto a projection of weight `k⁻ᵐ ≠ 1` (hence `V ∉ stateCentralizer ω`). -/
theorem exists_scale_transfer_isometry (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (V : B.Alg),
      ω 1 = 1 ∧ star V * V = 1 ∧ IsProjection (V * star V) ∧
      ω (V * star V) = ((k : ℂ) ^ m)⁻¹ ∧ ω (V * star V) ≠ ω 1 ∧
      V ∉ stateCentralizer ω := by
  rcases B.exists_k_fold_hierarchy k (by omega) with ⟨ω, V, hω1, hV1, _, _, hunit, _, _⟩
  have h0 : 0 < k ^ m := pow_pos (by omega) m
  have hiso : star (V m 0) * V m 0 = 1 := hV1 m 0 h0
  have hproj : IsProjection (V m 0 * star (V m 0)) :=
    ⟨by
      calc
        (V m 0 * star (V m 0)) * (V m 0 * star (V m 0))
          = V m 0 * (star (V m 0) * V m 0) * star (V m 0) := by simp only [mul_assoc]
        _ = V m 0 * star (V m 0) := by rw [hiso, mul_one],
     by change star (V m 0 * star (V m 0)) = V m 0 * star (V m 0); rw [star_mul, star_star]⟩
  have hwt : ω (V m 0 * star (V m 0)) = ((k : ℂ) ^ m)⁻¹ := by
    simpa using (hunit m 0 h0 0 h0).2
  have hne : ω (V m 0 * star (V m 0)) ≠ ω 1 := by
    rw [hwt, hω1]
    intro heq
    have hkm : (k : ℂ) ^ m = 1 := by
      have h := congrArg Inv.inv heq
      simpa using h
    have hnorm := congrArg norm hkm
    rw [norm_pow, Complex.norm_natCast, norm_one] at hnorm
    have hge : (2 : ℝ) ≤ (k : ℝ) ^ m := by
      have hnat : 2 ≤ k ^ m := by
        calc
          2 ≤ k := hk
          _ = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ m := Nat.pow_le_pow_right (by omega) hm
      exact_mod_cast hnat
    linarith
  have hnotcent : V m 0 ∉ stateCentralizer ω := fun hV ↦
    hne (posMap_eq_of_centralizer_partial_isometry hV hiso rfl).symm
  exact ⟨ω, V m 0, hω1, hiso, hproj, hwt, hne, hnotcent⟩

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
