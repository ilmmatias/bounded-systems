module

public import BoundedSystem.CausalDiamonds
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
This module proves foliation invariance, core vs full slice-transfer contrast, and slice-compression
obstructions on any `BoundedSystem` `B`, together with the finite matrix specialization:

- Core slice-transfer obstruction (`vacuum_eq_of_core_partial_isometry`,
  `not_exists_core_partial_isometry_of_vacuum_ne`), where any partial isometry `V ∈ B.dyadicCore`
  transferring `P = star V * V` to `Q = V * star V` forces equal vacuum weight, contrasted with
  unrestricted recursive transfer `B.dyadicIsom k i` inside `B.Alg` mapping `1` onto weight `2⁻ᵏ`.
- Time-reversal balance and unit normalization of dyadic foliation weights.
- Unitary slice-compression obstruction (`dyadicRegion_compression_isometric_iff`,
  `dyadicProj_compression_isometric_iff`).
- Finite-dimensional matrix specialization (`eq_of_unitary_transfer`,
  `not_exists_unitary_transfer_of_ne`), where any unitary transfer matrix `Fin m → Fin n` forces
  `m = n`.
-/

@[expose] public section

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Any core partial isometry `V ∈ B.dyadicCore` transferring `P = star V * V` to `Q = V * star V`
forces equal vacuum weight `B.vacuum P = B.vacuum Q`. -/
theorem vacuum_eq_of_core_partial_isometry {V P Q : B.Alg} (hV : V ∈ B.dyadicCore)
    (hsrc : star V * V = P) (htgt : V * star V = Q) :
    B.vacuum P = B.vacuum Q := by
  rw [← hsrc, ← htgt]
  exact B.vacuum_mul_comm_of_mem_dyadicCore (star_mem hV) V

/-- Two projections of distinct vacuum weight cannot be linked by a partial isometry inside the
gauge-invariant UHF core `B.dyadicCore`. -/
theorem not_exists_core_partial_isometry_of_vacuum_ne {P Q : B.Alg}
    (hne : B.vacuum P ≠ B.vacuum Q) :
    ¬ ∃ V : B.Alg, V ∈ B.dyadicCore ∧ star V * V = P ∧ V * star V = Q := by
  rintro ⟨V, hV, hsrc, htgt⟩
  exact hne (B.vacuum_eq_of_core_partial_isometry hV hsrc htgt)

/-- At every scale `k ≥ 1`, there exists an isometry in `B.Alg` mapping `1` onto a proper dyadic
slice of vacuum weight `2⁻ᵏ ≠ 1`. -/
theorem exists_scale_transfer_isometry (k : ℕ) (hk : 1 ≤ k) :
    ∃ V : B.Alg, star V * V = 1 ∧ V * star V = B.dyadicProj k 0 ∧
      B.vacuum (V * star V) = ((2 : ℂ) ^ k)⁻¹ ∧ B.vacuum (V * star V) ≠ B.vacuum 1 := by
  have h0 : 0 < 2 ^ k := Nat.two_pow_pos k
  refine ⟨B.dyadicIsom k 0, B.dyadicIsom_star_mul k 0, rfl, B.vacuum_dyadicProj k 0 h0, ?_⟩
  rw [show B.dyadicIsom k 0 * star (B.dyadicIsom k 0) = B.dyadicProj k 0 from rfl,
    B.vacuum_dyadicProj k 0 h0, B.vacuum_one]
  intro heq
  have h2k : (2 : ℂ) ^ k = 1 := by
    have h := congrArg Inv.inv heq
    simpa using h
  have hnorm := congrArg norm h2k
  rw [norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_one] at hnorm
  have hge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      simpa using this
    exact_mod_cast hnat
  linarith

theorem vacuum_dyadicPastProj_eq_future (k j : ℕ) :
    B.vacuum (B.dyadicPastProj k j) = B.vacuum (B.dyadicFutureProj k j) := by
  rw [← B.flipAut_dyadicPastProj k j]
  exact (B.vacuum_flipAut _).symm

theorem vacuum_dyadicRegionProj_eq_flipAut (k : ℕ) (I : Finset ℕ) :
    B.vacuum (B.dyadicRegionProj k I) = B.vacuum (B.dyadicRegionProj k (dyadicFlipSet k I)) := by
  rw [← B.flipAut_dyadicRegionProj k I]
  exact (B.vacuum_flipAut _).symm

/-- The vacuum weights of the scale-`k` dyadic slices sum to `1`. -/
theorem sum_vacuum_dyadicProj (k : ℕ) :
    ∑ i ∈ Finset.range (2 ^ k), B.vacuum (B.dyadicProj k i) = 1 := by
  rw [← map_sum, B.dyadicProj_sum, B.vacuum_one]

/-- Compression of an isometry `U ∈ B.Alg` to a dyadic region `P_{k,I}` is isometric on `P_{k,I}` if
and only if there is zero leakage across the region boundary. -/
theorem dyadicRegion_compression_isometric_iff {U : B.Alg} (hU : star U * U = 1) (k : ℕ)
    (I : Finset ℕ) :
    star (B.dyadicRegionProj k I * U * B.dyadicRegionProj k I) *
        (B.dyadicRegionProj k I * U * B.dyadicRegionProj k I) =
      B.dyadicRegionProj k I ↔
    (1 - B.dyadicRegionProj k I) * U * B.dyadicRegionProj k I = 0 :=
  projection_compression_isometric_iff (B.isProjection_dyadicRegionProj k I) hU

/-- Single-slice specialization of `dyadicRegion_compression_isometric_iff`. -/
theorem dyadicProj_compression_isometric_iff {U : B.Alg} (hU : star U * U = 1) (k i : ℕ) :
    star (B.dyadicProj k i * U * B.dyadicProj k i) *
        (B.dyadicProj k i * U * B.dyadicProj k i) =
      B.dyadicProj k i ↔
    (1 - B.dyadicProj k i) * U * B.dyadicProj k i = 0 :=
  projection_compression_isometric_iff (B.isProjection_dyadicProj k i) hU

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
