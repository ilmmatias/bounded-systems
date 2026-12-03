module

public import BoundedSystem.CausalDiamonds
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
This module proves foliation invariance, centralizer vs full slice-transfer contrast, and
slice-compression obstructions, together with the finite matrix specialization:

- Centralizer slice-transfer obstruction (`posMap_eq_of_centralizer_partial_isometry`,
  `not_exists_centralizer_partial_isometry_of_ne`), where a partial isometry
  `V ∈ stateCentralizer ω` transferring `P = star V * V` to `Q = V * star V` forces `ω P = ω Q`,
  contrasted with unrestricted `k`-ary scale-transfer isometries `kAryIsom k t m 0` mapping `1`
  onto weight `k⁻ᵐ ≠ 1` when `k ≥ 2` and `m ≥ 1`.
- Balance and unit normalization of `k`-ary foliation weights.
- Unitary slice-compression obstruction (`kAryRegion_compression_isometric_iff`,
  `kAryProj_compression_isometric_iff`).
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
/-- For `k ≥ 2`, `m ≥ 1`, and a normalized `k`-fold invariant state `ω`, `kAryIsom k t m 0` maps `1`
onto a proper slice of weight `k⁻ᵐ ≠ 1`. -/
theorem exists_kAry_scale_transfer_isometry {k : ℕ} (hk2 : 2 ≤ k) {t : ℕ → A} {ω : A →ₚ[ℂ] ℂ}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ V : A, star V * V = 1 ∧ V * star V = kAryProj k t m 0 ∧
      ω (V * star V) = ((k : ℂ) ^ m)⁻¹ ∧ ω (V * star V) ≠ ω 1 := by
  have h0 : 0 < k ^ m := pow_pos (by omega) m
  refine ⟨kAryIsom k t m 0, kAryIsom_star_mul ht m 0 h0, rfl,
    kFold_kAryProj ht h1 hω m 0 h0, ?_⟩
  rw [show kAryIsom k t m 0 * star (kAryIsom k t m 0) = kAryProj k t m 0 from rfl,
    kFold_kAryProj ht h1 hω m 0 h0, h1]
  intro heq
  have hkm : (k : ℂ) ^ m = 1 := by
    have h := congrArg Inv.inv heq
    simpa using h
  have hnorm := congrArg norm hkm
  rw [norm_pow, Complex.norm_natCast, norm_one] at hnorm
  have hge : (2 : ℝ) ≤ (k : ℝ) ^ m := by
    have hnat : 2 ≤ k ^ m := by
      calc
        2 ≤ k := hk2
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ m := Nat.pow_le_pow_right (by omega) hm
    exact_mod_cast hnat
  linarith

omit [StarOrderedRing A] in
/-- The `ω`-weights of the level-`m` `k`-ary slices sum to `1` for every normalized state `ω`. -/
theorem sum_posMap_kAryProj {k : ℕ} {t : ℕ → A} {ω : A →ₚ[ℂ] ℂ}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (m : ℕ) :
    ∑ i ∈ Finset.range (k ^ m), ω (kAryProj k t m i) = 1 := by
  rw [← map_sum, kAryProj_sum ht, h1]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Compression of an isometry `U : A` to a `k`-ary region `kAryRegionProj k t m I` is isometric
if and only if there is zero leakage across the region boundary. -/
theorem kAryRegion_compression_isometric_iff {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    {U : A} (hU : star U * U = 1) (m : ℕ) (I : Finset ℕ) :
    star (kAryRegionProj k t m I * U * kAryRegionProj k t m I) *
        (kAryRegionProj k t m I * U * kAryRegionProj k t m I) =
      kAryRegionProj k t m I ↔
    (1 - kAryRegionProj k t m I) * U * kAryRegionProj k t m I = 0 :=
  projection_compression_isometric_iff (isProjection_kAryRegionProj ht m I) hU

omit [PartialOrder A] [StarOrderedRing A] in
/-- Single-slice specialization of `kAryRegion_compression_isometric_iff`. -/
theorem kAryProj_compression_isometric_iff {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    {U : A} (hU : star U * U = 1) {m i : ℕ} (hi : i < k ^ m) :
    star (kAryProj k t m i * U * kAryProj k t m i) *
        (kAryProj k t m i * U * kAryProj k t m i) =
      kAryProj k t m i ↔
    (1 - kAryProj k t m i) * U * kAryProj k t m i = 0 :=
  projection_compression_isometric_iff (isProjection_kAryProj ht m i hi) hU

end GeneralFoliation

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- For `k ≥ 2` and `m ≥ 1`, `B` admits a `k`-fold `Dir`-splitting `t`, a `k`-fold invariant state
`ω`, and a scale-transfer isometry `V : B.Alg` mapping `1` onto a slice of weight `k⁻ᵐ ≠ 1`. -/
theorem exists_scale_transfer_isometry (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ t : ℕ → B.Alg, B.IsRecursiveKSplitting k t ∧
      ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧ (∀ x : B.Alg, ω (kFoldCoarseMap k t x) = ω x) ∧
        ∃ V : B.Alg, star V * V = 1 ∧ V * star V = kAryProj k t m 0 ∧
          ω (V * star V) = ((k : ℂ) ^ m)⁻¹ ∧ ω (V * star V) ≠ ω 1 := by
  rcases B.exists_cuntz_dir_splitting k (by omega) with ⟨t, ht⟩
  rcases exists_kFoldState ht.1 with ⟨ω, hω1, hωinv⟩
  exact ⟨t, ht, ω, hω1, hωinv, exists_kAry_scale_transfer_isometry hk ht.1 hω1 hωinv hm⟩

theorem splittingVacuum_kAryRegionProj_eq_flipAut {s₁ s₂ : B.Alg}
    (hs : B.IsRecursiveSplitting s₁ s₂) (m : ℕ) (I : Finset ℕ) :
    splittingVacuum hs (kAryRegionProj 2 (pairTuple s₁ s₂) m I) =
      splittingVacuum hs (kAryRegionProj 2 (pairTuple s₁ s₂) m (kAryFlipSet 2 m I)) := by
  rw [← flipAut_kAryRegionProj_pairTuple hs m I]
  exact (splittingVacuum_flipAut hs _).symm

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
