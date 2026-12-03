module

public import BoundedSystem.Dynamics
public import BoundedSystem.Information
public import BoundedSystem.CausalCutoff
public import BoundedSystem.CausalGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module develops binary Shannon entropy, Hilbert–Schmidt purity, `k`-ary horizon volume,
automorphism-complementary `log 2` entropy, and measurement purity decrease:

- Binary Shannon entropy `binaryShannonEntropy`, projection entropy `projectionEntropy ω P`,
  Hilbert–Schmidt distance `hsDistSq ω ρ₁ ρ₂`, and purity `purity ω ρ ≥ 1`.
- Cumulative `k`-ary horizon volume `kAryHorizonVolume ω k t m j = j / k ^ m` (`j ≤ k ^ m`), dense
  in `[0, 1]` for `k ≥ 2` (`exists_kAryHorizonVolume_approx`,
  `BoundedSystem.exists_kFold_continuum_horizonVolume`).
- Half-weight and `Real.log 2` entropy laws for a `ω`-preserving involution `Φ` with `P + Φ P = 1`,
  realized by `exists_flipAut_complement_proj`.
- Pythagorean purity-drop identity under `kAryPinch k t m` when the level-`m` slices lie in
  `stateCentralizer ω`, with strict drop on `kAryChain k t m + star (kAryChain k t m)` for `k ≥ 2`
  and `m ≥ 1`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section BinaryShannonEntropy

/-- Binary Shannon entropy `H(p) = -p log p - (1 - p) log (1 - p)` with `0 log 0 = 0`. -/
noncomputable def binaryShannonEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p) - (1 - p) * Real.log (1 - p)

@[simp]
theorem binaryShannonEntropy_zero : binaryShannonEntropy 0 = 0 := by
  simp [binaryShannonEntropy]

@[simp]
theorem binaryShannonEntropy_one : binaryShannonEntropy 1 = 0 := by
  simp [binaryShannonEntropy]

theorem binaryShannonEntropy_symm (p : ℝ) :
    binaryShannonEntropy (1 - p) = binaryShannonEntropy p := by
  unfold binaryShannonEntropy
  have h : 1 - (1 - p) = p := by ring
  rw [h]
  ring

theorem binaryShannonEntropy_half : binaryShannonEntropy (1 / 2 : ℝ) = Real.log 2 := by
  unfold binaryShannonEntropy
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

theorem binaryShannonEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryShannonEntropy p := by
  unfold binaryShannonEntropy
  have h1 : p * Real.log p ≤ 0 := by
    by_cases h0 : p = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)
  have h2 : (1 - p) * Real.log (1 - p) ≤ 0 := by
    have hq0 : 0 ≤ 1 - p := by linarith
    have hq1 : 1 - p ≤ 1 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hq0 (Real.log_nonpos hq0 hq1)
  linarith

theorem binaryShannonEntropy_le_log_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryShannonEntropy p ≤ Real.log 2 := by
  by_cases h0 : p = 0
  · rw [h0, binaryShannonEntropy_zero]
    exact Real.log_nonneg (by norm_num)
  by_cases h1 : p = 1
  · rw [h1, binaryShannonEntropy_one]
    exact Real.log_nonneg (by norm_num)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have hq_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (by intro h; exact h1 (by linarith))
  have hlog1 : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm1 : p * Real.log (1 / (2 * p)) ≤ p * (1 / (2 * p) - 1) :=
    mul_le_mul_of_nonneg_left hlog1 hp0
  have hm2 : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) :=
    mul_le_mul_of_nonneg_left hlog2 (by linarith)
  have hr1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
  have hr2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp
  have hl1 : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp_pos)]
    ring
  have hl2 : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hq_pos)]
    ring
  rw [hl1, hr1] at hm1
  rw [hl2, hr2] at hm2
  unfold binaryShannonEntropy
  linarith

end BinaryShannonEntropy

section GeneralEntropy

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Hilbert–Schmidt purity `(ω (star ρ * ρ)).re` relative to any positive functional `ω`. -/
noncomputable def purity (ω : A →ₚ[ℂ] ℂ) (ρ : A) : ℝ :=
  (ω (star ρ * ρ)).re

/-- Squared Hilbert–Schmidt distance `(ω (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).re` relative to `ω`. -/
noncomputable def hsDistSq (ω : A →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : A) : ℝ :=
  (ω (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).re

theorem purity_nonneg (ω : A →ₚ[ℂ] ℂ) (ρ : A) : 0 ≤ purity ω ρ := by
  have h := posMap_nonneg ω (star_mul_self_nonneg ρ)
  exact (Complex.le_def.mp h).1

theorem purity_le_norm_sq {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (ρ : A) :
    purity ω ρ ≤ ‖ρ‖ ^ 2 := by
  unfold purity
  calc
    (ω (star ρ * ρ)).re ≤ ‖ω (star ρ * ρ)‖ := Complex.re_le_norm _
    _ ≤ ‖star ρ * ρ‖ := norm_posMap_le_of_state h1 _
    _ = ‖ρ‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]

theorem hsDistSq_nonneg (ω : A →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : A) : 0 ≤ hsDistSq ω ρ₁ ρ₂ := by
  have h := posMap_nonneg ω (star_mul_self_nonneg (ρ₁ - ρ₂))
  exact (Complex.le_def.mp h).1

omit [StarOrderedRing A] in
theorem purity_sub_one_eq_hsDistSq {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {ρ : A}
    (hsa : IsSelfAdjoint ρ) (hωρ : ω ρ = 1) :
    purity ω ρ - 1 = hsDistSq ω ρ 1 := by
  unfold purity hsDistSq
  have hexp : star (ρ - 1) * (ρ - 1) = star ρ * ρ - (2 : ℂ) • ρ + 1 := by
    rw [star_sub, star_one, hsa.star_eq]
    have h2 : (2 : ℂ) • ρ = ρ + ρ := two_smul ℂ ρ
    rw [h2]
    noncomm_ring
  rw [hexp, map_add, map_sub, map_smul, hωρ, h1]
  simp
  ring

theorem one_le_purity {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {ρ : A}
    (hsa : IsSelfAdjoint ρ) (hωρ : ω ρ = 1) :
    1 ≤ purity ω ρ := by
  have h := purity_sub_one_eq_hsDistSq h1 hsa hωρ
  linarith [hsDistSq_nonneg ω ρ 1]

theorem purity_heisenbergEvol_of_mem_stateCentralizer {ω : A →ₚ[ℂ] ℂ} {H : A}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (t : ℝ) (ρ : A) :
    purity ω (heisenbergEvol H hH t ρ) = purity ω ρ := by
  unfold purity
  rw [← map_star, ← map_mul, posMap_heisenbergEvol_of_mem_stateCentralizer hH_cent]

omit [StarOrderedRing A] in
theorem purity_aut_of_invariant {ω : A →ₚ[ℂ] ℂ} {Φ : A ≃⋆ₐ[ℂ] A}
    (hinv : ∀ x : A, ω (Φ x) = ω x) (ρ : A) :
    purity ω (Φ ρ) = purity ω ρ := by
  unfold purity
  rw [← map_star, ← map_mul, hinv]

/-- Binary projection entropy `H(Re (ω P))` relative to any positive functional `ω`. -/
noncomputable def projectionEntropy (ω : A →ₚ[ℂ] ℂ) (P : A) : ℝ :=
  binaryShannonEntropy (ω P).re

omit [StarOrderedRing A] in
theorem projectionEntropy_heisenbergEvol_of_commute (ω : A →ₚ[ℂ] ℂ)
    {H P : A} (hH : IsSelfAdjoint H) (hcomm : Commute H P) (t : ℝ) :
    projectionEntropy ω (heisenbergEvol H hH t P) = projectionEntropy ω P := by
  unfold projectionEntropy
  rw [heisenbergEvol_eq_of_commute hH hcomm t]

theorem posMap_proj_re_nonneg (ω : A →ₚ[ℂ] ℂ) {P : A} (hP : IsProjection P) :
    0 ≤ (ω P).re := by
  have hmul : star P * P = P := by rw [hP.2.star_eq, hP.1]
  have hpos : (0 : ℂ) ≤ ω P := by
    simpa [hmul] using posMap_nonneg ω (star_mul_self_nonneg P)
  exact (Complex.le_def.mp hpos).1

theorem posMap_proj_re_le_one {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {P : A} (hP : IsProjection P) :
    (ω P).re ≤ 1 := by
  have hc := posMap_proj_re_nonneg ω hP.complement
  rw [map_sub, h1, Complex.sub_re, Complex.one_re] at hc
  linarith

theorem projectionEntropy_proj_nonneg {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {P : A} (hP : IsProjection P) :
    0 ≤ projectionEntropy ω P :=
  binaryShannonEntropy_nonneg (posMap_proj_re_nonneg ω hP) (posMap_proj_re_le_one h1 hP)

theorem projectionEntropy_proj_le_log_two {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {P : A} (hP : IsProjection P) :
    projectionEntropy ω P ≤ Real.log 2 :=
  binaryShannonEntropy_le_log_two (posMap_proj_re_nonneg ω hP) (posMap_proj_re_le_one h1 hP)

omit [StarOrderedRing A] in
/-- Any observable `P` summing with its `Φ`-image to `1` (`P + Φ P = 1`) carries weight `1 / 2` in
every `Φ`-invariant normalized state `ω`. -/
theorem posMap_eq_half_of_add_aut_eq_one {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {Φ : A ≃⋆ₐ[ℂ] A}
    (hinv : ∀ x : A, ω (Φ x) = ω x) {P : A} (hsum : P + Φ P = 1) :
    ω P = (2 : ℂ)⁻¹ := by
  have hvac : ω P + ω (Φ P) = 1 := by
    rw [← map_add, hsum, h1]
  rw [hinv, ← two_mul] at hvac
  have hmul := congrArg ((2 : ℂ)⁻¹ * ·) hvac
  rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, mul_one] at hmul
  exact hmul

omit [StarOrderedRing A] in
/-- Any observable `P` summing with its `Φ`-image to `1` carries projection entropy `Real.log 2` in
every `Φ`-invariant normalized state `ω`. -/
theorem projectionEntropy_eq_log_two_of_add_aut_eq_one {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {Φ : A ≃⋆ₐ[ℂ] A} (hinv : ∀ x : A, ω (Φ x) = ω x) {P : A} (hsum : P + Φ P = 1) :
    projectionEntropy ω P = Real.log 2 := by
  unfold projectionEntropy
  rw [posMap_eq_half_of_add_aut_eq_one h1 hinv hsum]
  have hre : ((2 : ℂ)⁻¹).re = (1 / 2 : ℝ) := by norm_num
  rw [hre, binaryShannonEntropy_half]

/-- Cumulative `k`-ary horizon volume of the first `j` cells at level `m` in a state `ω`. -/
noncomputable def kAryHorizonVolume (ω : A →ₚ[ℂ] ℂ) (k : ℕ) (t : ℕ → A) (m j : ℕ) : ℝ :=
  (ω (kAryRegionProj k t m (Finset.range j))).re

omit [StarOrderedRing A] in
@[simp]
theorem kAryHorizonVolume_zero (ω : A →ₚ[ℂ] ℂ) (k : ℕ) (t : ℕ → A) (m : ℕ) :
    kAryHorizonVolume ω k t m 0 = 0 := by
  simp [kAryHorizonVolume]

omit [StarOrderedRing A] in
theorem kAryHorizonVolume_top {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (m : ℕ) :
    kAryHorizonVolume ω k t m (k ^ m) = 1 := by
  rw [kAryHorizonVolume, kAryRegionProj_range ht, h1, Complex.one_re]

omit [StarOrderedRing A] in
theorem kAryHorizonVolume_eq {ω : A →ₚ[ℂ] ℂ} {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    {m j : ℕ} (hj : j ≤ k ^ m) :
    kAryHorizonVolume ω k t m j = (j : ℝ) / ((k : ℝ) ^ m) := by
  unfold kAryHorizonVolume
  rw [kFold_kAryRegionProj ht h1 hω, Finset.inter_eq_left.mpr (Finset.range_mono hj),
    Finset.card_range]
  have hcast : ((j : ℂ) * ((k : ℂ) ^ m)⁻¹) = (((j : ℝ) / ((k : ℝ) ^ m) : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv]
  rw [hcast, Complex.ofReal_re]

theorem kAryHorizonVolume_mono {ω : A →ₚ[ℂ] ℂ} {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    (m : ℕ) : Monotone (kAryHorizonVolume ω k t m) := by
  have hnt : Nontrivial A := ⟨⟨1, 0, fun h10 ↦ by
    have h0 : ω 1 = 0 := by rw [h10, map_zero]
    rw [h1] at h0
    exact one_ne_zero h0⟩⟩
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ht.one_le; omega)
  intro j₁ j₂ hle
  by_cases h2 : j₂ ≤ k ^ m
  · rw [kAryHorizonVolume_eq ht h1 hω (hle.trans h2), kAryHorizonVolume_eq ht h1 hω h2]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
  · have hmax : ∀ j, k ^ m ≤ j → kAryHorizonVolume ω k t m j = 1 := fun j hj ↦ by
      unfold kAryHorizonVolume
      rw [kFold_kAryRegionProj ht h1 hω, Finset.inter_eq_right.mpr (Finset.range_mono hj),
        Finset.card_range, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero m hk_ne), Complex.one_re]
    rw [hmax j₂ (by omega)]
    exact posMap_proj_re_le_one h1 (isProjection_kAryRegionProj ht m _)

omit [StarOrderedRing A] in
/-- For `k ≥ 2`, `k`-ary horizon volumes approximate every `x ∈ [0, 1]` within any `ε > 0`. -/
theorem exists_kAryHorizonVolume_approx {ω : A →ₚ[ℂ] ℂ} {k : ℕ} (hk2 : 2 ≤ k) {t : ℕ → A}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε : 0 < ε) :
    ∃ m j : ℕ, j ≤ k ^ m ∧ |kAryHorizonVolume ω k t m j - x| < ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 : ℝ) / ((k : ℝ) ^ m) < ε := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨n, ?_⟩
    have hpow_nat : n < k ^ n := (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_left hk2 n)
    have hpow : (n : ℝ) < (k : ℝ) ^ n := by exact_mod_cast hpow_nat
    have hpos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk_pos n
    rw [div_lt_iff₀ hpos]
    have h1' : 1 / ε < (k : ℝ) ^ n := hn.trans hpow
    rwa [div_lt_iff₀ hε, mul_comm] at h1'
  let j : ℕ := Nat.floor (x * (k : ℝ) ^ m)
  have hj_le : j ≤ k ^ m := by
    refine Nat.floor_le_of_le ?_
    have hmul : x * (k : ℝ) ^ m ≤ 1 * (k : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hx1 (pow_nonneg hk_pos.le m)
    simpa using hmul
  have hkmp : (0 : ℝ) < (k : ℝ) ^ m := pow_pos hk_pos m
  have hj1 : (j : ℝ) ≤ x * (k : ℝ) ^ m := Nat.floor_le (mul_nonneg hx0 hkmp.le)
  have hj2 : x * (k : ℝ) ^ m < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨m, j, hj_le, ?_⟩
  rw [kAryHorizonVolume_eq ht h1 hω hj_le]
  have hsub1 : (j : ℝ) / (k : ℝ) ^ m ≤ x := (div_le_iff₀ hkmp).mpr hj1
  have hsub2 : x - (j : ℝ) / (k : ℝ) ^ m < 1 / (k : ℝ) ^ m := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hkmp]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hsub1), neg_sub]
  exact hsub2.trans hm

/-- Pythagorean purity-drop identity under level-`m` `k`-ary pinching for any state `ω` whose
centralizer contains the level-`m` slices. -/
theorem purity_kAryPinch_add_hsDistSq {ω : A →ₚ[ℂ] ℂ} {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (m : ℕ)
    (hcent : ∀ i < k ^ m, kAryProj k t m i ∈ stateCentralizer ω)
    {ρ : A} (hρ : IsSelfAdjoint ρ) :
    purity ω (kAryPinch k t m ρ) + hsDistSq ω ρ (kAryPinch k t m ρ) = purity ω ρ := by
  have hEρ : IsSelfAdjoint (kAryPinch k t m ρ) := isSelfAdjoint_kAryPinch ht hρ
  have hcross1 : ω (ρ * kAryPinch k t m ρ) =
      ω (kAryPinch k t m ρ * kAryPinch k t m ρ) := by
    have h2 := posMap_star_mul_kAryPinch ht m hcent ρ (kAryPinch k t m ρ)
    rw [hρ.star_eq, hEρ.star_eq, kAryPinch_idem ht] at h2
    exact h2
  have hcross2 : ω (kAryPinch k t m ρ * ρ) =
      ω (kAryPinch k t m ρ * kAryPinch k t m ρ) := by
    have h2 := congrArg star hcross1
    rw [← posMap_star ω, ← posMap_star ω, star_mul, star_mul, hρ.star_eq, hEρ.star_eq] at h2
    exact h2
  have hdiff : ω (star (ρ - kAryPinch k t m ρ) * (ρ - kAryPinch k t m ρ)) =
      ω (ρ * ρ) - ω (kAryPinch k t m ρ * kAryPinch k t m ρ) := by
    rw [star_sub, hρ.star_eq, hEρ.star_eq, sub_mul, mul_sub, mul_sub,
      map_sub, map_sub, map_sub, hcross1, hcross2]
    ring
  unfold purity hsDistSq
  rw [hdiff, hρ.star_eq, hEρ.star_eq, Complex.sub_re]
  ring

/-- Level-`m` `k`-ary projective measurement never increases Hilbert–Schmidt purity. -/
theorem purity_kAryPinch_le {ω : A →ₚ[ℂ] ℂ} {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (m : ℕ)
    (hcent : ∀ i < k ^ m, kAryProj k t m i ∈ stateCentralizer ω)
    {ρ : A} (hρ : IsSelfAdjoint ρ) :
    purity ω (kAryPinch k t m ρ) ≤ purity ω ρ := by
  linarith [purity_kAryPinch_add_hsDistSq ht m hcent hρ, hsDistSq_nonneg ω ρ (kAryPinch k t m ρ)]

/-- For `k ≥ 2` and `m ≥ 1`, pinching strictly lowers the purity of
`kAryChain k t m + star (kAryChain k t m)` in a normalized `k`-fold invariant state `ω`. -/
theorem purity_kAryPinch_sym_kAryChain_lt {ω : A →ₚ[ℂ] ℂ} {k : ℕ} (hk2 : 2 ≤ k) {t : ℕ → A}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    {m : ℕ} (hm : 1 ≤ m) :
    purity ω (kAryPinch k t m (kAryChain k t m + star (kAryChain k t m))) <
      purity ω (kAryChain k t m + star (kAryChain k t m)) := by
  have hkm : 2 ≤ k ^ m := by
    calc
      2 ≤ k := hk2
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ m := Nat.pow_le_pow_right (by omega) hm
  let c : A := kAryChain k t m
  have hpinch0 : kAryPinch k t m (c + star c) = 0 := by
    rw [kAryPinch_add, kAryPinch_star ht, kAryPinch_kAryChain ht, star_zero, add_zero]
  rw [hpinch0, show purity ω 0 = 0 by simp [purity]]
  have hc2_vac : ω (c * c) = 0 := by
    by_cases h2lt : 2 < k ^ m
    · rw [← sq, kAryChain_pow ht m 2 (by omega) h2lt, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      rw [kFold_kAryUnit ht h1 hω m i (i + 2) (by omega) (by omega), ite_eq_right (by omega)]
    · have hkm2 : k ^ m = 2 := by omega
      rw [← sq, ← hkm2, kAryChain_pow_nilpotent ht, map_zero]
  have hcs2_vac : ω (star c * star c) = 0 := by
    have h := congrArg star hc2_vac
    rw [← posMap_star ω, star_mul, star_zero] at h
    exact h
  have hsc : star c * c = ∑ i ∈ Finset.range (k ^ m - 1), kAryProj k t m (i + 1) := by
    change star (kAryChain k t m) * kAryChain k t m = _
    unfold kAryChain
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [star_mul, star_star, Finset.mul_sum, Finset.sum_eq_single i]
    · calc
        kAryIsom k t m (i + 1) * star (kAryIsom k t m i) *
            (kAryIsom k t m i * star (kAryIsom k t m (i + 1)))
          = kAryIsom k t m (i + 1) * (star (kAryIsom k t m i) * kAryIsom k t m i) *
              star (kAryIsom k t m (i + 1)) := by simp only [mul_assoc]
        _ = kAryProj k t m (i + 1) := by
              rw [kAryIsom_star_mul ht m i (by omega), mul_one, kAryProj]
    · intro j hj hne
      have hj' := Finset.mem_range.mp hj
      calc
        kAryIsom k t m (i + 1) * star (kAryIsom k t m i) *
            (kAryIsom k t m j * star (kAryIsom k t m (j + 1)))
          = kAryIsom k t m (i + 1) * (star (kAryIsom k t m i) * kAryIsom k t m j) *
              star (kAryIsom k t m (j + 1)) := by simp only [mul_assoc]
        _ = 0 := by
              rw [kAryIsom_star_mul_of_ne ht m i j (by omega) (by omega) hne.symm,
                mul_zero, zero_mul]
    · intro hnot
      exact absurd hi hnot
  have hvac_sc : (ω (star c * c)).re = ((k ^ m - 1 : ℕ) : ℝ) / ((k : ℝ) ^ m) := by
    rw [hsc, map_sum]
    have hterm : ∀ i ∈ Finset.range (k ^ m - 1),
        ω (kAryProj k t m (i + 1)) = ((k : ℂ) ^ m)⁻¹ := fun i hi ↦
      kFold_kAryProj ht h1 hω m (i + 1) (by have := Finset.mem_range.mp hi; omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcast : ((k ^ m - 1 : ℕ) : ℂ) * ((k : ℂ) ^ m)⁻¹ =
        ((((k ^ m - 1 : ℕ) : ℝ) / ((k : ℝ) ^ m) : ℝ) : ℂ) := by
      push_cast; rw [div_eq_mul_inv]
    rw [hcast, Complex.ofReal_re]
  have hvac_cs : ω (c * star c) = ω (star c * c) :=
    (kAryCore_le_stateCentralizer ht hω (kAryChain_mem_kAryCore k t m)) (star c)
  have hsa : star (c + star c) = c + star c := by rw [star_add, star_star, add_comm]
  unfold purity
  rw [hsa, add_mul, mul_add, mul_add, map_add, map_add, map_add, hc2_vac, hcs2_vac, hvac_cs,
    zero_add, add_zero, Complex.add_re, hvac_sc]
  have hnum_pos : (0 : ℝ) < ((k ^ m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ m := pow_pos (by exact_mod_cast (show 0 < k by omega)) m
  have hq : 0 < ((k ^ m - 1 : ℕ) : ℝ) / (k : ℝ) ^ m := div_pos hnum_pos hden_pos
  linarith

end GeneralEntropy

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` contains a projection `P` summing with its causal reversal `B.flipAut P`
to `1`, without fixing any distinguished splitting. -/
theorem exists_flipAut_complement_proj :
    ∃ P : B.Alg, IsProjection P ∧ P + B.flipAut P = 1 := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  refine ⟨s₁ * star s₁, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · calc
        (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [hs.star_left_mul_left, mul_one]
    · change star (s₁ * star s₁) = s₁ * star s₁
      rw [star_mul, star_star]
  · rw [map_mul, map_star, hs.flipAut_left, hs.range_add]

/-- In any recursive splitting `(s₁, s₂)`, the left projection carries `Real.log 2` entropy in its
unique splitting vacuum state. -/
theorem projectionEntropy_left_proj_of_splitting {s₁ s₂ : B.Alg}
    (hs : B.IsRecursiveSplitting s₁ s₂) :
    projectionEntropy (splittingVacuum hs) (s₁ * star s₁) = Real.log 2 := by
  apply projectionEntropy_eq_log_two_of_add_aut_eq_one (splittingVacuum_one hs)
    (splittingVacuum_flipAut hs)
  rw [map_mul, map_star, hs.flipAut_left, hs.range_add]

/-- For `k ≥ 2`, `B` admits a `k`-fold `Dir`-splitting `t` and a normalized `k`-fold invariant
state `ω` whose horizon volumes are dense in `[0, 1]`. -/
theorem exists_kFold_continuum_horizonVolume (k : ℕ) (hk : 2 ≤ k) :
    ∃ t : ℕ → B.Alg, B.IsRecursiveKSplitting k t ∧
      ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧ (∀ x : B.Alg, ω (kFoldCoarseMap k t x) = ω x) ∧
        ∀ x ε : ℝ, 0 ≤ x → x ≤ 1 → 0 < ε →
          ∃ m j : ℕ, j ≤ k ^ m ∧ |kAryHorizonVolume ω k t m j - x| < ε := by
  rcases B.exists_cuntz_dir_splitting k (by omega) with ⟨t, ht⟩
  rcases exists_kFoldState ht.1 with ⟨ω, hω1, hωinv⟩
  exact ⟨t, ht, ω, hω1, hωinv, fun x ε hx0 hx1 hε ↦
    exists_kAryHorizonVolume_approx hk ht.1 hω1 hωinv hx0 hx1 hε⟩

end BoundedSystem
