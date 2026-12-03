module

public import BoundedSystem.Dynamics
public import BoundedSystem.Information
public import BoundedSystem.CausalCutoff
public import BoundedSystem.CausalGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module develops binary Shannon entropy, Hilbert–Schmidt purity, automorphism-complementary
`log 2` entropy, continuum projection weights, and measurement purity decrease:

- Binary Shannon entropy `binaryShannonEntropy`, projection entropy `projectionEntropy ω P`,
  Hilbert–Schmidt distance `hsDistSq ω ρ₁ ρ₂`, and purity `purity ω ρ ≥ 1`.
- Half-weight and `Real.log 2` entropy laws for any `ω`-preserving automorphism `Φ` with
  `P + Φ P = 1`, realized on `BoundedSystem` (`exists_flipAut_complement_proj`,
  `exists_log_two_projectionEntropy`).
- Pythagorean purity-drop identity under `projPinch P n` when the partition lies in
  `stateCentralizer ω`, with strict drop on `BoundedSystem` (`exists_strict_pinch_purity_drop`).
- Density of centralizer projection weights in `[0, 1]` on `BoundedSystem`
  (`exists_continuum_projection_weights`).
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

/-- Pythagorean purity-drop identity under `projPinch P n` for any state `ω` whose centralizer
contains the orthogonal projection partition `P`. -/
theorem purity_projPinch_add_hsDistSq {ω : A →ₚ[ℂ] ℂ} {P : ℕ → A} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0)
    (hcent : ∀ i < n, P i ∈ stateCentralizer ω)
    {ρ : A} (hρ : IsSelfAdjoint ρ) :
    purity ω (projPinch P n ρ) + hsDistSq ω ρ (projPinch P n ρ) = purity ω ρ := by
  have hEρ : IsSelfAdjoint (projPinch P n ρ) := isSelfAdjoint_projPinch hP hρ
  have hcross1 : ω (ρ * projPinch P n ρ) = ω (projPinch P n ρ * projPinch P n ρ) := by
    have h2 := posMap_star_mul_projPinch hP hcent ρ (projPinch P n ρ)
    rw [hρ.star_eq, hEρ.star_eq, projPinch_idem hP horth] at h2
    exact h2
  have hcross2 : ω (projPinch P n ρ * ρ) = ω (projPinch P n ρ * projPinch P n ρ) := by
    have h2 := congrArg star hcross1
    rw [← posMap_star ω, ← posMap_star ω, star_mul, star_mul, hρ.star_eq, hEρ.star_eq] at h2
    exact h2
  have hdiff : ω (star (ρ - projPinch P n ρ) * (ρ - projPinch P n ρ)) =
      ω (ρ * ρ) - ω (projPinch P n ρ * projPinch P n ρ) := by
    rw [star_sub, hρ.star_eq, hEρ.star_eq, sub_mul, mul_sub, mul_sub,
      map_sub, map_sub, map_sub, hcross1, hcross2]
    ring
  unfold purity hsDistSq
  rw [hdiff, hρ.star_eq, hEρ.star_eq, Complex.sub_re]
  ring

/-- Projective measurement `projPinch P n` never increases Hilbert–Schmidt purity. -/
theorem purity_projPinch_le {ω : A →ₚ[ℂ] ℂ} {P : ℕ → A} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0)
    (hcent : ∀ i < n, P i ∈ stateCentralizer ω)
    {ρ : A} (hρ : IsSelfAdjoint ρ) :
    purity ω (projPinch P n ρ) ≤ purity ω ρ := by
  linarith [purity_projPinch_add_hsDistSq hP horth hcent hρ, hsDistSq_nonneg ω ρ (projPinch P n ρ)]

end GeneralEntropy

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` contains a projection `P` summing with its derived causal reversal `Φ P`
to `1`. -/
theorem exists_flipAut_complement_proj :
    ∃ (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P : B.Alg),
      (∀ x : B.Alg, Φ (Φ x) = x) ∧ (∀ x : B.Alg, x ∈ B.Dir ↔ star (Φ x) ∈ B.Dir) ∧
      IsProjection P ∧ P + Φ P = 1 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨_, s₁, s₂, flipAut, _, _, _, hflip_inv, _, _, hflip_dir, _, _, _, _, h1, _, _, _, hsum,
      hflip, _⟩
  refine ⟨flipAut, s₁ * star s₁, hflip_inv, hflip_dir, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · calc
        (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    · change star (s₁ * star s₁) = s₁ * star s₁
      rw [star_mul, star_star]
  · rw [map_mul, map_star, hflip, hsum]

/-- Every `BoundedSystem` admits a causal-reversal-invariant normalized state `ω` and a projection
`P` carrying maximal binary projection entropy `Real.log 2`. -/
theorem exists_log_two_projectionEntropy :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ (∀ x : B.Alg, Φ (Φ x) = x) ∧ (∀ x : B.Alg, x ∈ B.Dir ↔ star (Φ x) ∈ B.Dir) ∧
      (∀ x : B.Alg, ω (Φ x) = ω x) ∧
      IsProjection P ∧ P + Φ P = 1 ∧ projectionEntropy ω P = Real.log 2 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, flipAut, _, hω1, _, hflip_inv, _, _, hflip_dir, _, hωflip, _, _, h1, _, _, _,
      hsum, hflip, _⟩
  have hP : IsProjection (s₁ * star s₁) :=
    ⟨by
      calc
        (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hadd : s₁ * star s₁ + flipAut (s₁ * star s₁) = 1 := by
    rw [map_mul, map_star, hflip, hsum]
  exact ⟨ω, flipAut, s₁ * star s₁, hω1, hflip_inv, hflip_dir, hωflip, hP, hadd,
    projectionEntropy_eq_log_two_of_add_aut_eq_one hω1 hωflip hadd⟩

/-- For every `k ≥ 2`, `B` admits a normalized state `ω` whose centralizer projections have weights
dense in `[0, 1]`. -/
theorem exists_continuum_projection_weights (k : ℕ) (hk : 2 ≤ k) :
    ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧
      ∀ x ε : ℝ, 0 ≤ x → x ≤ 1 → 0 < ε →
        ∃ P : B.Alg, IsProjection P ∧ P ∈ stateCentralizer ω ∧ |(ω P).re - x| < ε := by
  rcases B.exists_k_fold_hierarchy k (by omega) with ⟨ω, V, hω1, hV1, hV2, _, hunit, _, _⟩
  refine ⟨ω, hω1, fun x ε hx0 hx1 hε ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 : ℝ) / ((k : ℝ) ^ m) < ε := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨n, ?_⟩
    have hpow_nat : n < k ^ n := (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_left hk n)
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
  let P : B.Alg := ∑ i ∈ Finset.range j, V m i * star (V m i)
  have hP : IsProjection P := by
    refine ⟨?_, ?_⟩
    · change (∑ i ∈ Finset.range j, V m i * star (V m i)) *
          (∑ i ∈ Finset.range j, V m i * star (V m i)) =
        ∑ i ∈ Finset.range j, V m i * star (V m i)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < j := Finset.mem_range.mp hi
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · calc
          (V m i * star (V m i)) * (V m i * star (V m i))
            = V m i * (star (V m i) * V m i) * star (V m i) := by simp only [mul_assoc]
          _ = V m i * star (V m i) := by rw [hV1 m i (by omega), mul_one]
      · intro r hr hne
        have hr_lt : r < j := Finset.mem_range.mp hr
        calc
          (V m i * star (V m i)) * (V m r * star (V m r))
            = V m i * (star (V m i) * V m r) * star (V m r) := by simp only [mul_assoc]
          _ = 0 := by rw [hV2 m i (by omega) r (by omega) hne.symm, mul_zero, zero_mul]
      · intro hnot; exact absurd hi hnot
    · change star (∑ i ∈ Finset.range j, V m i * star (V m i)) =
        ∑ i ∈ Finset.range j, V m i * star (V m i)
      rw [star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_mul, star_star]
  have hP_cent : P ∈ stateCentralizer ω :=
    sum_mem fun i hi ↦
      (hunit m i (by have := Finset.mem_range.mp hi; omega) i
        (by have := Finset.mem_range.mp hi; omega)).1
  have hωP : (ω P).re = (j : ℝ) / ((k : ℝ) ^ m) := by
    change (ω (∑ i ∈ Finset.range j, V m i * star (V m i))).re = _
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range j, ω (V m i * star (V m i)) = ((k : ℂ) ^ m)⁻¹ := fun i hi ↦ by
      have hi' : i < k ^ m := by have := Finset.mem_range.mp hi; omega
      simpa using (hunit m i hi' i hi').2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcast : ((j : ℂ) * ((k : ℂ) ^ m)⁻¹) = (((j : ℝ) / ((k : ℝ) ^ m) : ℝ) : ℂ) := by
      push_cast
      rw [div_eq_mul_inv]
    rw [hcast, Complex.ofReal_re]
  have hkmp : (0 : ℝ) < (k : ℝ) ^ m := pow_pos hk_pos m
  have hj1 : (j : ℝ) ≤ x * (k : ℝ) ^ m := Nat.floor_le (mul_nonneg hx0 hkmp.le)
  have hj2 : x * (k : ℝ) ^ m < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨P, hP, hP_cent, ?_⟩
  rw [hωP]
  have hsub1 : (j : ℝ) / (k : ℝ) ^ m ≤ x := (div_le_iff₀ hkmp).mpr hj1
  have hsub2 : x - (j : ℝ) / (k : ℝ) ^ m < 1 / (k : ℝ) ^ m := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hkmp]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hsub1), neg_sub]
  exact hsub2.trans hm

/-- For every `k ≥ 2` and `m ≥ 1`, `B` admits a normalized state `ω`, an orthogonal centralizer
partition `P` of size `k ^ m`, and a self-adjoint observable `ρ` whose Hilbert–Schmidt purity
strictly drops under `projPinch P (k ^ m)`. -/
theorem exists_strict_pinch_purity_drop (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P : ℕ → B.Alg) (ρ : B.Alg),
      ω 1 = 1 ∧
      (∀ i < k ^ m, IsProjection (P i)) ∧
      (∀ i < k ^ m, ∀ j < k ^ m, i ≠ j → P i * P j = 0) ∧
      ∑ i ∈ Finset.range (k ^ m), P i = 1 ∧
      (∀ i < k ^ m, P i ∈ stateCentralizer ω) ∧
      IsSelfAdjoint ρ ∧
      purity ω (projPinch P (k ^ m) ρ) < purity ω ρ := by
  rcases B.exists_k_fold_hierarchy k (by omega) with ⟨ω, V, hω1, hV1, hV2, hVsum, hunit, _, _⟩
  have hkm : 2 ≤ k ^ m := by
    calc
      2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ m := Nat.pow_le_pow_right (by omega) hm
  let v : ℕ → B.Alg := V m
  let P : ℕ → B.Alg := fun i ↦ v i * star (v i)
  let c : B.Alg := nilpotentChain v (k ^ m)
  let ρ : B.Alg := c + star c
  have hP : ∀ i < k ^ m, IsProjection (P i) := fun i hi ↦
    ⟨by
      change (v i * star (v i)) * (v i * star (v i)) = v i * star (v i)
      calc
        (v i * star (v i)) * (v i * star (v i))
          = v i * (star (v i) * v i) * star (v i) := by simp only [mul_assoc]
        _ = v i * star (v i) := by rw [hV1 m i hi, mul_one],
     by change star (v i * star (v i)) = v i * star (v i); rw [star_mul, star_star]⟩
  have horth : ∀ i < k ^ m, ∀ j < k ^ m, i ≠ j → P i * P j = 0 := fun i hi j hj hne ↦ by
    change (v i * star (v i)) * (v j * star (v j)) = 0
    calc
      (v i * star (v i)) * (v j * star (v j))
        = v i * (star (v i) * v j) * star (v j) := by simp only [mul_assoc]
      _ = 0 := by rw [hV2 m i hi j hj hne, mul_zero, zero_mul]
  have hcent : ∀ i < k ^ m, P i ∈ stateCentralizer ω := fun i hi ↦ (hunit m i hi i hi).1
  have hsa : IsSelfAdjoint ρ := by
    change star (c + star c) = c + star c
    rw [star_add, star_star, add_comm]
  have hpinch0 : projPinch P (k ^ m) ρ = 0 := by
    have hc0 : projPinch P (k ^ m) c = 0 := by
      simpa [pow_one] using projPinch_nilpotentChain_pow_succ (hV1 m) (hV2 m) 0
    rw [show ρ = c + star c from rfl, projPinch_add, projPinch_star hP, hc0, star_zero, add_zero]
  have hc2_vac : ω (c * c) = 0 := by
    by_cases h2lt : 2 < k ^ m
    · rw [← sq, nilpotentChain_pow (hV1 m) (hV2 m) (by omega) h2lt, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hu := (hunit m i (by omega) (i + 2) (by omega)).2
      rw [ite_eq_right (by omega)] at hu
      exact hu
    · have hkm2 : k ^ m = 2 := by omega
      rw [← sq, ← hkm2, nilpotentChain_pow_nilpotent (by omega) (hV1 m) (hV2 m), map_zero]
  have hcs2_vac : ω (star c * star c) = 0 := by
    have h := congrArg star hc2_vac
    rw [← posMap_star ω, star_mul, star_zero] at h
    exact h
  have hsc : star c * c = ∑ i ∈ Finset.range (k ^ m - 1), P (i + 1) := by
    change star (nilpotentChain v (k ^ m)) * nilpotentChain v (k ^ m) = _
    unfold nilpotentChain
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [star_mul, star_star, Finset.mul_sum, Finset.sum_eq_single i]
    · calc
        v (i + 1) * star (v i) * (v i * star (v (i + 1)))
          = v (i + 1) * (star (v i) * v i) * star (v (i + 1)) := by simp only [mul_assoc]
        _ = P (i + 1) := by rw [hV1 m i (by omega), mul_one]
    · intro j hj hne
      have hj' := Finset.mem_range.mp hj
      calc
        v (i + 1) * star (v i) * (v j * star (v (j + 1)))
          = v (i + 1) * (star (v i) * v j) * star (v (j + 1)) := by simp only [mul_assoc]
        _ = 0 := by rw [hV2 m i (by omega) j (by omega) hne.symm, mul_zero, zero_mul]
    · intro hnot
      exact absurd hi hnot
  have hvac_sc : (ω (star c * c)).re = ((k ^ m - 1 : ℕ) : ℝ) / ((k : ℝ) ^ m) := by
    rw [hsc, map_sum]
    have hterm : ∀ i ∈ Finset.range (k ^ m - 1), ω (P (i + 1)) = ((k : ℂ) ^ m)⁻¹ := fun i hi ↦ by
      have hi' : i + 1 < k ^ m := by have := Finset.mem_range.mp hi; omega
      simpa [P] using (hunit m (i + 1) hi' (i + 1) hi').2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcast : ((k ^ m - 1 : ℕ) : ℂ) * ((k : ℂ) ^ m)⁻¹ =
        ((((k ^ m - 1 : ℕ) : ℝ) / ((k : ℝ) ^ m) : ℝ) : ℂ) := by
      push_cast; rw [div_eq_mul_inv]
    rw [hcast, Complex.ofReal_re]
  have hc_cent : c ∈ stateCentralizer ω :=
    sum_mem fun i hi ↦
      (hunit m i (by have := Finset.mem_range.mp hi; omega) (i + 1)
        (by have := Finset.mem_range.mp hi; omega)).1
  have hvac_cs : ω (c * star c) = ω (star c * c) := hc_cent (star c)
  refine ⟨ω, P, ρ, hω1, hP, horth, hVsum m, hcent, hsa, ?_⟩
  rw [hpinch0, show purity ω 0 = 0 by simp [purity]]
  unfold purity
  rw [hsa.star_eq, show ρ = c + star c from rfl, add_mul, mul_add, mul_add, map_add, map_add,
    map_add, hc2_vac, hcs2_vac, hvac_cs, zero_add, add_zero, Complex.add_re, hvac_sc]
  have hnum_pos : (0 : ℝ) < ((k ^ m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ m := pow_pos (by exact_mod_cast (show 0 < k by omega)) m
  have hq : 0 < ((k ^ m - 1 : ℕ) : ℝ) / (k : ℝ) ^ m := div_pos hnum_pos hden_pos
  linarith

end BoundedSystem
