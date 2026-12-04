module

public import BoundedSystem.Dynamics
public import BoundedSystem.Information
public import BoundedSystem.CausalCutoff
public import BoundedSystem.CausalGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module develops binary Shannon entropy, squared GNS seminorm, automorphism-complementary
`log 2` entropy, continuum projection weights, and measurement GNS seminorm decrease:

- Binary Shannon entropy `binaryShannonEntropy`, projection entropy `projectionEntropy ω P`,
  Hilbert–Schmidt distance `hsDistSq ω ρ₁ ρ₂`, and `gnsNormSq ω ρ ≥ 1`.
- Half-weight and `Real.log 2` entropy laws for any `ω`-preserving automorphism `Φ` with
  `P + Φ P = 1` (`exists_flipAut_complement_proj`, `exists_log_two_projectionEntropy`).
- Pythagorean GNS seminorm drop identity under `projPinch P n` when the partition lies in
  `stateCentralizer ω` (`exists_strict_pinch_gnsNormSq_drop`).
- Density of centralizer projection weights in `[0, 1]` (`exists_continuum_projection_weights`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralEntropy

variable {B : BoundedSystem.{u}}

/-- Squared GNS seminorm `(ω (star ρ * ρ)).re` relative to any positive functional `ω`. -/
noncomputable def gnsNormSq (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) : ℝ :=
  (ω (star ρ * ρ)).re

/-- Squared Hilbert–Schmidt distance `(ω (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).re` relative to `ω`. -/
noncomputable def hsDistSq (ω : B.Alg →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : B.Alg) : ℝ :=
  (ω (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).re

theorem gnsNormSq_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) : 0 ≤ gnsNormSq ω ρ := by
  have h := posMap_nonneg ω (star_mul_self_nonneg ρ)
  exact (Complex.le_def.mp h).1

theorem gnsNormSq_le_norm_sq {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (ρ : B.Alg) :
    gnsNormSq ω ρ ≤ ‖ρ‖ ^ 2 := by
  unfold gnsNormSq
  calc
    (ω (star ρ * ρ)).re ≤ ‖ω (star ρ * ρ)‖ := Complex.re_le_norm _
    _ ≤ ‖star ρ * ρ‖ := norm_posMap_le_of_state h1 _
    _ = ‖ρ‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]

theorem hsDistSq_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : B.Alg) : 0 ≤ hsDistSq ω ρ₁ ρ₂ := by
  have h := posMap_nonneg ω (star_mul_self_nonneg (ρ₁ - ρ₂))
  exact (Complex.le_def.mp h).1

theorem gnsNormSq_sub_one_eq_hsDistSq {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (hωρ : ω ρ = 1) :
    gnsNormSq ω ρ - 1 = hsDistSq ω ρ 1 := by
  unfold gnsNormSq hsDistSq
  have hexp : star (ρ - 1) * (ρ - 1) = star ρ * ρ - (2 : ℂ) • ρ + 1 := by
    rw [star_sub, star_one, hsa.star_eq]
    have h2 : (2 : ℂ) • ρ = ρ + ρ := two_smul ℂ ρ
    rw [h2]
    noncomm_ring
  rw [hexp, map_add, map_sub, map_smul, hωρ, h1]
  simp
  ring

theorem one_le_gnsNormSq {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (hωρ : ω ρ = 1) :
    1 ≤ gnsNormSq ω ρ := by
  have h := gnsNormSq_sub_one_eq_hsDistSq h1 hsa hωρ
  linarith [hsDistSq_nonneg ω ρ 1]

theorem gnsNormSq_aut_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (ρ : B.Alg) :
    gnsNormSq ω (Φ ρ) = gnsNormSq ω ρ := by
  unfold gnsNormSq
  rw [← map_star, ← map_mul, hinv]

/-- Binary projection entropy `H(Re (ω P))` relative to any positive functional `ω`. -/
noncomputable def projectionEntropy (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) : ℝ :=
  -((ω P).re * Real.log (ω P).re) - (1 - (ω P).re) * Real.log (1 - (ω P).re)

theorem posMap_proj_re_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) {P : B.Alg} (hP : IsProjection P) :
    0 ≤ (ω P).re := by
  have hmul : star P * P = P := by rw [hP.2.star_eq, hP.1]
  have hpos : (0 : ℂ) ≤ ω P := by
    simpa [hmul] using posMap_nonneg ω (star_mul_self_nonneg P)
  exact (Complex.le_def.mp hpos).1

theorem posMap_proj_re_le_one {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {P : B.Alg} (hP : IsProjection P) :
    (ω P).re ≤ 1 := by
  have hc := posMap_proj_re_nonneg ω hP.complement
  rw [map_sub, h1, Complex.sub_re, Complex.one_re] at hc
  linarith

theorem projectionEntropy_proj_nonneg {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {P : B.Alg} (hP : IsProjection P) :
    0 ≤ projectionEntropy ω P := by
  have hp0 : 0 ≤ (ω P).re := posMap_proj_re_nonneg ω hP
  have hp1 : (ω P).re ≤ 1 := posMap_proj_re_le_one h1 hP
  unfold projectionEntropy
  have h1' : (ω P).re * Real.log (ω P).re ≤ 0 := by
    by_cases h0 : (ω P).re = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)
  have h2' : (1 - (ω P).re) * Real.log (1 - (ω P).re) ≤ 0 := by
    by_cases h0 : 1 - (ω P).re = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith)
      (by linarith))
  linarith

theorem projectionEntropy_proj_le_log_two {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {P : B.Alg} (hP : IsProjection P) :
    projectionEntropy ω P ≤ Real.log 2 := by
  have hp0 : 0 ≤ (ω P).re := posMap_proj_re_nonneg ω hP
  have hp1 : (ω P).re ≤ 1 := posMap_proj_re_le_one h1 hP
  unfold projectionEntropy
  by_cases h0 : (ω P).re = 0
  · rw [h0, zero_mul, neg_zero, sub_zero, Real.log_one, mul_zero, sub_zero]
    exact Real.log_nonneg (by norm_num)
  · by_cases h1' : (ω P).re = 1
    · rw [h1', Real.log_one, mul_zero, neg_zero, sub_self, zero_mul, sub_zero]
      exact Real.log_nonneg (by norm_num)
    · have hp_pos : 0 < (ω P).re := lt_of_le_of_ne hp0 (Ne.symm h0)
      have hq_pos : 0 < 1 - (ω P).re := sub_pos.mpr (lt_of_le_of_ne hp1 h1')
      have h1a : Real.log ((1 / 2 : ℝ) / (ω P).re) ≤ (1 / 2 : ℝ) / (ω P).re - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by norm_num) hp_pos)
      have h2a : Real.log ((1 / 2 : ℝ) / (1 - (ω P).re)) ≤ (1 / 2 : ℝ) / (1 - (ω P).re) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by norm_num) hq_pos)
      have hm1 : (ω P).re * Real.log ((1 / 2 : ℝ) / (ω P).re) ≤ (1 / 2 : ℝ) - (ω P).re := by
        have hm := mul_le_mul_of_nonneg_left h1a hp_pos.le
        have hmul : (ω P).re * ((1 / 2 : ℝ) / (ω P).re - 1) = (1 / 2 : ℝ) - (ω P).re := by
          field_simp [hp_pos.ne']
        linarith
      have hm2 : (1 - (ω P).re) * Real.log ((1 / 2 : ℝ) / (1 - (ω P).re)) ≤
          (1 / 2 : ℝ) - (1 - (ω P).re) := by
        have hm := mul_le_mul_of_nonneg_left h2a hq_pos.le
        have hmul : (1 - (ω P).re) * ((1 / 2 : ℝ) / (1 - (ω P).re) - 1) =
            (1 / 2 : ℝ) - (1 - (ω P).re) := by
          field_simp [hq_pos.ne']
        linarith
      have hlog1 : Real.log ((1 / 2 : ℝ) / (ω P).re) = -Real.log 2 - Real.log (ω P).re := by
        rw [Real.log_div (by norm_num) hp_pos.ne', one_div, Real.log_inv]
      have hlog2 : Real.log ((1 / 2 : ℝ) / (1 - (ω P).re)) =
          -Real.log 2 - Real.log (1 - (ω P).re) := by
        rw [Real.log_div (by norm_num) hq_pos.ne', one_div, Real.log_inv]
      rw [hlog1] at hm1
      rw [hlog2] at hm2
      linarith

/-- Any element `P` summing with its `Φ`-image to `1` (`P + Φ P = 1`) carries weight `1 / 2` in
every `Φ`-invariant normalized state `ω`. -/
theorem posMap_eq_half_of_add_aut_eq_one {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) {P : B.Alg} (hsum : P + Φ P = 1) :
    ω P = (2 : ℂ)⁻¹ := by
  have hvac : ω P + ω (Φ P) = 1 := by
    rw [← map_add, hsum, h1]
  rw [hinv, ← two_mul] at hvac
  have hmul := congrArg ((2 : ℂ)⁻¹ * ·) hvac
  rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, mul_one] at hmul
  exact hmul

/-- Any element `P` summing with its `Φ`-image to `1` carries projection entropy `Real.log 2` in
every `Φ`-invariant normalized state `ω`. -/
theorem projectionEntropy_eq_log_two_of_add_aut_eq_one {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) {P : B.Alg} (hsum : P + Φ P = 1) :
    projectionEntropy ω P = Real.log 2 := by
  unfold projectionEntropy
  rw [posMap_eq_half_of_add_aut_eq_one h1 hinv hsum]
  have hre : ((2 : ℂ)⁻¹).re = (1 / 2 : ℝ) := by norm_num
  rw [hre]
  have h1' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1', one_div, Real.log_inv]
  ring

/-- Pythagorean GNS seminorm identity under binary projective pinching
`gnsNormSq ω (binaryPinch P ρ) + hsDistSq ω ρ (binaryPinch P ρ) = gnsNormSq ω ρ`. -/
theorem gnsNormSq_binaryPinch_add_hsDistSq {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg}
    (hP : IsProjection P) (hcent : P ∈ stateCentralizer ω) (ρ : B.Alg) :
    gnsNormSq ω (binaryPinch P ρ) + hsDistSq ω ρ (binaryPinch P ρ) = gnsNormSq ω ρ := by
  let x := binaryPinch P ρ
  have hcross1 : ω (star x * ρ) = ω (star x * x) := posMap_star_mul_binaryPinch hP hcent ρ ρ
  have hcross2 : ω (star ρ * x) = ω (star x * x) := by
    have h := congrArg star hcross1
    rw [← posMap_star, ← posMap_star, star_mul, star_star, star_mul, star_star] at h; exact h
  have hexp :
      ω (star (ρ - x) * (ρ - x)) = ω (star ρ * ρ) - ω (star x * x) := by
    have hmul : star (ρ - x) * (ρ - x) =
        star ρ * ρ - star ρ * x - star x * ρ + star x * x := by
      rw [star_sub, sub_mul, mul_sub, mul_sub]; abel
    rw [hmul, map_add, map_sub, map_sub, hcross1, hcross2]; ring
  unfold gnsNormSq hsDistSq
  rw [hexp, Complex.sub_re]; ring

/-- Binary projective pinching never increases `gnsNormSq`. -/
theorem gnsNormSq_binaryPinch_le {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg}
    (hP : IsProjection P) (hcent : P ∈ stateCentralizer ω) (ρ : B.Alg) :
    gnsNormSq ω (binaryPinch P ρ) ≤ gnsNormSq ω ρ := by
  have h := gnsNormSq_binaryPinch_add_hsDistSq hP hcent ρ
  linarith [hsDistSq_nonneg ω ρ (binaryPinch P ρ)]

/-- Any `ω`-preserving unital `*-endomorphism` `Φ` (including the non-surjective scale shift
`scaleShift`) preserves `gnsNormSq ω`, `hsDistSq ω`, and `projectionEntropy ω`. -/
theorem gnsNormSq_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (x : B.Alg) :
    gnsNormSq ω (Φ x) = gnsNormSq ω x := by
  unfold gnsNormSq
  rw [← map_star, ← map_mul, hinv]

theorem hsDistSq_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (x y : B.Alg) :
    hsDistSq ω (Φ x) (Φ y) = hsDistSq ω x y := by
  unfold hsDistSq
  rw [← map_sub, ← map_star, ← map_mul, hinv]

theorem projectionEntropy_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (P : B.Alg) :
    projectionEntropy ω (Φ P) = projectionEntropy ω P := by
  unfold projectionEntropy
  rw [hinv]

/-- Compressing `1` onto a single Cuntz branch `s * star s` of weight `2⁻¹` generates one bit of
binary projection entropy `projectionEntropy ω (s * star s) = Real.log 2` . -/
theorem projectionEntropy_branch_one {ω : B.Alg →ₚ[ℂ] ℂ} {s : B.Alg}
    (hwt : ω (s * star s) = (1 + 1 : ℂ)⁻¹) :
    projectionEntropy ω (s * star s) = Real.log 2 := by
  unfold projectionEntropy
  have hre : (ω (s * star s)).re = (2 : ℝ)⁻¹ := by
    rw [hwt, show (1 + 1 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.ofReal_re]
  rw [hre, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.log_inv]
  ring

/-- Ternary Shannon entropy `-∑ (ω Pᵢ).re * log (ω Pᵢ).re` of a 3-way partition `(P₁, P₂, P₃)`. -/
noncomputable def ternaryEntropy (ω : B.Alg →ₚ[ℂ] ℂ) (P₁ P₂ P₃ : B.Alg) : ℝ :=
  -((ω P₁).re * Real.log (ω P₁).re) - (ω P₂).re * Real.log (ω P₂).re -
    (ω P₃).re * Real.log (ω P₃).re

theorem ternaryEntropy_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (P₁ P₂ P₃ : B.Alg) :
    ternaryEntropy ω (Φ P₁) (Φ P₂) (Φ P₃) = ternaryEntropy ω P₁ P₂ P₃ := by
  unfold ternaryEntropy
  rw [hinv, hinv, hinv]

/-- Three-way Pythagorean `gnsNormSq` identity under `ternaryPinch P₁ P₂ P₃` for orthogonal
centralizer projections. -/
theorem gnsNormSq_ternaryPinch_add_hsDistSq {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ P₃ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂) (hP₃ : IsProjection P₃)
    (hC₁ : P₁ ∈ stateCentralizer ω) (hC₂ : P₂ ∈ stateCentralizer ω)
    (hC₃ : P₃ ∈ stateCentralizer ω)
    (h12 : P₁ * P₂ = 0) (h13 : P₁ * P₃ = 0) (h23 : P₂ * P₃ = 0) (ρ : B.Alg) :
    gnsNormSq ω (ternaryPinch P₁ P₂ P₃ ρ) + hsDistSq ω ρ (ternaryPinch P₁ P₂ P₃ ρ) =
      gnsNormSq ω ρ := by
  have h21 : P₂ * P₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, hP₁.2.star_eq, hP₂.2.star_eq] using h
  have h31 : P₃ * P₁ = 0 := by
    have h := congrArg star h13; simpa [star_mul, hP₁.2.star_eq, hP₃.2.star_eq] using h
  have h32 : P₃ * P₂ = 0 := by
    have h := congrArg star h23; simpa [star_mul, hP₂.2.star_eq, hP₃.2.star_eq] using h
  have hdiag : ∀ P : B.Alg, IsProjection P → P ∈ stateCentralizer ω →
      ω (star (P * ρ * P) * ρ) = ω (star (P * ρ * P) * (P * ρ * P)) := fun P hP hC ↦ by
    rw [star_mul, star_mul, hP.2.star_eq, ← mul_assoc P (star ρ) P]
    calc ω (P * star ρ * P * ρ)
        = ω ((P * P) * star ρ * P * ρ) := by rw [hP.1]
      _ = ω (P * (P * star ρ * P * ρ)) := by simp only [mul_assoc]
      _ = ω ((P * star ρ * P * ρ) * P) := hC _
      _ = ω (P * star ρ * (P * P) * ρ * P) := by rw [hP.1]
      _ = ω (P * star ρ * P * (P * ρ * P)) := by simp only [mul_assoc]
  have hcross : ∀ P Q : B.Alg, IsProjection P → P * Q = 0 →
      star (P * ρ * P) * (Q * ρ * Q) = 0 := fun P Q hP hPQ ↦ by
    rw [star_mul, star_mul, hP.2.star_eq, ← mul_assoc P (star ρ) P]
    calc P * star ρ * P * (Q * ρ * Q) = P * star ρ * (P * Q) * ρ * Q := by simp only [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero, zero_mul, zero_mul]
  let y : B.Alg := ternaryPinch P₁ P₂ P₃ ρ
  have hyy : ω (star y * y) = ω (star y * ρ) := by
    dsimp only [y, ternaryPinch]
    rw [star_add, star_add, add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
      hcross P₁ P₂ hP₁ h12, hcross P₁ P₃ hP₁ h13, hcross P₂ P₁ hP₂ h21, hcross P₂ P₃ hP₂ h23,
      hcross P₃ P₁ hP₃ h31, hcross P₃ P₂ hP₃ h32]
    simp only [add_zero, zero_add, add_mul, map_add]
    rw [hdiag P₁ hP₁ hC₁, hdiag P₂ hP₂ hC₂, hdiag P₃ hP₃ hC₃]
  have h1 : ω (star y * (ρ - y)) = 0 := by rw [mul_sub, map_sub, hyy, sub_self]
  have h2 : ω (star (ρ - y) * y) = 0 := by
    have hs := congrArg star h1
    rw [← posMap_star ω, star_mul, star_star, star_zero] at hs
    exact hs
  have hdecomp : star ρ * ρ =
      star y * y + star y * (ρ - y) + star (ρ - y) * y + star (ρ - y) * (ρ - y) := by
    have hρ : ρ = y + (ρ - y) := (add_sub_cancel y ρ).symm
    conv_lhs => rw [hρ]
    rw [star_add, add_mul, mul_add, mul_add]; abel
  unfold gnsNormSq hsDistSq
  change (ω (star y * y)).re + (ω (star (ρ - y) * (ρ - y))).re = (ω (star ρ * ρ)).re
  rw [hdecomp, map_add, map_add, map_add, h1, h2, add_zero, add_zero, Complex.add_re]

theorem gnsNormSq_ternaryPinch_le {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ P₃ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂) (hP₃ : IsProjection P₃)
    (hC₁ : P₁ ∈ stateCentralizer ω) (hC₂ : P₂ ∈ stateCentralizer ω)
    (hC₃ : P₃ ∈ stateCentralizer ω)
    (h12 : P₁ * P₂ = 0) (h13 : P₁ * P₃ = 0) (h23 : P₂ * P₃ = 0) (ρ : B.Alg) :
    gnsNormSq ω (ternaryPinch P₁ P₂ P₃ ρ) ≤ gnsNormSq ω ρ := by
  have h := gnsNormSq_ternaryPinch_add_hsDistSq hP₁ hP₂ hP₃ hC₁ hC₂ hC₃ h12 h13 h23 ρ
  have hnn := hsDistSq_nonneg ω ρ (ternaryPinch P₁ P₂ P₃ ρ)
  linarith

end GeneralEntropy

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem exists_flipAut_complement_proj :
    ∃ (s₁ s₂ : B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P : B.Alg),
      (∀ x : B.Alg, Φ (Φ x) = x) ∧
      (∀ x : B.Alg, x ∈ B.dirOf s₁ s₂ ↔ star (Φ x) ∈ B.dirOf s₁ s₂) ∧
      IsProjection P ∧ P + Φ P = 1 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨_, s₁, s₂, flipAut, _, _, _, hflip_inv, _, _, hflip_dir, _, _, _, _, h1, _, _, _, hsum,
      hflip, _⟩
  refine ⟨s₁, s₂, flipAut, s₁ * star s₁, hflip_inv, hflip_dir, ?_, ?_⟩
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
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ : B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ (∀ x : B.Alg, Φ (Φ x) = x) ∧
      (∀ x : B.Alg, x ∈ B.dirOf s₁ s₂ ↔ star (Φ x) ∈ B.dirOf s₁ s₂) ∧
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
  exact ⟨ω, s₁, s₂, flipAut, s₁ * star s₁, hω1, hflip_inv, hflip_dir, hωflip, hP, hadd,
    projectionEntropy_eq_log_two_of_add_aut_eq_one hω1 hωflip hadd⟩

/-- `B` admits a normalized faithful state `ω`, a centralizer projection `P`, and a self-adjoint
element `ρ` with `ω ρ = 1` whose binary projective pinching reduces `gnsNormSq`
(`gnsNormSq ω (binaryPinch P ρ) < gnsNormSq ω ρ`). -/
theorem exists_strict_pinch_gnsNormSq_drop :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P ρ : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ IsProjection P ∧ P ∈ stateCentralizer ω ∧
      IsSelfAdjoint ρ ∧ ω ρ = 1 ∧
      binaryPinch P ρ = 1 ∧
      gnsNormSq ω (binaryPinch P ρ) < gnsNormSq ω ρ := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, _, _, hω1, hfaith, _, _, _, _, _, _, _, _, h1, h2, h12, h21, hsum, _, _, _, _,
      hP1_cent, _, _, _, _, hω12⟩
  let P : B.Alg := s₁ * star s₁
  let e : B.Alg := s₁ * star s₂
  let ρ : B.Alg := 1 + (e + star e)
  have hP : IsProjection P :=
    ⟨by calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hcompl : 1 - P = s₂ * star s₂ := by
    change 1 - s₁ * star s₁ = s₂ * star s₂; rw [← hsum]; abel
  have hρ_sa : IsSelfAdjoint ρ := by
    change star (1 + (e + star e)) = 1 + (e + star e)
    rw [star_add, star_one, star_add, star_star, add_comm (star e) e]
  have hωe_star : ω (star e) = 0 := by rw [posMap_star, hω12, star_zero]
  have hωe : ω e = 0 := hω12
  have hωρ : ω ρ = 1 := by simp only [ρ, map_add, hω1, hωe, hωe_star, add_zero]
  have hPeP : P * e * P = 0 := by
    calc (s₁ * star s₁) * (s₁ * star s₂) * (s₁ * star s₁)
        = s₁ * (star s₁ * s₁) * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hQeQ : (1 - P) * e * (1 - P) = 0 := by
    rw [hcompl]
    calc (s₂ * star s₂) * (s₁ * star s₂) * (s₂ * star s₂)
        = s₂ * (star s₂ * s₁) * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
  have hpinch_e : binaryPinch P e = 0 := by unfold binaryPinch; rw [hPeP, hQeQ, add_zero]
  have hpinch_es : binaryPinch P (star e) = 0 := by
    rw [← binaryPinch_star hP, hpinch_e, star_zero]
  have hpinch_ρ : binaryPinch P ρ = 1 := by
    simp only [ρ, binaryPinch_add, binaryPinch_one hP, hpinch_e, hpinch_es, add_zero]
  have hne : e + star e ≠ 0 := by
    intro h0
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) h0
    simp only [e, star_mul, star_star, mul_add, add_mul, mul_zero, zero_mul] at h
    have ha : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    have hb : star s₁ * (s₂ * star s₁) * s₂ = 0 := by
      calc star s₁ * (s₂ * star s₁) * s₂ = (star s₁ * s₂) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul]
    rw [ha, hb, add_zero] at h; exact one_ne_zero h
  have hdist_pos : 0 < hsDistSq ω ρ (binaryPinch P ρ) := by
    rw [hpinch_ρ]
    have hsub : ρ - 1 = e + star e := by simp only [ρ]; abel
    have hpos_val : 0 ≤ hsDistSq ω ρ 1 := hsDistSq_nonneg ω ρ 1
    refine lt_of_le_of_ne hpos_val (Ne.symm ?_)
    intro h0; unfold hsDistSq at h0; rw [hsub] at h0
    have hnonneg : (0 : ℂ) ≤ ω (star (e + star e) * (e + star e)) :=
      posMap_nonneg ω (star_mul_self_nonneg _)
    have him : (ω (star (e + star e) * (e + star e))).im = 0 :=
      (Complex.nonneg_iff.mp hnonneg).2.symm
    exact hne (hfaith _ (Complex.ext h0 him))
  have hpyth := gnsNormSq_binaryPinch_add_hsDistSq hP hP1_cent ρ
  exact ⟨ω, P, ρ, hω1, hfaith, hP, hP1_cent, hρ_sa, hωρ, hpinch_ρ, by linarith⟩

end BoundedSystem
