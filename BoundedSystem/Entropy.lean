module

public import BoundedSystem.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module develops purity, Hilbert–Schmidt distance, causal asymmetry, and binary Shannon entropy
on a `BoundedSystem` `B`:

- Purity `B.purity τ ρ = (τ (star ρ * ρ)).re` and squared Hilbert–Schmidt distance
  `B.hsDistSq τ ρ₁ ρ₂ = (τ (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).re`.
- Pythagorean identity `B.purity τ ρ - 1 = B.hsDistSq τ ρ 1` for self-adjoint unit-trace `ρ`,
  giving `1 ≤ B.purity τ ρ` with equality iff `ρ = 1`, plus invariance under `B.heisenbergEvol`
  and `B.flipAut`.
- Causal asymmetry `B.causalAsymmetry τ = purity ρ_K - 1 ≥ 0`, vanishing if and only if
  `B.fwd = 0`.
- Binary Shannon entropy `0 ≤ H(p) ≤ Real.log 2` and conservation of projection entropy under
  commuting Heisenberg evolution.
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

namespace BoundedSystem

variable (B : BoundedSystem.{u})

noncomputable def purity (τ : B.FaithfulTracialState) (ρ : B.Alg) : ℝ :=
  (τ.toPosMap (star ρ * ρ)).re

noncomputable def hsDistSq (τ : B.FaithfulTracialState) (ρ₁ ρ₂ : B.Alg) : ℝ :=
  (τ.toPosMap (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).re

theorem hsDistSq_nonneg (τ : B.FaithfulTracialState) (ρ₁ ρ₂ : B.Alg) :
    0 ≤ B.hsDistSq τ ρ₁ ρ₂ := by
  have h := τ.toPosMap.monotone' (star_mul_self_nonneg (ρ₁ - ρ₂))
  simpa [hsDistSq] using (Complex.le_def.mp h).1

theorem hsDistSq_eq_zero_iff (τ : B.FaithfulTracialState) (ρ₁ ρ₂ : B.Alg) :
    B.hsDistSq τ ρ₁ ρ₂ = 0 ↔ ρ₁ = ρ₂ := by
  constructor
  · intro h0
    have hpos : (0 : ℂ) ≤ τ.toPosMap (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂)) := by
      have h := τ.toPosMap.monotone' (star_mul_self_nonneg (ρ₁ - ρ₂))
      simpa using h
    have him : (τ.toPosMap (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).im = 0 :=
      (Complex.le_def.mp hpos).2.symm
    have hsub : ρ₁ - ρ₂ = 0 := τ.faithful (ρ₁ - ρ₂) (Complex.ext h0 him)
    exact sub_eq_zero.mp hsub
  · rintro rfl
    simp [hsDistSq]

theorem purity_sub_one_eq_hsDistSq (τ : B.FaithfulTracialState) {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (htr : τ.toPosMap ρ = 1) :
    B.purity τ ρ - 1 = B.hsDistSq τ ρ 1 := by
  unfold purity hsDistSq
  have hexp : star (ρ - 1) * (ρ - 1) = star ρ * ρ - (2 : ℂ) • ρ + 1 := by
    rw [star_sub, star_one, hsa.star_eq]
    have h2 : (2 : ℂ) • ρ = ρ + ρ := two_smul ℂ ρ
    rw [h2]
    noncomm_ring
  rw [hexp, map_add, map_sub, map_smul, htr, τ.map_one]
  simp
  ring

theorem one_le_purity (τ : B.FaithfulTracialState) {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (htr : τ.toPosMap ρ = 1) :
    1 ≤ B.purity τ ρ := by
  have h := B.purity_sub_one_eq_hsDistSq τ hsa htr
  linarith [B.hsDistSq_nonneg τ ρ 1]

theorem purity_eq_one_iff (τ : B.FaithfulTracialState) {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (htr : τ.toPosMap ρ = 1) :
    B.purity τ ρ = 1 ↔ ρ = 1 := by
  have h := B.purity_sub_one_eq_hsDistSq τ hsa htr
  rw [← B.hsDistSq_eq_zero_iff τ ρ 1]
  constructor <;> intro h1 <;> linarith

theorem purity_heisenbergEvol (τ : B.FaithfulTracialState) (H : B.Alg) (hH : IsSelfAdjoint H)
    (t : ℝ) (ρ : B.Alg) :
    B.purity τ (B.heisenbergEvol H hH t ρ) = B.purity τ ρ := by
  unfold purity
  rw [← map_star, ← map_mul, B.tracial_heisenbergEvol τ]

@[simp]
theorem purity_flipAut (τ : B.FaithfulTracialState) (ρ : B.Alg) :
    B.purity τ (B.flipAut ρ) = B.purity τ ρ := by
  unfold purity
  rw [← map_star, ← map_mul, τ.flipAut_inv]

noncomputable def causalAsymmetry (τ : B.FaithfulTracialState) : ℝ :=
  B.purity τ (B.propagatorDensity τ) - 1

theorem isSelfAdjoint_propagatorDensity (τ : B.FaithfulTracialState) :
    IsSelfAdjoint (B.propagatorDensity τ) := by
  change star ((τ.toPosMap B.propagatorGram)⁻¹ • B.propagatorGram) =
    (τ.toPosMap B.propagatorGram)⁻¹ • B.propagatorGram
  have hpos := B.tracial_propagatorGram_nonneg τ
  have him : (τ.toPosMap B.propagatorGram).im = 0 := (Complex.le_def.mp hpos).2.symm
  have hstar_c : star (τ.toPosMap B.propagatorGram) = τ.toPosMap B.propagatorGram := by
    rw [Complex.star_def]
    exact Complex.ext rfl (by simp [him])
  rw [star_smul, star_inv₀, hstar_c, B.isSelfAdjoint_propagatorGram.star_eq]

theorem tracial_propagatorDensity (τ : B.FaithfulTracialState) :
    τ.toPosMap (B.propagatorDensity τ) = 1 := by
  simpa [propagatorState_apply] using B.propagatorState_one τ

theorem causalAsymmetry_nonneg (τ : B.FaithfulTracialState) :
    0 ≤ B.causalAsymmetry τ := by
  unfold causalAsymmetry
  linarith [B.one_le_purity τ (B.isSelfAdjoint_propagatorDensity τ)
    (B.tracial_propagatorDensity τ)]

theorem causalAsymmetry_eq_zero_iff_fwd_eq_zero (τ : B.FaithfulTracialState) :
    B.causalAsymmetry τ = 0 ↔ B.fwd = 0 := by
  unfold causalAsymmetry
  have hiff := B.purity_eq_one_iff τ (B.isSelfAdjoint_propagatorDensity τ)
    (B.tracial_propagatorDensity τ)
  constructor
  · intro h0
    have hrho : B.propagatorDensity τ = 1 := hiff.mp (by linarith)
    rw [← B.propagatorState_tracial_iff_fwd_eq_zero τ]
    intro x y
    rw [propagatorState_apply, propagatorState_apply, hrho, one_mul, one_mul, τ.tracial]
  · intro hf
    have hK : B.fwdPropagator 1 = 1 := B.fwdPropagator_eq_one_of_fwd_eq_zero hf 1
    have hG : B.propagatorGram = 1 := by rw [propagatorGram, hK, star_one, mul_one]
    have hrho : B.propagatorDensity τ = 1 := by
      rw [propagatorDensity, hG, τ.map_one, inv_one, one_smul]
    have hp1 : B.purity τ (B.propagatorDensity τ) = 1 := hiff.mpr hrho
    linarith

noncomputable def projectionEntropy (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) : ℝ :=
  binaryShannonEntropy (ω P).re

theorem projectionEntropy_heisenbergEvol_of_commute (ω : B.Alg →ₚ[ℂ] ℂ)
    {H P : B.Alg} (hH : IsSelfAdjoint H) (hcomm : Commute H P) (t : ℝ) :
    B.projectionEntropy ω (B.heisenbergEvol H hH t P) = B.projectionEntropy ω P := by
  unfold projectionEntropy
  rw [B.heisenbergEvol_eq_of_commute hH hcomm t]

end BoundedSystem
