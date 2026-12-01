module

public import BoundedSystem.Dynamics
public import BoundedSystem.Information
public import BoundedSystem.LiebRobinson
public import BoundedSystem.CausalGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module develops binary Shannon entropy, Hilbert–Schmidt purity, causal asymmetry, cumulative
horizon volume, and measurement purity decrease on a `BoundedSystem` `B`:

- Binary Shannon entropy `binaryShannonEntropy`, projection entropy, Hilbert–Schmidt distance
  `hsDistSq`, purity `purity τ ρ ≥ 1`, and causal asymmetry `causalAsymmetry τ`.
- Cumulative causal-horizon volume `B.horizonVolume τ k` increasing from `0` to `1`, exact `flipAut`
  balance between past and future slice entropies, and localized Heisenberg invariance.
- Arrow-of-time contrast (`τ B.causalTimeOp = 0` alongside `0 < B.causalAsymmetry τ`), modular
  invariance of `B.propagatorState τ`, and exact depth-2 values (`horizonVolume τ 1 = 1 / 2` and
  `projectionEntropy τ (B.pastLayerProj 0) = Real.log 2`).
- Pythagorean purity-drop identity under `B.pastPinch`, showing layer measurement never increases
  purity and strictly lowers purity on `B.symGen` and `B.fluxGen` whenever `B.fwd ≠ 0`.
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

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem tracial_proj_re_nonneg (τ : B.FaithfulTracialState) {P : B.Alg} (hP : IsProjection P) :
    0 ≤ (τ.toPosMap P).re := by
  have hmul : star P * P = P := by rw [hP.2.star_eq, hP.1]
  have hpos : (0 : ℂ) ≤ τ.toPosMap P := by
    simpa [hmul] using τ.toPosMap.monotone' (star_mul_self_nonneg P)
  exact (Complex.le_def.mp hpos).1

theorem tracial_proj_re_le_one (τ : B.FaithfulTracialState) {P : B.Alg} (hP : IsProjection P) :
    (τ.toPosMap P).re ≤ 1 := by
  have hc := B.tracial_proj_re_nonneg τ hP.complement
  rw [map_sub, τ.map_one, Complex.sub_re, Complex.one_re] at hc
  linarith

theorem tracial_proj_re_pos (τ : B.FaithfulTracialState) {P : B.Alg} (hP : IsProjection P)
    (hne : P ≠ 0) : 0 < (τ.toPosMap P).re := by
  have hnn := B.tracial_proj_re_nonneg τ hP
  refine lt_of_le_of_ne hnn ?_
  intro h0
  have hmul : star P * P = P := by rw [hP.2.star_eq, hP.1]
  have hpos : (0 : ℂ) ≤ τ.toPosMap P := by
    simpa [hmul] using τ.toPosMap.monotone' (star_mul_self_nonneg P)
  have him : (τ.toPosMap P).im = 0 := (Complex.le_def.mp hpos).2.symm
  have hzero : τ.toPosMap (star P * P) = 0 := by
    rw [hmul]
    exact Complex.ext h0.symm him
  exact hne (τ.faithful P hzero)

/-- Cumulative tracial volume of the first `k` past causal layers. -/
noncomputable def horizonVolume (τ : B.FaithfulTracialState) (k : ℕ) : ℝ :=
  (τ.toPosMap (B.pastRegionProj (Finset.range k))).re

@[simp]
theorem horizonVolume_zero (τ : B.FaithfulTracialState) : B.horizonVolume τ 0 = 0 := by
  simp [horizonVolume]

@[simp]
theorem horizonVolume_causalDepth (τ : B.FaithfulTracialState) :
    B.horizonVolume τ B.causalDepth = 1 := by
  rw [horizonVolume, B.pastRegionProj_range_causalDepth, τ.map_one, Complex.one_re]

theorem horizonVolume_succ (τ : B.FaithfulTracialState) (k : ℕ) :
    B.horizonVolume τ (k + 1) =
      B.horizonVolume τ k + (τ.toPosMap (B.pastLayerProj k)).re := by
  unfold horizonVolume
  rw [pastRegionProj, Finset.sum_range_succ, map_add, Complex.add_re, ← pastRegionProj]

theorem horizonVolume_mono (τ : B.FaithfulTracialState) : Monotone (B.horizonVolume τ) := by
  intro j k hle
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [B.horizonVolume_succ]
    linarith [B.tracial_proj_re_nonneg τ (B.isProjection_pastLayerProj m)]

/-- Whenever `B.fwd ≠ 0`, the first horizon slice carries strictly positive tracial volume. -/
theorem horizonVolume_one_pos (τ : B.FaithfulTracialState) (hf : B.fwd ≠ 0) :
    0 < B.horizonVolume τ 1 := by
  rw [B.horizonVolume_succ, B.horizonVolume_zero, zero_add]
  exact B.tracial_proj_re_pos τ (B.isProjection_pastLayerProj 0) (B.pastLayerProj_zero_ne_zero hf)

/-- Exact time-reversal symmetry of cumulative horizon volume. -/
theorem horizonVolume_eq_future (τ : B.FaithfulTracialState) (k : ℕ) :
    B.horizonVolume τ k = (τ.toPosMap (B.futureRegionProj (Finset.range k))).re := by
  unfold horizonVolume
  rw [B.tracial_pastRegionProj_eq_futureRegionProj τ]

theorem projectionEntropy_pastLayerProj_eq_future (τ : B.FaithfulTracialState) (k : ℕ) :
    B.projectionEntropy τ.toPosMap (B.pastLayerProj k) =
      B.projectionEntropy τ.toPosMap (B.futureLayerProj k) := by
  unfold projectionEntropy
  rw [B.tracial_pastLayerProj_eq_futureLayerProj τ k]

theorem projectionEntropy_pastRegionProj_eq_future (τ : B.FaithfulTracialState) (I : Finset ℕ) :
    B.projectionEntropy τ.toPosMap (B.pastRegionProj I) =
      B.projectionEntropy τ.toPosMap (B.futureRegionProj I) := by
  unfold projectionEntropy
  rw [B.tracial_pastRegionProj_eq_futureRegionProj τ I]

theorem projectionEntropy_pastRegionProj_nonneg (τ : B.FaithfulTracialState) (I : Finset ℕ) :
    0 ≤ B.projectionEntropy τ.toPosMap (B.pastRegionProj I) :=
  binaryShannonEntropy_nonneg
    (B.tracial_proj_re_nonneg τ (B.isProjection_pastRegionProj I))
    (B.tracial_proj_re_le_one τ (B.isProjection_pastRegionProj I))

theorem projectionEntropy_pastRegionProj_le_log_two (τ : B.FaithfulTracialState) (I : Finset ℕ) :
    B.projectionEntropy τ.toPosMap (B.pastRegionProj I) ≤ Real.log 2 :=
  binaryShannonEntropy_le_log_two
    (B.tracial_proj_re_nonneg τ (B.isProjection_pastRegionProj I))
    (B.tracial_proj_re_le_one τ (B.isProjection_pastRegionProj I))

/-- Any self-adjoint Hamiltonian localized in `B.pastLayerNet.region I` conserves the projection
entropy of `B.pastRegionProj I` in every state `ω`. -/
theorem projectionEntropy_pastRegionProj_heisenbergEvol_of_mem (ω : B.Alg →ₚ[ℂ] ℂ)
    {I : Finset ℕ} {H : B.Alg} (hH : IsSelfAdjoint H) (hHmem : H ∈ B.pastLayerNet.region I)
    (t : ℝ) :
    B.projectionEntropy ω (B.heisenbergEvol H hH t (B.pastRegionProj I)) =
      B.projectionEntropy ω (B.pastRegionProj I) :=
  B.projectionEntropy_heisenbergEvol_of_commute ω hH
    (B.commute_of_mem_localizedSubalgebra (B.isProjection_pastRegionProj I) hHmem).symm t

/-- Any self-adjoint Hamiltonian localized in `B.pastLayerNet.region I` conserves the
projection entropy of any disjoint region `J` in every state `ω`. -/
theorem projectionEntropy_heisenbergEvol_of_disjoint_pastLayerNet (ω : B.Alg →ₚ[ℂ] ℂ)
    {I J : Finset ℕ} (hdisj : Disjoint I J) {H : B.Alg} (hH : IsSelfAdjoint H)
    (hHmem : H ∈ B.pastLayerNet.region I) (t : ℝ) :
    B.projectionEntropy ω (B.heisenbergEvol H hH t (B.pastRegionProj J)) =
      B.projectionEntropy ω (B.pastRegionProj J) := by
  have hPJ : B.pastRegionProj J ∈ B.pastLayerNet.region J :=
    B.self_mem_localizedSubalgebra (B.isProjection_pastRegionProj J)
  unfold projectionEntropy
  rw [B.heisenbergEvol_eq_of_disjoint_pastLayerNet hdisj hH hHmem hPJ t]

/-- In any non-trivial bounded system (`B.fwd ≠ 0`), every `B.FaithfulTracialState` assigns zero
mean causal time (`τ T_causal = 0`) and balanced past/future horizon volume, while the causal
propagator state exhibits strictly positive causal asymmetry (`0 < B.causalAsymmetry τ`). -/
theorem arrow_of_time_asymmetry (τ : B.FaithfulTracialState) (hf : B.fwd ≠ 0) :
    τ.toPosMap B.causalTimeOp = 0 ∧ 0 < B.causalAsymmetry τ := by
  refine ⟨B.tracial_causalTimeOp τ, ?_⟩
  refine lt_of_le_of_ne (B.causalAsymmetry_nonneg τ) ?_
  intro h0
  exact hf ((B.causalAsymmetry_eq_zero_iff_fwd_eq_zero τ).mp h0.symm)

/-- Modular invariance `ω_prop (σ_τ x) = ω_prop x` of the propagator state. -/
theorem propagatorState_modularAutomorphism_inv (τ : B.FaithfulTracialState) (x : B.Alg) :
    B.propagatorState τ (B.modularAutomorphism τ x) = B.propagatorState τ x := by
  have h := B.propagatorState_kms τ x 1
  rw [mul_one, one_mul] at h
  exact h.symm

/-- Non-triviality of modular flow is equivalent to strictly positive causal asymmetry. -/
theorem modularAutomorphism_ne_refl_iff_causalAsymmetry_pos (τ : B.FaithfulTracialState) :
    B.modularAutomorphism τ ≠ AlgEquiv.refl ↔ 0 < B.causalAsymmetry τ := by
  rw [ne_eq, B.modularAutomorphism_eq_refl_iff_fwd_eq_zero τ]
  constructor
  · intro hf
    exact (B.arrow_of_time_asymmetry τ hf).2
  · intro hpos hf
    have h0 := (B.causalAsymmetry_eq_zero_iff_fwd_eq_zero τ).mpr hf
    linarith

/-- On any modular-fixed observable (`σ_τ x = x`), the propagator state is tracial. -/
theorem propagatorState_mul_comm_of_modular_fixed (τ : B.FaithfulTracialState) {x : B.Alg}
    (hfix : B.modularAutomorphism τ x = x) (y : B.Alg) :
    B.propagatorState τ (x * y) = B.propagatorState τ (y * x) := by
  rw [B.propagatorState_kms τ x y, hfix]

/-- Whenever `B.fwd ^ 2 = 0` and `B.fwd ≠ 0`, the causal depth is exactly `2`. -/
theorem causalDepth_eq_two_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) (hf : B.fwd ≠ 0) :
    B.causalDepth = 2 := by
  apply le_antisymm
  · exact @Nat.find_min' (fun d ↦ B.fwd ^ d = 0) (Classical.decPred _) B.isNilpotent_fwd 2 h2
  · by_contra hlt
    have hle : B.causalDepth ≤ 1 := by omega
    have h1 : B.fwd ^ 1 = 0 := B.fwd_pow_eq_zero_of_causalDepth_le hle
    rw [pow_one] at h1
    exact hf h1

/-- At depth 2 (`B.fwd ^ 2 = 0`, `B.fwd ≠ 0`), `B.pastLayerProj 0 = B.targetProj 1`. -/
theorem pastLayerProj_zero_eq_targetProj_one_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0)
    (hf : B.fwd ≠ 0) : B.pastLayerProj 0 = B.targetProj 1 := by
  have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hcar := B.bwd_mul_fwd_add_fwd_mul_bwd_of_fwd_sq_eq_zero h2
  have hsum : B.sourceProj 1 + B.targetProj 1 = 1 := by
    rw [sourceProj, targetProj, pow_one, pow_one, ← smul_add, hcar, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one, one_smul]
  rw [pastLayerProj, B.sourceProj_zero]
  exact eq_sub_of_add_eq' hsum |>.symm

/-- At depth 2 (`B.fwd ^ 2 = 0`), `B.pastLayerProj 1 = B.sourceProj 1`. -/
theorem pastLayerProj_one_eq_sourceProj_one_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) :
    B.pastLayerProj 1 = B.sourceProj 1 := by
  have h2s : B.sourceProj (1 + 1) = 0 := by
    change B.sourceProj 2 = 0
    rw [sourceProj, h2, mul_zero, smul_zero]
  rw [pastLayerProj, h2s, sub_zero]

/-- At depth 2 (`B.fwd ^ 2 = 0`, `B.fwd ≠ 0`), every `B.FaithfulTracialState` assigns weight `1/2`
to `B.pastLayerProj 0`. -/
theorem tracial_pastLayerProj_zero_of_fwd_sq_eq_zero (τ : B.FaithfulTracialState)
    (h2 : B.fwd ^ 2 = 0) (hf : B.fwd ≠ 0) :
    τ.toPosMap (B.pastLayerProj 0) = (2 : ℂ)⁻¹ := by
  have hd : B.causalDepth = 2 := B.causalDepth_eq_two_of_fwd_sq_eq_zero h2 hf
  have hsum : B.pastLayerProj 0 + B.pastLayerProj 1 = 1 := by
    have h := B.sum_pastLayerProj
    rw [hd, Finset.sum_range_succ, Finset.sum_range_one] at h
    exact h
  have hflip : B.flipAut (B.pastLayerProj 0) = B.pastLayerProj 1 := by
    rw [B.pastLayerProj_zero_eq_targetProj_one_of_fwd_sq_eq_zero h2 hf,
      B.pastLayerProj_one_eq_sourceProj_one_of_fwd_sq_eq_zero h2, B.flipAut_targetProj]
  have heq : τ.toPosMap (B.pastLayerProj 0) = τ.toPosMap (B.pastLayerProj 1) := by
    rw [← hflip, τ.flipAut_inv]
  have htr : τ.toPosMap (B.pastLayerProj 0) + τ.toPosMap (B.pastLayerProj 1) = 1 := by
    rw [← map_add, hsum, τ.map_one]
  rw [← heq, ← two_mul] at htr
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hmul := congrArg (fun z : ℂ ↦ (2 : ℂ)⁻¹ * z) htr
  rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul, mul_one] at hmul
  exact hmul

/-- At depth 2, `B.horizonVolume τ 1 = 1 / 2`. -/
theorem horizonVolume_one_of_fwd_sq_eq_zero (τ : B.FaithfulTracialState) (h2 : B.fwd ^ 2 = 0)
    (hf : B.fwd ≠ 0) : B.horizonVolume τ 1 = 1 / 2 := by
  rw [B.horizonVolume_succ, B.horizonVolume_zero, zero_add,
    B.tracial_pastLayerProj_zero_of_fwd_sq_eq_zero τ h2 hf]
  norm_num

/-- At depth 2, `B.projectionEntropy τ (B.pastLayerProj 0) = Real.log 2`. -/
theorem projectionEntropy_pastLayerProj_zero_of_fwd_sq_eq_zero (τ : B.FaithfulTracialState)
    (h2 : B.fwd ^ 2 = 0) (hf : B.fwd ≠ 0) :
    B.projectionEntropy τ.toPosMap (B.pastLayerProj 0) = Real.log 2 := by
  unfold projectionEntropy
  rw [B.tracial_pastLayerProj_zero_of_fwd_sq_eq_zero τ h2 hf]
  have hre : ((2 : ℂ)⁻¹).re = (1 / 2 : ℝ) := by norm_num
  rw [hre, binaryShannonEntropy_half]

end BoundedSystem

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Pythagorean purity-drop identity under layer pinching
`purity τ (E(ρ)) + hsDistSq τ ρ (E(ρ)) = purity τ ρ`. -/
theorem purity_pastPinch_add_hsDistSq (τ : B.FaithfulTracialState) {ρ : B.Alg}
    (hρ : IsSelfAdjoint ρ) :
    B.purity τ (B.pastPinch ρ) + B.hsDistSq τ ρ (B.pastPinch ρ) = B.purity τ ρ := by
  have hEρ : IsSelfAdjoint (B.pastPinch ρ) := B.isSelfAdjoint_pastPinch hρ
  have hcross1 : τ.toPosMap (ρ * B.pastPinch ρ) = τ.toPosMap (B.pastPinch ρ * B.pastPinch ρ) := by
    have h2 := B.tracial_star_mul_pastPinch τ ρ (B.pastPinch ρ)
    rw [hρ.star_eq, hEρ.star_eq, B.pastPinch_idem] at h2
    exact h2
  have hcross2 : τ.toPosMap (B.pastPinch ρ * ρ) = τ.toPosMap (B.pastPinch ρ * B.pastPinch ρ) := by
    rw [τ.tracial, hcross1]
  have hdiff : τ.toPosMap (star (ρ - B.pastPinch ρ) * (ρ - B.pastPinch ρ)) =
      τ.toPosMap (ρ * ρ) - τ.toPosMap (B.pastPinch ρ * B.pastPinch ρ) := by
    rw [star_sub, hρ.star_eq, hEρ.star_eq, sub_mul, mul_sub, mul_sub,
      map_sub, map_sub, map_sub, hcross1, hcross2]
    ring
  unfold purity hsDistSq
  rw [hdiff, hρ.star_eq, hEρ.star_eq, Complex.sub_re]
  ring

/-- Projective causal-layer measurement never increases Hilbert–Schmidt purity. -/
theorem purity_pastPinch_le (τ : B.FaithfulTracialState) {ρ : B.Alg} (hρ : IsSelfAdjoint ρ) :
    B.purity τ (B.pastPinch ρ) ≤ B.purity τ ρ := by
  linarith [B.purity_pastPinch_add_hsDistSq τ hρ, B.hsDistSq_nonneg τ ρ (B.pastPinch ρ)]

/-- Purity is preserved by `B.pastPinch` if and only if `ρ` is already layer-diagonal. -/
theorem purity_pastPinch_eq_iff (τ : B.FaithfulTracialState) {ρ : B.Alg} (hρ : IsSelfAdjoint ρ) :
    B.purity τ (B.pastPinch ρ) = B.purity τ ρ ↔ B.pastPinch ρ = ρ := by
  constructor
  · intro heq
    have h0 : B.hsDistSq τ ρ (B.pastPinch ρ) = 0 := by
      linarith [B.purity_pastPinch_add_hsDistSq τ hρ]
    exact ((B.hsDistSq_eq_zero_iff τ ρ (B.pastPinch ρ)).mp h0).symm
  · intro heq
    rw [heq]

/-- Whenever `B.fwd ≠ 0`, measuring past causal layers strictly lowers the purity of `B.symGen` from
`B.purity τ B.symGen > 0` down to `0`. -/
theorem purity_pastPinch_symGen_lt (τ : B.FaithfulTracialState) (hf : B.fwd ≠ 0) :
    B.purity τ (B.pastPinch B.symGen) < B.purity τ B.symGen := by
  refine lt_of_le_of_ne (B.purity_pastPinch_le τ B.isSelfAdjoint_symGen) ?_
  intro heq
  have hfix := (B.purity_pastPinch_eq_iff τ B.isSelfAdjoint_symGen).mp heq
  rw [B.pastPinch_symGen] at hfix
  have hcomm : Commute B.symGen B.fluxGen := by
    rw [← hfix]
    exact Commute.zero_left _
  exact hf (B.commute_symGen_fluxGen_iff_fwd_eq_zero.mp hcomm)

/-- Whenever `B.fwd ≠ 0`, measuring past causal layers strictly lowers the purity of `B.fluxGen`
from `B.purity τ B.fluxGen > 0` down to `0`. -/
theorem purity_pastPinch_fluxGen_lt (τ : B.FaithfulTracialState) (hf : B.fwd ≠ 0) :
    B.purity τ (B.pastPinch B.fluxGen) < B.purity τ B.fluxGen := by
  refine lt_of_le_of_ne (B.purity_pastPinch_le τ B.isSelfAdjoint_fluxGen) ?_
  intro heq
  have hfix := (B.purity_pastPinch_eq_iff τ B.isSelfAdjoint_fluxGen).mp heq
  rw [B.pastPinch_fluxGen] at hfix
  have hcomm : Commute B.symGen B.fluxGen := by
    rw [← hfix]
    exact Commute.zero_right _
  exact hf (B.commute_symGen_fluxGen_iff_fwd_eq_zero.mp hcomm)

end BoundedSystem
