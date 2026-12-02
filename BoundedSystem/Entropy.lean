module

public import BoundedSystem.Dynamics
public import BoundedSystem.Information
public import BoundedSystem.CausalCutoff
public import BoundedSystem.CausalGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module develops binary Shannon entropy, Hilbert–Schmidt purity, causal asymmetry, cumulative
horizon volume, and measurement purity decrease on a `BoundedSystem` `B`:

- Binary Shannon entropy `binaryShannonEntropy`, projection entropy `B.projectionEntropy`,
  Hilbert–Schmidt distance `B.hsDistSq`, purity `B.purity ρ ≥ 1`, and `B.causalAsymmetry`.
- Cumulative causal-horizon volume `B.horizonVolume k` increasing from `0` to `1`, maximum layer
  mesh `B.maxLayerWeight ≥ (B.causalDepth : ℝ)⁻¹`, discrete horizon cut `B.horizonCut x` with
  `|B.horizonVolume (B.horizonCut x) - x| ≤ B.maxLayerWeight` on `[0, 1]`, `flipAut` balance between
  past and future slice entropies, and localized Heisenberg invariance.
- Arrow-of-time contrast (`B.tracial B.causalTimeOp = 0` alongside
  `0 < B.causalAsymmetry ↔ ∃ x y : B.Alg, ¬ Commute x y`), modular invariance of
  `B.propagatorState`, `flipAut`-complementary half-trace and `Real.log 2` entropy laws, and
  concrete depth-2 evaluations on `chainModel 2`.
- Pythagorean purity-drop identity under `B.pastPinch`, showing layer measurement never increases
  purity and strictly lowers purity on `B.symGen` and `B.fluxGen` if and only if `B.Alg` is
  non-commutative.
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

noncomputable def purity (ρ : B.Alg) : ℝ :=
  (B.tracial (star ρ * ρ)).re

noncomputable def hsDistSq (ρ₁ ρ₂ : B.Alg) : ℝ :=
  (B.tracial (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).re

theorem hsDistSq_nonneg (ρ₁ ρ₂ : B.Alg) :
    0 ≤ B.hsDistSq ρ₁ ρ₂ := by
  have h := B.tracial.monotone' (star_mul_self_nonneg (ρ₁ - ρ₂))
  simpa [hsDistSq] using (Complex.le_def.mp h).1

theorem hsDistSq_eq_zero_iff (ρ₁ ρ₂ : B.Alg) :
    B.hsDistSq ρ₁ ρ₂ = 0 ↔ ρ₁ = ρ₂ := by
  constructor
  · intro h0
    have hpos : (0 : ℂ) ≤ B.tracial (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂)) := by
      have h := B.tracial.monotone' (star_mul_self_nonneg (ρ₁ - ρ₂))
      simpa using h
    have him : (B.tracial (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).im = 0 :=
      (Complex.le_def.mp hpos).2.symm
    have hsub : ρ₁ - ρ₂ = 0 := B.tracial_faithful (ρ₁ - ρ₂) (Complex.ext h0 him)
    exact sub_eq_zero.mp hsub
  · rintro rfl
    simp [hsDistSq]

theorem purity_sub_one_eq_hsDistSq {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (htr : B.tracial ρ = 1) :
    B.purity ρ - 1 = B.hsDistSq ρ 1 := by
  unfold purity hsDistSq
  have hexp : star (ρ - 1) * (ρ - 1) = star ρ * ρ - (2 : ℂ) • ρ + 1 := by
    rw [star_sub, star_one, hsa.star_eq]
    have h2 : (2 : ℂ) • ρ = ρ + ρ := two_smul ℂ ρ
    rw [h2]
    noncomm_ring
  rw [hexp, map_add, map_sub, map_smul, htr, B.tracial_one]
  simp
  ring

theorem one_le_purity {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (htr : B.tracial ρ = 1) :
    1 ≤ B.purity ρ := by
  have h := B.purity_sub_one_eq_hsDistSq hsa htr
  linarith [B.hsDistSq_nonneg ρ 1]

theorem purity_eq_one_iff {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (htr : B.tracial ρ = 1) :
    B.purity ρ = 1 ↔ ρ = 1 := by
  have h := B.purity_sub_one_eq_hsDistSq hsa htr
  rw [← B.hsDistSq_eq_zero_iff ρ 1]
  constructor <;> intro h1 <;> linarith

theorem purity_heisenbergEvol (H : B.Alg) (hH : IsSelfAdjoint H)
    (t : ℝ) (ρ : B.Alg) :
    B.purity (B.heisenbergEvol H hH t ρ) = B.purity ρ := by
  unfold purity
  rw [← map_star, ← map_mul, B.tracial_heisenbergEvol]

@[simp]
theorem purity_flipAut (ρ : B.Alg) :
    B.purity (B.flipAut ρ) = B.purity ρ := by
  unfold purity
  rw [← map_star, ← map_mul, B.tracial_flipAut]

noncomputable def causalAsymmetry : ℝ :=
  B.purity (B.propagatorDensity) - 1

theorem isSelfAdjoint_propagatorDensity :
    IsSelfAdjoint (B.propagatorDensity) := by
  change star ((B.tracial B.propagatorGram)⁻¹ • B.propagatorGram) =
    (B.tracial B.propagatorGram)⁻¹ • B.propagatorGram
  have hpos := B.tracial_propagatorGram_nonneg
  have him : (B.tracial B.propagatorGram).im = 0 := (Complex.le_def.mp hpos).2.symm
  have hstar_c : star (B.tracial B.propagatorGram) = B.tracial B.propagatorGram := by
    rw [Complex.star_def]
    exact Complex.ext rfl (by simp [him])
  rw [star_smul, star_inv₀, hstar_c, B.isSelfAdjoint_propagatorGram.star_eq]

theorem tracial_propagatorDensity :
    B.tracial (B.propagatorDensity) = 1 := by
  simpa [propagatorState_apply] using B.propagatorState_one

theorem causalAsymmetry_nonneg :
    0 ≤ B.causalAsymmetry := by
  unfold causalAsymmetry
  linarith [B.one_le_purity (B.isSelfAdjoint_propagatorDensity)
    (B.tracial_propagatorDensity)]

theorem causalAsymmetry_eq_zero_iff_fwd_eq_zero :
    B.causalAsymmetry = 0 ↔ B.fwd = 0 := by
  unfold causalAsymmetry
  have hiff := B.purity_eq_one_iff (B.isSelfAdjoint_propagatorDensity)
    (B.tracial_propagatorDensity)
  constructor
  · intro h0
    have hrho : B.propagatorDensity = 1 := hiff.mp (by linarith)
    rw [← B.propagatorState_tracial_iff_fwd_eq_zero]
    intro x y
    rw [propagatorState_apply, propagatorState_apply, hrho, one_mul, one_mul, B.tracial_mul_comm]
  · intro hf
    have hK : B.fwdPropagator 1 = 1 :=
      B.fwdPropagator_eq_one_iff.mpr (B.commute_all_iff_fwd_eq_zero.mpr hf) 1
    have hG : B.propagatorGram = 1 := by rw [propagatorGram, hK, star_one, mul_one]
    have hrho : B.propagatorDensity = 1 := by
      rw [propagatorDensity, hG, B.tracial_one, inv_one, one_smul]
    have hp1 : B.purity (B.propagatorDensity) = 1 := hiff.mpr hrho
    linarith

noncomputable def projectionEntropy (P : B.Alg) : ℝ :=
  binaryShannonEntropy (B.tracial P).re

theorem projectionEntropy_heisenbergEvol_of_commute
    {H P : B.Alg} (hH : IsSelfAdjoint H) (hcomm : Commute H P) (t : ℝ) :
    B.projectionEntropy (B.heisenbergEvol H hH t P) = B.projectionEntropy P := by
  unfold projectionEntropy
  rw [B.heisenbergEvol_eq_of_commute hH hcomm t]

end BoundedSystem

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem tracial_proj_re_nonneg {P : B.Alg} (hP : IsProjection P) :
    0 ≤ (B.tracial P).re := by
  have hmul : star P * P = P := by rw [hP.2.star_eq, hP.1]
  have hpos : (0 : ℂ) ≤ B.tracial P := by
    simpa [hmul] using B.tracial.monotone' (star_mul_self_nonneg P)
  exact (Complex.le_def.mp hpos).1

theorem tracial_proj_re_le_one {P : B.Alg} (hP : IsProjection P) :
    (B.tracial P).re ≤ 1 := by
  have hc := B.tracial_proj_re_nonneg hP.complement
  rw [map_sub, B.tracial_one, Complex.sub_re, Complex.one_re] at hc
  linarith

theorem tracial_proj_re_pos {P : B.Alg} (hP : IsProjection P)
    (hne : P ≠ 0) : 0 < (B.tracial P).re := by
  have hnn := B.tracial_proj_re_nonneg hP
  refine lt_of_le_of_ne hnn ?_
  intro h0
  have hmul : star P * P = P := by rw [hP.2.star_eq, hP.1]
  have hpos : (0 : ℂ) ≤ B.tracial P := by
    simpa [hmul] using B.tracial.monotone' (star_mul_self_nonneg P)
  have him : (B.tracial P).im = 0 := (Complex.le_def.mp hpos).2.symm
  have hzero : B.tracial (star P * P) = 0 := by
    rw [hmul]
    exact Complex.ext h0.symm him
  exact hne (B.tracial_faithful P hzero)

/-- Cumulative tracial volume of the first `k` past causal layers. -/
noncomputable def horizonVolume (k : ℕ) : ℝ :=
  (B.tracial (B.pastRegionProj (Finset.range k))).re

@[simp]
theorem horizonVolume_zero : B.horizonVolume 0 = 0 := by
  simp [horizonVolume]

@[simp]
theorem horizonVolume_causalDepth :
    B.horizonVolume B.causalDepth = 1 := by
  rw [horizonVolume, B.pastRegionProj_range_causalDepth, B.tracial_one, Complex.one_re]

theorem horizonVolume_succ (k : ℕ) :
    B.horizonVolume (k + 1) =
      B.horizonVolume k + (B.tracial (B.pastLayerProj k)).re := by
  unfold horizonVolume
  rw [pastRegionProj, Finset.sum_range_succ, map_add, Complex.add_re, ← pastRegionProj]

theorem horizonVolume_mono : Monotone (B.horizonVolume) := by
  intro j k hle
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [B.horizonVolume_succ]
    linarith [B.tracial_proj_re_nonneg (B.isProjection_pastLayerProj m)]

/-- The first horizon slice carries strictly positive tracial volume. -/
theorem horizonVolume_one_pos :
    0 < B.horizonVolume 1 := by
  rw [B.horizonVolume_succ, B.horizonVolume_zero, zero_add]
  exact B.tracial_proj_re_pos (B.isProjection_pastLayerProj 0) B.pastLayerProj_zero_ne_zero

/-- Time-reversal symmetry of cumulative horizon volume. -/
theorem horizonVolume_eq_future (k : ℕ) :
    B.horizonVolume k = (B.tracial (B.futureRegionProj (Finset.range k))).re := by
  unfold horizonVolume
  rw [B.tracial_pastRegionProj_eq_futureRegionProj]

/-- Largest single-layer tracial weight among the active past causal layers of `B`. -/
noncomputable def maxLayerWeight : ℝ :=
  (Finset.range B.causalDepth).sup' ⟨0, Finset.mem_range.mpr B.one_le_causalDepth⟩
    fun k ↦ (B.tracial (B.pastLayerProj k)).re

theorem tracial_pastLayerProj_re_le_maxLayerWeight (k : ℕ) :
    (B.tracial (B.pastLayerProj k)).re ≤ B.maxLayerWeight := by
  by_cases hk : k < B.causalDepth
  · exact Finset.le_sup' (fun j ↦ (B.tracial (B.pastLayerProj j)).re) (Finset.mem_range.mpr hk)
  · have h0 : B.pastLayerProj k = 0 := B.pastLayerProj_eq_zero_of_causalDepth_le (by omega)
    rw [h0, map_zero, Complex.zero_re]
    exact (B.tracial_proj_re_nonneg (B.isProjection_pastLayerProj 0)).trans
      (Finset.le_sup' (fun j ↦ (B.tracial (B.pastLayerProj j)).re)
        (Finset.mem_range.mpr B.one_le_causalDepth))

theorem maxLayerWeight_pos : 0 < B.maxLayerWeight :=
  (B.tracial_proj_re_pos (B.isProjection_pastLayerProj 0) B.pastLayerProj_zero_ne_zero).trans_le
    (B.tracial_pastLayerProj_re_le_maxLayerWeight 0)

theorem maxLayerWeight_le_one : B.maxLayerWeight ≤ 1 :=
  Finset.sup'_le _ _ fun k _ ↦ B.tracial_proj_re_le_one (B.isProjection_pastLayerProj k)

/-- The maximum layer weight is bounded below by the reciprocal causal depth `(B.causalDepth)⁻¹`. -/
theorem inv_causalDepth_le_maxLayerWeight :
    ((B.causalDepth : ℝ)⁻¹) ≤ B.maxLayerWeight := by
  have hsum : ∀ n : ℕ,
      B.horizonVolume n = ∑ k ∈ Finset.range n, (B.tracial (B.pastLayerProj k)).re := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [B.horizonVolume_succ, Finset.sum_range_succ, ih]
  have h1 : (1 : ℝ) ≤ (B.causalDepth : ℝ) * B.maxLayerWeight := by
    calc
      (1 : ℝ) = B.horizonVolume B.causalDepth := B.horizonVolume_causalDepth.symm
      _ = ∑ k ∈ Finset.range B.causalDepth, (B.tracial (B.pastLayerProj k)).re :=
          hsum B.causalDepth
      _ ≤ ∑ _k ∈ Finset.range B.causalDepth, B.maxLayerWeight :=
          Finset.sum_le_sum fun k _ ↦ B.tracial_pastLayerProj_re_le_maxLayerWeight k
      _ = (B.causalDepth : ℝ) * B.maxLayerWeight := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hd : (0 : ℝ) < (B.causalDepth : ℝ) := Nat.cast_pos.mpr B.one_le_causalDepth
  have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hd.le)
  rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul] at hmul

theorem horizonVolume_succ_sub_le (k : ℕ) :
    B.horizonVolume (k + 1) - B.horizonVolume k ≤ B.maxLayerWeight := by
  rw [B.horizonVolume_succ, add_sub_cancel_left]
  exact B.tracial_pastLayerProj_re_le_maxLayerWeight k

/-- Smallest causal step `k` whose cumulative horizon volume reaches `min x 1`. -/
noncomputable def horizonCut (x : ℝ) : ℕ :=
  @Nat.find (fun k ↦ min x 1 ≤ B.horizonVolume k) (Classical.decPred _)
    ⟨B.causalDepth, by rw [B.horizonVolume_causalDepth]; exact min_le_right x 1⟩

theorem horizonCut_le_causalDepth (x : ℝ) :
    B.horizonCut x ≤ B.causalDepth :=
  @Nat.find_min' (fun k ↦ min x 1 ≤ B.horizonVolume k) (Classical.decPred _)
    ⟨B.causalDepth, by rw [B.horizonVolume_causalDepth]; exact min_le_right x 1⟩
    B.causalDepth (by rw [B.horizonVolume_causalDepth]; exact min_le_right x 1)

theorem le_horizonVolume_horizonCut {x : ℝ} (hx1 : x ≤ 1) :
    x ≤ B.horizonVolume (B.horizonCut x) := by
  have h := @Nat.find_spec (fun k ↦ min x 1 ≤ B.horizonVolume k) (Classical.decPred _)
    ⟨B.causalDepth, by rw [B.horizonVolume_causalDepth]; exact min_le_right x 1⟩
  simpa [horizonCut, min_eq_left hx1] using h

theorem horizonVolume_horizonCut_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    B.horizonVolume (B.horizonCut x) - x ≤ B.maxLayerWeight := by
  cases hk : B.horizonCut x with
  | zero =>
    rw [B.horizonVolume_zero]
    linarith [B.maxLayerWeight_pos]
  | succ k =>
    have hlt : k < B.horizonCut x := by rw [hk]; exact Nat.lt_succ_self k
    have hnot : ¬ (min x 1 ≤ B.horizonVolume k) :=
      @Nat.find_min (fun j ↦ min x 1 ≤ B.horizonVolume j) (Classical.decPred _) _ k hlt
    rw [min_eq_left hx1, not_le] at hnot
    linarith [B.horizonVolume_succ_sub_le k]

/-- Discrete intermediate-value bound showing `B.horizonVolume (B.horizonCut x)` approximates every
target volume `x ∈ [0, 1]` within `B.maxLayerWeight`. -/
theorem abs_horizonVolume_horizonCut_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |B.horizonVolume (B.horizonCut x) - x| ≤ B.maxLayerWeight := by
  rw [abs_of_nonneg (sub_nonneg.mpr (B.le_horizonVolume_horizonCut hx1))]
  exact B.horizonVolume_horizonCut_sub_le hx0 hx1

theorem projectionEntropy_pastLayerProj_eq_future (k : ℕ) :
    B.projectionEntropy (B.pastLayerProj k) =
      B.projectionEntropy (B.futureLayerProj k) := by
  unfold projectionEntropy
  rw [B.tracial_pastLayerProj_eq_futureLayerProj k]

theorem projectionEntropy_pastRegionProj_eq_future (I : Finset ℕ) :
    B.projectionEntropy (B.pastRegionProj I) =
      B.projectionEntropy (B.futureRegionProj I) := by
  unfold projectionEntropy
  rw [B.tracial_pastRegionProj_eq_futureRegionProj I]

theorem projectionEntropy_pastRegionProj_nonneg (I : Finset ℕ) :
    0 ≤ B.projectionEntropy (B.pastRegionProj I) :=
  binaryShannonEntropy_nonneg
    (B.tracial_proj_re_nonneg (B.isProjection_pastRegionProj I))
    (B.tracial_proj_re_le_one (B.isProjection_pastRegionProj I))

theorem projectionEntropy_pastRegionProj_le_log_two (I : Finset ℕ) :
    B.projectionEntropy (B.pastRegionProj I) ≤ Real.log 2 :=
  binaryShannonEntropy_le_log_two
    (B.tracial_proj_re_nonneg (B.isProjection_pastRegionProj I))
    (B.tracial_proj_re_le_one (B.isProjection_pastRegionProj I))

/-- Any self-adjoint Hamiltonian localized in `B.pastLayerNet.region I` conserves the projection
entropy of `B.pastRegionProj I` in every state `ω`. -/
theorem projectionEntropy_pastRegionProj_heisenbergEvol_of_mem
    {I : Finset ℕ} {H : B.Alg} (hH : IsSelfAdjoint H) (hHmem : H ∈ B.pastLayerNet.region I)
    (t : ℝ) :
    B.projectionEntropy (B.heisenbergEvol H hH t (B.pastRegionProj I)) =
      B.projectionEntropy (B.pastRegionProj I) :=
  B.projectionEntropy_heisenbergEvol_of_commute hH
    (B.commute_of_mem_localizedSubalgebra (B.isProjection_pastRegionProj I) hHmem).symm t

/-- Any self-adjoint Hamiltonian localized in `B.pastLayerNet.region I` conserves the
projection entropy of any disjoint region `J` in every state `ω`. -/
theorem projectionEntropy_heisenbergEvol_of_disjoint_pastLayerNet
    {I J : Finset ℕ} (hdisj : Disjoint I J) {H : B.Alg} (hH : IsSelfAdjoint H)
    (hHmem : H ∈ B.pastLayerNet.region I) (t : ℝ) :
    B.projectionEntropy (B.heisenbergEvol H hH t (B.pastRegionProj J)) =
      B.projectionEntropy (B.pastRegionProj J) := by
  have hPJ : B.pastRegionProj J ∈ B.pastLayerNet.region J :=
    B.self_mem_localizedSubalgebra (B.isProjection_pastRegionProj J)
  unfold projectionEntropy
  rw [B.heisenbergEvol_eq_of_disjoint_pastLayerNet hdisj hH hHmem hPJ t]

/-- The causal propagator state exhibits strictly positive causal asymmetry if and only if `B.Alg`
is non-commutative. -/
theorem arrow_of_time_asymmetry_iff :
    0 < B.causalAsymmetry ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  rw [B.exists_not_commute_iff_fwd_ne_zero]
  constructor
  · intro hpos hf
    have h0 := B.causalAsymmetry_eq_zero_iff_fwd_eq_zero.mpr hf
    linarith
  · intro hf
    refine lt_of_le_of_ne B.causalAsymmetry_nonneg ?_
    intro h0
    exact hf (B.causalAsymmetry_eq_zero_iff_fwd_eq_zero.mp h0.symm)

/-- Modular invariance `ω_prop (σ_τ x) = ω_prop x` of the propagator state. -/
theorem propagatorState_modularAutomorphism_inv (x : B.Alg) :
    B.propagatorState (B.modularAutomorphism x) = B.propagatorState x := by
  have h := B.propagatorState_kms x 1
  rw [mul_one, one_mul] at h
  exact h.symm

/-- Non-triviality of modular flow is equivalent to strictly positive causal asymmetry. -/
theorem modularAutomorphism_ne_refl_iff_causalAsymmetry_pos :
    B.modularAutomorphism ≠ AlgEquiv.refl ↔ 0 < B.causalAsymmetry := by
  rw [ne_eq, B.modularAutomorphism_eq_refl_iff_fwd_eq_zero, ← ne_eq,
    ← B.exists_not_commute_iff_fwd_ne_zero, B.arrow_of_time_asymmetry_iff]

/-- On any modular-fixed observable (`σ_τ x = x`), the propagator state is tracial. -/
theorem propagatorState_mul_comm_of_modular_fixed {x : B.Alg}
    (hfix : B.modularAutomorphism x = x) (y : B.Alg) :
    B.propagatorState (x * y) = B.propagatorState (y * x) := by
  rw [B.propagatorState_kms x y, hfix]

/-- `B.causalDepth = 2` holds if and only if `B.Alg` is non-commutative and satisfies Wagner's
quadratic commutator identity. -/
theorem causalDepth_eq_two_iff :
    B.causalDepth = 2 ↔
      (∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z) ∧ ∃ x y : B.Alg, ¬ Commute x y := by
  rw [B.commute_sq_commutator_iff_fwd_sq_eq_zero, B.exists_not_commute_iff_fwd_ne_zero]
  constructor
  · intro hd
    refine ⟨?_, ?_⟩
    · have h := B.fwd_pow_causalDepth
      rwa [hd] at h
    · have h1 := B.fwd_pow_ne_zero_of_lt_causalDepth (k := 1) (by omega)
      rwa [pow_one] at h1
  · rintro ⟨h2, hf⟩
    apply le_antisymm
    · exact @Nat.find_min' (fun d ↦ B.fwd ^ d = 0) (Classical.decPred _) B.isNilpotent_fwd 2 h2
    · by_contra hlt
      have hle : B.causalDepth ≤ 1 := by omega
      have h1 : B.fwd ^ 1 = 0 := B.fwd_pow_eq_zero_of_causalDepth_le hle
      rw [pow_one] at h1
      exact hf h1

/-- `B.pastLayerProj 0 = B.targetProj 1` holds if and only if `B.Alg` is non-commutative and
satisfies Wagner's quadratic commutator identity. -/
theorem pastLayerProj_zero_eq_targetProj_one_iff :
    B.pastLayerProj 0 = B.targetProj 1 ↔
      (∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z) ∧ ∃ x y : B.Alg, ¬ Commute x y := by
  rw [B.commute_sq_commutator_iff_fwd_sq_eq_zero, B.exists_not_commute_iff_fwd_ne_zero]
  constructor
  · intro heq
    have hf : B.fwd ≠ 0 := by
      intro hf0
      have ht0 : B.targetProj 1 = 0 := by simp [targetProj, hf0]
      rw [ht0] at heq
      exact B.pastLayerProj_zero_ne_zero heq
    have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
    have hsum : B.sourceProj 1 + B.targetProj 1 = 1 := by
      rw [pastLayerProj, B.sourceProj_zero] at heq
      rw [← heq]
      abel
    have hcar : B.bwd * B.fwd + B.fwd * B.bwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
      have h := congrArg (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • ·) hsum
      simp only [sourceProj, targetProj, pow_one, ← smul_add, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one, one_smul] at h
      exact h
    exact ⟨B.bwd_mul_fwd_add_fwd_mul_bwd_iff_fwd_sq_eq_zero.mp hcar, hf⟩
  · rintro ⟨h2, hf⟩
    have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
    have hcar := B.bwd_mul_fwd_add_fwd_mul_bwd_iff_fwd_sq_eq_zero.mpr h2
    have hsum : B.sourceProj 1 + B.targetProj 1 = 1 := by
      rw [sourceProj, targetProj, pow_one, pow_one, ← smul_add, hcar, smul_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one, one_smul]
    rw [pastLayerProj, B.sourceProj_zero]
    exact eq_sub_of_add_eq' hsum |>.symm

/-- `B.pastLayerProj 1 = B.sourceProj 1` holds if and only if `B.Alg` satisfies Wagner's quadratic
commutator identity. -/
theorem pastLayerProj_one_eq_sourceProj_one_iff :
    B.pastLayerProj 1 = B.sourceProj 1 ↔ ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [B.commute_sq_commutator_iff_fwd_sq_eq_zero]
  constructor
  · intro heq
    have hs2 : B.sourceProj 2 = 0 := by
      rw [pastLayerProj] at heq
      exact sub_eq_self.mp heq
    have hmul := B.fwd_pow_mul_sourceProj 2
    rw [hs2, mul_zero] at hmul
    exact hmul.symm
  · intro h2
    have h2s : B.sourceProj (1 + 1) = 0 := by
      change B.sourceProj 2 = 0
      rw [sourceProj, h2, mul_zero, smul_zero]
    rw [pastLayerProj, h2s, sub_zero]

/-- Tracial weight of the initial past boundary slice `B.pastLayerProj 0`. -/
theorem tracial_pastLayerProj_zero :
    B.tracial (B.pastLayerProj 0) = 1 - B.tracial (B.sourceProj 1) := by
  rw [pastLayerProj, B.sourceProj_zero, map_sub, B.tracial_one]

/-- The initial past boundary slice carries non-zero tracial weight. -/
theorem tracial_pastLayerProj_zero_ne_zero :
    B.tracial (B.pastLayerProj 0) ≠ 0 := by
  intro h0
  have hpos := B.tracial_proj_re_pos (B.isProjection_pastLayerProj 0) B.pastLayerProj_zero_ne_zero
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- First-slice horizon volume `B.horizonVolume 1`. -/
theorem horizonVolume_one :
    B.horizonVolume 1 = 1 - (B.tracial (B.sourceProj 1)).re := by
  rw [B.horizonVolume_succ, B.horizonVolume_zero, zero_add, B.tracial_pastLayerProj_zero,
    Complex.sub_re, Complex.one_re]

/-- Any observable `P : B.Alg` summing with its causal reversal to `1` (`P + B.flipAut P = 1`)
carries tracial weight `1 / 2`. -/
theorem tracial_eq_half_of_add_flipAut_eq_one {P : B.Alg} (hsum : P + B.flipAut P = 1) :
    B.tracial P = (2 : ℂ)⁻¹ := by
  have htr : B.tracial P + B.tracial (B.flipAut P) = 1 := by
    rw [← map_add, hsum, B.tracial_one]
  rw [B.tracial_flipAut, ← two_mul] at htr
  have hmul := congrArg ((2 : ℂ)⁻¹ * ·) htr
  rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, mul_one] at hmul
  exact hmul

/-- Any observable `P : B.Alg` summing with its causal reversal to `1` (`P + B.flipAut P = 1`)
carries projection entropy `Real.log 2`. -/
theorem projectionEntropy_eq_log_two_of_add_flipAut_eq_one {P : B.Alg}
    (hsum : P + B.flipAut P = 1) :
    B.projectionEntropy P = Real.log 2 := by
  unfold projectionEntropy
  rw [B.tracial_eq_half_of_add_flipAut_eq_one hsum]
  have hre : ((2 : ℂ)⁻¹).re = (1 / 2 : ℝ) := by norm_num
  rw [hre, binaryShannonEntropy_half]

/-- Concrete depth-2 evaluation of `tracial (pastLayerProj 0)` on `chainModel 2`. -/
theorem chainModel_two_tracial_pastLayerProj_zero :
    (chainModel 2).tracial ((chainModel 2).pastLayerProj 0) = (2 : ℂ)⁻¹ := by
  have h2 : (chainModel 2).fwd ^ 2 = 0 := chainOp_pow_eq_zero 2
  have hf : (chainModel 2).fwd ≠ 0 := chainModel_fwd_ne_zero le_rfl
  have hwag := (chainModel 2).commute_sq_commutator_iff_fwd_sq_eq_zero.mpr h2
  have hnc := (chainModel 2).exists_not_commute_iff_fwd_ne_zero.mpr hf
  have hp0 := (chainModel 2).pastLayerProj_zero_eq_targetProj_one_iff.mpr ⟨hwag, hnc⟩
  have hp1 := (chainModel 2).pastLayerProj_one_eq_sourceProj_one_iff.mpr hwag
  have hsum : (chainModel 2).pastLayerProj 0 +
      (chainModel 2).flipAut ((chainModel 2).pastLayerProj 0) = 1 := by
    have hflip : (chainModel 2).flipAut ((chainModel 2).pastLayerProj 0) =
        (chainModel 2).pastLayerProj 1 := by
      rw [hp0, hp1, (chainModel 2).flipAut_targetProj]
    rw [hflip]
    have hd : (chainModel 2).causalDepth = 2 := chainModel_causalDepth 2
    have h := (chainModel 2).sum_pastLayerProj
    rwa [hd, Finset.sum_range_succ, Finset.sum_range_one] at h
  exact (chainModel 2).tracial_eq_half_of_add_flipAut_eq_one hsum

/-- Concrete depth-2 evaluation of `horizonVolume 1` on `chainModel 2`. -/
theorem chainModel_two_horizonVolume_one :
    (chainModel 2).horizonVolume 1 = 1 / 2 := by
  rw [(chainModel 2).horizonVolume_succ, (chainModel 2).horizonVolume_zero, zero_add,
    chainModel_two_tracial_pastLayerProj_zero]
  norm_num

/-- Concrete depth-2 evaluation of `projectionEntropy (pastLayerProj 0)` on `chainModel 2`. -/
theorem chainModel_two_projectionEntropy_pastLayerProj_zero :
    (chainModel 2).projectionEntropy ((chainModel 2).pastLayerProj 0) = Real.log 2 := by
  unfold projectionEntropy
  rw [chainModel_two_tracial_pastLayerProj_zero]
  have hre : ((2 : ℂ)⁻¹).re = (1 / 2 : ℝ) := by norm_num
  rw [hre, binaryShannonEntropy_half]

end BoundedSystem

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Pythagorean purity-drop identity under layer pinching
`purity τ (E(ρ)) + hsDistSq τ ρ (E(ρ)) = purity τ ρ`. -/
theorem purity_pastPinch_add_hsDistSq {ρ : B.Alg}
    (hρ : IsSelfAdjoint ρ) :
    B.purity (B.pastPinch ρ) + B.hsDistSq ρ (B.pastPinch ρ) = B.purity ρ := by
  have hEρ : IsSelfAdjoint (B.pastPinch ρ) := B.isSelfAdjoint_pastPinch hρ
  have hcross1 : B.tracial (ρ * B.pastPinch ρ) = B.tracial (B.pastPinch ρ * B.pastPinch ρ) := by
    have h2 := B.tracial_star_mul_pastPinch ρ (B.pastPinch ρ)
    rw [hρ.star_eq, hEρ.star_eq, B.pastPinch_idem] at h2
    exact h2
  have hcross2 : B.tracial (B.pastPinch ρ * ρ) = B.tracial (B.pastPinch ρ * B.pastPinch ρ) := by
    rw [B.tracial_mul_comm, hcross1]
  have hdiff : B.tracial (star (ρ - B.pastPinch ρ) * (ρ - B.pastPinch ρ)) =
      B.tracial (ρ * ρ) - B.tracial (B.pastPinch ρ * B.pastPinch ρ) := by
    rw [star_sub, hρ.star_eq, hEρ.star_eq, sub_mul, mul_sub, mul_sub,
      map_sub, map_sub, map_sub, hcross1, hcross2]
    ring
  unfold purity hsDistSq
  rw [hdiff, hρ.star_eq, hEρ.star_eq, Complex.sub_re]
  ring

/-- Projective causal-layer measurement never increases Hilbert–Schmidt purity. -/
theorem purity_pastPinch_le {ρ : B.Alg} (hρ : IsSelfAdjoint ρ) :
    B.purity (B.pastPinch ρ) ≤ B.purity ρ := by
  linarith [B.purity_pastPinch_add_hsDistSq hρ, B.hsDistSq_nonneg ρ (B.pastPinch ρ)]

/-- Purity is preserved by `B.pastPinch` if and only if `ρ` is already layer-diagonal. -/
theorem purity_pastPinch_eq_iff {ρ : B.Alg} (hρ : IsSelfAdjoint ρ) :
    B.purity (B.pastPinch ρ) = B.purity ρ ↔ B.pastPinch ρ = ρ := by
  constructor
  · intro heq
    have h0 : B.hsDistSq ρ (B.pastPinch ρ) = 0 := by
      linarith [B.purity_pastPinch_add_hsDistSq hρ]
    exact ((B.hsDistSq_eq_zero_iff ρ (B.pastPinch ρ)).mp h0).symm
  · intro heq
    rw [heq]

/-- Measuring past causal layers strictly lowers the purity of `B.symGen` if and only if `B.Alg` is
non-commutative. -/
theorem purity_pastPinch_symGen_lt_iff :
    B.purity (B.pastPinch B.symGen) < B.purity B.symGen ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  rw [B.exists_not_commute_iff_fwd_ne_zero]
  constructor
  · intro hlt hf
    have hs0 : B.symGen = 0 := by rw [symGen, bwd, hf, star_zero, add_zero]
    rw [hs0, B.pastPinch_zero] at hlt
    exact lt_irrefl _ hlt
  · intro hf
    refine lt_of_le_of_ne (B.purity_pastPinch_le B.isSelfAdjoint_symGen) ?_
    intro heq
    have hfix := (B.purity_pastPinch_eq_iff B.isSelfAdjoint_symGen).mp heq
    rw [B.pastPinch_symGen] at hfix
    have hcomm : Commute B.symGen B.fluxGen := by
      rw [← hfix]
      exact Commute.zero_left _
    exact hf (B.commute_symGen_fluxGen_iff_fwd_eq_zero.mp hcomm)

/-- Measuring past causal layers strictly lowers the purity of `B.fluxGen` if and only if `B.Alg` is
non-commutative. -/
theorem purity_pastPinch_fluxGen_lt_iff :
    B.purity (B.pastPinch B.fluxGen) < B.purity B.fluxGen ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  rw [B.exists_not_commute_iff_fwd_ne_zero]
  constructor
  · intro hlt hf
    have hfl0 : B.fluxGen = 0 := by rw [fluxGen, bwd, hf, star_zero, sub_self, smul_zero]
    rw [hfl0, B.pastPinch_zero] at hlt
    exact lt_irrefl _ hlt
  · intro hf
    refine lt_of_le_of_ne (B.purity_pastPinch_le B.isSelfAdjoint_fluxGen) ?_
    intro heq
    have hfix := (B.purity_pastPinch_eq_iff B.isSelfAdjoint_fluxGen).mp heq
    rw [B.pastPinch_fluxGen] at hfix
    have hcomm : Commute B.symGen B.fluxGen := by
      rw [← hfix]
      exact Commute.zero_right _
    exact hf (B.commute_symGen_fluxGen_iff_fwd_eq_zero.mp hcomm)

end BoundedSystem
