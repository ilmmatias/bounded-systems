module

public import BoundedSystem.Entropy
public import BoundedSystem.CausalGrowth
public import BoundedSystem.LiebRobinson
public import BoundedSystem.Information

/-!
This module connects thermodynamic entropy and causal asymmetry (`Entropy.lean`) to the causal
foliation (`CausalFiltration.lean`, `Foliation.lean`), local nets (`LocalNet.lean`), and
intrinsic horizon growth (`CausalGrowth.lean`):

- Projection tracial-weight bounds `0 ≤ (τ P).re ≤ 1` and strict positivity for `P ≠ 0`.
- Cumulative causal-horizon volume `B.horizonVolume τ k = (τ (B.pastRegionProj (range k))).re`:
  monotone from `0` at `k = 0` to `1` at `k = B.causalDepth`, strictly positive at `k = 1`
  whenever `B.fwd ≠ 0`, and strictly equal to the future-horizon volume.
- Exact `flipAut` balance of past and future slice/region `projectionEntropy`, uniform bounds
  in `[0, Real.log 2]`, and conservation under localized Heisenberg dynamics.
- Arrow-of-time tension (`arrow_of_time_asymmetry`): every `B.FaithfulTracialState` has zero
  mean `causalTimeOp` and symmetric slice entropies, while `B.causalAsymmetry τ > 0` strictly
  whenever `B.fwd ≠ 0`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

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

/-- Strict initial volume growth: whenever `B.fwd ≠ 0`, the first horizon slice carries
strictly positive tracial volume. -/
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

/-- Any self-adjoint Hamiltonian localized in `B.pastLayerNet.region I` conserves the
projection entropy of `B.pastRegionProj I` in every state `ω`. -/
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

/-- Arrow-of-time contrast: in any non-trivial bounded system (`B.fwd ≠ 0`), every
`B.FaithfulTracialState` assigns zero mean causal time (`τ T_causal = 0`) and balanced
past/future horizon volume, while the causal propagator state exhibits strictly positive
causal asymmetry (`0 < B.causalAsymmetry τ`). -/
theorem arrow_of_time_asymmetry (τ : B.FaithfulTracialState) (hf : B.fwd ≠ 0) :
    τ.toPosMap B.causalTimeOp = 0 ∧ 0 < B.causalAsymmetry τ := by
  refine ⟨B.tracial_causalTimeOp τ, ?_⟩
  refine lt_of_le_of_ne (B.causalAsymmetry_nonneg τ) ?_
  intro h0
  exact hf ((B.causalAsymmetry_eq_zero_iff_fwd_eq_zero τ).mp h0.symm)

/-- Exact modular invariance of the propagator state: `ω_prop (σ_τ x) = ω_prop x`. -/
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

end BoundedSystem
