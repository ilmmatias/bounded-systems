module

public import BoundedSystem.Foliation
public import BoundedSystem.LocalNet

/-!
This module derives the causal dispersion `causalDecay f = ‖f‖ * ‖f‖ - ‖f * f‖` for any
`BoundedSystem`:

- `0 ≤ causalDecay f` for every `f : B.Alg`.
- `causalDecay f = 0` for every self-adjoint element and every isometry `star s * s = 1`.
- `0 < causalDecay f` for every nonzero square-zero directed transition `f * f = 0`, realized in
  `B.dirOf s₁ s₂` (`exists_dir_causalDecay_pos`).
-/

@[expose] public section

universe u

section GeneralCausalGrowth

variable {B : BoundedSystem.{u}}

/-- Causal dispersion `‖f‖ * ‖f‖ - ‖f * f‖` of `f : B.Alg`. -/
noncomputable def causalDecay (f : B.Alg) : ℝ :=
  ‖f‖ * ‖f‖ - ‖f * f‖

theorem causalDecay_nonneg (f : B.Alg) : 0 ≤ causalDecay f := by
  rw [causalDecay]; exact sub_nonneg.mpr (norm_mul_le f f)

/-- Every self-adjoint element has vanishing causal dispersion. -/
theorem causalDecay_eq_zero_of_isSelfAdjoint {f : B.Alg} (hf : IsSelfAdjoint f) :
    causalDecay f = 0 := by
  have h : ‖f * f‖ = ‖f‖ * ‖f‖ := by
    simpa [hf.star_eq] using CStarRing.norm_star_mul_self (x := f)
  rw [causalDecay, h, sub_self]

/-- Every isometry `star s * s = 1` has vanishing causal dispersion. -/
theorem causalDecay_eq_zero_of_isometry {s : B.Alg} (hs : star s * s = 1) :
    causalDecay s = 0 := by
  have h1 : ‖s‖ = 1 := by
    have hsq : ‖s‖ * ‖s‖ = 1 := by rw [← CStarRing.norm_star_mul_self, hs, norm_one]
    nlinarith [norm_nonneg s]
  have hs2 : star (s * s) * (s * s) = 1 := by
    rw [star_mul, mul_assoc, ← mul_assoc (star s) s, hs, one_mul, hs]
  have h2 : ‖s * s‖ = 1 := by
    have hsq : ‖s * s‖ * ‖s * s‖ = 1 := by rw [← CStarRing.norm_star_mul_self, hs2, norm_one]
    nlinarith [norm_nonneg (s * s)]
  unfold causalDecay; rw [h1, h2]; norm_num

/-- Every nonzero square-zero element has positive causal dispersion. -/
theorem causalDecay_pos_of_sq_eq_zero {f : B.Alg} (hf : f ≠ 0) (hsq : f * f = 0) :
    0 < causalDecay f := by
  unfold causalDecay; rw [hsq, norm_zero, sub_zero]
  exact mul_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr hf)

/-- Dimensionless causal dispersion `causalDecay f / (‖u‖ * ‖u‖)` relative to `u : B.Alg`. -/
noncomputable def dimlessCausalDecay (u f : B.Alg) : ℝ :=
  causalDecay f / (‖u‖ * ‖u‖)

theorem dimlessCausalDecay_nonneg (u f : B.Alg) : 0 ≤ dimlessCausalDecay u f :=
  div_nonneg (causalDecay_nonneg f) (mul_self_nonneg ‖u‖)

/-- Any nonzero square-zero transition has unit dimensionless causal dispersion relative to
itself. -/
theorem dimlessCausalDecay_self_of_sq_eq_zero {f : B.Alg} (hf : f ≠ 0) (hsq : f * f = 0) :
    dimlessCausalDecay f f = 1 := by
  unfold dimlessCausalDecay causalDecay
  rw [hsq, norm_zero, sub_zero]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr hf) (norm_ne_zero_iff.mpr hf))

/-- Causal dispersion is invariant under isometric binary scale refinement `scaleShift s₁ s₂`. -/
theorem causalDecay_scaleShift {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (f : B.Alg) :
    causalDecay (scaleShift s₁ s₂ f) = causalDecay f := by
  unfold causalDecay
  rw [← scaleShift_mul h1 h2 hsum, norm_scaleShift h1 h2 hsum, norm_scaleShift h1 h2 hsum]

/-- Dimensionless causal dispersion is invariant under `scaleShift s₁ s₂`. -/
theorem dimlessCausalDecay_scaleShift {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1)
    (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (u f : B.Alg) :
    dimlessCausalDecay (scaleShift s₁ s₂ u) (scaleShift s₁ s₂ f) = dimlessCausalDecay u f := by
  unfold dimlessCausalDecay
  rw [causalDecay_scaleShift h1 h2 hsum, norm_scaleShift h1 h2 hsum]

/-- Dimensionless causal dispersion is invariant under positive rescaling by any nonzero element's
norm `‖s‖`. -/
theorem dimlessCausalDecay_rescale {s : B.Alg} (hs : s ≠ 0) (u f : B.Alg) :
    dimlessCausalDecay (((‖s‖ : ℝ) : ℂ) • u) (((‖s‖ : ℝ) : ℂ) • f) =
      dimlessCausalDecay u f := by
  have hne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hcn : ‖((‖s‖ : ℝ) : ℂ)‖ = ‖s‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg s)]
  unfold dimlessCausalDecay causalDecay
  rw [norm_smul, norm_smul, smul_mul_smul_comm, norm_smul, norm_mul, hcn]
  by_cases hu : u = 0
  · simp [hu]
  · have hune : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    field_simp [hne, hune]

end GeneralCausalGrowth

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` contains a nonzero directed transition `f ∈ B.dirOf s₁ s₂` with
`f * f = 0` and positive causal dispersion `0 < causalDecay f`. -/
theorem exists_dir_causalDecay_pos :
    ∃ s₁ s₂ f : B.Alg, f ∈ B.dirOf s₁ s₂ ∧ f ≠ 0 ∧ f * f = 0 ∧ 0 < causalDecay f := by
  rcases B.exists_square_zero_in_dir with ⟨s₁, s₂, f, hf_dir, hf_ne, hsq⟩
  exact ⟨s₁, s₂, f, hf_dir, hf_ne, hsq, causalDecay_pos_of_sq_eq_zero hf_ne hsq⟩

end BoundedSystem
