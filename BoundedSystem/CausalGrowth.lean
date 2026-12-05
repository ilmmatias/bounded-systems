module

public import BoundedSystem.Foliation
public import BoundedSystem.LocalNet

/-!
This module derives the causal dispersion `causalDecay f = ‖f‖ * ‖f‖ - ‖f * f‖` for any
`BoundedSystem`:

- `0 ≤ causalDecay f` for every `f : B.Alg`.
- `causalDecay f = 0` for every self-adjoint element and every isometry `star s * s = 1`.
- `0 < causalDecay f` for every nonzero square-zero transition `f * f = 0`, invariant under every
  unital `*-endomorphism` `α : B.Alg →⋆ₐ[ℂ] B.Alg` (`causalDecay_starAlgHom`,
  `dimlessCausalDecay_starAlgHom`, `exists_causalDecay_pos`).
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

/-- Every unital `*-endomorphism` `α : B.Alg →⋆ₐ[ℂ] B.Alg` preserves `causalDecay`. -/
theorem causalDecay_starAlgHom (α : B.Alg →⋆ₐ[ℂ] B.Alg) (f : B.Alg) :
    causalDecay (α f) = causalDecay f := by
  unfold causalDecay
  rw [← map_mul, starAlgHom_isometric α, starAlgHom_isometric α]

/-- Every unital `*-endomorphism` `α : B.Alg →⋆ₐ[ℂ] B.Alg` preserves `dimlessCausalDecay`. -/
theorem dimlessCausalDecay_starAlgHom (α : B.Alg →⋆ₐ[ℂ] B.Alg) (u f : B.Alg) :
    dimlessCausalDecay (α u) (α f) = dimlessCausalDecay u f := by
  unfold dimlessCausalDecay
  rw [causalDecay_starAlgHom α, starAlgHom_isometric α]

/-- Dimensionless causal dispersion is invariant under positive rescaling by any nonzero
element's norm `‖s‖`. -/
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

/-- Every `BoundedSystem` contains a nonzero square-zero element `f` with positive causal dispersion
and unit dimensionless causal dispersion, together with a non-surjective `*-endomorphism`
`α : B.Alg →⋆ₐ[ℂ] B.Alg` preserving `dimlessCausalDecay`. -/
theorem exists_causalDecay_pos :
    ∃ (f : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      f ≠ 0 ∧ f * f = 0 ∧ 0 < causalDecay f ∧ dimlessCausalDecay f f = 1 ∧
      ¬ Function.Surjective α ∧
      dimlessCausalDecay (α f) (α f) = 1 := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, α, P, _, f, _, _, _, _, hnsurj, _, _, _, _, _, _, hf_star, _, hsq, _, _, _, _, hωP_pos, _⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hP0 : P = 0 := by rw [← hf_star, h0, zero_mul]
    rw [hP0, map_zero, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
  have hdec1 : dimlessCausalDecay f f = 1 := dimlessCausalDecay_self_of_sq_eq_zero hf_ne hsq
  exact ⟨f, α, hf_ne, hsq, causalDecay_pos_of_sq_eq_zero hf_ne hsq, hdec1, hnsurj,
    by rw [dimlessCausalDecay_starAlgHom α, hdec1]⟩

end BoundedSystem
