module

public import BoundedSystem.Foliation
public import BoundedSystem.LocalNet
public import BoundedSystem.RGFlow

/-!
This module derives the causal dispersion `causalDecay f = ‖f‖ * ‖f‖ - ‖f * f‖` for any
`BoundedSystem`:

- `0 ≤ causalDecay f` for every `f : B.Alg`.
- `causalDecay f = 0` for every self-adjoint element and every isometry `star s * s = 1`.
- `0 < causalDecay f` for every nonzero square-zero transition `f * f = 0`, invariant under every
  unital `*-endomorphism` `α : B.Alg →⋆ₐ[ℂ] B.Alg` (`causalDecay_starAlgHom`,
  `dimlessCausalDecay_starAlgHom`, `exists_causalDecay_pos`), and contractive + branch-anisotropic
  under asymmetric RG coarse-graining `weightedCoarseMap`
  (`exists_anisotropic_rg_causalDecay_witness`).
-/

@[expose] public section

open scoped ComplexOrder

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

/-- Under asymmetric RG coarse-graining `L = weightedCoarseMap s₁ s₂ ω`, two depth-2 square-zero
transitions `f₁, f₂` with unit initial causal dispersion undergo anisotropic decay
`0 < causalDecay (L f₁) < causalDecay (L f₂) < causalDecay f₁` and vanish after two steps. -/
theorem exists_anisotropic_rg_causalDecay_witness :
    ∃ (s₁ s₂ f₁ f₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      ω 1 = 1 ∧ B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      f₁ * f₁ = 0 ∧ f₂ * f₂ = 0 ∧
      causalDecay f₁ = 1 ∧ causalDecay f₂ = 1 ∧
      let L := B.weightedCoarseMap s₁ s₂ ω
      0 < causalDecay (L f₁) ∧
      causalDecay (L f₁) < causalDecay (L f₂) ∧
      causalDecay (L f₂) < causalDecay f₁ ∧
      causalDecay (L (L f₁)) = 0 ∧
      causalDecay (L (L f₂)) = 0 := by
  rcases B.exists_asymmetric_rg_flow_witness with
    ⟨s₁, s₂, _, ω, _, h1, h2, hsum, _, _, hω1, _, hw1_pos, hw1_lt_w2, hw2_lt1, hωfix, _⟩
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : s₁ * star s₁ * (s₁ * star s₁) = s₁ * star s₁ := by
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    have hprod : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
      have h := congrArg (fun u ↦ (s₁ * star s₁) * u) hsum
      rw [mul_add, mul_one, hP1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * ((s₁ * star s₁) * (s₂ * star s₂)) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  let e : B.Alg := s₁ * star s₂
  let f₁ : B.Alg := s₁ * e * star s₁
  let f₂ : B.Alg := s₂ * e * star s₂
  have he_sq : e * e = 0 := by
    dsimp only [e]
    calc (s₁ * star s₂) * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have he_norm : ‖e‖ = 1 := by
    have hse : star e * e = s₂ * star s₂ := by
      dsimp only [e]; rw [star_mul, star_star]
      calc (s₂ * star s₁) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by
            simp only [mul_assoc]
        _ = s₂ * star s₂ := by rw [h1, mul_one]
    have hP2_norm : ‖s₂ * star s₂‖ = 1 := by
      have hne : s₂ * star s₂ ≠ 0 := fun h0 ↦ by
        have hpos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
        rw [h0, map_zero, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
      have hsq : ‖s₂ * star s₂‖ * ‖s₂ * star s₂‖ = ‖s₂ * star s₂‖ := by
        rw [← CStarRing.norm_star_mul_self, star_mul, star_star]
        calc ‖(s₂ * star s₂) * (s₂ * star s₂)‖ = ‖s₂ * (star s₂ * s₂) * star s₂‖ := by
              simp only [mul_assoc]
          _ = ‖s₂ * star s₂‖ := by rw [h2, mul_one]
      have hpos : 0 < ‖s₂ * star s₂‖ := norm_pos_iff.mpr hne
      nlinarith
    have hsq : ‖e‖ * ‖e‖ = 1 := by rw [← CStarRing.norm_star_mul_self, hse, hP2_norm]
    nlinarith [norm_nonneg e]
  have hf1_sq : f₁ * f₁ = 0 := by
    dsimp only [f₁]
    calc (s₁ * e * star s₁) * (s₁ * e * star s₁)
        = s₁ * e * (star s₁ * s₁) * e * star s₁ := by simp only [mul_assoc]
      _ = s₁ * (e * e) * star s₁ := by rw [h1, mul_one]; simp only [mul_assoc]
      _ = 0 := by rw [he_sq, mul_zero, zero_mul]
  have hf2_sq : f₂ * f₂ = 0 := by
    dsimp only [f₂]
    calc (s₂ * e * star s₂) * (s₂ * e * star s₂)
        = s₂ * e * (star s₂ * s₂) * e * star s₂ := by simp only [mul_assoc]
      _ = s₂ * (e * e) * star s₂ := by rw [h2, mul_one]; simp only [mul_assoc]
      _ = 0 := by rw [he_sq, mul_zero, zero_mul]
  have hiso_conj_norm : ∀ (s : B.Alg), star s * s = 1 → ‖s * e * star s‖ = 1 := fun s hs ↦ by
    have hn : ‖s‖ ≤ 1 := by
      have hsq : ‖s‖ * ‖s‖ = 1 := by rw [← CStarRing.norm_star_mul_self, hs, norm_one]
      nlinarith [norm_nonneg s]
    have hle : ‖s * e * star s‖ ≤ 1 := by
      calc ‖s * e * star s‖ ≤ ‖s * e‖ * ‖star s‖ := norm_mul_le _ _
        _ ≤ (‖s‖ * ‖e‖) * ‖star s‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 := by
            rw [norm_star, he_norm]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hn zero_le_one) hn
              (norm_nonneg _) (by positivity)
        _ = 1 := by ring
    have hge : 1 ≤ ‖s * e * star s‖ := by
      have hrec : e = star s * (s * e * star s) * s := by
        calc e = (star s * s) * e * (star s * s) := by rw [hs, one_mul, mul_one]
          _ = star s * (s * e * star s) * s := by simp only [mul_assoc]
      calc (1 : ℝ) = ‖e‖ := he_norm.symm
        _ = ‖star s * (s * e * star s) * s‖ := by rw [← hrec]
        _ ≤ ‖star s * (s * e * star s)‖ * ‖s‖ := norm_mul_le _ _
        _ ≤ (‖star s‖ * ‖s * e * star s‖) * ‖s‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * ‖s * e * star s‖) * 1 := by
            rw [norm_star]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) hn
              (norm_nonneg _) (by positivity)
        _ = ‖s * e * star s‖ := by ring
    exact le_antisymm hle hge
  have hf1_dec : causalDecay f₁ = 1 := by
    unfold causalDecay; rw [hiso_conj_norm s₁ h1, hf1_sq, norm_zero]; ring
  have hf2_dec : causalDecay f₂ = 1 := by
    unfold causalDecay; rw [hiso_conj_norm s₂ h2, hf2_sq, norm_zero]; ring
  let L := B.weightedCoarseMap s₁ s₂ ω
  let w₁ : ℂ := ω (s₁ * star s₁)
  let w₂ : ℂ := ω (s₂ * star s₂)
  have hnn_p : ∀ t : B.Alg, (0 : ℂ) ≤ ω (t * star t) := fun t ↦ by
    have h0 : (0 : B.Alg) ≤ star (star t) * (star t) := star_mul_self_nonneg (star t)
    rw [star_star] at h0
    have hle : ω 0 ≤ ω (t * star t) := ω.monotone h0
    rwa [map_zero] at hle
  have hnw1 : ‖w₁‖ = w₁.re := by
    have heq : w₁ = (w₁.re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₁)).2.symm, w₁])
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_of_nonneg hw1_pos.le]
  have hw2_pos : 0 < w₂.re := lt_trans hw1_pos hw1_lt_w2
  have hnw2 : ‖w₂‖ = w₂.re := by
    have heq : w₂ = (w₂.re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₂)).2.symm, w₂])
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_of_nonneg hw2_pos.le]
  have hLf1 : L f₁ = w₁ • e := by
    dsimp only [L, f₁, w₁]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * (s₁ * e * star s₁) * s₁ = e := by
      calc star s₁ * (s₁ * e * star s₁) * s₁ = (star s₁ * s₁) * e * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = e := by rw [h1, one_mul, mul_one]
    have hb : star s₂ * (s₁ * e * star s₁) * s₂ = 0 := by
      calc star s₂ * (s₁ * e * star s₁) * s₂ = (star s₂ * s₁) * e * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul, zero_mul]
    rw [ha, hb, smul_zero, add_zero]
  have hLf2 : L f₂ = w₂ • e := by
    dsimp only [L, f₂, w₂]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * (s₂ * e * star s₂) * s₁ = 0 := by
      calc star s₁ * (s₂ * e * star s₂) * s₁ = (star s₁ * s₂) * e * (star s₂ * s₁) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul, zero_mul]
    have hb : star s₂ * (s₂ * e * star s₂) * s₂ = e := by
      calc star s₂ * (s₂ * e * star s₂) * s₂ = (star s₂ * s₂) * e * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = e := by rw [h2, one_mul, mul_one]
    rw [ha, hb, smul_zero, zero_add]
  have hLe : L e = 0 := by
    dsimp only [L, e]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * (s₁ * star s₂) * s₁ = 0 := by
      calc star s₁ * (s₁ * star s₂) * s₁ = (star s₁ * s₁) * (star s₂ * s₁) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero]
    have hb : star s₂ * (s₁ * star s₂) * s₂ = 0 := by
      calc star s₂ * (s₁ * star s₂) * s₂ = (star s₂ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [ha, hb, smul_zero, smul_zero, add_zero]
  have hdec1 : causalDecay (L f₁) = w₁.re * w₁.re := by
    unfold causalDecay
    rw [hLf1, smul_mul_smul_comm, he_sq, smul_zero, norm_zero, sub_zero, norm_smul, hnw1, he_norm,
      mul_one]
  have hdec2 : causalDecay (L f₂) = w₂.re * w₂.re := by
    unfold causalDecay
    rw [hLf2, smul_mul_smul_comm, he_sq, smul_zero, norm_zero, sub_zero, norm_smul, hnw2, he_norm,
      mul_one]
  have hdec1_2 : causalDecay (L (L f₁)) = 0 := by
    rw [hLf1, map_smul, hLe, smul_zero]; unfold causalDecay; simp
  have hdec2_2 : causalDecay (L (L f₂)) = 0 := by
    rw [hLf2, map_smul, hLe, smul_zero]; unfold causalDecay; simp
  refine ⟨s₁, s₂, f₁, f₂, ω, h1, h2, hsum, hω1, hωfix, hf1_sq, hf2_sq, hf1_dec, hf2_dec,
    ?_, ?_, ?_, hdec1_2, hdec2_2⟩
  · rw [hdec1]; exact mul_pos hw1_pos hw1_pos
  · rw [hdec1, hdec2]; nlinarith
  · rw [hdec2, hf1_dec]; nlinarith

end BoundedSystem
