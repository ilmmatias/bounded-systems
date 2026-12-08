module

public import BoundedSystem.Entropy
public import BoundedSystem.InnerFluctuations

/-!
This module develops block-traceable hypercharge and mixing geometry on a `BoundedSystem`:

- The hypercharge `blockHypercharge ω P = (1 - P) - (ω (1 - P) / ω P) • P` is traceless in `ω`.
- `normRatio ω P` and `mixingAngle ω P` satisfy the block mixing laws (`block_mixing_laws`),
  invariance under state-preserving `*-endomorphisms` (`block_mixing_starAlgHom_of_invariant`), and
  monotone running when projection weights shift (`block_mixing_running_of_ratio_lt`).
- `exists_full_gns_backreaction_mixing_shift_witness` links full-GNS inner-fluctuation back-reaction
  to the projection weight-ratio shift, spectral dimension, and modular inverse temperature.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralMixing

variable {B : BoundedSystem.{u}}

/-- Traceless hypercharge `(1 - P) - (ω (1 - P) / ω P) • P` for a projection `P`. -/
noncomputable def blockHypercharge (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) : B.Alg :=
  (1 - P) - (ω (1 - P) / ω P) • P

/-- Normalization ratio `gnsNormSq ω (blockHypercharge ω P) / (ω (1 - P)).re`. -/
noncomputable def normRatio (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) : ℝ :=
  gnsNormSq ω (blockHypercharge ω P) / (ω (1 - P)).re

/-- Algebraic mixing angle `1 / (1 + normRatio ω P)` determined by a projection `P` in `ω`. -/
noncomputable def mixingAngle (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) : ℝ :=
  1 / (1 + normRatio ω P)

private theorem posMap_proj_eq_ofReal (ω : B.Alg →ₚ[ℂ] ℂ) {P : B.Alg} (hP : IsProjection P) :
    ω P = ((ω P).re : ℂ) := by
  have hnn : (0 : B.Alg) ≤ P := by
    rw [← hP.1]; exact star_mul_self_nonneg P
  have him : (ω P).im = 0 := (Complex.nonneg_iff.mp (ω.map_nonneg hnn)).2.symm
  exact Complex.ext rfl him

/-- Mixing-angle and normalization-ratio laws for a projection `P` with positive weights on `P` and
`1 - P`. -/
theorem block_mixing_laws {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg}
    (hP : IsProjection P) (hApos : 0 < (ω P).re) (hBpos : 0 < (ω (1 - P)).re) :
    ω (blockHypercharge ω P) = 0 ∧
    normRatio ω P = 1 + (ω (1 - P)).re / (ω P).re ∧
    1 < normRatio ω P ∧
    0 < mixingAngle ω P ∧
    mixingAngle ω P < 1 - mixingAngle ω P := by
  have hQ : IsProjection (1 - P) := hP.complement
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hQsq : (1 - P) * (1 - P) = 1 - P := by simpa only [hQ.2.star_eq] using hQ.1
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPsq, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPsq, sub_self]
  have hωP : ω P = ((ω P).re : ℂ) := posMap_proj_eq_ofReal ω hP
  have hωQ : ω (1 - P) = ((ω (1 - P)).re : ℂ) := posMap_proj_eq_ofReal ω hQ
  have hPne : (ω P).re ≠ 0 := ne_of_gt hApos
  have hQne : (ω (1 - P)).re ≠ 0 := ne_of_gt hBpos
  have hωP_ne : ω P ≠ 0 := by rw [hωP]; exact Complex.ofReal_ne_zero.mpr hPne
  have hrat : ω (1 - P) / ω P = (((ω (1 - P)).re / (ω P).re : ℝ) : ℂ) := by
    conv_lhs => rw [hωQ, hωP]
    push_cast; rfl
  have hrat_s : star (ω (1 - P) / ω P) = ω (1 - P) / ω P := by
    rw [hrat, Complex.star_def, Complex.conj_ofReal]
  have hYsa : IsSelfAdjoint (blockHypercharge ω P) := by
    unfold blockHypercharge; change star _ = _
    rw [star_sub, star_smul, hrat_s, hQ.2.star_eq, hP.2.star_eq]
  have hωY : ω (blockHypercharge ω P) = 0 := by
    unfold blockHypercharge
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hωP_ne, sub_self]
  have hYnorm : gnsNormSq ω (blockHypercharge ω P) =
      (ω (1 - P)).re + (ω (1 - P)).re * (ω (1 - P)).re / (ω P).re := by
    have hsq : star (blockHypercharge ω P) * blockHypercharge ω P =
        (1 - P) +
          (((ω (1 - P)).re / (ω P).re * ((ω (1 - P)).re / (ω P).re) : ℝ) : ℂ) • P := by
      rw [hYsa.star_eq]; unfold blockHypercharge
      let Q : B.Alg := 1 - P
      change (Q - (ω Q / ω P) • P) * (Q - (ω Q / ω P) • P) = _
      rw [sub_mul, mul_sub Q, mul_sub ((ω Q / ω P) • P), smul_mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, hQsq, hPsq, hQP, hPQ, smul_zero, sub_zero, zero_sub,
        sub_neg_eq_add, hrat, ← Complex.ofReal_mul]
    unfold gnsNormSq
    rw [hsq, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hPne]
  have hk1 : normRatio ω P = 1 + (ω (1 - P)).re / (ω P).re := by
    unfold normRatio; rw [hYnorm]; field_simp [hPne, hQne]
  have hgt1 : 1 < normRatio ω P := by
    rw [hk1]
    have hpos : 0 < (ω (1 - P)).re / (ω P).re := div_pos hBpos hApos
    linarith
  have hpos_den : 0 < 1 + normRatio ω P := by linarith
  refine ⟨hωY, hk1, hgt1, ?_, ?_⟩
  · unfold mixingAngle; exact div_pos zero_lt_one hpos_den
  · have hlt : mixingAngle ω P < (2 : ℝ)⁻¹ := by
      unfold mixingAngle
      rw [one_div, inv_lt_inv₀ hpos_den (by norm_num)]
      linarith
    linarith

/-- `blockHypercharge`, `normRatio`, and `mixingAngle` are invariant under any `ω`-preserving
`*-endomorphism` `Φ`. -/
theorem block_mixing_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : pullbackPosMap Φ ω = ω) (P : B.Alg) :
    blockHypercharge ω (Φ P) = Φ (blockHypercharge ω P) ∧
    normRatio ω (Φ P) = normRatio ω P ∧
    mixingAngle ω (Φ P) = mixingAngle ω P := by
  have hinv' : ∀ x : B.Alg, ω (Φ x) = ω x := fun x ↦
    congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hinv
  have h1m : Φ (1 - P) = 1 - Φ P := by rw [map_sub, map_one]
  have hY : blockHypercharge ω (Φ P) = Φ (blockHypercharge ω P) := by
    unfold blockHypercharge
    rw [map_sub Φ, map_smul Φ, h1m, ← h1m, hinv', hinv']
  have hnr : normRatio ω (Φ P) = normRatio ω P := by
    unfold normRatio
    rw [hY, gnsNormSq_starAlgHom_of_invariant hinv, ← h1m, hinv']
  refine ⟨hY, hnr, ?_⟩
  unfold mixingAngle
  rw [hnr]

/-- Increasing the projection weight ratio `(ω (1 - P)).re / (ω P).re` increases `normRatio` and
decreases `mixingAngle`. -/
theorem block_mixing_running_of_ratio_lt {ω φ : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg}
    (hP : IsProjection P)
    (hA1 : 0 < (ω P).re) (hB1 : 0 < (ω (1 - P)).re)
    (hA2 : 0 < (φ P).re) (hB2 : 0 < (φ (1 - P)).re)
    (hrat : (ω (1 - P)).re * (φ P).re < (φ (1 - P)).re * (ω P).re) :
    normRatio ω P < normRatio φ P ∧
    mixingAngle φ P < mixingAngle ω P := by
  have hm1 := block_mixing_laws hP hA1 hB1
  have hm2 := block_mixing_laws hP hA2 hB2
  have hdiv : (ω (1 - P)).re / (ω P).re < (φ (1 - P)).re / (φ P).re :=
    (div_lt_div_iff₀ hA1 hA2).mpr hrat
  have hnr : normRatio ω P < normRatio φ P := by
    rw [hm1.2.1, hm2.2.1]; linarith
  have hma : mixingAngle φ P < mixingAngle ω P := by
    unfold mixingAngle
    have hpos1 : 0 < 1 + normRatio ω P := by linarith [hm1.2.2.1]
    rw [one_div, one_div]
    exact inv_strictAnti₀ hpos1 (by linarith)
  exact ⟨hnr, hma⟩

end GeneralMixing

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Full-GNS inner-fluctuation back-reaction shifts the projection weight ratio
`(ω P).re / (ω (1 - P)).re < (ψ_A P).re / (ψ_A (1 - P)).re` alongside spectral-dimension growth and
modular inverse-temperature decrease. -/
theorem exists_full_gns_backreaction_mixing_shift_witness :
    ∃ (ω ψ_A : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (E : B.Alg →ₚ[ℂ] B.Alg)
      (T : B.Alg →L[ℂ] B.Alg) (P : B.Alg)
      (R_D R_A A M : ω.GNS →L[ℂ] ω.GNS),
      ω 1 = 1 ∧ ψ_A 1 = 1 ∧ ψ_A ≠ ω ∧
      ¬ Function.Surjective α ∧
      E 1 = 1 ∧ posMapEndComp E (starAlgHomPosMap α) = starAlgHomPosMap (StarAlgHom.id ℂ B.Alg) ∧
      B.rgPullback E ω = ω ∧
      1 < (ω (T 1)).re ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧
      B.resolventState ω R_D = ω ∧
      IsSelfAdjoint A ∧
      M.comp (1 + A.comp R_D) = 1 ∧ (1 + A.comp R_D).comp M = 1 ∧
      R_A = B.connesFluctResolvent ω R_D A ∧
      ‖R_D‖ < ‖R_A‖ ∧
      ψ_A = B.resolventState ω R_A ∧
      (ω P).re / (ω (1 - P)).re < (ψ_A P).re / (ψ_A (1 - P)).re ∧
      0 < B.spectralDim T P ω ∧
      B.spectralDim T P ω < B.spectralDim T P ψ_A ∧
      0 < B.modularBeta P ψ_A ∧
      B.modularBeta P ψ_A < B.modularBeta P ω := by
  rcases B.exists_full_gns_inner_fluctuation_backreaction_witness with
    ⟨ω, ψ_A, α, E, T, P, _, R_D, R_A, _, _, A, M,
      hω1, hα_ns, hE1, hE_left, hω_fix, hT_norm, _, _, hP, hP0, hP1,
      hωP_pos, hωP_lt, _, hRD_sa, hRD_inj, _, hRD_st, _, _, _, _, _, _, _, _, _, _,
      hA_sa, hML, hMR, hRA_eq, _, _, _, _, _, hnorm_lt, _, _, hψA_eq, hψA1, hψA_ne,
      hωP_lt_ψAP, hψAP_lt_ψAQ, hψAQ_lt_ωQ, hdim_pos, hdim_lt, hbeta_pos, hbeta_lt⟩
  have hωQ_pos : 0 < (ω (1 - P)).re := lt_trans hωP_pos hωP_lt
  have hψAP_pos : 0 < (ψ_A P).re := lt_trans hωP_pos hωP_lt_ψAP
  have hψAQ_pos : 0 < (ψ_A (1 - P)).re := lt_trans hψAP_pos hψAP_lt_ψAQ
  have hratio : (ω P).re / (ω (1 - P)).re < (ψ_A P).re / (ψ_A (1 - P)).re := by
    rw [div_lt_div_iff₀ hωQ_pos hψAQ_pos]
    exact mul_lt_mul'' hωP_lt_ψAP hψAQ_lt_ωQ hωP_pos.le hψAQ_pos.le
  exact ⟨ω, ψ_A, α, E, T, P, R_D, R_A, A, M,
    hω1, hψA1, hψA_ne, hα_ns, hE1, hE_left, hω_fix, hT_norm, hP, hP0, hP1,
    hRD_sa, hRD_inj, hRD_st, hA_sa, hML, hMR, hRA_eq, hnorm_lt, hψA_eq,
    hratio, hdim_pos, hdim_lt, hbeta_pos, hbeta_lt⟩

end BoundedSystem
