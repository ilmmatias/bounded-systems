module

public import BoundedSystem.UnifiedFieldTheory
public import BoundedSystem.RGFlow

/-!
This module derives mixing-angle and normalization-ratio laws from `gnsNormSq ω` for any
`BoundedSystem`:

- Traceless hypercharge `blockHypercharge ω P_A P_B = P_B - (ω P_B / ω P_A) • P_A`, mixing angle
  `mixingAngle ω T Y = gnsNormSq ω T / gnsNormSq ω (T + Y)`, and normalization ratio
  `normRatio ω T Y = gnsNormSq ω Y / gnsNormSq ω T`.
- `block_mixing_laws` for orthogonal projections `P_A, P_B` of positive weight and a traceless
  self-adjoint involution `T` supported on `P_B`: `normRatio ω T Y = 1 + p_B / p_A`,
  `mixingAngle ω T Y = 1 / (1 + normRatio ω T Y)`, `1 < normRatio ω T Y`, and
  `0 < mixingAngle ω T Y < 1 - mixingAngle ω T Y`.
- Monotone running of `normRatio` and `mixingAngle` under weight-ratio shifts
  (`block_mixing_running_of_ratio_lt`), invariance under `ω`-preserving `*-endomorphisms`
  (`block_mixing_starAlgHom_of_invariant`), and both fixed-point (`exists_block_mixing_witness`)
  and off-fixed-point RG-running (`exists_rg_running_block_mixing_witness`) witnesses.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralMixing

variable {B : BoundedSystem.{u}}

/-- Traceless hypercharge `P_B - (ω P_B / ω P_A) • P_A` for orthogonal projections `P_A, P_B`. -/
noncomputable def blockHypercharge (ω : B.Alg →ₚ[ℂ] ℂ) (P_A P_B : B.Alg) : B.Alg :=
  P_B - (ω P_B / ω P_A) • P_A

/-- Mixing angle `gnsNormSq ω T / gnsNormSq ω (T + Y)` for generators `T, Y`. -/
noncomputable def mixingAngle (ω : B.Alg →ₚ[ℂ] ℂ) (T Y : B.Alg) : ℝ :=
  gnsNormSq ω T / gnsNormSq ω (T + Y)

/-- Normalization ratio `gnsNormSq ω Y / gnsNormSq ω T` for generators `T, Y`. -/
noncomputable def normRatio (ω : B.Alg →ₚ[ℂ] ℂ) (T Y : B.Alg) : ℝ :=
  gnsNormSq ω Y / gnsNormSq ω T

private theorem posMap_proj_eq_ofReal (ω : B.Alg →ₚ[ℂ] ℂ) {P : B.Alg} (hP : IsProjection P) :
    ω P = ((ω P).re : ℂ) := by
  have hnn : (0 : B.Alg) ≤ P := by
    have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
    rw [← hsq]; exact star_mul_self_nonneg P
  have him : (ω P).im = 0 := (Complex.nonneg_iff.mp (ω.map_nonneg hnn)).2.symm
  exact Complex.ext rfl him

theorem gnsNormSq_add_of_ortho {ω : B.Alg →ₚ[ℂ] ℂ} {T Y : B.Alg}
    (hT : IsSelfAdjoint T) (hY : IsSelfAdjoint Y) (horth : (ω (T * Y)).re = 0) :
    gnsNormSq ω (T + Y) = gnsNormSq ω T + gnsNormSq ω Y := by
  have hcross : (ω (Y * T)).re = (ω (T * Y)).re := by
    have hst : star (T * Y) = Y * T := by rw [star_mul, hT.star_eq, hY.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  rw [gnsNormSq_add_eq ω hT hY, hcross, horth]; ring

/-- Mixing-angle and normalization-ratio laws for orthogonal projections `P_A, P_B` of positive
weight and a traceless self-adjoint involution `T` supported on `P_B`. -/
theorem block_mixing_laws {ω : B.Alg →ₚ[ℂ] ℂ} {P_A P_B T : B.Alg}
    (hPA : IsProjection P_A) (hPB : IsProjection P_B) (hAB : P_A * P_B = 0)
    (hApos : 0 < (ω P_A).re) (hBpos : 0 < (ω P_B).re)
    (hTsa : IsSelfAdjoint T) (hTsq : T * T = P_B) (hTsupp : T * P_B = T) (hTtr : ω T = 0) :
    let Y : B.Alg := blockHypercharge ω P_A P_B
    let pA : ℝ := (ω P_A).re
    let pB : ℝ := (ω P_B).re
    ω Y = 0 ∧
    (ω (T * Y)).re = 0 ∧
    gnsNormSq ω (T + Y) = gnsNormSq ω T + gnsNormSq ω Y ∧
    normRatio ω T Y = 1 + pB / pA ∧
    mixingAngle ω T Y = 1 / (1 + normRatio ω T Y) ∧
    1 < normRatio ω T Y ∧
    0 < mixingAngle ω T Y ∧
    mixingAngle ω T Y < 1 - mixingAngle ω T Y := by
  have hBA : P_B * P_A = 0 := by
    have h := congrArg star hAB; simpa [star_mul, hPA.2.star_eq, hPB.2.star_eq] using h
  have hωA : ω P_A = ((ω P_A).re : ℂ) := posMap_proj_eq_ofReal ω hPA
  have hωB : ω P_B = ((ω P_B).re : ℂ) := posMap_proj_eq_ofReal ω hPB
  have hAne : (ω P_A).re ≠ 0 := ne_of_gt hApos
  have hBne : (ω P_B).re ≠ 0 := ne_of_gt hBpos
  have hωA_ne : ω P_A ≠ 0 := by rw [hωA]; exact Complex.ofReal_ne_zero.mpr hAne
  have hrat : ω P_B / ω P_A = (((ω P_B).re / (ω P_A).re : ℝ) : ℂ) := by
    conv_lhs => rw [hωB, hωA]
    push_cast; rfl
  have hrat_s : star (ω P_B / ω P_A) = ω P_B / ω P_A := by
    rw [hrat, Complex.star_def, Complex.conj_ofReal]
  have hYsa : IsSelfAdjoint (blockHypercharge ω P_A P_B) := by
    unfold blockHypercharge; change star _ = _
    rw [star_sub, star_smul, hrat_s, hPB.2.star_eq, hPA.2.star_eq]
  have hωY : ω (blockHypercharge ω P_A P_B) = 0 := by
    unfold blockHypercharge
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hωA_ne, sub_self]
  have hTA : T * P_A = 0 := by
    calc T * P_A = (T * P_B) * P_A := by rw [hTsupp]
      _ = T * (P_B * P_A) := by rw [mul_assoc]
      _ = 0 := by rw [hBA, mul_zero]
  have hTY : T * blockHypercharge ω P_A P_B = T := by
    unfold blockHypercharge
    rw [mul_sub, mul_smul_comm, hTsupp, hTA, smul_zero, sub_zero]
  have horth : (ω (T * blockHypercharge ω P_A P_B)).re = 0 := by
    rw [hTY, hTtr, Complex.zero_re]
  have hpyth : gnsNormSq ω (T + blockHypercharge ω P_A P_B) =
      gnsNormSq ω T + gnsNormSq ω (blockHypercharge ω P_A P_B) :=
    gnsNormSq_add_of_ortho hTsa hYsa horth
  have hTnorm : gnsNormSq ω T = (ω P_B).re := by
    unfold gnsNormSq; rw [hTsa.star_eq, hTsq]
  have hYnorm : gnsNormSq ω (blockHypercharge ω P_A P_B) =
      (ω P_B).re + (ω P_B).re * (ω P_B).re / (ω P_A).re := by
    have hsq : star (blockHypercharge ω P_A P_B) * blockHypercharge ω P_A P_B =
        P_B + (((ω P_B).re / (ω P_A).re * ((ω P_B).re / (ω P_A).re) : ℝ) : ℂ) • P_A := by
      rw [hYsa.star_eq]; unfold blockHypercharge
      rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        hPB.1, hPA.1, hBA, hAB, smul_zero, sub_zero, zero_sub, sub_neg_eq_add, hrat,
        ← Complex.ofReal_mul]
    unfold gnsNormSq
    rw [hsq, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hAne]
  have hk1 : normRatio ω T (blockHypercharge ω P_A P_B) = 1 + (ω P_B).re / (ω P_A).re := by
    unfold normRatio; rw [hYnorm, hTnorm]; field_simp [hAne, hBne]
  have hden_pos : 0 < 2 * (ω P_A).re + (ω P_B).re := by linarith
  have hden_ne : 2 * (ω P_A).re + (ω P_B).re ≠ 0 := ne_of_gt hden_pos
  have hsw : mixingAngle ω T (blockHypercharge ω P_A P_B) =
      (ω P_A).re / (2 * (ω P_A).re + (ω P_B).re) := by
    unfold mixingAngle; rw [hpyth, hTnorm, hYnorm]; field_simp [hAne, hBne, hden_ne]; ring
  have hrel : mixingAngle ω T (blockHypercharge ω P_A P_B) =
      1 / (1 + normRatio ω T (blockHypercharge ω P_A P_B)) := by
    rw [hsw, hk1]; field_simp [hAne, hden_ne]; ring
  refine ⟨hωY, horth, hpyth, hk1, hrel, ?_, ?_, ?_⟩
  · rw [hk1]; have hpos : 0 < (ω P_B).re / (ω P_A).re := div_pos hBpos hApos; linarith
  · rw [hsw]; exact div_pos hApos hden_pos
  · have hlt : mixingAngle ω T (blockHypercharge ω P_A P_B) < (2 : ℝ)⁻¹ := by
      rw [hsw, div_lt_iff₀ hden_pos]; linarith
    linarith

/-- `blockHypercharge`, `normRatio`, and `mixingAngle` are invariant under any `ω`-preserving
`*-endomorphism` `Φ`. -/
theorem block_mixing_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) {P_A P_B T : B.Alg}
    (_hA : ω P_A ≠ 0) (_hT : gnsNormSq ω T ≠ 0)
    (_hTY : gnsNormSq ω (T + blockHypercharge ω P_A P_B) ≠ 0) :
    blockHypercharge ω (Φ P_A) (Φ P_B) = Φ (blockHypercharge ω P_A P_B) ∧
    normRatio ω (Φ T) (blockHypercharge ω (Φ P_A) (Φ P_B)) =
      normRatio ω T (blockHypercharge ω P_A P_B) ∧
    mixingAngle ω (Φ T) (blockHypercharge ω (Φ P_A) (Φ P_B)) =
      mixingAngle ω T (blockHypercharge ω P_A P_B) := by
  have hY : blockHypercharge ω (Φ P_A) (Φ P_B) = Φ (blockHypercharge ω P_A P_B) := by
    simp only [blockHypercharge, hinv, map_sub, map_smul]
  refine ⟨hY, ?_, ?_⟩
  · unfold normRatio
    rw [hY, gnsNormSq_starAlgHom_of_invariant hinv, gnsNormSq_starAlgHom_of_invariant hinv]
  · unfold mixingAngle
    rw [hY, ← map_add, gnsNormSq_starAlgHom_of_invariant hinv,
      gnsNormSq_starAlgHom_of_invariant hinv]

/-- Increasing the projection weight ratio `(ω P_B).re / (ω P_A).re` increases `normRatio` and
decreases `mixingAngle`. -/
theorem block_mixing_running_of_ratio_lt {ω₁ ω₂ : B.Alg →ₚ[ℂ] ℂ} {P_A P_B T : B.Alg}
    (hPA : IsProjection P_A) (hPB : IsProjection P_B) (hAB : P_A * P_B = 0)
    (hA1 : 0 < (ω₁ P_A).re) (hB1 : 0 < (ω₁ P_B).re)
    (hA2 : 0 < (ω₂ P_A).re) (hB2 : 0 < (ω₂ P_B).re)
    (hTsa : IsSelfAdjoint T) (hTsq : T * T = P_B) (hTsupp : T * P_B = T)
    (hT1 : ω₁ T = 0) (hT2 : ω₂ T = 0)
    (hrat : (ω₁ P_B).re * (ω₂ P_A).re < (ω₂ P_B).re * (ω₁ P_A).re) :
    normRatio ω₁ T (blockHypercharge ω₁ P_A P_B) <
      normRatio ω₂ T (blockHypercharge ω₂ P_A P_B) ∧
    mixingAngle ω₂ T (blockHypercharge ω₂ P_A P_B) <
      mixingAngle ω₁ T (blockHypercharge ω₁ P_A P_B) := by
  have hm1 := block_mixing_laws hPA hPB hAB hA1 hB1 hTsa hTsq hTsupp hT1
  have hm2 := block_mixing_laws hPA hPB hAB hA2 hB2 hTsa hTsq hTsupp hT2
  have hdiv : (ω₁ P_B).re / (ω₁ P_A).re < (ω₂ P_B).re / (ω₂ P_A).re :=
    (div_lt_div_iff₀ hA1 hA2).mpr hrat
  have hnr : normRatio ω₁ T (blockHypercharge ω₁ P_A P_B) <
      normRatio ω₂ T (blockHypercharge ω₂ P_A P_B) := by
    rw [hm1.2.2.2.1, hm2.2.2.2.1]; linarith
  have hma : mixingAngle ω₂ T (blockHypercharge ω₂ P_A P_B) <
      mixingAngle ω₁ T (blockHypercharge ω₁ P_A P_B) := by
    rw [hm1.2.2.2.2.1, hm2.2.2.2.2.1]
    have hpos1 : 0 < 1 + normRatio ω₁ T (blockHypercharge ω₁ P_A P_B) := by
      linarith [hm1.2.2.2.2.2.1]
    have hpos2 : 0 < 1 + normRatio ω₂ T (blockHypercharge ω₂ P_A P_B) := by
      linarith [hm2.2.2.2.2.2.1]
    rw [one_div, one_div]
    exact inv_strictAnti₀ hpos1 (by linarith)
  exact ⟨hnr, hma⟩

end GeneralMixing

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a faithful state `ω` invariant under a proper injective
`*-endomorphism` `α`, complementary projections `P_A, P_B`, a traceless centralizer involution `T`
supported on `P_B`, and a centralizer Hamiltonian `H` acting nontrivially on `P_A` while both `α`
and `heisenbergEvol H hH` preserve `mixingAngle`. -/
theorem exists_block_mixing_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (P_A P_B T H : B.Alg)
      (hH : IsSelfAdjoint H),
      ω 1 = 1 ∧ IsFaithful ω ∧
      (∀ x : B.Alg, ω (α x) = ω x) ∧ Function.Injective α ∧ ¬ Function.Surjective α ∧
      IsProjection P_A ∧ IsProjection P_B ∧ P_A * P_B = 0 ∧ P_A + P_B = 1 ∧
      T ∈ stateCentralizer ω ∧ T * T = P_B ∧ T * P_B = T ∧ ω T = 0 ∧
      H ∈ stateCentralizer ω ∧
      heisenbergEvol H hH P_A ≠ P_A ∧
      ω (blockHypercharge ω P_A P_B) = 0 ∧
      1 < normRatio ω T (blockHypercharge ω P_A P_B) ∧
      0 < mixingAngle ω T (blockHypercharge ω P_A P_B) ∧
      mixingAngle ω T (blockHypercharge ω P_A P_B) <
        1 - mixingAngle ω T (blockHypercharge ω P_A P_B) ∧
      mixingAngle ω (α T) (blockHypercharge ω (α P_A) (α P_B)) =
        mixingAngle ω T (blockHypercharge ω P_A P_B) ∧
      mixingAngle ω (heisenbergEvol H hH T)
          (blockHypercharge ω (heisenbergEvol H hH P_A) (heisenbergEvol H hH P_B)) =
        mixingAngle ω T (blockHypercharge ω P_A P_B) := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, α, P_A, P_B, e, _, hω1, hfaith, hinv, hnsurj, hα_cent, _,
      hPA, hPB, hAB, hsum, he_star, hstar_e, he_sq, hPA_cent, hPB_cent, he_cent,
      _, hApos, _, hBpos, hωe, _, hPBα, _, _, hωPBα, _⟩
  have hωA_ne : ω P_A ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hApos; exact lt_irrefl 0 hApos
  have hse_sq : star e * star e = 0 := by
    have h := congrArg star he_sq; simpa [star_mul] using h
  -- Non-commuting centralizer Hamiltonian H = e + star e
  let H : B.Alg := e + star e
  have hHsa : IsSelfAdjoint H := by
    change star (e + star e) = e + star e
    rw [star_add, star_star, add_comm]
  have hHcent : H ∈ stateCentralizer ω := add_mem he_cent (star_mem he_cent)
  have hHsq : H * H = 1 := by
    dsimp only [H]
    rw [add_mul, mul_add, mul_add, he_sq, he_star, hstar_e, hse_sq, zero_add, add_zero, hsum]
  have hωse : ω (star e) = 0 := by rw [posMap_star ω, hωe, star_zero]
  have hωH : ω H = 0 := by dsimp only [H]; rw [map_add, hωe, hωse, add_zero]
  -- Traceless self-adjoint involution T = P_B * α H supported on P_B
  let T : B.Alg := P_B * α H
  have hTsa : IsSelfAdjoint T := by
    change star (P_B * α H) = P_B * α H
    rw [star_mul, ← map_star, hHsa.star_eq, hPB.2.star_eq, ← hPBα]
  have hTsq : T * T = P_B := by
    dsimp only [T]
    calc (P_B * α H) * (P_B * α H) = P_B * (α H * P_B) * α H := by simp only [mul_assoc]
      _ = (P_B * P_B) * (α H * α H) := by rw [← hPBα]; simp only [mul_assoc]
      _ = P_B * α (H * H) := by rw [hPB.1, ← map_mul]
      _ = P_B := by rw [hHsq, map_one, mul_one]
  have hTsupp : T * P_B = T := by
    dsimp only [T]
    calc (P_B * α H) * P_B = P_B * (α H * P_B) := by rw [mul_assoc]
      _ = (P_B * P_B) * α H := by rw [← hPBα, ← mul_assoc]
      _ = P_B * α H := by rw [hPB.1]
  have hTcent : T ∈ stateCentralizer ω := mul_mem hPB_cent (hα_cent H hHcent)
  have hTtr : ω T = 0 := by dsimp only [T]; rw [hωPBα, hωH, mul_zero]
  -- Prove heisenbergEvol H hHsa P_A ≠ P_A via spectral projections of H
  have hHevol_ne : heisenbergEvol H hHsa P_A ≠ P_A := by
    intro hfix
    have hcomm : unitaryEvol H * P_A = P_A * unitaryEvol H := by
      have h := congrArg (· * unitaryEvol H) hfix
      simp only [heisenbergEvol_apply, mul_assoc, unitaryEvol_neg_mul, mul_one] at h
      exact h
    let Qp : B.Alg := ((2 : ℂ)⁻¹) • (1 + H)
    let Qm : B.Alg := ((2 : ℂ)⁻¹) • (1 - H)
    have hHQp : H * Qp = Qp := by
      dsimp only [Qp]; rw [mul_smul_comm, mul_add, mul_one, hHsq, add_comm]
    have hHQm : H * Qm = -Qm := by
      dsimp only [Qm]; rw [mul_smul_comm, mul_sub, mul_one, hHsq, ← smul_neg, neg_sub]
    have hQpH : Qp * H = Qp := by
      dsimp only [Qp]; rw [smul_mul_assoc, add_mul, one_mul, hHsq, add_comm]
    have hpow_p : ∀ n : ℕ, Qp * (Complex.I • H) ^ n = (Complex.I ^ n) • Qp := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_smul_comm, hQpH, smul_smul, pow_succ]
    have hpow_m : ∀ n : ℕ, (Complex.I • H) ^ n * Qm = ((-Complex.I) ^ n) • Qm := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc, ih, mul_smul_comm, smul_mul_assoc, hHQm, smul_neg, ← neg_smul,
          smul_smul, pow_succ', mul_comm (-Complex.I)]
    let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
    let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
    have hhasH : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (Complex.I • H) ^ n)
        (unitaryEvol H) := by
      unfold unitaryEvol; rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) (Complex.I • H)).hasSum
    have hhasI : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (Complex.I : ℂ) ^ n)
        (Complex.exp Complex.I) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) (Complex.I : ℂ)).hasSum
    have hhasNI : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (-Complex.I : ℂ) ^ n)
        (Complex.exp (-Complex.I)) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) (-Complex.I : ℂ)).hasSum
    have hexp_p : Qp * unitaryEvol H = Complex.exp Complex.I • Qp := by
      have hs1 := hhasH.mul_left Qp
      have hs2 := hhasI.smul_const Qp
      have heq_f : (fun n : ℕ ↦ Qp * ((n.factorial : ℂ)⁻¹ • (Complex.I • H) ^ n)) =
          (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (Complex.I : ℂ) ^ n) • Qp) := by
        funext n; rw [mul_smul_comm, hpow_p n, smul_smul, smul_eq_mul]
      rw [heq_f] at hs1; exact hs1.unique hs2
    have hexp_m : unitaryEvol H * Qm = Complex.exp (-Complex.I) • Qm := by
      have hs1 := hhasH.mul_right Qm
      have hs2 := hhasNI.smul_const Qm
      have heq_f : (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (Complex.I • H) ^ n) * Qm) =
          (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (-Complex.I : ℂ) ^ n) • Qm) := by
        funext n; rw [smul_mul_assoc, hpow_m n, smul_smul, smul_eq_mul]
      rw [heq_f] at hs1; exact hs1.unique hs2
    have hscal : Complex.exp Complex.I • (Qp * P_A * Qm) =
        Complex.exp (-Complex.I) • (Qp * P_A * Qm) := by
      calc Complex.exp Complex.I • (Qp * P_A * Qm)
          = (Complex.exp Complex.I • Qp) * P_A * Qm := by
              rw [smul_mul_assoc (Complex.exp Complex.I), smul_mul_assoc (Complex.exp Complex.I)]
        _ = (Qp * unitaryEvol H) * P_A * Qm := by rw [hexp_p]
        _ = Qp * (unitaryEvol H * P_A) * Qm := by simp only [mul_assoc]
        _ = Qp * (P_A * unitaryEvol H) * Qm := by rw [hcomm]
        _ = Qp * P_A * (unitaryEvol H * Qm) := by simp only [mul_assoc]
        _ = Complex.exp (-Complex.I) • (Qp * P_A * Qm) := by
              rw [hexp_m, mul_smul_comm]
    have hePA : e * P_A = 0 := by rw [← he_star, ← mul_assoc, he_sq, zero_mul]
    have hPAse : P_A * star e = 0 := by
      have h := congrArg star hePA; simpa [star_mul, hPA.2.star_eq] using h
    have hPA_H_PA : P_A * H * P_A = 0 := by
      dsimp only [H]
      rw [mul_add, add_mul, mul_assoc P_A e P_A, hePA, mul_zero, hPAse, zero_mul, add_zero]
    have hcorn : P_A * (Qp * P_A * Qm) * P_A = ((4 : ℂ)⁻¹) • P_A := by
      dsimp only [Qp, Qm]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      have h14 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
      rw [h14]
      congr 1
      have hL : P_A * (1 + H) * P_A = P_A := by
        rw [mul_add, mul_one, add_mul, hPA.1, hPA_H_PA, add_zero]
      have hR : P_A * (1 - H) * P_A = P_A := by
        rw [mul_sub, mul_one, sub_mul, hPA.1, hPA_H_PA, sub_zero]
      calc P_A * ((1 + H) * P_A * (1 - H)) * P_A
          = (P_A * (1 + H) * P_A) * (P_A * (1 - H) * P_A) := by
              have hP2 : P_A * P_A = P_A := hPA.1
              simp only [mul_assoc]
              rw [← mul_assoc P_A P_A, hP2]
        _ = P_A := by rw [hL, hR, hPA.1]
    have hexp_eq : Complex.exp Complex.I = Complex.exp (-Complex.I) := by
      have h := congrArg (fun a : B.Alg ↦ ω (P_A * a * P_A)) hscal
      simp only [mul_smul_comm, smul_mul_assoc, map_smul, hcorn, smul_eq_mul] at h
      have hnz : (4 : ℂ)⁻¹ * ω P_A ≠ 0 := mul_ne_zero (by norm_num) hωA_ne
      exact mul_right_cancel₀ hnz (by linear_combination h)
    rcases Complex.exp_eq_exp_iff_exists_int.mp hexp_eq with ⟨k, hk⟩
    have hre : (2 : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [Complex.I_im, Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.mul_re,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.re_ofNat, Complex.im_ofNat] at him
      linarith
    have hpi : (1 : ℝ) = (k : ℝ) * Real.pi := by linarith
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      nlinarith
    · simp at hpi
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      nlinarith
  have hmix := block_mixing_laws hPA hPB hAB hApos hBpos hTsa hTsq hTsupp hTtr
  have hinj : Function.Injective α := fun a b hab ↦
    sub_eq_zero.mp (norm_eq_zero.mp (by
      rw [← starAlgHom_isometric α, map_sub, hab, sub_self, norm_zero]))
  have hTnorm_ne : gnsNormSq ω T ≠ 0 := by
    have hTn : gnsNormSq ω T = (ω P_B).re := by unfold gnsNormSq; rw [hTsa.star_eq, hTsq]
    rw [hTn]; exact ne_of_gt hBpos
  have hTYnorm_ne : gnsNormSq ω (T + blockHypercharge ω P_A P_B) ≠ 0 := by
    rw [hmix.2.2.1]
    have hTn : gnsNormSq ω T = (ω P_B).re := by unfold gnsNormSq; rw [hTsa.star_eq, hTsq]
    have hYnn : 0 ≤ gnsNormSq ω (blockHypercharge ω P_A P_B) := gnsNormSq_nonneg ω _
    linarith
  have hα := block_mixing_starAlgHom_of_invariant (Φ := α) hinv hωA_ne hTnorm_ne hTYnorm_ne
  have hH := block_mixing_starAlgHom_of_invariant (Φ := (heisenbergEvol H hHsa).toStarAlgHom)
    (posMap_heisenbergEvol hHcent hHsa) hωA_ne hTnorm_ne hTYnorm_ne
  exact ⟨ω, α, P_A, P_B, T, H, hHsa, hω1, hfaith, hinv, hinj, hnsurj,
    hPA, hPB, hAB, hsum,
    hTcent, hTsq, hTsupp, hTtr, hHcent, hHevol_ne, hmix.1, hmix.2.2.2.2.2.1,
    hmix.2.2.2.2.2.2.1, hmix.2.2.2.2.2.2.2, hα.2.2, hH.2.2⟩

/-- Every `BoundedSystem` admits an asymmetric RG-fixed state `ω`, a non-fixed state `ψ`,
orthogonal projections `P_A, P_B`, and a traceless self-adjoint involution `T` supported on `P_B`
such that two steps of `rgPullback (weightedCoarseMap s₁ s₂ ω)` increase `normRatio` and decrease
`mixingAngle` to the IR fixed-point value. -/
theorem exists_rg_running_block_mixing_witness :
    ∃ (s₁ s₂ P_A P_B T : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P_A ∧ IsProjection P_B ∧ P_A * P_B = 0 ∧
      IsSelfAdjoint T ∧ T * T = P_B ∧ T * P_B = T ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ ≠ ψ ∧
      let L := B.weightedCoarseMap s₁ s₂ ω
      let ψ₁ := B.rgPullback L ψ
      let ψ₂ := B.rgPullback L ψ₁
      normRatio ψ T (blockHypercharge ψ P_A P_B) <
        normRatio ψ₁ T (blockHypercharge ψ₁ P_A P_B) ∧
      normRatio ψ₁ T (blockHypercharge ψ₁ P_A P_B) <
        normRatio ψ₂ T (blockHypercharge ψ₂ P_A P_B) ∧
      normRatio ψ₂ T (blockHypercharge ψ₂ P_A P_B) =
        normRatio ω T (blockHypercharge ω P_A P_B) ∧
      0 < mixingAngle ω T (blockHypercharge ω P_A P_B) ∧
      mixingAngle ω T (blockHypercharge ω P_A P_B) =
        mixingAngle ψ₂ T (blockHypercharge ψ₂ P_A P_B) ∧
      mixingAngle ψ₂ T (blockHypercharge ψ₂ P_A P_B) <
        mixingAngle ψ₁ T (blockHypercharge ψ₁ P_A P_B) ∧
      mixingAngle ψ₁ T (blockHypercharge ψ₁ P_A P_B) <
        mixingAngle ψ T (blockHypercharge ψ P_A P_B) := by
  rcases B.exists_asymmetric_rg_flow_witness with
    ⟨s₁, s₂, _, ω, _, h1, h2, hsum, _, _, hω1, _, hw1_pos, hw1_lt_w2, hw2_lt1, hωfix, _⟩
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  let P_A : B.Alg := s₁ * P₁ * star s₁
  let P_B : B.Alg := P₂
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : P₁ * P₁ = P₁ := by
      dsimp only [P₁]
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    have hprod : P₁ * P₂ = 0 := by
      have h := congrArg (fun u ↦ P₁ * u) hsum
      rw [mul_add, mul_one, hP1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * P₂) * s₂ := by dsimp only [P₁, P₂]; simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  have hP₁_proj : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hPB : IsProjection P_B :=
    ⟨by dsimp only [P_B, P₂]
        calc s₂ * star s₂ * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by
              simp only [mul_assoc]
          _ = s₂ * star s₂ := by rw [h2, mul_one],
     by change star (s₂ * star s₂) = s₂ * star s₂; rw [star_mul, star_star]⟩
  have hPA : IsProjection P_A :=
    ⟨by dsimp only [P_A, P₁]
        have hmid : star s₁ * ((star s₁ * s₁) * s₁) = 1 := by rw [h1, one_mul, h1]
        calc (s₁ * (s₁ * star s₁) * star s₁) * (s₁ * (s₁ * star s₁) * star s₁)
            = s₁ * s₁ * (star s₁ * ((star s₁ * s₁) * s₁)) * star s₁ * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * (s₁ * star s₁) * star s₁ := by rw [hmid, mul_one]; simp only [mul_assoc],
     by change star (s₁ * P₁ * star s₁) = s₁ * P₁ * star s₁
        rw [star_mul, star_mul, star_star, hP₁_proj.2.star_eq]
        dsimp only [P₁]; simp only [mul_assoc]⟩
  have hAB : P_A * P_B = 0 := by
    dsimp only [P_A, P_B, P₁, P₂]
    calc s₁ * (s₁ * star s₁) * star s₁ * (s₂ * star s₂)
        = s₁ * (s₁ * star s₁) * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  let e : B.Alg := s₁ * star s₂
  let H : B.Alg := e + star e
  let T : B.Alg := s₂ * H * star s₂
  have hHsa : IsSelfAdjoint H := by
    change star (e + star e) = e + star e
    rw [star_add, star_star, add_comm]
  have hHsq : H * H = 1 := by
    dsimp only [H, e]
    have he1 : (s₁ * star s₂) * (s₁ * star s₂) = 0 := by
      calc (s₁ * star s₂) * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    have he2 : star (s₁ * star s₂) * star (s₁ * star s₂) = 0 := by
      have h := congrArg star he1; simpa [star_mul] using h
    have he3 : (s₁ * star s₂) * star (s₁ * star s₂) = s₁ * star s₁ := by
      rw [star_mul, star_star]
      calc (s₁ * star s₂) * (s₂ * star s₁) = s₁ * (star s₂ * s₂) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h2, mul_one]
    have he4 : star (s₁ * star s₂) * (s₁ * star s₂) = s₂ * star s₂ := by
      rw [star_mul, star_star]
      calc (s₂ * star s₁) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by
            simp only [mul_assoc]
        _ = s₂ * star s₂ := by rw [h1, mul_one]
    rw [add_mul, mul_add, mul_add, he1, he2, he3, he4, zero_add, add_zero, hsum]
  have hTsa : IsSelfAdjoint T := by
    change star (s₂ * H * star s₂) = s₂ * H * star s₂
    rw [star_mul, star_mul, star_star, hHsa.star_eq, mul_assoc]
  have hTsq : T * T = P_B := by
    dsimp only [T, P_B, P₂]
    calc (s₂ * H * star s₂) * (s₂ * H * star s₂)
        = s₂ * H * (star s₂ * s₂) * H * star s₂ := by simp only [mul_assoc]
      _ = s₂ * (H * H) * star s₂ := by rw [h2, mul_one]; simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [hHsq, mul_one]
  have hTsupp : T * P_B = T := by
    dsimp only [T, P_B, P₂]
    calc (s₂ * H * star s₂) * (s₂ * star s₂)
        = s₂ * H * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = s₂ * H * star s₂ := by rw [h2, mul_one]
  rcases B.weighted_pair_kms h1 h2 hsum hωfix with ⟨hωc11, hωc22, hωc12, hωc21, _, _, _, _⟩
  let w₁ : ℂ := ω P₁
  let w₂ : ℂ := ω P₂
  have hw2_pos : 0 < w₂.re := lt_trans hw1_pos hw1_lt_w2
  have hw₁_eq : w₁ = (w₁.re : ℂ) := posMap_proj_eq_ofReal ω hP₁_proj
  have hw₂_eq : w₂ = (w₂.re : ℂ) := posMap_proj_eq_ofReal ω hPB
  have hw₁_ne : w₁ ≠ 0 := by rw [hw₁_eq]; exact Complex.ofReal_ne_zero.mpr hw1_pos.ne'
  have hw₂_ne : w₂ ≠ 0 := by rw [hw₂_eq]; exact Complex.ofReal_ne_zero.mpr hw2_pos.ne'
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂, P₁, P₂]; rw [← map_add, hsum, hω1]
  let c₁ : ℂ := ((w₂.re / w₁.re : ℝ) : ℂ)
  let c₂ : ℂ := ((w₁.re / w₂.re : ℝ) : ℂ)
  have hc₁_eq : c₁ = w₂ / w₁ := by
    dsimp only [c₁]; conv_rhs => rw [hw₁_eq, hw₂_eq]
    push_cast; rfl
  have hc₂_eq : c₂ = w₁ / w₂ := by
    dsimp only [c₂]; conv_rhs => rw [hw₁_eq, hw₂_eq]
    push_cast; rfl
  let ψ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ c₁ * ω (P₁ * x * P₁) + c₂ * ω (P₂ * x * P₂)
          map_add' := fun x y ↦ by
            simp only [mul_add, add_mul, map_add]; ring
          map_smul' := fun k x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := by
        intro x y hxy
        rw [StarOrderedRing.le_iff] at hxy
        rcases hxy with ⟨p, hp, rfl⟩
        change c₁ * ω (P₁ * x * P₁) + c₂ * ω (P₂ * x * P₂) ≤
          c₁ * ω (P₁ * (x + p) * P₁) + c₂ * ω (P₂ * (x + p) * P₂)
        have hsplit :
            c₁ * ω (P₁ * (x + p) * P₁) + c₂ * ω (P₂ * (x + p) * P₂) =
            (c₁ * ω (P₁ * x * P₁) + c₂ * ω (P₂ * x * P₂)) +
              (c₁ * ω (P₁ * p * P₁) + c₂ * ω (P₂ * p * P₂)) := by
          simp only [mul_add, add_mul, map_add]; ring
        rw [hsplit]
        clear hsplit
        refine le_add_of_nonneg_right (add_nonneg ?_ ?_)
        · have hPpP : (0 : B.Alg) ≤ P₁ * p * P₁ := by
            induction hp using AddSubmonoid.closure_induction with
            | mem _ ha =>
              rcases ha with ⟨a, rfl⟩
              have heq : P₁ * (star a * a) * P₁ = star (a * P₁) * (a * P₁) := by
                rw [star_mul, hP₁_proj.2.star_eq]; simp only [mul_assoc]
              rw [heq]; exact star_mul_self_nonneg _
            | zero => simp
            | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_nonneg ha hb
          have hz := posMap_nonneg ω hPpP
          rw [Complex.le_def] at hz ⊢
          refine ⟨?_, ?_⟩
          · dsimp only [c₁]
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact mul_nonneg (div_nonneg hw2_pos.le hw1_pos.le) hz.1
          · dsimp only [c₁]
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hz.2,
              Complex.zero_im, mul_zero]
        · have hPpP : (0 : B.Alg) ≤ P₂ * p * P₂ := by
            induction hp using AddSubmonoid.closure_induction with
            | mem _ ha =>
              rcases ha with ⟨a, rfl⟩
              have hP₂_star : star P₂ = P₂ := hPB.2.star_eq
              have heq : P₂ * (star a * a) * P₂ = star (a * P₂) * (a * P₂) := by
                rw [star_mul, hP₂_star]; simp only [mul_assoc]
              rw [heq]; exact star_mul_self_nonneg _
            | zero => simp
            | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_nonneg ha hb
          have hz := posMap_nonneg ω hPpP
          rw [Complex.le_def] at hz ⊢
          refine ⟨?_, ?_⟩
          · dsimp only [c₂]
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact mul_nonneg (div_nonneg hw1_pos.le hw2_pos.le) hz.1
          · dsimp only [c₂]
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hz.2,
              Complex.zero_im, mul_zero] }
  have hP₁P₂ : P₁ * P₂ = 0 := by
    dsimp only [P₁, P₂]
    calc s₁ * star s₁ * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hP₂P₁ : P₂ * P₁ = 0 := by
    dsimp only [P₁, P₂]
    calc s₂ * star s₂ * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hψ1 : ψ 1 = 1 := by
    change c₁ * ω (P₁ * 1 * P₁) + c₂ * ω (P₂ * 1 * P₂) = 1
    rw [mul_one, mul_one, hP₁_proj.1, hPB.1, hc₁_eq, hc₂_eq]
    change (w₂ / w₁) * w₁ + (w₁ / w₂) * w₂ = 1
    rw [div_mul_cancel₀ _ hw₁_ne, div_mul_cancel₀ _ hw₂_ne, add_comm, hw_sum]
  have hψP₁ : ψ P₁ = w₂ := by
    change c₁ * ω (P₁ * P₁ * P₁) + c₂ * ω (P₂ * P₁ * P₂) = w₂
    rw [hP₁_proj.1, hP₁_proj.1, hP₂P₁, zero_mul, map_zero, mul_zero, add_zero, hc₁_eq]
    exact div_mul_cancel₀ _ hw₁_ne
  have hψPB : ψ P_B = w₁ := by
    change c₁ * ω (P₁ * P₂ * P₁) + c₂ * ω (P₂ * P₂ * P₂) = w₁
    rw [hP₁P₂, zero_mul, map_zero, mul_zero, zero_add, hPB.1, hPB.1, hc₂_eq]
    exact div_mul_cancel₀ _ hw₂_ne
  have hP₁PA : P₁ * P_A * P₁ = P_A := by
    dsimp only [P_A, P₁]
    calc (s₁ * star s₁) * (s₁ * (s₁ * star s₁) * star s₁) * (s₁ * star s₁)
        = s₁ * (star s₁ * s₁) * (s₁ * star s₁) * (star s₁ * s₁) * star s₁ := by
          simp only [mul_assoc]
      _ = s₁ * (s₁ * star s₁) * star s₁ := by rw [h1, mul_one, mul_one]
  have hP₂PA : P₂ * P_A * P₂ = 0 := by
    dsimp only [P_A, P₁, P₂]
    calc (s₂ * star s₂) * (s₁ * (s₁ * star s₁) * star s₁) * (s₂ * star s₂)
        = s₂ * (star s₂ * s₁) * (s₁ * star s₁) * star s₁ * (s₂ * star s₂) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul, zero_mul]
  have hωPA : ω P_A = w₁ * w₁ := by dsimp only [P_A, w₁]; exact hωc11 P₁
  have hψPA : ψ P_A = w₁ * w₂ := by
    change c₁ * ω (P₁ * P_A * P₁) + c₂ * ω (P₂ * P_A * P₂) = w₁ * w₂
    rw [hP₁PA, hP₂PA, map_zero, mul_zero, add_zero, hωPA, hc₁_eq]
    field_simp [hw₁_ne]
  let L := B.weightedCoarseMap s₁ s₂ ω
  let ψ₁ := B.rgPullback L ψ
  let ψ₂ := B.rgPullback L ψ₁
  have hL1 : L 1 = 1 := B.weightedCoarseMap_one h1 h2 hsum hω1
  have hLP₁ : L P₁ = w₁ • (1 : B.Alg) := by
    dsimp only [L, w₁]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * P₁ * s₁ = 1 := by
      dsimp only [P₁]
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    have hb : star s₂ * P₁ * s₂ = 0 := by
      dsimp only [P₁]
      calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [ha, hb, smul_zero, add_zero]
  have hLPB : L P_B = w₂ • (1 : B.Alg) := by
    dsimp only [L, w₂, P_B]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * P₂ * s₁ = 0 := by
      dsimp only [P₂]
      calc star s₁ * (s₂ * star s₂) * s₁ = (star s₁ * s₂) * (star s₂ * s₁) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul]
    have hb : star s₂ * P₂ * s₂ = 1 := by
      dsimp only [P₂]
      calc star s₂ * (s₂ * star s₂) * s₂ = (star s₂ * s₂) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one]
    rw [ha, hb, smul_zero, zero_add]
  have hLPA : L P_A = w₁ • P₁ := by
    dsimp only [L, w₁]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * P_A * s₁ = P₁ := by
      dsimp only [P_A, P₁]
      calc star s₁ * (s₁ * (s₁ * star s₁) * star s₁) * s₁
          = (star s₁ * s₁) * (s₁ * star s₁) * (star s₁ * s₁) := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, one_mul, mul_one]
    have hb : star s₂ * P_A * s₂ = 0 := by
      dsimp only [P_A, P₁]
      calc star s₂ * (s₁ * (s₁ * star s₁) * star s₁) * s₂
          = (star s₂ * s₁) * (s₁ * star s₁) * (star s₁ * s₂) := by simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul, zero_mul]
    rw [ha, hb, smul_zero, add_zero]
  have hLT : L T = w₂ • H := by
    dsimp only [L, w₂, T]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * (s₂ * H * star s₂) * s₁ = 0 := by
      calc star s₁ * (s₂ * H * star s₂) * s₁ = (star s₁ * s₂) * H * (star s₂ * s₁) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul, zero_mul]
    have hb : star s₂ * (s₂ * H * star s₂) * s₂ = H := by
      calc star s₂ * (s₂ * H * star s₂) * s₂ = (star s₂ * s₂) * H * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = H := by rw [h2, one_mul, mul_one]
    rw [ha, hb, smul_zero, zero_add]
  have hLH : L H = 0 := by
    dsimp only [L, H, e]; rw [weightedCoarseMap_apply]
    have hse : star (s₁ * star s₂) = s₂ * star s₁ := by rw [star_mul, star_star]
    rw [hse]
    have ha : star s₁ * (s₁ * star s₂ + s₂ * star s₁) * s₁ = 0 := by
      rw [mul_add, add_mul]
      have h1' : star s₁ * (s₁ * star s₂) * s₁ = 0 := by
        calc star s₁ * (s₁ * star s₂) * s₁ = (star s₁ * s₁) * (star s₂ * s₁) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero]
      have h2' : star s₁ * (s₂ * star s₁) * s₁ = 0 := by
        calc star s₁ * (s₂ * star s₁) * s₁ = (star s₁ * s₂) * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul]
      rw [h1', h2', add_zero]
    have hb : star s₂ * (s₁ * star s₂ + s₂ * star s₁) * s₂ = 0 := by
      rw [mul_add, add_mul]
      have h1' : star s₂ * (s₁ * star s₂) * s₂ = 0 := by
        calc star s₂ * (s₁ * star s₂) * s₂ = (star s₂ * s₁) * (star s₂ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul]
      have h2' : star s₂ * (s₂ * star s₁) * s₂ = 0 := by
        calc star s₂ * (s₂ * star s₁) * s₂ = (star s₂ * s₂) * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero]
      rw [h1', h2', add_zero]
    rw [ha, hb, smul_zero, smul_zero, add_zero]
  have hωT : ω T = 0 := by
    have h := (B.rgPullback_fixed_iff.mp hωfix) T
    have h2' := (B.rgPullback_fixed_iff.mp hωfix) (L T)
    rw [← h, ← h2', hLT, map_smul, hLH, smul_zero, map_zero]
  have hψT : ψ T = 0 := by
    have hP₁T : P₁ * T * P₁ = 0 := by
      dsimp only [P₁, T]
      calc (s₁ * star s₁) * (s₂ * H * star s₂) * (s₁ * star s₁)
          = s₁ * (star s₁ * s₂) * H * star s₂ * (s₁ * star s₁) := by simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul, zero_mul]
    have hP₂T : P₂ * T * P₂ = T := by
      dsimp only [P₂, T]
      calc (s₂ * star s₂) * (s₂ * H * star s₂) * (s₂ * star s₂)
          = s₂ * (star s₂ * s₂) * H * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
        _ = s₂ * H * star s₂ := by rw [h2, mul_one, mul_one]
    change c₁ * ω (P₁ * T * P₁) + c₂ * ω (P₂ * T * P₂) = 0
    rw [hP₁T, hP₂T, map_zero, hωT, mul_zero, mul_zero, add_zero]
  have hψH : ψ H = 0 := by
    have hse : star e = s₂ * star s₁ := by dsimp only [e]; rw [star_mul, star_star]
    have hP₁H : P₁ * H * P₁ = 0 := by
      dsimp only [P₁, H]; rw [hse]; dsimp only [e]
      rw [mul_add, add_mul]
      have ha : (s₁ * star s₁) * (s₁ * star s₂) * (s₁ * star s₁) = 0 := by
        calc (s₁ * star s₁) * (s₁ * star s₂) * (s₁ * star s₁)
            = s₁ * (star s₁ * s₁) * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero, zero_mul]
      have hb : (s₁ * star s₁) * (s₂ * star s₁) * (s₁ * star s₁) = 0 := by
        calc (s₁ * star s₁) * (s₂ * star s₁) * (s₁ * star s₁)
            = s₁ * (star s₁ * s₂) * star s₁ * (s₁ * star s₁) := by simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
      rw [ha, hb, add_zero]
    have hP₂H : P₂ * H * P₂ = 0 := by
      dsimp only [P₂, H]; rw [hse]; dsimp only [e]
      rw [mul_add, add_mul]
      have ha : (s₂ * star s₂) * (s₁ * star s₂) * (s₂ * star s₂) = 0 := by
        calc (s₂ * star s₂) * (s₁ * star s₂) * (s₂ * star s₂)
            = s₂ * (star s₂ * s₁) * star s₂ * (s₂ * star s₂) := by simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
      have hb : (s₂ * star s₂) * (s₂ * star s₁) * (s₂ * star s₂) = 0 := by
        calc (s₂ * star s₂) * (s₂ * star s₁) * (s₂ * star s₂)
            = s₂ * (star s₂ * s₂) * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero, zero_mul]
      rw [ha, hb, add_zero]
    change c₁ * ω (P₁ * H * P₁) + c₂ * ω (P₂ * H * P₂) = 0
    rw [hP₁H, hP₂H, map_zero, mul_zero, mul_zero, add_zero]
  have hψ₁T : ψ₁ T = 0 := by
    dsimp only [ψ₁]; rw [rgPullback_apply, hLT, map_smul, hψH, smul_zero]
  have hψ₂T : ψ₂ T = 0 := by
    dsimp only [ψ₂, ψ₁]
    rw [rgPullback_apply, rgPullback_apply, hLT, map_smul, hLH, smul_zero, map_zero]
  have hψ₁PA : ψ₁ P_A = w₁ * w₂ := by
    dsimp only [ψ₁]; rw [rgPullback_apply, hLPA, map_smul, smul_eq_mul, hψP₁]
  have hψ₁PB : ψ₁ P_B = w₂ := by
    dsimp only [ψ₁]; rw [rgPullback_apply, hLPB, map_smul, smul_eq_mul, hψ1, mul_one]
  have hψ₂PA : ψ₂ P_A = w₁ * w₁ := by
    dsimp only [ψ₂, ψ₁]
    rw [rgPullback_apply, rgPullback_apply, hLPA, map_smul, map_smul, hLP₁, map_smul,
      smul_eq_mul, smul_eq_mul, hψ1, mul_one]
  have hψ₂PB : ψ₂ P_B = w₂ := by
    dsimp only [ψ₂, ψ₁]
    rw [rgPullback_apply, rgPullback_apply, hLPB, map_smul, map_smul, hL1, hψ1, smul_eq_mul,
      mul_one]
  have hψ_ne : ψ₁ ≠ ψ := by
    intro heq
    have hPB_eq := congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ f P_B) heq
    rw [hψ₁PB, hψPB] at hPB_eq
    have hre := congrArg Complex.re hPB_eq
    exact hw1_lt_w2.ne' hre
  have hre_mul : ∀ a b : ℝ, (((a : ℂ) * (b : ℂ))).re = a * b := fun a b ↦ by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hψPA_re : (ψ P_A).re = w₁.re * w₂.re := by
    rw [hψPA, hw₁_eq, hw₂_eq]; exact hre_mul _ _
  have hψPB_re : (ψ P_B).re = w₁.re := by rw [hψPB]
  have hψ₁PA_re : (ψ₁ P_A).re = w₁.re * w₂.re := by
    rw [hψ₁PA, hw₁_eq, hw₂_eq]; exact hre_mul _ _
  have hψ₁PB_re : (ψ₁ P_B).re = w₂.re := by rw [hψ₁PB]
  have hψ₂PA_re : (ψ₂ P_A).re = w₁.re * w₁.re := by
    rw [hψ₂PA, hw₁_eq]; exact hre_mul _ _
  have hψ₂PB_re : (ψ₂ P_B).re = w₂.re := by rw [hψ₂PB]
  have hωPA_re : (ω P_A).re = w₁.re * w₁.re := by
    rw [hωPA, hw₁_eq]; exact hre_mul _ _
  have hωPB_re : (ω P_B).re = w₂.re := rfl
  have hA0_pos : 0 < (ψ P_A).re := by rw [hψPA_re]; exact mul_pos hw1_pos hw2_pos
  have hB0_pos : 0 < (ψ P_B).re := by rw [hψPB_re]; exact hw1_pos
  have hA1_pos : 0 < (ψ₁ P_A).re := by rw [hψ₁PA_re]; exact mul_pos hw1_pos hw2_pos
  have hB1_pos : 0 < (ψ₁ P_B).re := by rw [hψ₁PB_re]; exact hw2_pos
  have hA2_pos : 0 < (ψ₂ P_A).re := by rw [hψ₂PA_re]; exact mul_pos hw1_pos hw1_pos
  have hB2_pos : 0 < (ψ₂ P_B).re := by rw [hψ₂PB_re]; exact hw2_pos
  have hrat01 : (ψ P_B).re * (ψ₁ P_A).re < (ψ₁ P_B).re * (ψ P_A).re := by
    rw [hψPB_re, hψPA_re, hψ₁PB_re, hψ₁PA_re]
    exact mul_lt_mul_of_pos_right hw1_lt_w2 (mul_pos hw1_pos hw2_pos)
  have hrat12 : (ψ₁ P_B).re * (ψ₂ P_A).re < (ψ₂ P_B).re * (ψ₁ P_A).re := by
    rw [hψ₁PB_re, hψ₁PA_re, hψ₂PB_re, hψ₂PA_re]
    nlinarith [mul_pos hw1_pos hw2_pos, hw1_lt_w2]
  have hrun01 := block_mixing_running_of_ratio_lt hPA hPB hAB hA0_pos hB0_pos hA1_pos hB1_pos
    hTsa hTsq hTsupp hψT hψ₁T hrat01
  have hrun12 := block_mixing_running_of_ratio_lt hPA hPB hAB hA1_pos hB1_pos hA2_pos hB2_pos
    hTsa hTsq hTsupp hψ₁T hψ₂T hrat12
  have hm2 := block_mixing_laws hPA hPB hAB hA2_pos hB2_pos hTsa hTsq hTsupp hψ₂T
  have hmω := block_mixing_laws hPA hPB hAB (by rw [hωPA_re]; exact mul_pos hw1_pos hw1_pos)
    (by rw [hωPB_re]; exact hw2_pos) hTsa hTsq hTsupp hωT
  have hnr_eq : normRatio ψ₂ T (blockHypercharge ψ₂ P_A P_B) =
      normRatio ω T (blockHypercharge ω P_A P_B) := by
    rw [hm2.2.2.2.1, hmω.2.2.2.1, hψ₂PA_re, hψ₂PB_re, hωPA_re, hωPB_re]
  have hma_eq : mixingAngle ω T (blockHypercharge ω P_A P_B) =
      mixingAngle ψ₂ T (blockHypercharge ψ₂ P_A P_B) := by
    rw [hmω.2.2.2.2.1, hm2.2.2.2.2.1, hnr_eq]
  exact ⟨s₁, s₂, P_A, P_B, T, ω, ψ, h1, h2, hsum, hPA, hPB, hAB, hTsa, hTsq, hTsupp,
    hω1, hψ1, hωfix, hψ_ne, hrun01.1, hrun12.1, hnr_eq, hmω.2.2.2.2.2.2.1, hma_eq,
    hrun12.2, hrun01.2⟩

end BoundedSystem
