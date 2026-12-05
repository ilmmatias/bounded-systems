module

public import BoundedSystem.UnifiedFieldTheory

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
- Invariance under `ω`-preserving `*-endomorphisms` (`block_mixing_starAlgHom_of_invariant`) and
  existence witness `exists_block_mixing_witness`.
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

end GeneralMixing

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a faithful state `ω` invariant under a proper injective
`*-endomorphism` `α`, complementary projections `P_A, P_B`, a traceless centralizer involution
`T` supported on `P_B`, and a centralizer Hamiltonian `H` acting nontrivially on `P_A` while
both `α` and `heisenbergEvol H hH` preserve `mixingAngle`. -/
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
end BoundedSystem
