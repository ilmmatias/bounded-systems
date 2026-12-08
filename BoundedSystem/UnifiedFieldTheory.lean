module

public import BoundedSystem.QuantumFieldTheory
public import BoundedSystem.GeneralRelativity
public import BoundedSystem.YangMills
public import BoundedSystem.Fractional

/-!
This module unifies the generator-level gauge, spectral, quantum-field, and Doob-Schur structures on
any `BoundedSystem`:

- Spectral action `spectralAction ω D = gnsNormSq ω (star D * D - 1)` with nonnegativity, vanishing
  on involutions, and `*-endomorphism` covariance.
- Coupled matter-gauge action `unifiedAction ω D E x = ymAction ω D E x + (ω x).re` with
  `*-endomorphism` covariance.
- `exists_rg_unified_field_witness` combines downward RG running of `twoPointFwd`, downward RG
  running of `ymAction`, and spectral-dimension flow on a common element generator.
- `exists_full_gns_dynamical_uft_backreaction_witness` pairs full-GNS inner-fluctuation horizon
  capacity and spectral-dimension back-reaction with localized Yang-Mills action shift.
- `exists_doob_schur_uft_witness` combines the free-energy variational minimizer, Doob-Schur
  diffusion metric witness, and full-GNS inner-fluctuation back-reaction.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

universe u

section GeneralUnifiedFieldTheory

variable {B : BoundedSystem.{u}}

/-- Spectral action `gnsNormSq ω (star D * D - 1)` measuring deviation from involution. -/
noncomputable def spectralAction (ω : B.Alg →ₚ[ℂ] ℂ) (D : B.Alg) : ℝ :=
  gnsNormSq ω (star D * D - 1)

theorem spectralAction_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (D : B.Alg) :
    0 ≤ spectralAction ω D :=
  gnsNormSq_nonneg ω _

theorem spectralAction_eq_zero_of_sq_eq_one (ω : B.Alg →ₚ[ℂ] ℂ) {D : B.Alg}
    (hD : star D * D = 1) :
    spectralAction ω D = 0 := by
  unfold spectralAction gnsNormSq
  rw [hD, sub_self, star_zero, mul_zero, map_zero, Complex.zero_re]

theorem spectralAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : pullbackPosMap Φ ω = ω) (D : B.Alg) :
    spectralAction ω (Φ D) = spectralAction ω D := by
  have hsub : star (Φ D) * Φ D - 1 = Φ (star D * D - 1) := by
    rw [map_sub, map_mul, map_star, map_one]
  unfold spectralAction
  rw [hsub, gnsNormSq_starAlgHom_of_invariant hinv]

/-- Coupled matter-gauge action `ymAction ω D E x + (ω x).re`. -/
noncomputable def unifiedAction (ω : B.Alg →ₚ[ℂ] ℂ) (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : ℝ :=
  ymAction ω D E x + (ω x).re

theorem unifiedAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {D E D' E' : B.Alg →L[ℂ] B.Alg}
    (hinv : pullbackPosMap Φ ω = ω)
    (hD : D'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp D)
    (hE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E) (x : B.Alg) :
    unifiedAction ω D' E' (Φ x) = unifiedAction ω D E x := by
  have hinv' : ω (Φ x) = ω x := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hinv
  unfold unifiedAction
  rw [ymAction_starAlgHom_of_invariant hinv hD hE x, hinv']

end GeneralUnifiedFieldTheory

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Unified RG witness combining downward RG running of `twoPointFwd`, downward RG running of
`ymAction`, and positive spectral dimension on a common nilpotent transition `c`. -/
theorem exists_rg_unified_field_witness :
    ∃ (E : B.Alg →ₚ[ℂ] B.Alg) (T : B.Alg →L[ℂ] B.Alg) (c : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      IsProjection (c * star c) ∧ IsProjection (star c * c) ∧
      c * star c + star c * c = 1 ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧ E 1 = 1 ∧
      B.rgPullback E ω = ω ∧
      B.rgPullback E ψ ≠ ψ ∧
      1 < (ω (T 1)).re ∧
      T ≠ (ω (T 1)) • (1 : B.Alg →L[ℂ] B.Alg) ∧
      0 < (twoPointFwd ω (leftMulCLM (dirPropagator c)) (c * star c)).re ∧
      (twoPointFwd (B.rgPullback E ψ) (leftMulCLM (dirPropagator c)) (c * star c)).re =
        (twoPointFwd ω (leftMulCLM (dirPropagator c)) (c * star c)).re ∧
      (twoPointFwd ω (leftMulCLM (dirPropagator c)) (c * star c)).re <
        (twoPointFwd ψ (leftMulCLM (dirPropagator c)) (c * star c)).re ∧
      0 < ymAction ω (leftMulCLM (c * star c)) (adOp (symGenOf c)) (star c) ∧
      ymAction (B.rgPullback E ψ) (leftMulCLM (c * star c)) (adOp (symGenOf c)) (star c) =
        ymAction ω (leftMulCLM (c * star c)) (adOp (symGenOf c)) (star c) ∧
      ymAction ω (leftMulCLM (c * star c)) (adOp (symGenOf c)) (star c) <
        ymAction ψ (leftMulCLM (c * star c)) (adOp (symGenOf c)) (star c) ∧
      0 < B.spectralDim T (c * star c) ω := by
  rcases B.exists_rg_running_twoPointFwd_witness with
    ⟨E, c, ω, ψ, hP, hQ, hsum, hω1, hψ1, hE1, hω_fix, hψ_ne, hωR_lt_Q, htp_pos, htp_eq, htp_lt⟩
  have hPsq_c : (c * star c) * (c * star c) = c * star c := by simpa only [hP.2.star_eq] using hP.1
  have hQsq_c : (star c * c) * (star c * c) = star c * c := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq_c : star c * c = 1 - c * star c := eq_sub_of_add_eq' hsum
  have hQP_c : (star c * c) * (c * star c) = 0 := by rw [hQeq_c, sub_mul, one_mul, hPsq_c, sub_self]
  have hPc : (c * star c) * c = c := by
    have h0 : ((1 - c * star c) * c) * star ((1 - c * star c) * c) = 0 := by
      rw [star_mul, star_sub, star_one, hP.2.star_eq]
      calc (1 - c * star c) * c * (star c * (1 - c * star c))
          = (1 - c * star c) * (c * star c) * (1 - c * star c) := by simp only [mul_assoc]
        _ = 0 := by rw [← hQeq_c, hQP_c, zero_mul]
    have hn : ‖star ((1 - c * star c) * c)‖ * ‖star ((1 - c * star c) * c)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, star_star, h0, norm_zero]
    rw [norm_star] at hn
    have h1 : (1 - c * star c) * c = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have hcQ_c : c * (star c * c) = c := by
    have h0 : star (c * (1 - star c * c)) * (c * (1 - star c * c)) = 0 := by
      rw [star_mul, star_sub, star_one, hQ.2.star_eq]
      calc (1 - star c * c) * star c * (c * (1 - star c * c))
          = (1 - star c * c) * (star c * c) * (1 - star c * c) := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hQsq_c, sub_self, zero_mul]
    have hn : ‖c * (1 - star c * c)‖ * ‖c * (1 - star c * c)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    have h1 : c * (1 - star c * c) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have hcc : c * c = 0 := by
    calc c * c = (c * (star c * c)) * ((c * star c) * c) := by rw [hcQ_c, hPc]
      _ = c * ((star c * c) * (c * star c)) * c := by simp only [mul_assoc]
      _ = 0 := by rw [hQP_c, mul_zero, zero_mul]
  have hR : IsProjection (c * star c) := hP
  set R : B.Alg := c * star c
  have hRsq : R * R = R := by simpa only [hR.2.star_eq] using hR.1
  have hQR : (1 - R) * R = 0 := by rw [sub_mul, one_mul, hRsq, sub_self]
  have hcQ : c * (1 - R) = c := by rw [← hQeq_c]; exact hcQ_c
  have hsc2 : star c * star c = 0 := by have h := congrArg star hcc; simpa [star_mul] using h
  have hcR : c * R = 0 := by
    calc c * R = (c * (1 - R)) * R := by rw [hcQ]
      _ = c * ((1 - R) * R) := by rw [mul_assoc]
      _ = 0 := by rw [hQR, mul_zero]
  have hRsc : R * star c = 0 := by
    have h := congrArg star hcR
    rwa [star_mul, hR.2.star_eq, star_zero] at h
  have hF_sc : fieldStrength (leftMulCLM R) (adOp (symGenOf c)) (star c) = R := by
    change R * ((c + star c) * star c - star c * (c + star c)) -
      ((c + star c) * (R * star c) - (R * star c) * (c + star c)) = R
    rw [hRsc, mul_zero, zero_mul, sub_self, sub_zero, add_mul, mul_add, hsc2, add_zero, add_zero]
    have hRsc_c : R * (star c * c) = 0 := by rw [← mul_assoc, hRsc, zero_mul]
    rw [mul_sub, hRsq, hRsc_c, sub_zero]
  have hym_eq : ∀ φ : B.Alg →ₚ[ℂ] ℂ,
      ymAction φ (leftMulCLM R) (adOp (symGenOf c)) (star c) = (φ R).re := fun φ ↦ by
    unfold ymAction gnsNormSq
    rw [hF_sc, hR.1]
  have hcsq : IsNilpotentStep c := by
    have hR' : (1 - c) * (1 + c) = 1 := by
      calc (1 - c) * (1 + c) = 1 - c * c := by noncomm_ring
        _ = 1 := by rw [hcc, sub_zero]
    have hL' : (1 + c) * (1 - c) = 1 := by
      calc (1 + c) * (1 - c) = 1 - c * c := by noncomm_ring
        _ = 1 := by rw [hcc, sub_zero]
    have hdir : dirPropagator c = 1 + c := by
      unfold dirPropagator; exact Ring.inverse_unit ⟨1 - c, 1 + c, hR', hL'⟩
    exact ⟨by rw [hdir]; exact hR', hdir⟩
  have hdir : dirPropagator c = 1 + c := dirPropagator_eq_one_add_of_nilpotent hcsq
  have htp_re : ∀ φ : B.Alg →ₚ[ℂ] ℂ,
      (twoPointFwd φ (leftMulCLM (dirPropagator c)) R).re = (φ R).re := fun φ ↦ by
    unfold twoPointFwd
    change (φ (star R * (dirPropagator c * R))).re = (φ R).re
    rw [hdir, hR.2.star_eq, add_mul, one_mul, hcR, add_zero, hRsq]
  have hωR_pos : 0 < (ω R).re := by rwa [htp_re ω] at htp_pos
  have hωR_lt_ψR : (ω R).re < (ψ R).re := by rwa [htp_re ω, htp_re ψ] at htp_lt
  have hflow_R : (B.rgPullback E ψ R).re = (ω R).re := by
    rwa [htp_re (B.rgPullback E ψ), htp_re ω] at htp_eq
  let pin : B.Alg →L[ℂ] B.Alg :=
    (leftMulCLM R).comp (rightMulCLM R) + (leftMulCLM (1 - R)).comp (rightMulCLM (1 - R))
  let T : B.Alg →L[ℂ] B.Alg := (2 : ℂ) • pin
  have hT1_eq : T 1 = (2 : ℂ) • (1 : B.Alg) := by
    change (2 : ℂ) • (R * (1 * R) + (1 - R) * (1 * (1 - R))) = _
    have hQQ' : (1 - R) * (1 - R) = 1 - R := by rw [mul_sub, mul_one, hQR, sub_zero]
    rw [one_mul, one_mul, hRsq, hQQ', add_sub_cancel]
  have hT_ω_val : ω (T 1) = (2 : ℂ) := by
    rw [hT1_eq, map_smul, hω1, smul_eq_mul, mul_one]
  have hT_ω : 1 < (ω (T 1)).re := by rw [hT_ω_val]; norm_num
  have hT_nonscalar : T ≠ (ω (T 1)) • (1 : B.Alg →L[ℂ] B.Alg) := by
    intro heq
    have hTc : T c = 0 := by
      change (2 : ℂ) • (R * (c * R) + (1 - R) * (c * (1 - R))) = 0
      have hQc : (1 - R) * c = 0 := by
        rw [sub_mul, one_mul, hPc, sub_self]
      rw [hcR, mul_zero, ← mul_assoc, hQc, zero_mul, add_zero, smul_zero]
    have heval := congrArg (fun op : B.Alg →L[ℂ] B.Alg ↦ op c) heq
    change T c = (ω (T 1)) • c at heval
    rw [hTc, hT_ω_val] at heval
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hR0 : R = 0 := by dsimp only [R]; rw [hc0, zero_mul]
      rw [hR0, map_zero, Complex.zero_re] at hωR_pos
      exact lt_irrefl 0 hωR_pos
    exact hc_ne ((smul_eq_zero.mp heval.symm).resolve_left (by norm_num))
  exact ⟨E, T, c, ω, ψ, hR, hQ, hsum, hω1, hψ1, hE1, hω_fix, hψ_ne, hT_ω, hT_nonscalar,
    htp_pos, htp_eq, htp_lt,
    by rw [hym_eq ω]; exact hωR_pos,
    by rw [hym_eq (B.rgPullback E ψ), hym_eq ω]; exact hflow_R,
    by rw [hym_eq ω, hym_eq ψ]; exact hωR_lt_ψR,
    B.spectralDim_pos hT_ω hωR_pos hωR_lt_Q⟩

/-- Full-GNS dynamical UFT back-reaction witness combining horizon capacity saturation and
localized Connes-Yang-Mills action shift on a common generator `e`. -/
theorem exists_full_gns_dynamical_uft_backreaction_witness :
    ∃ (X : B.Alg) (rotY : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω ψ_A : B.Alg →ₚ[ℂ] ℂ)
      (R_D R_A U C_u A M : ω.GNS →L[ℂ] ω.GNS),
      IsProjection (star X * X) ∧
      star X * X ≠ 0 ∧ star X * X ≠ 1 ∧
      ω 1 = 1 ∧ ψ_A 1 = 1 ∧ ψ_A ≠ ω ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧ ‖R_D‖ = 1 ∧
      IsSelfAdjoint U ∧
      (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      (R_D.comp C_u).comp R_D = -(R_D.comp U - U.comp R_D) ∧
      B.connesFluctResolvent ω R_D (U.comp C_u) = (U.comp R_D).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (U.comp C_u)‖ = ‖R_D‖ ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint (rotY X) ∧
      star (rotY X) * rotY X = star X * X ∧
      fieldStrength (adOp X) (adOp (rotY X)) ≠ 0 ∧
      IsSelfAdjoint A ∧ M.comp (1 + A.comp R_D) = 1 ∧ (1 + A.comp R_D).comp M = 1 ∧
      R_A = B.connesFluctResolvent ω R_D A ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A).comp R_A) ∧
      R_A - R_D = -((R_A.comp A).comp R_D) ∧
      (⟪gnsCyclicVector ω, A (gnsCyclicVector ω)⟫_ℂ).re < 0 ∧
      ‖R_D‖ < ‖R_A‖ ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A) =
        (U.comp R_A).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A)‖ = ‖R_A‖ ∧
      ψ_A = B.resolventState ω R_A ∧
      0 < ymAction ω (adOp X) (adOp (rotY X)) X ∧
      ymAction ω (adOp X) (adOp (rotY X)) X <
        ymAction ψ_A (adOp X) (adOp (rotY X)) X :=
  B.exists_full_gns_connes_ym_unification_witness

/-- Doob-Schur UFT witness combining the free-energy minimizer, the Doob-Schur diffusion metric
witness, and the full-GNS inner-fluctuation back-reaction witness on a common projection `P`. -/
theorem exists_doob_schur_uft_witness :
    ∃ (P : B.Alg) (ω_fe ω ψ_A : B.Alg →ₚ[ℂ] ℂ)
      (P_d L_d T : B.Alg →L[ℂ] B.Alg)
      (R_D R_A U C_u A : ω.GNS →L[ℂ] ω.GNS),
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      ω_fe 1 = 1 ∧
      0 < (ω_fe P).re ∧ (ω_fe P).re < (ω_fe (1 - P)).re ∧ (ω_fe (1 - P)).re < 1 ∧
      0 < B.modularBeta P ω_fe ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
        B.projectionFreeEnergy ω_fe P ω_fe ≤ B.projectionFreeEnergy ω_fe P φ ∧
        (B.projectionFreeEnergy ω_fe P φ = B.projectionFreeEnergy ω_fe P ω_fe ↔ φ P = ω_fe P)) ∧
      P_d 1 = 1 ∧ L_d = P_d - 1 ∧ L_d 1 = 0 ∧
      Ring.inverse (1 + P) * (1 + P) = 1 ∧ (1 + P) * Ring.inverse (1 + P) = 1 ∧
      B.doobGen L_d (1 + P) 1 = 0 ∧
      (B.doobNormSim P_d (1 + P) - 1) 1 = 0 ∧
      (0 : B.Alg) ≤ B.genCarreDuChamp L_d P ∧
      0 < (B.diffMetric ω L_d P).re ∧
      B.doobGen L_d (1 + P) ≠ L_d ∧
      B.doobNormSim P_d (1 + P) - 1 ≠ L_d ∧
      ω 1 = 1 ∧ 1 < (ω (T 1)).re ∧ T ≠ (ω (T 1)) • (1 : B.Alg →L[ℂ] B.Alg) ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧
      B.resolventState ω R_D = ω ∧ ‖R_D‖ = 1 ∧
      IsSelfAdjoint A ∧ R_A = B.connesFluctResolvent ω R_D A ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      (⟪gnsCyclicVector ω, A (gnsCyclicVector ω)⟫_ℂ).re < 0 ∧
      ‖R_D‖ < ‖R_A‖ ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A) =
        (U.comp R_A).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A)‖ = ‖R_A‖ ∧
      ψ_A = B.resolventState ω R_A ∧ ψ_A 1 = 1 ∧ ψ_A ≠ ω ∧
      (ω P).re < (ψ_A P).re ∧ (ψ_A P).re < (ψ_A (1 - P)).re ∧
      0 < B.spectralDim T P ω ∧
      B.spectralDim T P ω < B.spectralDim T P ψ_A ∧
      B.modularBeta P ψ_A < B.modularBeta P ω :=
  B.exists_doob_schur_inner_fluctuation_witness

end BoundedSystem
