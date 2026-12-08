module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
This module proves GNS, Hilbert-space, and operator-algebraic theorems for spectral-gap resolvents
and Connes inner fluctuations on a unital C⋆-algebra:

- Unitary gauge covariance `R_{D + A^u} = U R_{D + A} U*` and operator-norm invariance for
  algebraically represented resolvent fluctuations (`gnsStarAlgHom_fluctResolvent_gaugeTransform`).
- Operator-norm Rayleigh bound for positive self-adjoint Hilbert-space operators
  (`isSelfAdjoint_opNorm_le_of_rayleigh`).
- Spectral-gap GNS resolvent and Connes inner-fluctuation back-reaction theorem
  (`exists_gns_spectral_gap_inner_fluctuation`) for a state `ω`, an asymmetric projection `P`
  (`0 < (ω P).re < (ω (1 - P)).re`), and a unitary `u`, constructing the resolvent
  `R_D = P_Ω + (ω P).re • (1 - P_Ω)`, bounded commutators `C a` for every `a : A`, pure-gauge
  unitary invariance, a curved self-adjoint 1-form `A` with `⟪Ω, A Ω⟫.re < 0`, `‖R_D‖ < ‖R_A‖`,
  unitary gauge covariance `R_{D + A^u} = U R_A U*`, and the resolvent-dressed weight shift
  `(ω P).re < (ψ_A P).re < (ψ_A (1 - P)).re < (ω (1 - P)).re`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open UniformSpace

section GeneralGNSAndOperators

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem sa_inner_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (u v : H) :
    ⟪u, T v⟫_ℂ = ⟪T u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hT.star_eq]

private theorem clm_unitary_iso {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : H →L[ℂ] H} (hU1 : (star U).comp U = 1) (ξ : H) :
    ‖U ξ‖ = ‖ξ‖ := by
  have hin : ⟪U ξ, U ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change ⟪ξ, ((star U).comp U) ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ
    rw [hU1]; rfl
  have hre := congrArg Complex.re hin
  have hsq : ‖U ξ‖ * ‖U ξ‖ = ‖ξ‖ * ‖ξ‖ := by
    simpa [inner_self_eq_norm_sq_to_K, pow_two] using hre
  rw [← Real.sqrt_mul_self (norm_nonneg (U ξ)), hsq, Real.sqrt_mul_self (norm_nonneg ξ)]

private theorem clm_unitary_conj_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : H →L[ℂ] H} (hU1 : (star U).comp U = 1) (_hU2 : U.comp (star U) = 1)
    (T : H →L[ℂ] H) : ‖(U.comp T).comp (star U)‖ = ‖T‖ := by
  have hU_le : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound U zero_le_one fun ξ ↦ by
    rw [clm_unitary_iso hU1, one_mul]
  have hUs_le : ‖star U‖ ≤ 1 := by rwa [norm_star]
  have hle1 : ‖(U.comp T).comp (star U)‖ ≤ ‖T‖ := by
    calc ‖(U.comp T).comp (star U)‖ ≤ ‖U.comp T‖ * ‖star U‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖U‖ * ‖T‖) * ‖star U‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖T‖) * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_right hU_le (norm_nonneg _)) hUs_le (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖T‖ := by ring
  have hback : ((star U).comp ((U.comp T).comp (star U))).comp U = T := by
    change star U * (U * T * star U) * U = T
    have h1 : star U * U = 1 := hU1
    calc star U * (U * T * star U) * U = (star U * U) * T * (star U * U) := by noncomm_ring
      _ = T := by rw [h1, one_mul, mul_one]
  have hle2 : ‖T‖ ≤ ‖(U.comp T).comp (star U)‖ := by
    calc ‖T‖ = ‖((star U).comp ((U.comp T).comp (star U))).comp U‖ := by rw [hback]
      _ ≤ ‖(star U).comp ((U.comp T).comp (star U))‖ * ‖U‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖star U‖ * ‖(U.comp T).comp (star U)‖) * ‖U‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖(U.comp T).comp (star U)‖) * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_right hUs_le (norm_nonneg _)) hU_le (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖(U.comp T).comp (star U)‖ := by ring
  exact le_antisymm hle1 hle2

private theorem clm_neumann_inv_of_norm_lt_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : H →L[ℂ] H} (hX : ‖X‖ < 1) :
    ∃ M : H →L[ℂ] H, ‖M‖ ≤ (1 - ‖X‖)⁻¹ ∧ M.comp (1 + X) = 1 ∧ (1 + X).comp M = 1 := by
  have hgeom : Summable (fun n : ℕ ↦ ‖X‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg X) hX
  have hpow : ∀ n : ℕ, ‖(-X) ^ n‖ ≤ ‖X‖ ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc ‖(-X) ^ k * (-X)‖ ≤ ‖(-X) ^ k‖ * ‖-X‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖(-X) ^ k‖ * ‖X‖ := by rw [norm_neg]
        _ ≤ ‖X‖ ^ k * ‖X‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg X)
  have hns : Summable (fun n : ℕ ↦ ‖(-X) ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow hgeom
  have hs : Summable (fun n : ℕ ↦ (-X) ^ n) := Summable.of_norm_bounded hgeom hpow
  let M : H →L[ℂ] H := ∑' n : ℕ, (-X) ^ n
  have hM_norm : ‖M‖ ≤ (1 - ‖X‖)⁻¹ := by
    calc ‖∑' n : ℕ, (-X) ^ n‖ ≤ ∑' n : ℕ, ‖(-X) ^ n‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' n : ℕ, ‖X‖ ^ n := hns.tsum_le_tsum hpow hgeom
      _ = (1 - ‖X‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg X) hX
  have hM_R : (1 + X).comp M = 1 := by
    have hs1 : HasSum (fun n : ℕ ↦ X * (-X) ^ n) (X * M) :=
      (ContinuousLinearMap.compL ℂ H H H X).hasSum hs.hasSum
    have hshift : ∀ n : ℕ, X * (-X) ^ n = -((-X) ^ (n + 1)) := fun n ↦ by
      rw [pow_succ']; noncomm_ring
    have hsplit : M = (-X) ^ 0 + ∑' n : ℕ, (-X) ^ (n + 1) := hs.tsum_eq_zero_add
    have hneg : ∑' n : ℕ, X * (-X) ^ n = -(∑' n : ℕ, (-X) ^ (n + 1)) := by
      simp_rw [hshift]; exact tsum_neg
    rw [hs1.tsum_eq] at hneg
    rw [pow_zero] at hsplit
    have hneg' : ∑' n : ℕ, (-X) ^ (n + 1) = -(X * M) := neg_eq_iff_eq_neg.mp hneg.symm
    rw [hneg', ← sub_eq_add_neg] at hsplit
    change (1 + X) * M = 1
    rw [add_mul, one_mul]
    calc M + X * M = (1 - X * M) + X * M := by rw [← hsplit]
      _ = 1 := sub_add_cancel _ _
  have hM_L : M.comp (1 + X) = 1 := by
    have hs1 : HasSum (fun n : ℕ ↦ (-X) ^ n * X) (M * X) :=
      ((ContinuousLinearMap.compL ℂ H H H).flip X).hasSum hs.hasSum
    have hshift : ∀ n : ℕ, (-X) ^ n * X = -((-X) ^ (n + 1)) := fun n ↦ by
      rw [pow_succ]; noncomm_ring
    have hsplit : M = (-X) ^ 0 + ∑' n : ℕ, (-X) ^ (n + 1) := hs.tsum_eq_zero_add
    have hneg : ∑' n : ℕ, (-X) ^ n * X = -(∑' n : ℕ, (-X) ^ (n + 1)) := by
      simp_rw [hshift]; exact tsum_neg
    rw [hs1.tsum_eq] at hneg
    rw [pow_zero] at hsplit
    have hneg' : ∑' n : ℕ, (-X) ^ (n + 1) = -(M * X) := neg_eq_iff_eq_neg.mp hneg.symm
    rw [hneg', ← sub_eq_add_neg] at hsplit
    change M * (1 + X) = 1
    rw [mul_add, mul_one]
    calc M + M * X = (1 - M * X) + M * X := by rw [← hsplit]
      _ = 1 := sub_add_cancel _ _
  exact ⟨M, hM_norm, hM_L, hM_R⟩

private theorem clm_fluct_eq_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R_D A' M' : H →L[ℂ] H}
    (hL : M'.comp (1 + A'.comp R_D) = 1) (hR : (1 + A'.comp R_D).comp M' = 1) :
    R_D.comp (Ring.inverse (1 + A'.comp R_D)) = R_D.comp M' := by
  have hu : Ring.inverse (1 + A'.comp R_D) = M' := by
    let u : (H →L[ℂ] H)ˣ := ⟨1 + A'.comp R_D, M', hR, hL⟩
    change Ring.inverse (u : H →L[ℂ] H) = ↑u⁻¹
    exact Ring.inverse_unit u
  rw [hu]

private theorem clm_fluct_gauge_cov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R_D A' M' U' C_u' C_uS' : H →L[ℂ] H}
    (hL : M'.comp (1 + A'.comp R_D) = 1) (hR : (1 + A'.comp R_D).comp M' = 1)
    (hU1 : (star U').comp U' = 1) (hU2 : U'.comp (star U') = 1)
    (hleib : C_u'.comp (star U') + U'.comp C_uS' = 0)
    (hCu : (R_D.comp C_u').comp R_D = U'.comp R_D - R_D.comp U')
    (hCuS : (R_D.comp C_uS').comp R_D = (star U').comp R_D - R_D.comp (star U')) :
    let Au := (U'.comp A').comp (star U') + U'.comp C_uS'
    R_D.comp (Ring.inverse (1 + Au.comp R_D)) =
      (U'.comp (R_D.comp (Ring.inverse (1 + A'.comp R_D)))).comp (star U') ∧
    ‖R_D.comp (Ring.inverse (1 + Au.comp R_D))‖ =
      ‖R_D.comp (Ring.inverse (1 + A'.comp R_D))‖ := by
  have hU1m : star U' * U' = 1 := hU1
  have hU2m : U' * star U' = 1 := hU2
  have hLm : M' * (1 + A' * R_D) = 1 := hL
  have hRm : (1 + A' * R_D) * M' = 1 := hR
  have hCum : R_D * C_u' * R_D = U' * R_D - R_D * U' := hCu
  have hCuSm : R_D * C_uS' * R_D = star U' * R_D - R_D * star U' := hCuS
  have hucuS_u : U' * C_uS' * U' = -C_u' := by
    have hcu_eq : C_u' * star U' = -(U' * C_uS') := eq_neg_of_add_eq_zero_left hleib
    calc U' * C_uS' * U' = -(-(U' * C_uS')) * U' := by noncomm_ring
      _ = -(C_u' * star U') * U' := by rw [← hcu_eq]
      _ = -(C_u' * (star U' * U')) := by noncomm_ring
      _ = -C_u' := by rw [hU1m, mul_one]
  have hrp : R_D * (1 + C_u' * R_D * star U') = U' * R_D * star U' := by
    calc R_D * (1 + C_u' * R_D * star U')
        = R_D + (R_D * C_u' * R_D) * star U' := by noncomm_ring
      _ = R_D + (U' * R_D - R_D * U') * star U' := by rw [hCum]
      _ = R_D + U' * R_D * star U' - R_D * (U' * star U') := by noncomm_ring
      _ = U' * R_D * star U' := by rw [hU2m, mul_one]; abel
  have hqp : (1 + U' * C_uS' * R_D) * (1 + C_u' * R_D * star U') = 1 := by
    calc (1 + U' * C_uS' * R_D) * (1 + C_u' * R_D * star U')
        = 1 + U' * C_uS' * R_D + C_u' * R_D * star U' +
            U' * C_uS' * (R_D * C_u' * R_D) * star U' := by noncomm_ring
      _ = 1 + U' * C_uS' * R_D + C_u' * R_D * star U' +
            U' * C_uS' * (U' * R_D - R_D * U') * star U' := by rw [hCum]
      _ = 1 + U' * C_uS' * R_D + C_u' * R_D * star U' +
            (U' * C_uS' * U') * R_D * star U' -
            U' * C_uS' * R_D * (U' * star U') := by noncomm_ring
      _ = 1 + U' * C_uS' * R_D + C_u' * R_D * star U' +
            (-C_u') * R_D * star U' - U' * C_uS' * R_D * 1 := by rw [hucuS_u, hU2m]
      _ = 1 := by noncomm_ring
  have hpq : (1 + C_u' * R_D * star U') * (1 + U' * C_uS' * R_D) = 1 := by
    have hcu_eq : C_u' * star U' = -(U' * C_uS') := eq_neg_of_add_eq_zero_left hleib
    calc (1 + C_u' * R_D * star U') * (1 + U' * C_uS' * R_D)
        = 1 + C_u' * R_D * star U' + U' * C_uS' * R_D +
            C_u' * R_D * (star U' * U') * C_uS' * R_D := by noncomm_ring
      _ = 1 + C_u' * R_D * star U' + U' * C_uS' * R_D +
            C_u' * (R_D * C_uS' * R_D) := by rw [hU1m]; noncomm_ring
      _ = 1 + C_u' * R_D * star U' + U' * C_uS' * R_D +
            C_u' * (star U' * R_D - R_D * star U') := by rw [hCuSm]
      _ = 1 + C_u' * R_D * star U' + U' * C_uS' * R_D +
            (C_u' * star U') * R_D - C_u' * R_D * star U' := by noncomm_ring
      _ = 1 + C_u' * R_D * star U' + U' * C_uS' * R_D +
            (-(U' * C_uS')) * R_D - C_u' * R_D * star U' := by rw [hcu_eq]
      _ = 1 := by noncomm_ring
  let p_g : H →L[ℂ] H := 1 + C_u' * R_D * star U'
  let q_g : H →L[ℂ] H := 1 + U' * C_uS' * R_D
  let au_g : H →L[ℂ] H := U' * A' * star U' + U' * C_uS'
  have hfac : (1 + au_g * R_D) * p_g = U' * (1 + A' * R_D) * star U' := by
    calc (1 + au_g * R_D) * p_g
        = q_g * p_g + U' * A' * star U' * (R_D * p_g) := by
          dsimp only [au_g, p_g, q_g]; noncomm_ring
      _ = 1 + U' * A' * star U' * (U' * R_D * star U') := by rw [hqp, hrp]
      _ = U' * star U' + U' * A' * (star U' * U') * R_D * star U' := by
          rw [hU2m]; noncomm_ring
      _ = U' * (1 + A' * R_D) * star U' := by rw [hU1m]; noncomm_ring
  have hL' : (p_g * (U' * M' * star U')) * (1 + au_g * R_D) = 1 := by
    calc (p_g * (U' * M' * star U')) * (1 + au_g * R_D)
        = (p_g * (U' * M' * star U')) * ((1 + au_g * R_D) * (p_g * q_g)) := by
          rw [hpq, mul_one]
      _ = p_g * (U' * M' * star U') * ((1 + au_g * R_D) * p_g) * q_g := by noncomm_ring
      _ = p_g * (U' * M' * star U') * (U' * (1 + A' * R_D) * star U') * q_g := by rw [hfac]
      _ = p_g * (U' * M' * (star U' * U') * (1 + A' * R_D) * star U') * q_g := by noncomm_ring
      _ = p_g * (U' * (M' * (1 + A' * R_D)) * star U') * q_g := by rw [hU1m]; noncomm_ring
      _ = p_g * (U' * star U') * q_g := by rw [hLm]; noncomm_ring
      _ = p_g * q_g := by rw [hU2m]; noncomm_ring
      _ = 1 := hpq
  have hR' : (1 + au_g * R_D) * (p_g * (U' * M' * star U')) = 1 := by
    calc (1 + au_g * R_D) * (p_g * (U' * M' * star U'))
        = ((1 + au_g * R_D) * p_g) * (U' * M' * star U') := by noncomm_ring
      _ = (U' * (1 + A' * R_D) * star U') * (U' * M' * star U') := by rw [hfac]
      _ = U' * (1 + A' * R_D) * (star U' * U') * M' * star U' := by noncomm_ring
      _ = U' * ((1 + A' * R_D) * M') * star U' := by rw [hU1m]; noncomm_ring
      _ = U' * star U' := by rw [hRm]; noncomm_ring
      _ = 1 := hU2
  have hrm : R_D * (p_g * (U' * M' * star U')) = U' * (R_D * M') * star U' := by
    calc R_D * (p_g * (U' * M' * star U')) = (R_D * p_g) * (U' * M' * star U') := by noncomm_ring
      _ = (U' * R_D * star U') * (U' * M' * star U') := by rw [hrp]
      _ = U' * R_D * (star U' * U') * M' * star U' := by noncomm_ring
      _ = U' * (R_D * M') * star U' := by rw [hU1m]; noncomm_ring
  have hL'' :
      ((1 + (C_u'.comp R_D).comp (star U')).comp ((U'.comp M').comp (star U'))).comp
        (1 + ((U'.comp A').comp (star U') + U'.comp C_uS').comp R_D) = 1 := hL'
  have hR'' :
      (1 + ((U'.comp A').comp (star U') + U'.comp C_uS').comp R_D).comp
        ((1 + (C_u'.comp R_D).comp (star U')).comp ((U'.comp M').comp (star U'))) = 1 := hR'
  have hconj :
      R_D.comp (Ring.inverse (1 + ((U'.comp A').comp (star U') + U'.comp C_uS').comp R_D)) =
        (U'.comp (R_D.comp (Ring.inverse (1 + A'.comp R_D)))).comp (star U') := by
    rw [clm_fluct_eq_comp hL'' hR'', clm_fluct_eq_comp hL hR]
    exact hrm
  exact ⟨hconj, (congrArg norm hconj).trans (clm_unitary_conj_norm hU1 hU2 _)⟩

private theorem clm_fluct_sa {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R_D A' M' : H →L[ℂ] H}
    (hRD_sa : IsSelfAdjoint R_D) (hA_sa : IsSelfAdjoint A')
    (hL : M'.comp (1 + A'.comp R_D) = 1) (hR : (1 + A'.comp R_D).comp M' = 1) :
    IsSelfAdjoint (R_D.comp (Ring.inverse (1 + A'.comp R_D))) := by
  rw [clm_fluct_eq_comp hL hR]
  change star (R_D * M') = R_D * M'
  have hLm : M' * (1 + A' * R_D) = 1 := hL
  have hRm : (1 + A' * R_D) * M' = 1 := hR
  have hstar_L : (1 + R_D * A') * star M' = 1 := by
    have h := congrArg star hLm
    simpa only [star_mul, star_add, star_one, hRD_sa.star_eq, hA_sa.star_eq] using h
  calc star (R_D * M') = star M' * R_D := by rw [star_mul, hRD_sa.star_eq]
    _ = star M' * (R_D * ((1 + A' * R_D) * M')) := by rw [hRm, mul_one]
    _ = (star M' * (1 + R_D * A')) * (R_D * M') := by noncomm_ring
    _ = ((1 + R_D * A') * star M' * star M' * (1 + R_D * A')) * (R_D * M') := by
        rw [hstar_L, one_mul]
    _ = R_D * M' := by
        have hstar_R : star M' * (1 + R_D * A') = 1 := by
          have h := congrArg star hRm
          simpa only [star_mul, star_add, star_one, hRD_sa.star_eq, hA_sa.star_eq] using h
        rw [hstar_L, one_mul, hstar_R, one_mul]

private theorem clm_fluct_inj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R_D A' M' : H →L[ℂ] H}
    (hRD_inj : Function.Injective R_D)
    (hL : M'.comp (1 + A'.comp R_D) = 1) (hR : (1 + A'.comp R_D).comp M' = 1) :
    Function.Injective (R_D.comp (Ring.inverse (1 + A'.comp R_D))) := by
  rw [clm_fluct_eq_comp hL hR]
  intro ξ₁ ξ₂ h
  have hM : M' ξ₁ = M' ξ₂ := hRD_inj h
  have h1 := congrArg (fun T : H →L[ℂ] H ↦ T ξ₁) hR
  have h2 := congrArg (fun T : H →L[ℂ] H ↦ T ξ₂) hR
  simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1 h2
  rw [← h1, ← h2, hM]

private theorem clm_fluct_second_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R_D A' M' : H →L[ℂ] H}
    (hRD_sa : IsSelfAdjoint R_D) (hA_sa : IsSelfAdjoint A')
    (hL : M'.comp (1 + A'.comp R_D) = 1) (hR : (1 + A'.comp R_D).comp M' = 1) :
    let R_A := R_D.comp (Ring.inverse (1 + A'.comp R_D))
    R_A - R_D = -((R_D.comp A').comp R_A) ∧ R_A - R_D = -((R_A.comp A').comp R_D) := by
  have hRA_eq : R_D.comp (Ring.inverse (1 + A'.comp R_D)) = R_D.comp M' :=
    clm_fluct_eq_comp hL hR
  have hRA_sa : IsSelfAdjoint (R_D.comp M') := by
    rw [← hRA_eq]; exact clm_fluct_sa hRD_sa hA_sa hL hR
  have hres_r : R_D.comp M' - R_D = -((R_D.comp A').comp (R_D.comp M')) := by
    change R_D * M' - R_D = -(R_D * A' * (R_D * M'))
    have hRm : (1 + A' * R_D) * M' = 1 := hR
    calc R_D * M' - R_D = R_D * M' - R_D * ((1 + A' * R_D) * M') := by rw [hRm, mul_one]
      _ = -(R_D * A' * (R_D * M')) := by noncomm_ring
  have hres_l : R_D.comp M' - R_D = -(((R_D.comp M').comp A').comp R_D) := by
    have hRA_sa' : star M' * R_D = R_D * M' := by
      have hs : star (R_D * M') = R_D * M' := hRA_sa.star_eq
      rwa [star_mul, hRD_sa.star_eq] at hs
    have h := congrArg star hres_r
    change star (R_D * M' - R_D) = star (-(R_D * A' * (R_D * M'))) at h
    simp only [star_sub, star_neg, star_mul, hRD_sa.star_eq, hA_sa.star_eq, hRA_sa'] at h
    change R_D * M' - R_D = -(R_D * M' * A' * R_D)
    simpa only [mul_assoc] using h
  rw [hRA_eq]
  exact ⟨hres_r, hres_l⟩

/-- Unitary gauge covariance `R_{D + A^u} = U R_{D + A} U*` and operator-norm invariance of
resolvent-form Connes inner fluctuations for algebraically represented operators on a GNS Hilbert
space. -/
theorem gnsStarAlgHom_fluctResolvent_gaugeTransform {ω : A →ₚ[ℂ] ℂ}
    {r a m u c_u c_uStar : A}
    (hr : IsSelfAdjoint r)
    (hL : m * (1 + a * r) = 1) (hR : (1 + a * r) * m = 1)
    (huL : star u * u = 1) (huR : u * star u = 1)
    (hleib : c_u * star u + u * c_uStar = 0)
    (hCu : star r * c_u * r = u * r - r * u)
    (hCuStar : star r * c_uStar * r = star u * r - r * star u) :
    let R_D := ω.gnsStarAlgHom r
    let A' := ω.gnsStarAlgHom a
    let U := ω.gnsStarAlgHom u
    let C_uStar := ω.gnsStarAlgHom c_uStar
    let Au := (U.comp A').comp (star U) + U.comp C_uStar
    R_D.comp (Ring.inverse (1 + Au.comp R_D)) =
      (U.comp (R_D.comp (Ring.inverse (1 + A'.comp R_D)))).comp (star U) ∧
    ‖R_D.comp (Ring.inverse (1 + Au.comp R_D))‖ =
      ‖R_D.comp (Ring.inverse (1 + A'.comp R_D))‖ := by
  let R_D := ω.gnsStarAlgHom r
  let A' := ω.gnsStarAlgHom a
  let U := ω.gnsStarAlgHom u
  let C_u := ω.gnsStarAlgHom c_u
  let C_uStar := ω.gnsStarAlgHom c_uStar
  let M := ω.gnsStarAlgHom m
  have hML : M.comp (1 + A'.comp R_D) = 1 := by
    change ω.gnsStarAlgHom m * (1 + ω.gnsStarAlgHom a * ω.gnsStarAlgHom r) = 1
    rw [← map_mul, ← map_one ω.gnsStarAlgHom, ← map_add, ← map_mul, hL, map_one]
  have hMR : (1 + A'.comp R_D).comp M = 1 := by
    change (1 + ω.gnsStarAlgHom a * ω.gnsStarAlgHom r) * ω.gnsStarAlgHom m = 1
    rw [← map_mul, ← map_one ω.gnsStarAlgHom, ← map_add, ← map_mul, hR, map_one]
  have hU1 : (star U).comp U = 1 := by
    change star (ω.gnsStarAlgHom u) * ω.gnsStarAlgHom u = 1
    rw [← map_star, ← map_mul, huL, map_one]
  have hU2 : U.comp (star U) = 1 := by
    change ω.gnsStarAlgHom u * star (ω.gnsStarAlgHom u) = 1
    rw [← map_star, ← map_mul, huR, map_one]
  have hleib' : C_u.comp (star U) + U.comp C_uStar = 0 := by
    change ω.gnsStarAlgHom c_u * star (ω.gnsStarAlgHom u) +
      ω.gnsStarAlgHom u * ω.gnsStarAlgHom c_uStar = 0
    rw [← map_star, ← map_mul, ← map_mul, ← map_add, hleib, map_zero]
  have hCu_r : r * c_u * r = u * r - r * u := by rwa [hr.star_eq] at hCu
  have hCuS_r : r * c_uStar * r = star u * r - r * star u := by rwa [hr.star_eq] at hCuStar
  have hCu' : (R_D.comp C_u).comp R_D = U.comp R_D - R_D.comp U := by
    change ω.gnsStarAlgHom r * ω.gnsStarAlgHom c_u * ω.gnsStarAlgHom r =
      ω.gnsStarAlgHom u * ω.gnsStarAlgHom r - ω.gnsStarAlgHom r * ω.gnsStarAlgHom u
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, hCu_r]
  have hCuS' : (R_D.comp C_uStar).comp R_D = (star U).comp R_D - R_D.comp (star U) := by
    change ω.gnsStarAlgHom r * ω.gnsStarAlgHom c_uStar * ω.gnsStarAlgHom r =
      star (ω.gnsStarAlgHom u) * ω.gnsStarAlgHom r - ω.gnsStarAlgHom r * star (ω.gnsStarAlgHom u)
    rw [← map_star, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, hCuS_r]
  exact clm_fluct_gauge_cov hML hMR hU1 hU2 hleib' hCu' hCuS'

/-- Positive self-adjoint operator-norm bound from the unit-sphere Rayleigh quotient. -/
theorem isSelfAdjoint_opNorm_le_of_rayleigh {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} {c : ℝ} {u : E} (hu : ‖u‖ = 1) (hTsa : IsSelfAdjoint T)
    (hTnn : ∀ v : E, 0 ≤ (⟪v, T v⟫_ℂ).re)
    (hTle : ∀ v : E, ‖v‖ = 1 → (⟪v, T v⟫_ℂ).re ≤ c) :
    ‖T‖ ≤ c := by
  have hc : 0 ≤ c := le_trans (hTnn u) (hTle u hu)
  have hvv : ∀ u : E, (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := fun u ↦ by
    rw [inner_self_eq_norm_sq_to_K, pow_two, pow_two]; simp
  have hTle_all : ∀ v : E, (⟪v, T v⟫_ℂ).re ≤ c * ‖v‖ ^ 2 := fun v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : E := ((‖v‖ : ℝ) : ℂ)⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le,
          inv_mul_cancel₀ hn.ne']
      have hu_ip : ⟪u, T u⟫_ℂ = (((‖v‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪v, T v⟫_ℂ := by
        dsimp only [u]
        rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
          ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, ← sq, ← Complex.ofReal_inv]
      have hu_re : (⟪u, T u⟫_ℂ).re = (‖v‖ ^ 2)⁻¹ * (⟪v, T v⟫_ℂ).re := by
        rw [hu_ip, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hb : (‖v‖ ^ 2)⁻¹ * (⟪v, T v⟫_ℂ).re ≤ c := hu_re ▸ hTle u hu_norm
      have hpos : 0 < ‖v‖ ^ 2 := pow_pos hn 2
      have hmul := mul_le_mul_of_nonneg_left hb hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at hmul
      exact hmul
  apply ContinuousLinearMap.opNorm_le_bound T hc
  intro x
  let S : E →L[ℂ] E := T - (((c / 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E))
  have hSx_le : ‖S x‖ ≤ (c / 2) * ‖x‖ := by
    by_cases hSx : S x = 0
    · rw [hSx, norm_zero]; exact mul_nonneg (by linarith only [hc]) (norm_nonneg x)
    · have hSx_pos : 0 < ‖S x‖ := norm_pos_iff.mpr hSx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ hSx (by rw [hx0, map_zero])
      have hT_adj : ∀ a b : E, ⟪a, T b⟫_ℂ = ⟪T a, b⟫_ℂ := sa_inner_right hTsa
      have hS_adj : ∀ a b : E, ⟪a, S b⟫_ℂ = ⟪S a, b⟫_ℂ := fun a b ↦ by
        dsimp only [S]
        simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_sub_left,
          inner_smul_right, inner_smul_left, Complex.conj_ofReal, hT_adj a b]
      have hS_symm : ∀ a b : E, (⟪a, S b⟫_ℂ).re = (⟪b, S a⟫_ℂ).re := fun a b ↦ by
        rw [hS_adj a b, ← inner_conj_symm, Complex.conj_re]
      have hS_bd : ∀ u : E,
          -(c / 2) * ‖u‖ ^ 2 ≤ (⟪u, S u⟫_ℂ).re ∧ (⟪u, S u⟫_ℂ).re ≤ (c / 2) * ‖u‖ ^ 2 :=
        fun u ↦ by
          have hSu : (⟪u, S u⟫_ℂ).re = (⟪u, T u⟫_ℂ).re - (c / 2) * ‖u‖ ^ 2 := by
            dsimp only [S]
            rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
              Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, hvv u]
          have h1 := hTnn u; have h2 := hTle_all u
          exact ⟨by linarith only [hSu, h1], by linarith only [hSu, h2]⟩
      let y : E := ((‖x‖ / ‖S x‖ : ℝ) : ℂ) • S x
      have hy_norm : ‖y‖ = ‖x‖ := by
        dsimp only [y]
        rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hx_pos.le hSx_pos.le),
          div_mul_cancel₀ _ hSx_pos.ne']
      have hxy_re : (⟪x, S y⟫_ℂ).re = ‖x‖ * ‖S x‖ := by
        dsimp only [y]
        rw [map_smul, inner_smul_right, hS_adj x (S x), Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hvv (S x), pow_two]
        field_simp [hSx_pos.ne']
      have hpol : 4 * (⟪x, S y⟫_ℂ).re =
          (⟪x + y, S (x + y)⟫_ℂ).re - (⟪x - y, S (x - y)⟫_ℂ).re := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re, hS_symm y x]
        ring
      have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        rw [← hvv (x + y), ← hvv (x - y), ← hvv x, ← hvv y]
        simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          Complex.add_re, Complex.sub_re]
        ring
      have hb1 := (hS_bd (x + y)).2; have hb2 := (hS_bd (x - y)).1
      rw [hxy_re] at hpol; rw [hy_norm] at hpar
      have hstep : 4 * (‖x‖ * ‖S x‖) ≤ (c / 2) * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by
        linarith only [hpol, hb1, hb2]
      rw [hpar] at hstep
      have hstep2 : ‖x‖ * (4 * ‖S x‖) ≤ ‖x‖ * (2 * c * ‖x‖) := by linarith only [hstep]
      have hstep3 := le_of_mul_le_mul_left hstep2 hx_pos
      linarith only [hstep3]
  have hTx : T x = S x + ((c / 2 : ℝ) : ℂ) • x := by
    dsimp only [S]
    rw [sub_apply, smul_apply, one_apply_eq_self, sub_add_cancel]
  calc ‖T x‖ = ‖S x + ((c / 2 : ℝ) : ℂ) • x‖ := by rw [hTx]
    _ ≤ ‖S x‖ + ‖((c / 2 : ℝ) : ℂ) • x‖ := norm_add_le _ _
    _ = ‖S x‖ + (c / 2) * ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hc])]
    _ ≤ c * ‖x‖ := by linarith only [hSx_le]

private theorem clm_comm_inv_leibniz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {R_D R_Dinv U C_u : H →L[ℂ] H}
    (hL : R_Dinv.comp R_D = 1) (hR : R_D.comp R_Dinv = 1)
    (hU_sa : star U = U) (hU1 : (star U).comp U = 1)
    (hCu : (R_D.comp C_u).comp R_D = U.comp R_D - R_D.comp U) :
    C_u.comp (star U) + U.comp C_u = 0 := by
  have hLm : R_Dinv * R_D = 1 := hL
  have hRm : R_D * R_Dinv = 1 := hR
  have hU2m : U * U = 1 := by change U.comp U = 1; simpa only [hU_sa] using hU1
  have h1 : R_D * C_u * R_D = U * R_D - R_D * U := hCu
  have hmid : R_D * (C_u * star U + U * C_u) * R_D = 0 := by
    rw [hU_sa]
    have h1' : R_D * C_u * U * R_D = (R_D * C_u * R_D) * (R_Dinv * U * R_D) := by
      calc R_D * C_u * U * R_D = R_D * C_u * (R_D * R_Dinv) * U * R_D := by
            rw [hRm, mul_one]
        _ = (R_D * C_u * R_D) * (R_Dinv * U * R_D) := by noncomm_ring
    have h2' : R_D * U * C_u * R_D = (R_D * U * R_Dinv) * (R_D * C_u * R_D) := by
      calc R_D * U * C_u * R_D = R_D * U * (R_Dinv * R_D) * C_u * R_D := by
            rw [hLm, mul_one]
        _ = (R_D * U * R_Dinv) * (R_D * C_u * R_D) := by noncomm_ring
    calc R_D * (C_u * U + U * C_u) * R_D
        = R_D * C_u * U * R_D + R_D * U * C_u * R_D := by noncomm_ring
      _ = (R_D * C_u * R_D) * (R_Dinv * U * R_D) +
            (R_D * U * R_Dinv) * (R_D * C_u * R_D) := by rw [h1', h2']
      _ = (U * R_D - R_D * U) * (R_Dinv * U * R_D) +
            (R_D * U * R_Dinv) * (U * R_D - R_D * U) := by rw [h1]
      _ = U * (R_D * R_Dinv) * U * R_D - R_D * U * R_Dinv * U * R_D +
            R_D * U * R_Dinv * U * R_D - R_D * U * (R_Dinv * R_D) * U := by noncomm_ring
      _ = (U * U) * R_D - R_D * (U * U) := by rw [hRm, hLm]; noncomm_ring
      _ = 0 := by rw [hU2m, one_mul, mul_one, sub_self]
  change C_u * star U + U * C_u = 0
  calc C_u * star U + U * C_u
      = (R_Dinv * R_D) * (C_u * star U + U * C_u) * (R_D * R_Dinv) := by
        rw [hLm, hRm, one_mul, mul_one]
    _ = R_Dinv * (R_D * (C_u * star U + U * C_u) * R_D) * R_Dinv := by noncomm_ring
    _ = 0 := by rw [hmid, mul_zero, zero_mul]

private theorem clm_rankOne_gap_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) {w₁ : ℝ} (hΩ_norm : ‖Ω‖ = 1) (hw1_pos : 0 < w₁) (hw1_lt1 : w₁ < 1) :
    ∃ P_Ω R_D R_Dinv : H →L[ℂ] H,
      (∀ ξ : H, P_Ω ξ = ⟪Ω, ξ⟫_ℂ • Ω) ∧
      (star P_Ω).comp P_Ω = P_Ω ∧ IsSelfAdjoint P_Ω ∧ P_Ω Ω = Ω ∧
      IsSelfAdjoint R_D ∧ R_Dinv.comp R_D = 1 ∧ R_D.comp R_Dinv = 1 ∧
      Function.Injective R_D ∧ R_D Ω = Ω ∧ ‖R_D‖ = 1 ∧ R_D.comp P_Ω = P_Ω ∧
      (∀ ξ : H, P_Ω ξ = 0 → R_D ξ = ((w₁ : ℝ) : ℂ) • ξ) := by
  have hΩ_self : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ_norm]; simp
  let P_Ω : H →L[ℂ] H := ContinuousLinearMap.smulRight (innerSL ℂ Ω) Ω
  have hPΩ_apply : ∀ ξ : H, P_Ω ξ = ⟪Ω, ξ⟫_ℂ • Ω := fun ξ ↦ by
    simp only [P_Ω, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hPΩ_sa : IsSelfAdjoint P_Ω := by
    change star P_Ω = P_Ω
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext ξ
    apply ext_inner_left ℂ; intro η
    rw [ContinuousLinearMap.adjoint_inner_right, hPΩ_apply, hPΩ_apply,
      inner_smul_right, inner_smul_left, ← inner_conj_symm η Ω, mul_comm]
  have hPΩ_sq : P_Ω.comp P_Ω = P_Ω := by
    ext ξ; rw [ContinuousLinearMap.comp_apply, hPΩ_apply, hPΩ_apply, inner_smul_right,
      hΩ_self, mul_one]
  have hPΩ_idem : (star P_Ω).comp P_Ω = P_Ω := by rw [hPΩ_sa.star_eq]; exact hPΩ_sq
  have hPΩ_Ω : P_Ω Ω = Ω := by rw [hPΩ_apply, hΩ_self, one_smul]
  let R_D : H →L[ℂ] H := P_Ω + ((w₁ : ℝ) : ℂ) • (1 - P_Ω)
  let R_Dinv : H →L[ℂ] H := P_Ω + ((w₁⁻¹ : ℝ) : ℂ) • (1 - P_Ω)
  have hRD_sa : IsSelfAdjoint R_D := by
    change star (P_Ω + ((w₁ : ℝ) : ℂ) • (1 - P_Ω)) = P_Ω + ((w₁ : ℝ) : ℂ) • (1 - P_Ω)
    simp only [star_add, star_smul, star_sub, star_one, Complex.star_def, Complex.conj_ofReal,
      hPΩ_sa.star_eq]
  have hRD_invL : R_Dinv.comp R_D = 1 := by
    ext ξ
    have hP2 : P_Ω (P_Ω ξ) = P_Ω ξ := congrArg (fun T : H →L[ℂ] H ↦ T ξ) hPΩ_sq
    simp only [R_Dinv, R_D, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      one_apply_eq_self, map_add, map_sub, map_smul, hP2, sub_self, smul_zero, add_zero,
      add_sub_cancel_left, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw1_pos.ne',
      Complex.ofReal_one, one_smul]
    abel
  have hRD_invR : R_D.comp R_Dinv = 1 := by
    ext ξ
    have hP2 : P_Ω (P_Ω ξ) = P_Ω ξ := congrArg (fun T : H →L[ℂ] H ↦ T ξ) hPΩ_sq
    simp only [R_Dinv, R_D, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      one_apply_eq_self, map_add, map_sub, map_smul, hP2, sub_self, smul_zero, add_zero,
      add_sub_cancel_left, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hw1_pos.ne',
      Complex.ofReal_one, one_smul]
    abel
  have hRD_inj : Function.Injective R_D := fun ξ₁ ξ₂ h ↦ by
    have h1 := congrArg (fun T : H →L[ℂ] H ↦ T ξ₁) hRD_invL
    have h2 := congrArg (fun T : H →L[ℂ] H ↦ T ξ₂) hRD_invL
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1 h2
    rw [← h1, ← h2, h]
  have hRD_Ω : R_D Ω = Ω := by
    simp only [R_D, add_apply, sub_apply, smul_apply, one_apply_eq_self, hPΩ_Ω, sub_self,
      smul_zero, add_zero]
  have hRD_PΩ : R_D.comp P_Ω = P_Ω := by
    ext ξ
    have hP2 : P_Ω (P_Ω ξ) = P_Ω ξ := congrArg (fun T : H →L[ℂ] H ↦ T ξ) hPΩ_sq
    simp only [R_D, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      one_apply_eq_self, hP2, sub_self, smul_zero, add_zero]
  have hRD_ker : ∀ ξ : H, P_Ω ξ = 0 → R_D ξ = ((w₁ : ℝ) : ℂ) • ξ := fun ξ h0 ↦ by
    simp only [R_D, add_apply, sub_apply, smul_apply, one_apply_eq_self, h0, sub_zero, zero_add]
  have hRD_norm : ‖R_D‖ = 1 := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound R_D zero_le_one; intro ξ
      rw [one_mul]
      have horth : ⟪P_Ω ξ, ξ - P_Ω ξ⟫_ℂ = 0 := by
        rw [hPΩ_apply, inner_sub_right, inner_smul_left, inner_smul_left,
          inner_smul_right, hΩ_self, mul_one, sub_self]
      have horth_rev : ⟪ξ - P_Ω ξ, P_Ω ξ⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      have hpyth : ‖ξ‖ ^ 2 = ‖P_Ω ξ‖ ^ 2 + ‖ξ - P_Ω ξ‖ ^ 2 := by
        have hsum_v : P_Ω ξ + (ξ - P_Ω ξ) = ξ := add_sub_cancel _ _
        have hin : ⟪ξ, ξ⟫_ℂ = ⟪P_Ω ξ, P_Ω ξ⟫_ℂ + ⟪ξ - P_Ω ξ, ξ - P_Ω ξ⟫_ℂ := by
          calc ⟪ξ, ξ⟫_ℂ = ⟪P_Ω ξ + (ξ - P_Ω ξ), P_Ω ξ + (ξ - P_Ω ξ)⟫_ℂ := by rw [hsum_v]
            _ = ⟪P_Ω ξ, P_Ω ξ⟫_ℂ + ⟪ξ - P_Ω ξ, ξ - P_Ω ξ⟫_ℂ := by
                rw [inner_add_left, inner_add_right, inner_add_right, horth, horth_rev,
                  add_zero, zero_add]
        simpa [inner_self_eq_norm_sq_to_K, pow_two] using congrArg Complex.re hin
      have hRD_sq : ‖R_D ξ‖ ^ 2 = ‖P_Ω ξ‖ ^ 2 + w₁ ^ 2 * ‖ξ - P_Ω ξ‖ ^ 2 := by
        have hRDξ : R_D ξ = P_Ω ξ + ((w₁ : ℝ) : ℂ) • (ξ - P_Ω ξ) := by
          simp only [R_D, add_apply, sub_apply, smul_apply, one_apply_eq_self]
        have horth' : ⟪P_Ω ξ, ((w₁ : ℝ) : ℂ) • (ξ - P_Ω ξ)⟫_ℂ = 0 := by
          rw [inner_smul_right, horth, mul_zero]
        have horth'_rev : ⟪((w₁ : ℝ) : ℂ) • (ξ - P_Ω ξ), P_Ω ξ⟫_ℂ = 0 := by
          rw [← inner_conj_symm, horth', map_zero]
        have hin : ⟪R_D ξ, R_D ξ⟫_ℂ =
            ⟪P_Ω ξ, P_Ω ξ⟫_ℂ + ((w₁ : ℝ) : ℂ) * (((w₁ : ℝ) : ℂ) * ⟪ξ - P_Ω ξ, ξ - P_Ω ξ⟫_ℂ) := by
          rw [hRDξ, inner_add_left, inner_add_right, inner_add_right, horth', horth'_rev,
            add_zero, zero_add, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        simpa [inner_self_eq_norm_sq_to_K, pow_two, mul_assoc] using congrArg Complex.re hin
      have hsq_le : ‖R_D ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [hRD_sq, hpyth]
        have hw1_sq : w₁ ^ 2 ≤ 1 := by nlinarith only [hw1_pos, hw1_lt1]
        nlinarith only [hw1_sq, sq_nonneg ‖ξ - P_Ω ξ‖]
      nlinarith only [hsq_le, norm_nonneg (R_D ξ), norm_nonneg ξ]
    · have hle := R_D.le_opNorm Ω
      rw [hRD_Ω, hΩ_norm, mul_one] at hle
      exact hle
  exact ⟨P_Ω, R_D, R_Dinv, hPΩ_apply, hPΩ_idem, hPΩ_sa, hPΩ_Ω, hRD_sa, hRD_invL, hRD_invR,
    hRD_inj, hRD_Ω, hRD_norm, hRD_PΩ, hRD_ker⟩

private theorem clm_spectral_gap_backreaction_block {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω v₁ : H} {R_D P1_op A' M R_A : H →L[ℂ] H} {w₁ w₂ σ ε : ℝ}
    (hΩ_norm : ‖Ω‖ = 1) (hv₁_orth : ⟪Ω, v₁⟫_ℂ = 0)
    (hv₁_norm : ‖v₁‖ = Real.sqrt σ) (hσ_def : σ = w₁ * w₂)
    (hw1_pos : 0 < w₁) (hw1_lt_w2 : w₁ < w₂) (hw_sum : w₁ + w₂ = 1)
    (hε_pos : 0 < ε) (hε_lt_σ : ε < σ) (hε_lt_gap : ε < w₂ - w₁)
    (hRD_norm : ‖R_D‖ = 1) (hRD_Ω : R_D Ω = Ω) (hv₁_RD : R_D v₁ = ((w₁ : ℝ) : ℂ) • v₁)
    (hP1_Ω : P1_op Ω = ((w₁ : ℝ) : ℂ) • Ω + v₁)
    (hP1_v₁ : P1_op v₁ = ((σ : ℝ) : ℂ) • Ω + ((w₂ : ℝ) : ℂ) • v₁)
    (hA_def : A' = (-(ε : ℂ)) • P1_op)
    (hM_L : M.comp (1 + A'.comp R_D) = 1)
    (hRA_eq : R_A = R_D.comp M) :
    ‖R_D‖ < ‖R_A‖ ∧
    (let v_n : H := ((‖R_A Ω‖ : ℝ) : ℂ)⁻¹ • R_A Ω
     ‖v_n‖ = 1 ∧
     w₁ < (⟪v_n, P1_op v_n⟫_ℂ).re ∧
     (⟪v_n, P1_op v_n⟫_ℂ).re < 1 - (⟪v_n, P1_op v_n⟫_ℂ).re) := by
  subst hσ_def
  have hw2_pos : 0 < w₂ := lt_trans hw1_pos hw1_lt_w2
  have hw1_lt_half : w₁ < 1 / 2 := by linarith only [hw_sum, hw1_lt_w2]
  have hw12_le : w₁ * w₂ ≤ 1 / 4 := by nlinarith only [hw_sum, sq_nonneg (w₁ - w₂)]
  have hε_lt : ε < 1 / 2 := by linarith only [hε_lt_σ, hw12_le]
  have hΩ_self : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ_norm]; simp
  have hv₁_orth' : ⟪v₁, Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, hv₁_orth, map_zero]
  have hv₁_self : ⟪v₁, v₁⟫_ℂ = ((w₁ * w₂ : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hv₁_norm]
    norm_cast
    rw [Real.sq_sqrt (mul_pos hw1_pos hw2_pos).le]; rfl
  let Δ : ℝ := 1 - ε * w₁ * (1 + w₂)
  let α : ℝ := 1 - ε * w₁ * w₂
  let β : ℝ := ε * w₁
  have hΔ_pos : 0 < Δ := by
    have hεw1 : ε * w₁ < 1 / 4 := by nlinarith only [hε_pos, hε_lt, hw1_pos, hw1_lt_half]
    have h12 : 1 + w₂ < 2 := by linarith only [hw_sum, hw1_pos]
    have hεw1_pos : 0 < ε * w₁ := mul_pos hε_pos hw1_pos
    have hprod : ε * w₁ * (1 + w₂) < 1 := by nlinarith only [hεw1, hεw1_pos, h12]
    dsimp only [Δ]; linarith only [hprod]
  have hα_gt_Δ : Δ < α := by dsimp only [Δ, α]; nlinarith only [hε_pos, hw1_pos]
  have hα_pos : 0 < α := lt_trans hΔ_pos hα_gt_Δ
  have hβ_pos : 0 < β := mul_pos hε_pos hw1_pos
  have hM_Ω : M Ω = ((Δ⁻¹ * α : ℝ) : ℂ) • Ω + ((Δ⁻¹ * ε : ℝ) : ℂ) • v₁ := by
    let ξ : H := ((Δ⁻¹ * α : ℝ) : ℂ) • Ω + ((Δ⁻¹ * ε : ℝ) : ℂ) • v₁
    have hξ : (1 + A'.comp R_D) ξ = Ω := by
      have hAR_Ω : A' (R_D Ω) = ((-(ε * w₁) : ℝ) : ℂ) • Ω + (-(ε : ℂ)) • v₁ := by
        rw [hRD_Ω, hA_def, smul_apply, hP1_Ω, smul_add, smul_smul]
        congr 1; congr 1; push_cast; ring
      have hAR_v₁ : A' (R_D v₁) =
          ((-(ε * w₁ * w₁ * w₂) : ℝ) : ℂ) • Ω + ((-(ε * w₁ * w₂) : ℝ) : ℂ) • v₁ := by
        rw [hv₁_RD, hA_def, smul_apply, map_smul, hP1_v₁, smul_add, smul_add,
          smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1 <;> (congr 1; push_cast; ring)
      simp only [ξ, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
        map_add, map_smul, hAR_Ω, hAR_v₁, smul_add, smul_smul]
      have hΩ_c : ((Δ⁻¹ * α : ℝ) : ℂ) +
          (((Δ⁻¹ * α : ℝ) : ℂ) * ((-(ε * w₁) : ℝ) : ℂ) +
            ((Δ⁻¹ * ε : ℝ) : ℂ) * ((-(ε * w₁ * w₁ * w₂) : ℝ) : ℂ)) = 1 := by
        have hr : Δ⁻¹ * α + (Δ⁻¹ * α * -(ε * w₁) + Δ⁻¹ * ε * -(ε * w₁ * w₁ * w₂)) = 1 := by
          have hnum : α + (α * -(ε * w₁) + ε * -(ε * w₁ * w₁ * w₂)) = Δ := by
            dsimp only [α, Δ]; ring
          calc Δ⁻¹ * α + (Δ⁻¹ * α * -(ε * w₁) + Δ⁻¹ * ε * -(ε * w₁ * w₁ * w₂))
              = Δ⁻¹ * (α + (α * -(ε * w₁) + ε * -(ε * w₁ * w₁ * w₂))) := by ring
            _ = Δ⁻¹ * Δ := by rw [hnum]
            _ = 1 := inv_mul_cancel₀ hΔ_pos.ne'
        exact_mod_cast hr
      have hv₁_c : ((Δ⁻¹ * ε : ℝ) : ℂ) +
          (((Δ⁻¹ * α : ℝ) : ℂ) * (-(ε : ℂ)) +
            ((Δ⁻¹ * ε : ℝ) : ℂ) * ((-(ε * w₁ * w₂) : ℝ) : ℂ)) = 0 := by
        have hr : Δ⁻¹ * ε + (Δ⁻¹ * α * -ε + Δ⁻¹ * ε * -(ε * w₁ * w₂)) = 0 := by
          dsimp only [α]; ring
        exact_mod_cast hr
      calc _ = (((Δ⁻¹ * α : ℝ) : ℂ) +
              (((Δ⁻¹ * α : ℝ) : ℂ) * ((-(ε * w₁) : ℝ) : ℂ) +
                ((Δ⁻¹ * ε : ℝ) : ℂ) * ((-(ε * w₁ * w₁ * w₂) : ℝ) : ℂ))) • Ω +
            (((Δ⁻¹ * ε : ℝ) : ℂ) +
              (((Δ⁻¹ * α : ℝ) : ℂ) * (-(ε : ℂ)) +
                ((Δ⁻¹ * ε : ℝ) : ℂ) * ((-(ε * w₁ * w₂) : ℝ) : ℂ))) • v₁ := by
              simp only [add_smul]; abel
        _ = Ω := by rw [hΩ_c, hv₁_c, one_smul, zero_smul, add_zero]
    have hMξ := congrArg (fun T : H →L[ℂ] H ↦ T ξ) hM_L
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, hξ] at hMξ
    exact hMξ
  have hRA_Ω : R_A Ω = ((Δ⁻¹ * α : ℝ) : ℂ) • Ω + ((Δ⁻¹ * β : ℝ) : ℂ) • v₁ := by
    rw [hRA_eq, ContinuousLinearMap.comp_apply, hM_Ω, map_add, map_smul, map_smul,
      hRD_Ω, hv₁_RD, smul_smul, ← Complex.ofReal_mul]
    congr 1; congr 1; dsimp only [β]; push_cast; ring
  have hRA_norm_sq : ‖R_A Ω‖ ^ 2 = Δ⁻¹ ^ 2 * (α ^ 2 + β ^ 2 * (w₁ * w₂)) := by
    have hin : ⟪R_A Ω, R_A Ω⟫_ℂ = (((Δ⁻¹ ^ 2 * (α ^ 2 + β ^ 2 * (w₁ * w₂)) : ℝ)) : ℂ) := by
      rw [hRA_Ω, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hΩ_self, hv₁_orth, hv₁_orth', hv₁_self, Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast; ring
    have hre := congrArg Complex.re hin
    simpa [inner_self_eq_norm_sq_to_K, pow_two] using hre
  have hRA_norm_gt1 : 1 < ‖R_A Ω‖ := by
    have hsq_gt1 : 1 < ‖R_A Ω‖ ^ 2 := by
      rw [hRA_norm_sq]
      have h1 : Δ ^ 2 < α ^ 2 + β ^ 2 * (w₁ * w₂) := by
        have h2 : 0 < β ^ 2 * (w₁ * w₂) := mul_pos (pow_pos hβ_pos 2) (mul_pos hw1_pos hw2_pos)
        nlinarith only [hΔ_pos, hα_gt_Δ, h2]
      have hΔ2_pos : 0 < Δ ^ 2 := pow_pos hΔ_pos 2
      have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hΔ2_pos)
      rwa [inv_mul_cancel₀ hΔ2_pos.ne', ← inv_pow] at hmul
    nlinarith only [hsq_gt1, norm_nonneg (R_A Ω)]
  have hRD_lt_RA : ‖R_D‖ < ‖R_A‖ := by
    rw [hRD_norm]
    have hle := R_A.le_opNorm Ω
    rw [hΩ_norm, mul_one] at hle
    exact lt_of_lt_of_le hRA_norm_gt1 hle
  let v_n : H := ((‖R_A Ω‖ : ℝ) : ℂ)⁻¹ • R_A Ω
  have hvn_norm : ‖v_n‖ = 1 := by
    dsimp only [v_n]
    rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (lt_trans zero_lt_one hRA_norm_gt1).le,
      inv_mul_cancel₀ (lt_trans zero_lt_one hRA_norm_gt1).ne']
  have hP1_RA_in : (⟪R_A Ω, P1_op (R_A Ω)⟫_ℂ).re =
      Δ⁻¹ ^ 2 * (w₁ * α ^ 2 + 2 * α * β * (w₁ * w₂) + β ^ 2 * (w₁ * w₂ ^ 2)) := by
    have hin : ⟪R_A Ω, P1_op (R_A Ω)⟫_ℂ =
        (((Δ⁻¹ ^ 2 * (w₁ * α ^ 2 + 2 * α * β * (w₁ * w₂) + β ^ 2 * (w₁ * w₂ ^ 2)) : ℝ)) : ℂ) := by
      rw [hRA_Ω, map_add, map_smul, map_smul, hP1_Ω, hP1_v₁]
      simp only [smul_add, smul_smul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, hΩ_self, hv₁_orth, hv₁_orth',
        hv₁_self, Complex.conj_ofReal]
      push_cast; ring
    rw [hin, Complex.ofReal_re]
  have hden_pos : 0 < α ^ 2 + β ^ 2 * (w₁ * w₂) := by
    have : 0 < α ^ 2 := pow_pos hα_pos 2
    have : 0 < β ^ 2 * (w₁ * w₂) := mul_pos (pow_pos hβ_pos 2) (mul_pos hw1_pos hw2_pos)
    linarith
  have hvn_P1_re : (⟪v_n, P1_op v_n⟫_ℂ).re =
      (w₁ * α ^ 2 + 2 * α * β * (w₁ * w₂) + β ^ 2 * (w₁ * w₂ ^ 2)) /
        (α ^ 2 + β ^ 2 * (w₁ * w₂)) := by
    have hvn_re : (⟪v_n, P1_op v_n⟫_ℂ).re =
        (‖R_A Ω‖ ^ 2)⁻¹ * (⟪R_A Ω, P1_op (R_A Ω)⟫_ℂ).re := by
      dsimp only [v_n]
      rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, ← sq, ← Complex.ofReal_inv,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hvn_re, hRA_norm_sq, hP1_RA_in]
    have hΔ2_ne : (Δ⁻¹ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (inv_ne_zero hΔ_pos.ne')
    field_simp [hΔ2_ne, hden_pos.ne']
  have hψ_gt_w1 : w₁ < (⟪v_n, P1_op v_n⟫_ℂ).re := by
    rw [hvn_P1_re, lt_div_iff₀ hden_pos]
    have ht1 : 0 < 2 * α * β * (w₁ * w₂) := by
      have := mul_pos hα_pos hβ_pos; have := mul_pos hw1_pos hw2_pos; nlinarith
    have ht2 : 0 < β ^ 2 * (w₁ * w₂) * (w₂ - w₁) :=
      mul_pos (mul_pos (pow_pos hβ_pos 2) (mul_pos hw1_pos hw2_pos)) (sub_pos.mpr hw1_lt_w2)
    nlinarith only [ht1, ht2]
  have hψ_lt_half : (⟪v_n, P1_op v_n⟫_ℂ).re < 1 / 2 := by
    rw [hvn_P1_re, div_lt_iff₀ hden_pos]
    have hw12_pos : 0 < w₁ * w₂ := mul_pos hw1_pos hw2_pos
    have hα_gt : 15 / 16 < α := by
      have hprod : ε * (w₁ * w₂) < 1 / 16 := by nlinarith only [hε_pos, hε_lt_σ, hw12_le, hw12_pos]
      dsimp only [α]; linarith only [hprod]
    have hβ_lt : β < (1 / 2) * (w₂ - w₁) := by
      dsimp only [β]; nlinarith only [hε_pos, hε_lt_gap, hw1_pos, hw1_lt_half]
    have hα_le1 : α ≤ 1 := by
      have hpos : 0 < ε * (w₁ * w₂) := mul_pos hε_pos hw12_pos
      dsimp only [α]; linarith only [hpos]
    have hgap_pos : 0 < w₂ - w₁ := sub_pos.mpr hw1_lt_w2
    have hterm1 : (7 / 8) * (w₂ - w₁) < α ^ 2 * (w₂ - w₁) := by
      have : (7 / 8 : ℝ) < α ^ 2 := by nlinarith only [hα_gt]
      nlinarith only [this, hgap_pos]
    have hterm2 : 4 * α * β * (w₁ * w₂) < (1 / 2) * (w₂ - w₁) := by
      have h1 : α * β < (1 / 2) * (w₂ - w₁) := by nlinarith only [hα_pos, hα_le1, hβ_lt, hβ_pos]
      have h2 : 4 * α * β * (w₁ * w₂) ≤ α * β := by
        nlinarith only [hw12_le, mul_pos hα_pos hβ_pos]
      linarith only [h1, h2]
    have hterm3 : β ^ 2 * (w₁ * w₂) * (2 * w₂ - 1) < (1 / 8) * (w₂ - w₁) := by
      have hβ2 : β ^ 2 < (1 / 2) * (w₂ - w₁) := by
        have hβ_lt1 : β < 1 := by nlinarith only [hβ_lt, hw_sum, hw1_pos]
        nlinarith only [hβ_pos, hβ_lt, hβ_lt1]
      have hβw : β ^ 2 * (w₁ * w₂) < (1 / 8) * (w₂ - w₁) := by
        nlinarith only [hβ2, hw12_le, hw12_pos, sq_nonneg β]
      have h2w2 : 2 * w₂ - 1 < 1 := by linarith only [hw_sum, hw1_pos]
      have h2w2_pos : 0 < 2 * w₂ - 1 := by linarith only [hw_sum, hw1_lt_w2]
      nlinarith only [hβw, h2w2, h2w2_pos, mul_pos (pow_pos hβ_pos 2) hw12_pos]
    have heq : (1 / 2) * (α ^ 2 + β ^ 2 * (w₁ * w₂)) -
        (w₁ * α ^ 2 + 2 * α * β * (w₁ * w₂) + β ^ 2 * (w₁ * w₂ ^ 2)) =
        (1 / 2) * (α ^ 2 * (w₂ - w₁) - 4 * α * β * (w₁ * w₂) -
          β ^ 2 * (w₁ * w₂) * (2 * w₂ - 1)) := by
      have hw2_eq : w₂ = 1 - w₁ := by linarith only [hw_sum]
      rw [hw2_eq]; ring
    linarith only [heq, hterm1, hterm2, hterm3, hgap_pos]
  exact ⟨hRD_lt_RA, hvn_norm, hψ_gt_w1, by linarith only [hψ_lt_half]⟩

private theorem clm_spectral_gap_fluct_ops {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {R_D R_Dinv U P1_op : H →L[ℂ] H} {ε : ℝ}
    (hRD_sa : IsSelfAdjoint R_D) (hRD_invL : R_Dinv.comp R_D = 1)
    (hRD_invR : R_D.comp R_Dinv = 1) (hRD_inj : Function.Injective R_D)
    (hRD_norm : ‖R_D‖ = 1)
    (hU_sa : star U = U) (hU1 : (star U).comp U = 1)
    (hP1_sa : IsSelfAdjoint P1_op) (hP1_norm : ‖P1_op‖ ≤ 1)
    (hε_pos : 0 < ε) (hε_lt1 : ε < 1) :
    let C_u : H →L[ℂ] H := -(R_Dinv.comp ((R_D.comp U - U.comp R_D).comp R_Dinv))
    let A' : H →L[ℂ] H := (-(ε : ℂ)) • P1_op
    ∃ R_A M : H →L[ℂ] H,
      U.comp (star U) = 1 ∧
      R_D.comp (Ring.inverse (1 + (U.comp C_u).comp R_D)) = (U.comp R_D).comp (star U) ∧
      ‖R_D.comp (Ring.inverse (1 + (U.comp C_u).comp R_D))‖ = ‖R_D‖ ∧
      IsSelfAdjoint A' ∧
      M.comp (1 + A'.comp R_D) = 1 ∧ (1 + A'.comp R_D).comp M = 1 ∧
      R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)) ∧
      R_A = R_D.comp M ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A').comp R_A) ∧
      R_A - R_D = -((R_A.comp A').comp R_D) ∧
      R_D.comp (Ring.inverse (1 + ((U.comp A').comp (star U) + U.comp C_u).comp R_D)) =
        (U.comp R_A).comp (star U) ∧
      ‖R_D.comp (Ring.inverse (1 + ((U.comp A').comp (star U) + U.comp C_u).comp R_D))‖ =
        ‖R_A‖ := by
  let C_u : H →L[ℂ] H := -(R_Dinv.comp ((R_D.comp U - U.comp R_D).comp R_Dinv))
  let A' : H →L[ℂ] H := (-(ε : ℂ)) • P1_op
  have hU2 : U.comp (star U) = 1 := by simpa only [hU_sa] using hU1
  have hCu_comm : (R_D.comp C_u).comp R_D = U.comp R_D - R_D.comp U := by
    dsimp only [C_u]
    change R_D * -(R_Dinv * ((R_D * U - U * R_D) * R_Dinv)) * R_D = U * R_D - R_D * U
    have hL : R_Dinv * R_D = 1 := hRD_invL
    have hR : R_D * R_Dinv = 1 := hRD_invR
    calc R_D * -(R_Dinv * ((R_D * U - U * R_D) * R_Dinv)) * R_D
        = -((R_D * R_Dinv) * (R_D * U - U * R_D) * (R_Dinv * R_D)) := by noncomm_ring
      _ = U * R_D - R_D * U := by rw [hR, hL, one_mul, mul_one]; abel
  have hCuStar_comm : (R_D.comp C_u).comp R_D = (star U).comp R_D - R_D.comp (star U) := by
    rw [hU_sa]; exact hCu_comm
  have hCu_leib : C_u.comp (star U) + U.comp C_u = 0 :=
    clm_comm_inv_leibniz hRD_invL hRD_invR hU_sa hU1 hCu_comm
  have hpg : R_D.comp (Ring.inverse (1 + (U.comp C_u).comp R_D)) = (U.comp R_D).comp (star U) ∧
      ‖R_D.comp (Ring.inverse (1 + (U.comp C_u).comp R_D))‖ = ‖R_D‖ := by
    have h1' : (1 : H →L[ℂ] H).comp ((1 : H →L[ℂ] H) + (0 : H →L[ℂ] H).comp R_D) = 1 := by
      change (1 : H →L[ℂ] H) * (1 + 0 * R_D) = 1; simp
    have h2' : ((1 : H →L[ℂ] H) + (0 : H →L[ℂ] H).comp R_D).comp (1 : H →L[ℂ] H) = 1 := by
      change (1 + 0 * R_D) * (1 : H →L[ℂ] H) = 1; simp
    have hzero : R_D.comp (Ring.inverse (1 + (0 : H →L[ℂ] H).comp R_D)) = R_D := by
      rw [clm_fluct_eq_comp h1' h2']; change R_D * 1 = R_D; simp
    have h := clm_fluct_gauge_cov h1' h2' hU1 hU2 hCu_leib hCu_comm hCuStar_comm
    rw [hzero] at h
    simpa only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, zero_add] using h
  have hA_sa : IsSelfAdjoint A' := by
    change star ((-(ε : ℂ)) • P1_op) = (-(ε : ℂ)) • P1_op
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_ofReal, hP1_sa.star_eq]
  have hXA_lt1 : ‖A'.comp R_D‖ < 1 := by
    calc ‖A'.comp R_D‖ ≤ ‖A'‖ * ‖R_D‖ := ContinuousLinearMap.opNorm_comp_le A' R_D
      _ = ‖A'‖ := by rw [hRD_norm, mul_one]
      _ = ε * ‖P1_op‖ := by
          dsimp only [A']; rw [norm_smul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg hε_pos.le]
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hP1_norm hε_pos.le
      _ < 1 := by linarith only [hε_lt1]
  rcases clm_neumann_inv_of_norm_lt_one hXA_lt1 with ⟨M, _, hM_L, hM_R⟩
  obtain ⟨R_A, hRA_def⟩ :
      ∃ R_A : H →L[ℂ] H, R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)) := ⟨_, rfl⟩
  have hRA_eq : R_A = R_D.comp M := hRA_def.trans (clm_fluct_eq_comp hM_L hM_R)
  have hRA_sa : IsSelfAdjoint R_A := by rw [hRA_def]; exact clm_fluct_sa hRD_sa hA_sa hM_L hM_R
  have hRA_inj : Function.Injective R_A := by
    rw [hRA_def]; exact clm_fluct_inj hRD_inj hM_L hM_R
  rcases clm_fluct_second_resolvent hRD_sa hA_sa hM_L hM_R with ⟨hres_r, hres_l⟩
  rw [← hRA_def] at hres_r hres_l
  have hgauge := clm_fluct_gauge_cov hM_L hM_R hU1 hU2 hCu_leib hCu_comm hCuStar_comm
  rw [← hRA_def] at hgauge
  exact ⟨R_A, M, hU2, hpg.1, hpg.2, hA_sa, hM_L, hM_R, hRA_def, hRA_eq, hRA_sa, hRA_inj,
    hres_r, hres_l, hgauge.1, hgauge.2⟩

/-- GNS spectral-gap inner-fluctuation and resolvent back-reaction theorem.
For a unital C⋆-algebra `A`, state `ω`, asymmetric projection `P` (`0 < (ω P).re < (ω (1 - P)).re`),
and self-adjoint unitary `u`, constructs the spectral-gap resolvent `R_D = P_Ω + w (1 - P_Ω)`
with bounded directional commutators `C a` for every `a : A`, pure-gauge invariance for `U C u`,
curved self-adjoint 1-form `A'`, unitary gauge covariance `R_{D + A^u} = U R_{D + A} U*`,
spectral norm expansion `‖R_D‖ < ‖R_A‖`, and resolvent-dressed weight shift
`(ω P).re < (ψ_A P).re < (ψ_A (1 - P)).re < (ω (1 - P)).re`. -/
theorem exists_gns_spectral_gap_inner_fluctuation {ω : A →ₚ[ℂ] ℂ} {P u : A}
    (hω : ω 1 = 1)
    (hP_sq : star P * P = P) (hP_sa : IsSelfAdjoint P)
    (hw_pos : 0 < (ω P).re) (hw_lt : (ω P).re < (ω (1 - P)).re)
    (hu_star : star u = u) (hu_sq : star u * u = 1) :
    let Ω : ω.GNS := (ω.toPreGNS (1 : A) : ω.GNS)
    let U : ω.GNS →L[ℂ] ω.GNS := ω.gnsStarAlgHom u
    ∃ (P_Ω R_D R_A A' M : ω.GNS →L[ℂ] ω.GNS) (C : A → (ω.GNS →L[ℂ] ω.GNS)),
      (star P_Ω).comp P_Ω = P_Ω ∧ IsSelfAdjoint P_Ω ∧ P_Ω Ω = Ω ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧ R_D Ω = Ω ∧ ‖R_D‖ = 1 ∧
      R_D.comp P_Ω = P_Ω ∧
      (∀ a : A, (R_D.comp (C a)).comp R_D =
        -(R_D.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp R_D)) ∧
      (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      R_D.comp (Ring.inverse (1 + (U.comp (C u)).comp R_D)) = (U.comp R_D).comp (star U) ∧
      ‖R_D.comp (Ring.inverse (1 + (U.comp (C u)).comp R_D))‖ = ‖R_D‖ ∧
      IsSelfAdjoint A' ∧
      M.comp (1 + A'.comp R_D) = 1 ∧ (1 + A'.comp R_D).comp M = 1 ∧
      R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)) ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A').comp R_A) ∧
      R_A - R_D = -((R_A.comp A').comp R_D) ∧
      (⟪Ω, A' Ω⟫_ℂ).re < 0 ∧
      ‖R_D‖ < ‖R_A‖ ∧
      R_D.comp (Ring.inverse (1 + ((U.comp A').comp (star U) + U.comp (C u)).comp R_D)) =
        (U.comp R_A).comp (star U) ∧
      ‖R_D.comp (Ring.inverse (1 + ((U.comp A').comp (star U) + U.comp (C u)).comp R_D))‖ =
        ‖R_A‖ ∧
      (let v_n : ω.GNS := ((‖R_A Ω‖ : ℝ) : ℂ)⁻¹ • R_A Ω
       ⟪v_n, ω.gnsStarAlgHom (1 : A) v_n⟫_ℂ = 1 ∧
       (ω P).re < (⟪v_n, ω.gnsStarAlgHom P v_n⟫_ℂ).re ∧
       (⟪v_n, ω.gnsStarAlgHom P v_n⟫_ℂ).re < (⟪v_n, ω.gnsStarAlgHom (1 - P) v_n⟫_ℂ).re ∧
       (⟪v_n, ω.gnsStarAlgHom (1 - P) v_n⟫_ℂ).re < (ω (1 - P)).re) := by
  let Ω : ω.GNS := (ω.toPreGNS (1 : A) : ω.GNS)
  let U : ω.GNS →L[ℂ] ω.GNS := ω.gnsStarAlgHom u
  let w₁ : ℝ := (ω P).re
  let w₂ : ℝ := (ω (1 - P)).re
  have hΩ_expect : ∀ a : A, ⟪Ω, ω.gnsStarAlgHom a Ω⟫_ℂ = ω a := fun a ↦ by
    change ⟪(ω.toPreGNS 1 : ω.GNS), (ω.gnsNonUnitalStarAlgHom a) (ω.toPreGNS 1 : ω.GNS)⟫_ℂ = ω a
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, Completion.inner_coe,
      PositiveLinearMap.preGNS_inner_def]
    simp [PositiveLinearMap.leftMulMapPreGNS]
  have hΩ_norm : ‖Ω‖ = 1 := by
    have hsq : ‖Ω‖ * ‖Ω‖ = 1 := by
      have hre := congrArg Complex.re (hΩ_expect 1)
      rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hω, Complex.one_re] at hre
      simpa [pow_two] using hre
    rw [← Real.sqrt_mul_self (norm_nonneg Ω), hsq, Real.sqrt_one]
  have hΩ_self : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ_norm]; simp
  have hw_sum : w₁ + w₂ = 1 := by
    have hs : ω P + ω (1 - P) = 1 := by rw [← map_add, add_sub_cancel, hω]
    simpa only [w₁, w₂, Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  have hw2_pos : 0 < w₂ := lt_trans hw_pos hw_lt
  have hw1_lt1 : w₁ < 1 := by linarith only [hw_sum, hw2_pos]
  have hP1_nn : (0 : A) ≤ P := by rw [← hP_sq]; exact star_mul_self_nonneg P
  have hωP1_eq : ω P = (w₁ : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (ω.map_nonneg hP1_nn)).2.symm])
  have hP1_mul : P * P = P := by rwa [hP_sa.star_eq] at hP_sq
  have hP1_op_sa : IsSelfAdjoint (ω.gnsStarAlgHom P) := by
    change star (ω.gnsStarAlgHom P) = _; rw [← map_star, hP_sa.star_eq]
  have hP1_norm_le : ‖ω.gnsStarAlgHom P‖ ≤ 1 := by
    have hle := NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom P
    have hP1_n : ‖P‖ ≤ 1 := by
      have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by rw [← CStarRing.norm_star_mul_self, hP_sq]
      nlinarith only [hsq, norm_nonneg P]
    exact le_trans hle hP1_n
  have hU_sa : star U = U := by dsimp only [U]; rw [← map_star, hu_star]
  have hU1 : (star U).comp U = 1 := by
    change star (ω.gnsStarAlgHom u) * ω.gnsStarAlgHom u = 1
    rw [← map_star, ← map_mul, hu_sq, map_one]
  let ε : ℝ := w₁ * (w₂ - w₁)
  have hε_pos : 0 < ε := mul_pos hw_pos (sub_pos.mpr hw_lt)
  have hε_lt1 : ε < 1 := by
    have h1 : w₂ - w₁ < 1 := by linarith only [hw_sum, hw_pos]
    nlinarith only [hw_pos, hw1_lt1, h1]
  rcases clm_rankOne_gap_resolvent Ω hΩ_norm hw_pos hw1_lt1 with
    ⟨P_Ω, R_D, R_Dinv, hPΩ_apply, hPΩ_idem, hPΩ_sa, hPΩ_Ω, hRD_sa, hRD_invL, hRD_invR,
      hRD_inj, hRD_Ω, hRD_norm, hRD_PΩ, hRD_ker⟩
  let C : A → (ω.GNS →L[ℂ] ω.GNS) := fun a ↦
    -(R_Dinv.comp ((R_D.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp R_D).comp R_Dinv))
  have hC_id : ∀ a : A, (R_D.comp (C a)).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp R_D) := fun a ↦ by
    dsimp only [C]
    change R_D * -(R_Dinv * ((R_D * ω.gnsStarAlgHom a - ω.gnsStarAlgHom a * R_D) * R_Dinv)) *
        R_D = -(R_D * ω.gnsStarAlgHom a - ω.gnsStarAlgHom a * R_D)
    have hL : R_Dinv * R_D = 1 := hRD_invL
    have hR : R_D * R_Dinv = 1 := hRD_invR
    calc R_D * -(R_Dinv * ((R_D * ω.gnsStarAlgHom a - ω.gnsStarAlgHom a * R_D) * R_Dinv)) * R_D
        = -((R_D * R_Dinv) * (R_D * ω.gnsStarAlgHom a - ω.gnsStarAlgHom a * R_D) *
            (R_Dinv * R_D)) := by noncomm_ring
      _ = -(R_D * ω.gnsStarAlgHom a - ω.gnsStarAlgHom a * R_D) := by
          rw [hR, hL, one_mul, mul_one]
  rcases clm_spectral_gap_fluct_ops hRD_sa hRD_invL hRD_invR hRD_inj hRD_norm hU_sa hU1
      hP1_op_sa hP1_norm_le hε_pos hε_lt1 with
    ⟨R_A, M, hU2, hpg1, hpg2, hA_sa, hM_L, hM_R, hRA_def, hRA_eq, hRA_sa, hRA_inj,
      hres_r, hres_l, hgauge1, hgauge2⟩
  let A' : ω.GNS →L[ℂ] ω.GNS := (-(ε : ℂ)) • ω.gnsStarAlgHom P
  have hA_vac_neg : (⟪Ω, A' Ω⟫_ℂ).re < 0 := by
    dsimp only [A']
    rw [smul_apply, inner_smul_right, hΩ_expect P, hωP1_eq, neg_mul, Complex.neg_re,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith only [hε_pos, hw_pos]
  let v₁ : ω.GNS := ω.gnsStarAlgHom P Ω - ((w₁ : ℝ) : ℂ) • Ω
  have hv₁_orth : ⟪Ω, v₁⟫_ℂ = 0 := by
    dsimp only [v₁]
    rw [inner_sub_right, inner_smul_right, hΩ_expect P, hωP1_eq, hΩ_self, mul_one, sub_self]
  have hv₁_RD : R_D v₁ = ((w₁ : ℝ) : ℂ) • v₁ := hRD_ker v₁ (by rw [hPΩ_apply, hv₁_orth, zero_smul])
  have hP1_Ω : ω.gnsStarAlgHom P Ω = ((w₁ : ℝ) : ℂ) • Ω + v₁ := by dsimp only [v₁]; abel
  have hP1_v₁ : ω.gnsStarAlgHom P v₁ =
      ((w₁ * w₂ : ℝ) : ℂ) • Ω + ((w₂ : ℝ) : ℂ) • v₁ := by
    have hP1_idem_v : ω.gnsStarAlgHom P (ω.gnsStarAlgHom P Ω) = ω.gnsStarAlgHom P Ω := by
      change (ω.gnsStarAlgHom P * ω.gnsStarAlgHom P) Ω = ω.gnsStarAlgHom P Ω
      rw [← map_mul, hP1_mul]
    have h1 : ω.gnsStarAlgHom P v₁ = ((w₂ : ℝ) : ℂ) • ω.gnsStarAlgHom P Ω := by
      dsimp only [v₁]
      rw [map_sub, map_smul, hP1_idem_v]
      have hw2_eq : (w₂ : ℂ) = 1 - (w₁ : ℂ) := by
        have : w₂ = 1 - w₁ := by linarith only [hw_sum]
        rw [this]; push_cast; rfl
      rw [hw2_eq, sub_smul, one_smul]
    rw [h1, hP1_Ω, smul_add, smul_smul, ← Complex.ofReal_mul, mul_comm w₂ w₁]
  have hv₁_norm : ‖v₁‖ = Real.sqrt (w₁ * w₂) := by
    have hv₁_self : ⟪v₁, v₁⟫_ℂ = ((w₁ * w₂ : ℝ) : ℂ) := by
      dsimp only [v₁]
      have hP_sq_in : ⟪ω.gnsStarAlgHom P Ω, ω.gnsStarAlgHom P Ω⟫_ℂ = ((w₁ : ℝ) : ℂ) := by
        rw [← sa_inner_right hP1_op_sa]
        change ⟪Ω, (ω.gnsStarAlgHom P * ω.gnsStarAlgHom P) Ω⟫_ℂ = ((w₁ : ℝ) : ℂ)
        rw [← map_mul, hP1_mul, hΩ_expect P, hωP1_eq]
      have hP1_l : ⟪ω.gnsStarAlgHom P Ω, Ω⟫_ℂ = ((w₁ : ℝ) : ℂ) := by
        rw [← inner_conj_symm, hΩ_expect P, hωP1_eq, Complex.conj_ofReal]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hP_sq_in,
        inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
        hP1_l, hΩ_expect P, hωP1_eq, hΩ_self, Complex.conj_ofReal, mul_one]
      have : w₁ * w₂ = w₁ - w₁ * w₁ := by
        have hw2_eq : w₂ = 1 - w₁ := by linarith only [hw_sum]
        rw [hw2_eq]; ring
      rw [this]; push_cast; ring
    have hsq : ‖v₁‖ * ‖v₁‖ = w₁ * w₂ := by
      have hre := congrArg Complex.re hv₁_self
      simpa [inner_self_eq_norm_sq_to_K, pow_two] using hre
    rw [← Real.sqrt_mul_self (norm_nonneg v₁), hsq]
  have hε_lt_σ : ε < w₁ * w₂ := by dsimp only [ε]; nlinarith only [hw_pos]
  have hε_lt_gap : ε < w₂ - w₁ := by
    dsimp only [ε]; nlinarith only [hw1_lt1, sub_pos.mpr hw_lt]
  rcases clm_spectral_gap_backreaction_block hΩ_norm hv₁_orth hv₁_norm rfl hw_pos hw_lt hw_sum
      hε_pos hε_lt_σ hε_lt_gap hRD_norm hRD_Ω hv₁_RD hP1_Ω hP1_v₁ rfl hM_L hRA_eq with
    ⟨hRD_lt_RA, hvn_norm, hψ_gt_w1, hψ_lt_sub⟩
  let v_n : ω.GNS := ((‖R_A Ω‖ : ℝ) : ℂ)⁻¹ • R_A Ω
  have hvn_one : ⟪v_n, ω.gnsStarAlgHom (1 : A) v_n⟫_ℂ = 1 := by
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hvn_norm]; simp
  have hψ_sum : (⟪v_n, ω.gnsStarAlgHom P v_n⟫_ℂ).re +
      (⟪v_n, ω.gnsStarAlgHom (1 - P) v_n⟫_ℂ).re = 1 := by
    have hs : ⟪v_n, ω.gnsStarAlgHom P v_n⟫_ℂ + ⟪v_n, ω.gnsStarAlgHom (1 - P) v_n⟫_ℂ = 1 := by
      rw [← inner_add_right, ← add_apply, ← map_add, add_sub_cancel, hvn_one]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  have hψ_p1_lt_p2 : (⟪v_n, ω.gnsStarAlgHom P v_n⟫_ℂ).re <
      (⟪v_n, ω.gnsStarAlgHom (1 - P) v_n⟫_ℂ).re := by linarith only [hψ_sum, hψ_lt_sub]
  have hψ_p2_lt_w2 : (⟪v_n, ω.gnsStarAlgHom (1 - P) v_n⟫_ℂ).re < w₂ := by
    linarith only [hψ_sum, hw_sum, hψ_gt_w1]
  exact ⟨P_Ω, R_D, R_A, A', M, C,
    hPΩ_idem, hPΩ_sa, hPΩ_Ω, hRD_sa, hRD_inj, hRD_Ω, hRD_norm, hRD_PΩ,
    hC_id, hU1, hU2, hpg1, hpg2,
    hA_sa, hM_L, hM_R, hRA_def, hRA_sa, hRA_inj, hres_r, hres_l,
    hA_vac_neg, hRD_lt_RA, hgauge1, hgauge2,
    hvn_one, hψ_gt_w1, hψ_p1_lt_p2, hψ_p2_lt_w2⟩

end GeneralGNSAndOperators
