module

public import BoundedSystem.GNS
public import BoundedSystem.PauliClifford
public import BoundedSystem.CausalCutoff
public import BoundedSystem.Entropy

/-!
This module derives the general C⋆-algebraic Robertson–Heisenberg uncertainty relation from the GNS
inner-product structure (`GNS.lean`) and specializes it to `BoundedSystem`:

- GNS inner-product identities and Cauchy–Schwarz for any positive linear functional `ω : A →ₚ[ℂ] ℂ`
  on a unital C⋆-algebra `A`, `‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re`.
- `stateVariance ω x = (ω (star (x - ω x • 1) * (x - ω x • 1))).re ≥ 0`.
- The Robertson–Heisenberg bound for any positive functional `ω` and self-adjoint `x, y`,
  `‖ω (x * y - y * x)‖ ^ 2 ≤ 4 * stateVariance ω x * stateVariance ω y`, together with its
  saturation condition for anticommuting scaled involutions.
- Specialization to `B.symGen` and `B.fluxGen` (`symGen_fluxGen_uncertainty`), tracial variances
  `2 * ‖B.fwd‖ ^ 2 * (B.tracial (B.sourceProj 1)).re`, the normalized initial past-layer state
  `B.pastLayerZeroState`, and concrete depth-2 uncertainty saturation on `chainModel 2`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

universe u

section GeneralUncertainty

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- GNS inner product between `π_ω(a) Ω_ω` and `π_ω(b) Ω_ω` equals `ω (star a * b)`. -/
theorem gns_inner_star_mul (ω : A →ₚ[ℂ] ℂ) (a b : A) :
    ⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ =
      ω (star a * b) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  change ⟪gnsCyclicVector ω, (ω.gnsStarAlgHom (star a) * ω.gnsStarAlgHom b) (gnsCyclicVector ω)⟫_ℂ =
    ω (star a * b)
  rw [← map_mul, gns_expectation]

/-- Any positive linear functional `ω : A →ₚ[ℂ] ℂ` commutes with `star`. -/
theorem posMap_star (ω : A →ₚ[ℂ] ℂ) (a : A) : ω (star a) = star (ω a) := by
  have h := gns_inner_star_mul ω a 1
  rw [mul_one, map_one] at h
  have h1 : (1 : ω.GNS →L[ℂ] ω.GNS) (gnsCyclicVector ω) = gnsCyclicVector ω := rfl
  rw [h1] at h
  rw [← h, ← inner_conj_symm, gns_expectation]
  rfl

/-- Norm squared of `π_ω(a) Ω_ω` in `ω.GNS` equals `(ω (star a * a)).re`. -/
theorem gns_norm_sq (ω : A →ₚ[ℂ] ℂ) (a : A) :
    ‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ ^ 2 = (ω (star a * a)).re := by
  have h := gns_inner_star_mul ω a a
  have hre := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at hre
  change ((‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ : ℂ) ^ 2).re = (ω (star a * a)).re at hre
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-- GNS Cauchy–Schwarz inequality for positive linear functionals on a unital C⋆-algebra. -/
theorem gns_cauchy_schwarz (ω : A →ₚ[ℂ] ℂ) (a b : A) :
    ‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re := by
  rw [← gns_inner_star_mul ω a b, ← gns_norm_sq ω a, ← gns_norm_sq ω b]
  have hcs : ‖⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ‖ ≤
      ‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ * ‖ω.gnsStarAlgHom b (gnsCyclicVector ω)‖ :=
    norm_inner_le_norm _ _
  have hsq : ‖⟪ω.gnsStarAlgHom a (gnsCyclicVector ω),
      ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ‖ ^ 2 ≤
      (‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ * ‖ω.gnsStarAlgHom b (gnsCyclicVector ω)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  simpa [mul_pow] using hsq

/-- Variance of an observable `x : A` in a positive linear functional `ω : A →ₚ[ℂ] ℂ`. -/
noncomputable def stateVariance (ω : A →ₚ[ℂ] ℂ) (x : A) : ℝ :=
  (ω (star (x - ω x • (1 : A)) * (x - ω x • (1 : A)))).re

theorem stateVariance_nonneg (ω : A →ₚ[ℂ] ℂ) (x : A) : 0 ≤ stateVariance ω x := by
  unfold stateVariance
  rw [← gns_norm_sq]
  positivity

/-- General Robertson–Heisenberg uncertainty relation for any state `ω` (`ω 1 = 1`) and any two
self-adjoint observables `x, y : A`. -/
theorem robertson_heisenberg_uncertainty (ω : A →ₚ[ℂ] ℂ) {x y : A}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    ‖ω (x * y - y * x)‖ ^ 2 ≤ 4 * stateVariance ω x * stateVariance ω y := by
  let dx : A := x - ω x • (1 : A)
  let dy : A := y - ω y • (1 : A)
  have hwx : star (ω x) = ω x := by rw [← posMap_star, hx.star_eq]
  have hwy : star (ω y) = ω y := by rw [← posMap_star, hy.star_eq]
  have hdx : star dx = dx := by
    simp only [dx, star_sub, star_smul, star_one, hx.star_eq, hwx]
  have hdy : star dy = dy := by
    simp only [dy, star_sub, star_smul, star_one, hy.star_eq, hwy]
  have hcomm : dx * dy - dy * dx = x * y - y * x := by
    simp only [dx, dy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_sub, smul_smul, mul_comm (ω x) (ω y)]
    abel
  have hconj : ω (dy * dx) = star (ω (dx * dy)) := by
    rw [← posMap_star, star_mul, hdx, hdy]
  have hdiff : ω (x * y - y * x) = ω (dx * dy) - star (ω (dx * dy)) := by
    rw [← hcomm, map_sub, hconj]
  have hnorm : ‖ω (x * y - y * x)‖ ≤ 2 * ‖ω (dx * dy)‖ := by
    rw [hdiff]
    calc
      ‖ω (dx * dy) - star (ω (dx * dy))‖ ≤ ‖ω (dx * dy)‖ + ‖star (ω (dx * dy))‖ :=
        norm_sub_le _ _
      _ = 2 * ‖ω (dx * dy)‖ := by rw [norm_star]; ring
  have hsq : ‖ω (x * y - y * x)‖ ^ 2 ≤ 4 * ‖ω (dx * dy)‖ ^ 2 := by
    have h1 : ‖ω (x * y - y * x)‖ ^ 2 ≤ (2 * ‖ω (dx * dy)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
  have hcs : ‖ω (dx * dy)‖ ^ 2 ≤ stateVariance ω x * stateVariance ω y := by
    have h := gns_cauchy_schwarz ω dx dy
    rw [hdx] at h
    simpa [stateVariance, dx, dy, hdx, hdy] using h
  linarith

omit [StarOrderedRing A] in
/-- Saturation of the Robertson–Heisenberg uncertainty relation for any centered anticommuting
scaled involutions `x, y` in a normalized state `ω` with `‖ω (x * y)‖ = r ^ 2`. -/
theorem robertson_heisenberg_uncertainty_eq_of_anticommute (ω : A →ₚ[ℂ] ℂ)
    {x y : A} {r : ℝ} (h1 : ω 1 = 1) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (hωx : ω x = 0) (hωy : ω y = 0)
    (hxsq : x ^ 2 = ((r ^ 2 : ℝ) : ℂ) • (1 : A))
    (hysq : y ^ 2 = ((r ^ 2 : ℝ) : ℂ) • (1 : A))
    (hanti : x * y + y * x = 0) (hxy : ‖ω (x * y)‖ = r ^ 2) :
    ‖ω (x * y - y * x)‖ ^ 2 = 4 * stateVariance ω x * stateVariance ω y := by
  have hvarx : stateVariance ω x = r ^ 2 := by
    unfold stateVariance
    rw [hωx, zero_smul, sub_zero, hx.star_eq, ← sq, hxsq, map_smul, h1, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  have hvary : stateVariance ω y = r ^ 2 := by
    unfold stateVariance
    rw [hωy, zero_smul, sub_zero, hy.star_eq, ← sq, hysq, map_smul, h1, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  have hyx : y * x = -(x * y) := eq_neg_of_add_eq_zero_right hanti
  have hcomm : x * y - y * x = (2 : ℂ) • (x * y) := by
    rw [hyx, sub_neg_eq_add, ← two_smul ℂ]
  rw [hcomm, map_smul, smul_eq_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hxy, hvarx, hvary]
  ring

end GeneralUncertainty

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Robertson–Heisenberg uncertainty relation for the internal generators `B.symGen` and `B.fluxGen`
in `B.tracial`. -/
theorem symGen_fluxGen_uncertainty :
    ‖B.tracial (adOp B.symGen B.fluxGen)‖ ^ 2 ≤
      4 * stateVariance B.tracial B.symGen * stateVariance B.tracial B.fluxGen :=
  robertson_heisenberg_uncertainty B.tracial B.isSelfAdjoint_symGen B.isSelfAdjoint_fluxGen

/-- Tracial variance of `B.symGen`. -/
theorem tracial_variance_symGen :
    stateVariance B.tracial B.symGen = 2 * ‖B.fwd‖ ^ 2 * (B.tracial (B.sourceProj 1)).re := by
  have h0 : B.tracial B.symGen = 0 := by
    simpa [pow_one] using B.odd_pow_symGen_eq_zero 0
  have htr_f2 : B.tracial (B.fwd ^ 2) = 0 := by
    refine B.tracial_eq_zero_of_pow_eq_zero (m := B.causalDepth) ?_
    rw [← pow_mul, mul_comm, pow_mul, B.fwd_pow_causalDepth, zero_pow (by norm_num)]
  have htr_b2 : B.tracial (B.bwd ^ 2) = 0 := by
    refine B.tracial_eq_zero_of_pow_eq_zero (m := B.causalDepth) ?_
    rw [← pow_mul, mul_comm, pow_mul, B.bwd_pow_causalDepth, zero_pow (by norm_num)]
  have hbf : B.bwd * B.fwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • B.sourceProj 1 := by
    by_cases hf : B.fwd = 0
    · simp [hf]
    · have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
      rw [sourceProj, pow_one, pow_one, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one, one_smul]
  have hsq : B.symGen ^ 2 = (B.fwd ^ 2 + B.bwd ^ 2) + (B.fwd * B.bwd + B.bwd * B.fwd) := by
    rw [sq, sq, sq, symGen, add_mul, mul_add, mul_add]
    abel
  unfold stateVariance
  rw [h0, zero_smul, sub_zero, B.isSelfAdjoint_symGen.star_eq, ← sq, hsq, map_add, map_add,
    htr_f2, htr_b2, add_zero, zero_add, map_add, B.tracial_mul_comm B.fwd B.bwd, hbf, map_smul,
    smul_eq_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

/-- Tracial variance of `B.fluxGen`. -/
theorem tracial_variance_fluxGen :
    stateVariance B.tracial B.fluxGen = 2 * ‖B.fwd‖ ^ 2 * (B.tracial (B.sourceProj 1)).re := by
  have h0 : B.tracial B.fluxGen = 0 := by
    simpa [pow_one] using B.odd_pow_fluxGen_eq_zero 0
  have htr_f2 : B.tracial (B.fwd ^ 2) = 0 := by
    refine B.tracial_eq_zero_of_pow_eq_zero (m := B.causalDepth) ?_
    rw [← pow_mul, mul_comm, pow_mul, B.fwd_pow_causalDepth, zero_pow (by norm_num)]
  have htr_b2 : B.tracial (B.bwd ^ 2) = 0 := by
    refine B.tracial_eq_zero_of_pow_eq_zero (m := B.causalDepth) ?_
    rw [← pow_mul, mul_comm, pow_mul, B.bwd_pow_causalDepth, zero_pow (by norm_num)]
  have hbf : B.bwd * B.fwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • B.sourceProj 1 := by
    by_cases hf : B.fwd = 0
    · simp [hf]
    · have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
      rw [sourceProj, pow_one, pow_one, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one, one_smul]
  have hsq : B.fluxGen ^ 2 = -(B.fwd ^ 2 + B.bwd ^ 2) + (B.fwd * B.bwd + B.bwd * B.fwd) := by
    rw [sq, sq, sq, fluxGen, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub,
      mul_sub]
    abel
  unfold stateVariance
  rw [h0, zero_smul, sub_zero, B.isSelfAdjoint_fluxGen.star_eq, ← sq, hsq, map_add, map_neg,
    map_add, htr_f2, htr_b2, add_zero, neg_zero, zero_add, map_add, B.tracial_mul_comm B.fwd B.bwd,
    hbf, map_smul, smul_eq_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

/-- Normalized past-layer boundary state `ω₀(x) = τ(Π^past_0)⁻¹ * τ(Π^past_0 * x * Π^past_0)` at
arbitrary causal depth. -/
noncomputable def pastLayerZeroState : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun x ↦
        (B.tracial (B.pastLayerProj 0))⁻¹ *
          B.tracial (B.pastLayerProj 0 * x * B.pastLayerProj 0)
      map_add' := fun x y ↦ by rw [mul_add, add_mul, map_add, mul_add]
      map_smul' := fun c x ↦ by
        rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
        ring }
  monotone' := monotone_of_nonneg_star_mul_self
    { toFun := fun x ↦
        (B.tracial (B.pastLayerProj 0))⁻¹ *
          B.tracial (B.pastLayerProj 0 * x * B.pastLayerProj 0)
      map_add' := fun x y ↦ by rw [mul_add, add_mul, map_add, mul_add]
      map_smul' := fun c x ↦ by
        rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
        ring }
    fun s ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have heq : B.pastLayerProj 0 * (star s * s) * B.pastLayerProj 0 =
          star (s * B.pastLayerProj 0) * (s * B.pastLayerProj 0) := by
        rw [star_mul, B.star_pastLayerProj]
        simp only [mul_assoc]
      rw [heq]
      have hpos : (0 : ℂ) ≤
          B.tracial (star (s * B.pastLayerProj 0) * (s * B.pastLayerProj 0)) := by
        simpa using B.tracial.monotone' (star_mul_self_nonneg (s * B.pastLayerProj 0))
      have hP0_nn : (0 : ℂ) ≤ B.tracial (B.pastLayerProj 0) := by
        have hmul : star (B.pastLayerProj 0) * B.pastLayerProj 0 = B.pastLayerProj 0 := by
          rw [B.star_pastLayerProj, B.pastLayerProj_mul_self]
        have h : B.tracial 0 ≤ B.tracial (star (B.pastLayerProj 0) * B.pastLayerProj 0) :=
          B.tracial.monotone' (star_mul_self_nonneg (B.pastLayerProj 0))
        rwa [map_zero, hmul] at h
      have hinv_nn : (0 : ℂ) ≤ (B.tracial (B.pastLayerProj 0))⁻¹ := by
        rcases Complex.le_def.mp hP0_nn with ⟨hre, him⟩
        have hre_pos : 0 < (B.tracial (B.pastLayerProj 0)).re :=
          B.tracial_proj_re_pos (B.isProjection_pastLayerProj 0) B.pastLayerProj_zero_ne_zero
        have heq_real : B.tracial (B.pastLayerProj 0) =
            ((B.tracial (B.pastLayerProj 0)).re : ℂ) :=
          Complex.ext rfl (by simpa using him.symm)
        rw [heq_real, ← Complex.ofReal_inv]
        exact Complex.le_def.mpr ⟨inv_nonneg.mpr hre_pos.le, by simp⟩
      exact mul_nonneg hinv_nn hpos

@[simp]
theorem pastLayerZeroState_apply (x : B.Alg) :
    B.pastLayerZeroState x =
      (B.tracial (B.pastLayerProj 0))⁻¹ *
        B.tracial (B.pastLayerProj 0 * x * B.pastLayerProj 0) :=
  rfl

/-- `B.pastLayerZeroState` is normalized (`B.pastLayerZeroState 1 = 1`) for every
`BoundedSystem` `B`. -/
@[simp]
theorem pastLayerZeroState_one : B.pastLayerZeroState 1 = 1 := by
  rw [pastLayerZeroState_apply, mul_one, B.pastLayerProj_mul_self,
    inv_mul_cancel₀ B.tracial_pastLayerProj_zero_ne_zero]

/-- Concrete depth-2 saturation of the Robertson–Heisenberg uncertainty relation for `symGen` and
`fluxGen` on `chainModel 2` in `(chainModel 2).pastLayerZeroState`. -/
theorem chainModel_two_symGen_fluxGen_uncertainty_eq :
    ‖(chainModel 2).pastLayerZeroState (adOp (chainModel 2).symGen (chainModel 2).fluxGen)‖ ^ 2 =
      4 * stateVariance (chainModel 2).pastLayerZeroState (chainModel 2).symGen *
        stateVariance (chainModel 2).pastLayerZeroState (chainModel 2).fluxGen := by
  have h2 : (chainModel 2).fwd ^ 2 = 0 := chainOp_pow_eq_zero 2
  have hf : (chainModel 2).fwd ≠ 0 := chainModel_fwd_ne_zero le_rfl
  have hr_ne : ‖(chainModel 2).fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hwag := (chainModel 2).commute_sq_commutator_iff_fwd_sq_eq_zero.mpr h2
  have hnc := (chainModel 2).exists_not_commute_iff_fwd_ne_zero.mpr hf
  have hP0_fwd : (chainModel 2).pastLayerProj 0 * (chainModel 2).fwd *
      (chainModel 2).pastLayerProj 0 = 0 := by
    simpa [pow_one] using (chainModel 2).pastLayerProj_mul_fwd_pow_succ_mul_pastLayerProj 0 0
  have hP0_bwd : (chainModel 2).pastLayerProj 0 * (chainModel 2).bwd *
      (chainModel 2).pastLayerProj 0 = 0 := by
    have hs := congrArg star hP0_fwd
    rw [star_mul, star_mul, (chainModel 2).star_pastLayerProj, star_fwd,
      star_zero (chainModel 2).Alg, ← mul_assoc] at hs
    exact hs
  have hsym0 : (chainModel 2).pastLayerZeroState (chainModel 2).symGen = 0 := by
    rw [pastLayerZeroState_apply, symGen, mul_add, add_mul, hP0_fwd, hP0_bwd, add_zero,
      map_zero, mul_zero]
  have hflux0 : (chainModel 2).pastLayerZeroState (chainModel 2).fluxGen = 0 := by
    rw [pastLayerZeroState_apply, fluxGen, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      hP0_fwd, hP0_bwd, sub_zero, smul_zero, map_zero, mul_zero]
  have hP0_bf : (chainModel 2).pastLayerProj 0 * ((chainModel 2).bwd * (chainModel 2).fwd) *
      (chainModel 2).pastLayerProj 0 = 0 := by
    have hbf : (chainModel 2).bwd * (chainModel 2).fwd =
        ((‖(chainModel 2).fwd‖ ^ 2 : ℝ) : ℂ) • (chainModel 2).pastLayerProj 1 := by
      rw [(chainModel 2).pastLayerProj_one_eq_sourceProj_one_iff.mpr hwag, sourceProj, pow_one,
        pow_one, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hr_ne),
        Complex.ofReal_one, one_smul]
    rw [hbf, mul_smul_comm, smul_mul_assoc,
      (chainModel 2).pastLayerProj_mul_of_ne (by decide : (0 : ℕ) ≠ 1), zero_mul, smul_zero]
  have hP0_fb : (chainModel 2).pastLayerProj 0 * ((chainModel 2).fwd * (chainModel 2).bwd) *
      (chainModel 2).pastLayerProj 0 =
      ((‖(chainModel 2).fwd‖ ^ 2 : ℝ) : ℂ) • (chainModel 2).pastLayerProj 0 := by
    have hfb : (chainModel 2).fwd * (chainModel 2).bwd =
        ((‖(chainModel 2).fwd‖ ^ 2 : ℝ) : ℂ) • (chainModel 2).pastLayerProj 0 := by
      rw [(chainModel 2).pastLayerProj_zero_eq_targetProj_one_iff.mpr ⟨hwag, hnc⟩, targetProj,
        pow_one, pow_one, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hr_ne),
        Complex.ofReal_one, one_smul]
    rw [hfb, mul_smul_comm, smul_mul_assoc, (chainModel 2).pastLayerProj_mul_self,
      (chainModel 2).pastLayerProj_mul_self]
  have hxy : ‖(chainModel 2).pastLayerZeroState ((chainModel 2).symGen * (chainModel 2).fluxGen)‖ =
      ‖(chainModel 2).fwd‖ ^ 2 := by
    rw [(chainModel 2).symGen_mul_fluxGen_iff.mpr hwag, map_smul, smul_eq_mul,
      pastLayerZeroState_apply, mul_sub, sub_mul, hP0_bf, hP0_fb, zero_sub, map_neg, map_smul,
      smul_eq_mul, mul_neg,
      mul_left_comm ((chainModel 2).tracial ((chainModel 2).pastLayerProj 0))⁻¹,
      inv_mul_cancel₀ (chainModel 2).tracial_pastLayerProj_zero_ne_zero, mul_one, mul_neg,
      norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  rw [adOp_apply]
  exact robertson_heisenberg_uncertainty_eq_of_anticommute (chainModel 2).pastLayerZeroState
    (chainModel 2).pastLayerZeroState_one (chainModel 2).isSelfAdjoint_symGen
    (chainModel 2).isSelfAdjoint_fluxGen hsym0 hflux0
    ((chainModel 2).symGen_sq_iff.mpr hwag) ((chainModel 2).fluxGen_sq_iff.mpr hwag)
    ((chainModel 2).symGen_mul_fluxGen_add_fluxGen_mul_symGen_iff.mpr hwag) hxy

end BoundedSystem
