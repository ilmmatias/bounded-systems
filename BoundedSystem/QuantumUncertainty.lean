module

public import BoundedSystem.GNS
public import BoundedSystem.PauliClifford
public import BoundedSystem.LiebRobinson
public import BoundedSystem.Entropy

/-!
This module derives the general C⋆-algebraic Robertson–Heisenberg uncertainty relation from the GNS
inner-product structure (`GNS.lean`) and specializes it to `BoundedSystem`:

- GNS inner-product identities and Cauchy–Schwarz for any positive linear functional `ω : A →ₚ[ℂ] ℂ`
  on a unital C⋆-algebra `A`, `‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re`.
- `stateVariance ω x = (ω (star (x - ω x • 1) * (x - ω x • 1))).re ≥ 0`.
- The Robertson–Heisenberg bound for any positive functional `ω` and self-adjoint `x, y`,
  `‖ω (x * y - y * x)‖ ^ 2 ≤ 4 * stateVariance ω x * stateVariance ω y`.
- Specialization to `B.symGen` and `B.fluxGen` (`symGen_fluxGen_uncertainty`), plus exact depth-2
  tracial variances `stateVariance τ.toPosMap B.symGen = ‖B.fwd‖ ^ 2` and
  `stateVariance τ.toPosMap B.fluxGen = ‖B.fwd‖ ^ 2`.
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

end GeneralUncertainty

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Robertson–Heisenberg uncertainty relation for the internal generators `B.symGen` and `B.fluxGen`
in any positive linear functional `ω : B.Alg →ₚ[ℂ] ℂ`. -/
theorem symGen_fluxGen_uncertainty (ω : B.Alg →ₚ[ℂ] ℂ) :
    ‖ω (adOp B.symGen B.fluxGen)‖ ^ 2 ≤
      4 * stateVariance ω B.symGen * stateVariance ω B.fluxGen :=
  robertson_heisenberg_uncertainty ω B.isSelfAdjoint_symGen B.isSelfAdjoint_fluxGen

/-- At depth 2, `stateVariance τ.toPosMap B.symGen = ‖B.fwd‖ ^ 2`. -/
theorem tracial_variance_symGen_of_fwd_sq_eq_zero (τ : B.FaithfulTracialState)
    (h2 : B.fwd ^ 2 = 0) :
    stateVariance τ.toPosMap B.symGen = ‖B.fwd‖ ^ 2 := by
  have h0 : τ.toPosMap B.symGen = 0 := by
    simpa [pow_one] using FaithfulTracialState.odd_pow_symGen_eq_zero B τ 0
  unfold stateVariance
  rw [h0, zero_smul, sub_zero, B.isSelfAdjoint_symGen.star_eq, ← sq,
    B.symGen_sq_of_fwd_sq_eq_zero h2, map_smul, τ.map_one, smul_eq_mul, mul_one,
    Complex.ofReal_re]

/-- At depth 2, `stateVariance τ.toPosMap B.fluxGen = ‖B.fwd‖ ^ 2`. -/
theorem tracial_variance_fluxGen_of_fwd_sq_eq_zero (τ : B.FaithfulTracialState)
    (h2 : B.fwd ^ 2 = 0) :
    stateVariance τ.toPosMap B.fluxGen = ‖B.fwd‖ ^ 2 := by
  have h0 : τ.toPosMap B.fluxGen = 0 := by
    simpa [pow_one] using FaithfulTracialState.odd_pow_fluxGen_eq_zero B τ 0
  unfold stateVariance
  rw [h0, zero_smul, sub_zero, B.isSelfAdjoint_fluxGen.star_eq, ← sq,
    B.fluxGen_sq_of_fwd_sq_eq_zero h2, map_smul, τ.map_one, smul_eq_mul, mul_one,
    Complex.ofReal_re]

/-- Past-layer compressed positive linear functional `ω₀(x) = 2 * τ(Π^past_0 * x * Π^past_0)`. At
causal depth 2 (`B.fwd ^ 2 = 0`, `B.fwd ≠ 0`), `ω₀` is a normalized state saturating the
Robertson–Heisenberg uncertainty relation for `B.symGen` and `B.fluxGen`. -/
noncomputable def depthTwoPastLayerState (τ : B.FaithfulTracialState) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun x ↦ (2 : ℂ) * τ.toPosMap (B.pastLayerProj 0 * x * B.pastLayerProj 0)
      map_add' := fun x y ↦ by rw [mul_add, add_mul, map_add, mul_add]
      map_smul' := fun c x ↦ by
        rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
        ring }
  monotone' := monotone_of_nonneg_star_mul_self
    { toFun := fun x ↦ (2 : ℂ) * τ.toPosMap (B.pastLayerProj 0 * x * B.pastLayerProj 0)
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
      have hpos : (0 : ℂ) ≤ τ.toPosMap (star (s * B.pastLayerProj 0) * (s * B.pastLayerProj 0)) :=
        by simpa using τ.toPosMap.monotone' (star_mul_self_nonneg (s * B.pastLayerProj 0))
      have h2 : (0 : ℂ) ≤ (2 : ℂ) := by norm_num
      exact mul_nonneg h2 hpos

@[simp]
theorem depthTwoPastLayerState_apply (τ : B.FaithfulTracialState) (x : B.Alg) :
    B.depthTwoPastLayerState τ x =
      (2 : ℂ) * τ.toPosMap (B.pastLayerProj 0 * x * B.pastLayerProj 0) :=
  rfl

theorem depthTwoPastLayerState_one (τ : B.FaithfulTracialState) (h2 : B.fwd ^ 2 = 0)
    (hf : B.fwd ≠ 0) : B.depthTwoPastLayerState τ 1 = 1 := by
  rw [depthTwoPastLayerState_apply, mul_one, B.pastLayerProj_mul_self,
    B.tracial_pastLayerProj_zero_of_fwd_sq_eq_zero τ h2 hf]
  norm_num

/-- Exact depth-2 saturation of the Robertson–Heisenberg uncertainty relation for `B.symGen` and
`B.fluxGen` in the past-layer state `B.depthTwoPastLayerState τ`. -/
theorem symGen_fluxGen_uncertainty_eq_of_fwd_sq_eq_zero (τ : B.FaithfulTracialState)
    (h2 : B.fwd ^ 2 = 0) (hf : B.fwd ≠ 0) :
    ‖B.depthTwoPastLayerState τ (adOp B.symGen B.fluxGen)‖ ^ 2 =
      4 * stateVariance (B.depthTwoPastLayerState τ) B.symGen *
        stateVariance (B.depthTwoPastLayerState τ) B.fluxGen := by
  have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have h1 := B.depthTwoPastLayerState_one τ h2 hf
  have hP0_fwd : B.pastLayerProj 0 * B.fwd * B.pastLayerProj 0 = 0 := by
    simpa [pow_one] using B.pastLayerProj_mul_fwd_pow_succ_mul_pastLayerProj 0 0
  have hP0_bwd : B.pastLayerProj 0 * B.bwd * B.pastLayerProj 0 = 0 := by
    have hs := congrArg star hP0_fwd
    rw [star_mul, star_mul, B.star_pastLayerProj, star_fwd, star_zero B.Alg, ← mul_assoc] at hs
    exact hs
  have hsym0 : B.depthTwoPastLayerState τ B.symGen = 0 := by
    rw [depthTwoPastLayerState_apply, symGen, mul_add, add_mul, hP0_fwd, hP0_bwd, add_zero,
      map_zero, mul_zero]
  have hflux0 : B.depthTwoPastLayerState τ B.fluxGen = 0 := by
    rw [depthTwoPastLayerState_apply, fluxGen, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      hP0_fwd, hP0_bwd, sub_zero, smul_zero, map_zero, mul_zero]
  have hvar_sym : stateVariance (B.depthTwoPastLayerState τ) B.symGen = ‖B.fwd‖ ^ 2 := by
    unfold stateVariance
    rw [hsym0, zero_smul, sub_zero, B.isSelfAdjoint_symGen.star_eq, ← sq,
      B.symGen_sq_of_fwd_sq_eq_zero h2, map_smul, h1, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hvar_flux : stateVariance (B.depthTwoPastLayerState τ) B.fluxGen = ‖B.fwd‖ ^ 2 := by
    unfold stateVariance
    rw [hflux0, zero_smul, sub_zero, B.isSelfAdjoint_fluxGen.star_eq, ← sq,
      B.fluxGen_sq_of_fwd_sq_eq_zero h2, map_smul, h1, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hP0_bf : B.pastLayerProj 0 * (B.bwd * B.fwd) * B.pastLayerProj 0 = 0 := by
    have hbf : B.bwd * B.fwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • B.pastLayerProj 1 := by
      rw [B.pastLayerProj_one_eq_sourceProj_one_of_fwd_sq_eq_zero h2, sourceProj,
        pow_one, pow_one, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hr_ne),
        Complex.ofReal_one, one_smul]
    rw [hbf, mul_smul_comm, smul_mul_assoc, B.pastLayerProj_mul_of_ne (by decide : (0 : ℕ) ≠ 1),
      zero_mul, smul_zero]
  have hP0_fb : B.pastLayerProj 0 * (B.fwd * B.bwd) * B.pastLayerProj 0 =
      ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • B.pastLayerProj 0 := by
    have hfb : B.fwd * B.bwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • B.pastLayerProj 0 := by
      rw [B.pastLayerProj_zero_eq_targetProj_one_of_fwd_sq_eq_zero h2 hf, targetProj,
        pow_one, pow_one, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hr_ne),
        Complex.ofReal_one, one_smul]
    rw [hfb, mul_smul_comm, smul_mul_assoc, B.pastLayerProj_mul_self, B.pastLayerProj_mul_self]
  have hcomm_val : B.depthTwoPastLayerState τ (adOp B.symGen B.fluxGen) =
      -((2 : ℂ) * Complex.I * ((‖B.fwd‖ ^ 2 : ℝ) : ℂ)) := by
    rw [adOp_apply, B.symGen_comm_fluxGen_of_fwd_sq_eq_zero h2, map_smul, smul_eq_mul,
      depthTwoPastLayerState_apply, mul_sub, sub_mul, hP0_bf, hP0_fb, zero_sub, map_neg,
      map_smul, smul_eq_mul, B.tracial_pastLayerProj_zero_of_fwd_sq_eq_zero τ h2 hf]
    ring
  rw [hcomm_val, hvar_sym, hvar_flux, norm_neg, norm_mul, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  ring

end BoundedSystem
