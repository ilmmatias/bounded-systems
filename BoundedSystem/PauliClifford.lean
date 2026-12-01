module

public import BoundedSystem.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
This module develops the depth-2 Pauli/Clifford algebra and exact closed-form dynamics of a
`BoundedSystem` `B`:

- Depth-2 Clifford identities `B.symGen ^ 2 = ‖B.fwd‖² • 1`, `B.fluxGen ^ 2 = ‖B.fwd‖² • 1`, and
  exact anticommutation `{B.symGen, B.fluxGen} = 0`.
- Closed-form depth-2 propagators `G_fwd(z) = 1 + z • B.fwd`, `G_sym(z) = 2 + z • B.symGen`, and
  `H_causal(z) = z • B.fluxGen`.
- Exact Euler formula `B.unitaryEvol S θ = cos θ • 1 + (i * sin θ) • S` for any involution
  `S * S = 1`, specialized to `B.symGen` and `B.fluxGen` at depth 2.
-/

@[expose] public section

open scoped ComplexOrder
open NormedSpace

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

private noncomputable local instance instModuleRat : Module ℚ B.Alg :=
  Module.compHom B.Alg (algebraMap ℚ ℂ)

private local instance instIsScalarTowerRatComplex : IsScalarTower ℚ ℂ B.Alg :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private noncomputable local instance instNormedAlgebraRat : NormedAlgebra ℚ B.Alg :=
  NormedAlgebra.restrictScalars ℚ ℂ B.Alg

/-- At depth 2, `B.symGen ^ 2 = ‖B.fwd‖² • 1`. -/
theorem symGen_sq_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) :
    B.symGen ^ 2 = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
  have hsq : B.fwd * B.fwd = 0 := by rwa [sq] at h2
  have hb2 : B.bwd * B.bwd = 0 := by
    have h := congrArg star hsq
    simpa [star_mul] using h
  calc
    B.symGen ^ 2 = (B.fwd + B.bwd) * (B.fwd + B.bwd) := by rw [sq, symGen]
    _ = B.fwd * B.fwd + B.fwd * B.bwd + (B.bwd * B.fwd + B.bwd * B.bwd) := by
        rw [add_mul, mul_add, mul_add]
    _ = B.bwd * B.fwd + B.fwd * B.bwd := by
        rw [hsq, hb2, zero_add, add_zero, add_comm]
    _ = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) :=
        B.bwd_mul_fwd_add_fwd_mul_bwd_of_fwd_sq_eq_zero h2

/-- At depth 2, `B.fluxGen ^ 2 = ‖B.fwd‖² • 1`. -/
theorem fluxGen_sq_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) :
    B.fluxGen ^ 2 = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
  have hsq : B.fwd * B.fwd = 0 := by rwa [sq] at h2
  have hb2 : B.bwd * B.bwd = 0 := by
    have h := congrArg star hsq
    simpa [star_mul] using h
  calc
    B.fluxGen ^ 2 = (Complex.I • (B.fwd - B.bwd)) * (Complex.I • (B.fwd - B.bwd)) := by
        rw [sq, fluxGen]
    _ = (Complex.I * Complex.I) • ((B.fwd - B.bwd) * (B.fwd - B.bwd)) := by
        rw [smul_mul_smul_comm]
    _ = -((B.fwd * B.fwd - B.fwd * B.bwd) - (B.bwd * B.fwd - B.bwd * B.bwd)) := by
        rw [Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub]
    _ = B.bwd * B.fwd + B.fwd * B.bwd := by
        rw [hsq, hb2, zero_sub, sub_zero]
        abel
    _ = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) :=
        B.bwd_mul_fwd_add_fwd_mul_bwd_of_fwd_sq_eq_zero h2

/-- At depth 2, `B.symGen` and `B.fluxGen` anticommute. -/
theorem symGen_mul_fluxGen_add_fluxGen_mul_symGen_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) :
    B.symGen * B.fluxGen + B.fluxGen * B.symGen = 0 := by
  have hsq : B.fwd * B.fwd = 0 := by rwa [sq] at h2
  have hb2 : B.bwd * B.bwd = 0 := by
    have h := congrArg star hsq
    simpa [star_mul] using h
  rw [symGen, fluxGen, mul_smul_comm, smul_mul_assoc, ← smul_add]
  have hzero :
      (B.fwd + B.bwd) * (B.fwd - B.bwd) + (B.fwd - B.bwd) * (B.fwd + B.bwd) = 0 := by
    rw [add_mul, sub_mul, mul_sub, mul_sub, mul_add, mul_add, hsq, hb2]
    abel
  rw [hzero, smul_zero]

/-- At depth 2, `G_fwd(z) = 1 + z • B.fwd`. -/
theorem fwdPropagator_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) (z : ℂ) :
    B.fwdPropagator z = 1 + z • B.fwd := by
  rw [B.fwdPropagator_eq_sum_of_pow_eq_zero h2 z, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- At depth 2, `G_sym(z) = 2 + z • B.symGen`. -/
theorem symPropagator_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) (z : ℂ) :
    B.symPropagator z = 2 + z • B.symGen := by
  have h1 := B.fwdPropagator_of_fwd_sq_eq_zero h2 z
  have h2' : B.bwdPropagator z = 1 + z • B.bwd := by
    rw [bwdPropagator, h1, map_add, map_one, map_smul, B.flipAut_fwd, star_fwd]
  rw [symPropagator, h1, h2', symGen, smul_add]
  have htwo : (1 : B.Alg) + 1 = 2 := one_add_one_eq_two
  calc
    (1 + z • B.fwd) + (1 + z • B.bwd) = (1 + 1) + (z • B.fwd + z • B.bwd) := by abel
    _ = 2 + (z • B.fwd + z • B.bwd) := by rw [htwo]

/-- At depth 2, `H_causal(z) = z • B.fluxGen`. -/
theorem hermitianCausalOp_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) (z : ℂ) :
    B.hermitianCausalOp z = z • B.fluxGen := by
  have h1 := B.fwdPropagator_of_fwd_sq_eq_zero h2 z
  have h2' : B.bwdPropagator z = 1 + z • B.bwd := by
    rw [bwdPropagator, h1, map_add, map_one, map_smul, B.flipAut_fwd, star_fwd]
  rw [hermitianCausalOp, causalPropagator, h1, h2', fluxGen]
  have hsub : (1 + z • B.fwd) - (1 + z • B.bwd) = z • (B.fwd - B.bwd) := by
    rw [smul_sub]
    abel
  rw [hsub, smul_comm Complex.I z]

/-- Exact Euler formula for any involution `S * S = 1`,
`unitaryEvol S θ = cos θ • 1 + (i * sin θ) • S`. -/
theorem unitaryEvol_of_mul_self_eq_one {S : B.Alg} (hS : S * S = 1) (θ : ℝ) :
    B.unitaryEvol S θ =
      ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
  let Ep : B.Alg := ((2 : ℂ)⁻¹) • ((1 : B.Alg) + S)
  let Em : B.Alg := ((2 : ℂ)⁻¹) • ((1 : B.Alg) - S)
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hEpEm_add : Ep + Em = 1 := by
    rw [← smul_add]
    have h : ((1 : B.Alg) + S) + ((1 : B.Alg) - S) = (2 : ℂ) • (1 : B.Alg) := by
      rw [two_smul]
      abel
    rw [h, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hEpEm_sub : Ep - Em = S := by
    rw [← smul_sub]
    have h : ((1 : B.Alg) + S) - ((1 : B.Alg) - S) = (2 : ℂ) • S := by
      rw [two_smul]
      abel
    rw [h, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hEp_sq : Ep * Ep = Ep := by
    rw [smul_mul_smul_comm]
    have h : ((1 : B.Alg) + S) * ((1 : B.Alg) + S) = (2 : ℂ) • ((1 : B.Alg) + S) := by
      simp only [add_mul, mul_add, mul_one, one_mul, hS, two_smul]
      abel
    rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hEm_sq : Em * Em = Em := by
    rw [smul_mul_smul_comm]
    have h : ((1 : B.Alg) - S) * ((1 : B.Alg) - S) = (2 : ℂ) • ((1 : B.Alg) - S) := by
      simp only [sub_mul, mul_sub, mul_one, one_mul, hS, two_smul]
      abel
    rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hEpEm : Ep * Em = 0 := by
    rw [smul_mul_smul_comm]
    have h : ((1 : B.Alg) + S) * ((1 : B.Alg) - S) = 0 := by
      simp only [add_mul, mul_sub, mul_one, one_mul, hS]
      abel
    rw [h, smul_zero]
  have hEmEp : Em * Ep = 0 := by
    rw [smul_mul_smul_comm]
    have h : ((1 : B.Alg) - S) * ((1 : B.Alg) + S) = 0 := by
      simp only [sub_mul, mul_add, mul_one, one_mul, hS]
      abel
    rw [h, smul_zero]
  let φ : ℂ × ℂ →+* B.Alg :=
    { toFun := fun p ↦ p.1 • Ep + p.2 • Em
      map_one' := by
        change (1 : ℂ) • Ep + (1 : ℂ) • Em = 1
        rw [one_smul, one_smul, hEpEm_add]
      map_mul' := fun p q ↦ by
        change (p.1 * q.1) • Ep + (p.2 * q.2) • Em =
          (p.1 • Ep + p.2 • Em) * (q.1 • Ep + q.2 • Em)
        rw [add_mul, mul_add, mul_add, smul_mul_smul_comm p.1 Ep q.1 Ep,
          smul_mul_smul_comm p.1 Ep q.2 Em, smul_mul_smul_comm p.2 Em q.1 Ep,
          smul_mul_smul_comm p.2 Em q.2 Em, hEp_sq, hEm_sq, hEpEm, hEmEp,
          smul_zero, smul_zero, add_zero, zero_add]
      map_zero' := by
        change (0 : ℂ) • Ep + (0 : ℂ) • Em = 0
        rw [zero_smul, zero_smul, add_zero]
      map_add' := fun p q ↦ by
        change (p.1 + q.1) • Ep + (p.2 + q.2) • Em =
          (p.1 • Ep + p.2 • Em) + (q.1 • Ep + q.2 • Em)
        rw [add_smul, add_smul]
        abel }
  have hcont : Continuous φ :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  let z : ℂ := (θ : ℂ) * Complex.I
  have hφz : φ (z, -z) = z • S := by
    change z • Ep + (-z) • Em = z • S
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, hEpEm_sub]
  have hexp_pair :
      NormedSpace.exp (z, -z) = (Complex.exp z, Complex.exp (-z)) := by
    ext
    · have h1 := map_exp (RingHom.fst ℂ ℂ) continuous_fst (z, -z)
      change (NormedSpace.exp (z, -z)).1 = NormedSpace.exp z at h1
      rw [h1, Complex.exp_eq_exp_ℂ]
    · have h2 := map_exp (RingHom.snd ℂ ℂ) continuous_snd (z, -z)
      change (NormedSpace.exp (z, -z)).2 = NormedSpace.exp (-z) at h2
      rw [h2, Complex.exp_eq_exp_ℂ]
  have hmap := map_exp φ hcont (z, -z)
  rw [hφz, hexp_pair] at hmap
  have hcos : (Complex.exp z + Complex.exp (-z)) * (2 : ℂ)⁻¹ = ((Real.cos θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, div_eq_mul_inv, neg_mul]
  have hsin :
      (Complex.exp z - Complex.exp (-z)) * (2 : ℂ)⁻¹ =
        Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, div_eq_mul_inv, neg_mul]
    have hi : Complex.I * ((Complex.exp (-z) - Complex.exp z) * Complex.I * (2 : ℂ)⁻¹) =
        (Complex.exp z - Complex.exp (-z)) * (2 : ℂ)⁻¹ := by
      have hcommI : (Complex.exp (-z) - Complex.exp z) * Complex.I * (2 : ℂ)⁻¹ =
          Complex.I * ((Complex.exp (-z) - Complex.exp z) * (2 : ℂ)⁻¹) := by ring
      rw [hcommI, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
      ring
    exact hi.symm
  calc
    B.unitaryEvol S θ = NormedSpace.exp (z • S) := rfl
    _ = Complex.exp z • Ep + Complex.exp (-z) • Em := hmap.symm
    _ = ((Complex.exp z + Complex.exp (-z)) * (2 : ℂ)⁻¹) • (1 : B.Alg) +
          ((Complex.exp z - Complex.exp (-z)) * (2 : ℂ)⁻¹) • S := by
        simp only [Ep, Em, smul_add, smul_sub, smul_smul, add_mul, sub_mul, add_smul, sub_smul]
        abel
    _ = ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) +
          (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
        rw [hcos, hsin]

/-- Closed-form depth-2 unitary evolution generated by `B.symGen`. -/
theorem unitaryEvol_symGen_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) (hf : B.fwd ≠ 0) (t : ℝ) :
    B.unitaryEvol B.symGen t =
      ((Real.cos (t * ‖B.fwd‖) : ℝ) : ℂ) • (1 : B.Alg) +
        (Complex.I * ((Real.sin (t * ‖B.fwd‖) : ℝ) : ℂ)) •
          (((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.symGen) := by
  have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hrC_ne : (‖B.fwd‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  let S : B.Alg := ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.symGen
  have hS : S * S = 1 := by
    rw [smul_mul_smul_comm, ← sq B.symGen, B.symGen_sq_of_fwd_sq_eq_zero h2, smul_smul]
    have hc : (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * ((‖B.fwd‖⁻¹ : ℝ) : ℂ)) * ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one]
    rw [hc, one_smul]
  have harg : B.unitaryEvol B.symGen t = B.unitaryEvol S (t * ‖B.fwd‖) := by
    unfold unitaryEvol
    congr 1
    rw [Complex.ofReal_mul, smul_smul]
    congr 1
    rw [Complex.ofReal_inv]
    symm
    rw [mul_right_comm ((t : ℂ) * (‖B.fwd‖ : ℂ)), mul_assoc (t : ℂ),
      mul_inv_cancel₀ hrC_ne, mul_one]
  rw [harg, B.unitaryEvol_of_mul_self_eq_one hS (t * ‖B.fwd‖)]

/-- Closed-form depth-2 unitary evolution generated by `B.fluxGen`. -/
theorem unitaryEvol_fluxGen_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) (hf : B.fwd ≠ 0) (t : ℝ) :
    B.unitaryEvol B.fluxGen t =
      ((Real.cos (t * ‖B.fwd‖) : ℝ) : ℂ) • (1 : B.Alg) +
        (Complex.I * ((Real.sin (t * ‖B.fwd‖) : ℝ) : ℂ)) •
          (((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.fluxGen) := by
  have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hrC_ne : (‖B.fwd‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  let S : B.Alg := ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.fluxGen
  have hS : S * S = 1 := by
    rw [smul_mul_smul_comm, ← sq B.fluxGen, B.fluxGen_sq_of_fwd_sq_eq_zero h2, smul_smul]
    have hc : (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * ((‖B.fwd‖⁻¹ : ℝ) : ℂ)) * ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one]
    rw [hc, one_smul]
  have harg : B.unitaryEvol B.fluxGen t = B.unitaryEvol S (t * ‖B.fwd‖) := by
    unfold unitaryEvol
    congr 1
    rw [Complex.ofReal_mul, smul_smul]
    congr 1
    rw [Complex.ofReal_inv]
    symm
    rw [mul_right_comm ((t : ℂ) * (‖B.fwd‖ : ℂ)), mul_assoc (t : ℂ),
      mul_inv_cancel₀ hrC_ne, mul_one]
  rw [harg, B.unitaryEvol_of_mul_self_eq_one hS (t * ‖B.fwd‖)]

/-- Exact Heisenberg Rabi oscillation for any self-adjoint involution `S * S = 1` anticommuting
with `T` (`S * T + T * S = 0`),
`heisenbergEvol S hS θ T = cos(2θ) • T + (i * sin(2θ)) • (S * T)`. -/
theorem heisenbergEvol_of_anticommute {S T : B.Alg} (hS_sa : IsSelfAdjoint S) (hS : S * S = 1)
    (hanti : S * T + T * S = 0) (θ : ℝ) :
    B.heisenbergEvol S hS_sa θ T =
      ((Real.cos (2 * θ) : ℝ) : ℂ) • T +
        (Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ)) • (S * T) := by
  have hTS : T * S = -(S * T) := eq_neg_of_add_eq_zero_right hanti
  have hU := B.unitaryEvol_of_mul_self_eq_one hS θ
  have hUneg : B.unitaryEvol S (-θ) =
      ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) -
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
    rw [B.unitaryEvol_of_mul_self_eq_one hS (-θ), Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, mul_neg, neg_smul, sub_eq_add_neg]
  have hTU : T * B.unitaryEvol S (-θ) =
      ((Real.cos θ : ℝ) : ℂ) • T +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • (S * T) := by
    rw [hUneg, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, hTS, smul_neg, sub_neg_eq_add]
  have hcos2 :
      ((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) =
      ((Real.cos (2 * θ) : ℝ) : ℂ) := by
    have hI : (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) =
        -(((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) := by
      calc
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))
          = (Complex.I * Complex.I) * (((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) := by
              ring
        _ = -(((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) := by
              rw [Complex.I_mul_I, neg_one_mul]
    rw [hI, ← sub_eq_add_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      ← sq, ← sq, Real.cos_two_mul]
    congr 1
    linarith [Real.cos_sq_add_sin_sq θ]
  have hsin2 :
      ((Real.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * ((Real.cos θ : ℝ) : ℂ) =
      Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ) := by
    rw [Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [B.heisenbergEvol_apply, mul_assoc, hTU, hU, add_mul, mul_add, mul_add,
    smul_mul_smul_comm, one_mul, smul_mul_smul_comm, one_mul,
    smul_mul_smul_comm, smul_mul_smul_comm, ← mul_assoc S S T, hS, one_mul]
  calc
    ((((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) • T +
        (((Real.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) • (S * T)) +
      (((Complex.I * ((Real.sin θ : ℝ) : ℂ)) * ((Real.cos θ : ℝ) : ℂ)) • (S * T) +
        ((Complex.I * ((Real.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) • T)
      = (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) +
          (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) • T +
        (((Real.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) +
          (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * ((Real.cos θ : ℝ) : ℂ)) • (S * T) := by
          rw [add_smul, add_smul]
          abel
    _ = ((Real.cos (2 * θ) : ℝ) : ℂ) • T +
          (Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ)) • (S * T) := by
          rw [hcos2, hsin2]

/-- Depth-2 product `B.symGen * B.fluxGen = i • (B.bwd * B.fwd - B.fwd * B.bwd)`. -/
theorem symGen_mul_fluxGen_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) :
    B.symGen * B.fluxGen = Complex.I • (B.bwd * B.fwd - B.fwd * B.bwd) := by
  have hsq : B.fwd * B.fwd = 0 := by rwa [sq] at h2
  have hb2 : B.bwd * B.bwd = 0 := by
    have h := congrArg star hsq
    simpa [star_mul] using h
  rw [symGen, fluxGen, mul_smul_comm, add_mul, mul_sub, mul_sub, hsq, hb2, zero_sub, sub_zero]
  congr 1
  abel

/-- Depth-2 exact commutator `B.symGen * B.fluxGen - B.fluxGen * B.symGen`. -/
theorem symGen_comm_fluxGen_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) :
    B.symGen * B.fluxGen - B.fluxGen * B.symGen =
      ((2 : ℂ) * Complex.I) • (B.bwd * B.fwd - B.fwd * B.bwd) := by
  have hanti := B.symGen_mul_fluxGen_add_fluxGen_mul_symGen_of_fwd_sq_eq_zero h2
  have hfs : B.fluxGen * B.symGen = -(B.symGen * B.fluxGen) :=
    eq_neg_of_add_eq_zero_right hanti
  rw [hfs, sub_neg_eq_add, B.symGen_mul_fluxGen_of_fwd_sq_eq_zero h2, ← two_smul ℂ, smul_smul]

/-- Closed-form depth-2 Rabi oscillation of `B.fluxGen` under `B.symGen`. -/
theorem heisenbergEvol_symGen_fluxGen_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) (hf : B.fwd ≠ 0)
    (t : ℝ) :
    B.heisenbergEvol B.symGen B.isSelfAdjoint_symGen t B.fluxGen =
      ((Real.cos (2 * (t * ‖B.fwd‖)) : ℝ) : ℂ) • B.fluxGen -
        ((Real.sin (2 * (t * ‖B.fwd‖)) * ‖B.fwd‖⁻¹ : ℝ) : ℂ) •
          (B.bwd * B.fwd - B.fwd * B.bwd) := by
  have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hrC_ne : (‖B.fwd‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  let S : B.Alg := ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.symGen
  have hS_sa : IsSelfAdjoint S := by
    change star S = S
    simp only [S, star_smul, Complex.star_def, Complex.conj_ofReal, B.isSelfAdjoint_symGen.star_eq]
  have hS : S * S = 1 := by
    rw [smul_mul_smul_comm, ← sq B.symGen, B.symGen_sq_of_fwd_sq_eq_zero h2, smul_smul]
    have hc : (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * ((‖B.fwd‖⁻¹ : ℝ) : ℂ)) * ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one]
    rw [hc, one_smul]
  have hanti : S * B.fluxGen + B.fluxGen * S = 0 := by
    simp only [S, smul_mul_assoc, mul_smul_comm, ← smul_add,
      B.symGen_mul_fluxGen_add_fluxGen_mul_symGen_of_fwd_sq_eq_zero h2, smul_zero]
  have harg : ∀ s : ℝ, B.unitaryEvol B.symGen s = B.unitaryEvol S (s * ‖B.fwd‖) := by
    intro s
    unfold unitaryEvol
    congr 1
    rw [Complex.ofReal_mul, smul_smul]
    congr 1
    rw [Complex.ofReal_inv]
    symm
    rw [mul_right_comm ((s : ℂ) * (‖B.fwd‖ : ℂ)), mul_assoc (s : ℂ),
      mul_inv_cancel₀ hrC_ne, mul_one]
  have hheis : B.heisenbergEvol B.symGen B.isSelfAdjoint_symGen t B.fluxGen =
      B.heisenbergEvol S hS_sa (t * ‖B.fwd‖) B.fluxGen := by
    rw [B.heisenbergEvol_apply, B.heisenbergEvol_apply, harg t, harg (-t), neg_mul]
  rw [hheis, B.heisenbergEvol_of_anticommute hS_sa hS hanti (t * ‖B.fwd‖)]
  simp only [S, smul_mul_assoc, B.symGen_mul_fluxGen_of_fwd_sq_eq_zero h2, smul_smul]
  have hcoeff :
      Complex.I * ((Real.sin (2 * (t * ‖B.fwd‖)) : ℝ) : ℂ) *
          (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * Complex.I) =
        -((Real.sin (2 * (t * ‖B.fwd‖)) * ‖B.fwd‖⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    calc
      Complex.I * ((Real.sin (2 * (t * ‖B.fwd‖)) : ℝ) : ℂ) *
          (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * Complex.I)
        = (Complex.I * Complex.I) *
            (((Real.sin (2 * (t * ‖B.fwd‖)) : ℝ) : ℂ) * ((‖B.fwd‖⁻¹ : ℝ) : ℂ)) := by ring
      _ = -(((Real.sin (2 * (t * ‖B.fwd‖)) : ℝ) : ℂ) * ((‖B.fwd‖⁻¹ : ℝ) : ℂ)) := by
            rw [Complex.I_mul_I, neg_one_mul]
  rw [hcoeff, neg_smul, ← sub_eq_add_neg]

/-- Closed-form depth-2 Rabi oscillation of `B.symGen` under `B.fluxGen`. -/
theorem heisenbergEvol_fluxGen_symGen_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) (hf : B.fwd ≠ 0)
    (t : ℝ) :
    B.heisenbergEvol B.fluxGen B.isSelfAdjoint_fluxGen t B.symGen =
      ((Real.cos (2 * (t * ‖B.fwd‖)) : ℝ) : ℂ) • B.symGen +
        ((Real.sin (2 * (t * ‖B.fwd‖)) * ‖B.fwd‖⁻¹ : ℝ) : ℂ) •
          (B.bwd * B.fwd - B.fwd * B.bwd) := by
  have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hrC_ne : (‖B.fwd‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  let S : B.Alg := ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.fluxGen
  have hS_sa : IsSelfAdjoint S := by
    change star S = S
    simp only [S, star_smul, Complex.star_def, Complex.conj_ofReal, B.isSelfAdjoint_fluxGen.star_eq]
  have hS : S * S = 1 := by
    rw [smul_mul_smul_comm, ← sq B.fluxGen, B.fluxGen_sq_of_fwd_sq_eq_zero h2, smul_smul]
    have hc : (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * ((‖B.fwd‖⁻¹ : ℝ) : ℂ)) * ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one]
    rw [hc, one_smul]
  have hanti : S * B.symGen + B.symGen * S = 0 := by
    simp only [S, smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm (B.fluxGen * B.symGen),
      B.symGen_mul_fluxGen_add_fluxGen_mul_symGen_of_fwd_sq_eq_zero h2, smul_zero]
  have harg : ∀ s : ℝ, B.unitaryEvol B.fluxGen s = B.unitaryEvol S (s * ‖B.fwd‖) := by
    intro s
    unfold unitaryEvol
    congr 1
    rw [Complex.ofReal_mul, smul_smul]
    congr 1
    rw [Complex.ofReal_inv]
    symm
    rw [mul_right_comm ((s : ℂ) * (‖B.fwd‖ : ℂ)), mul_assoc (s : ℂ),
      mul_inv_cancel₀ hrC_ne, mul_one]
  have hheis : B.heisenbergEvol B.fluxGen B.isSelfAdjoint_fluxGen t B.symGen =
      B.heisenbergEvol S hS_sa (t * ‖B.fwd‖) B.symGen := by
    rw [B.heisenbergEvol_apply, B.heisenbergEvol_apply, harg t, harg (-t), neg_mul]
  have hfs : B.fluxGen * B.symGen = -(Complex.I • (B.bwd * B.fwd - B.fwd * B.bwd)) := by
    rw [← B.symGen_mul_fluxGen_of_fwd_sq_eq_zero h2]
    exact eq_neg_of_add_eq_zero_right
      (B.symGen_mul_fluxGen_add_fluxGen_mul_symGen_of_fwd_sq_eq_zero h2)
  rw [hheis, B.heisenbergEvol_of_anticommute hS_sa hS hanti (t * ‖B.fwd‖)]
  simp only [S, smul_mul_assoc, hfs, smul_neg, smul_smul]
  rw [← neg_smul]
  have hcoeff :
      -(Complex.I * ((Real.sin (2 * (t * ‖B.fwd‖)) : ℝ) : ℂ) *
          (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * Complex.I)) =
        ((Real.sin (2 * (t * ‖B.fwd‖)) * ‖B.fwd‖⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    calc
      -(Complex.I * ((Real.sin (2 * (t * ‖B.fwd‖)) : ℝ) : ℂ) *
          (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * Complex.I))
        = -(Complex.I * Complex.I) *
            (((Real.sin (2 * (t * ‖B.fwd‖)) : ℝ) : ℂ) * ((‖B.fwd‖⁻¹ : ℝ) : ℂ)) := by ring
      _ = ((Real.sin (2 * (t * ‖B.fwd‖)) : ℝ) : ℂ) * ((‖B.fwd‖⁻¹ : ℝ) : ℂ) := by
            rw [Complex.I_mul_I, neg_neg, one_mul]
  rw [hcoeff]

end BoundedSystem
