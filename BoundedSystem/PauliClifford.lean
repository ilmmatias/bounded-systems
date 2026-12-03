module

public import BoundedSystem.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
This module develops closed-form involution dynamics, Pauli/Clifford algebraic relations, and
internal Pauli triples on `BoundedSystem`:

- Euler formula `unitaryEvol S θ = cos θ • 1 + (i * sin θ) • S` for any involution `S * S = 1`,
  and Heisenberg Rabi oscillations for anticommuting involutions and scaled involutions.
- Clifford anticommutation, commutator, and Rabi oscillation identities for any self-adjoint
  Pauli triple satisfying `X * Y = (-i) • Z`.
- Existence of an internal centralizer Pauli triple `(X, Y, Z)` with vanishing expectations and
  Klein-4 parities on every `BoundedSystem` (`exists_pauli_triple`).
-/

@[expose] public section

open scoped ComplexOrder
open NormedSpace

universe u

section GeneralInvolutionDynamics

variable {B : BoundedSystem.{u}}

/-- For any involution `S * S = 1`, `unitaryEvol S θ = cos θ • 1 + (i * sin θ) • S`. -/
theorem unitaryEvol_of_mul_self_eq_one {S : B.Alg} (hS : S * S = 1) (θ : ℝ) :
    unitaryEvol S θ =
      ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) + (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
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
    unitaryEvol S θ = NormedSpace.exp (z • S) := rfl
    _ = Complex.exp z • Ep + Complex.exp (-z) • Em := hmap.symm
    _ = ((Complex.exp z + Complex.exp (-z)) * (2 : ℂ)⁻¹) • (1 : B.Alg) +
          ((Complex.exp z - Complex.exp (-z)) * (2 : ℂ)⁻¹) • S := by
        simp only [Ep, Em, smul_add, smul_sub, smul_smul, add_mul, sub_mul, add_smul, sub_smul]
        abel
    _ = ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) + (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
        rw [hcos, hsin]

/-- For any self-adjoint involution `S * S = 1` anticommuting with `T`,
`heisenbergEvol S hS θ T = cos(2θ) • T + (i * sin(2θ)) • (S * T)`. -/
theorem heisenbergEvol_of_anticommute {S T : B.Alg} (hS_sa : IsSelfAdjoint S) (hS : S * S = 1)
    (hanti : S * T + T * S = 0) (θ : ℝ) :
    heisenbergEvol S hS_sa θ T =
      ((Real.cos (2 * θ) : ℝ) : ℂ) • T +
        (Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ)) • (S * T) := by
  have hTS : T * S = -(S * T) := eq_neg_of_add_eq_zero_right hanti
  have hU := unitaryEvol_of_mul_self_eq_one hS θ
  have hUneg : unitaryEvol S (-θ) =
      ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) - (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
    rw [unitaryEvol_of_mul_self_eq_one hS (-θ), Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, mul_neg, neg_smul, sub_eq_add_neg]
  have hTU : T * unitaryEvol S (-θ) =
      ((Real.cos θ : ℝ) : ℂ) • T + (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • (S * T) := by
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
  rw [heisenbergEvol_apply, mul_assoc, hTU, hU, add_mul, mul_add, mul_add,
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

/-- Closed-form Heisenberg Rabi oscillation for any scaled self-adjoint involution
`H ^ 2 = r ^ 2 • 1` (`r ≠ 0`) anticommuting with `T`. -/
theorem heisenbergEvol_of_sq_eq_smul_one_of_anticommute {H T : B.Alg} {r : ℝ}
    (hH : IsSelfAdjoint H) (hr : r ≠ 0) (hHsq : H ^ 2 = ((r ^ 2 : ℝ) : ℂ) • (1 : B.Alg))
    (hanti : H * T + T * H = 0) (t : ℝ) :
    heisenbergEvol H hH t T =
      ((Real.cos (2 * (t * r)) : ℝ) : ℂ) • T +
        (Complex.I * ((Real.sin (2 * (t * r)) * r⁻¹ : ℝ) : ℂ)) • (H * T) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let S : B.Alg := ((r⁻¹ : ℝ) : ℂ) • H
  have hS_sa : IsSelfAdjoint S := by
    change star S = S
    simp only [S, star_smul, Complex.star_def, Complex.conj_ofReal, hH.star_eq]
  have hS : S * S = 1 := by
    rw [smul_mul_smul_comm, ← sq H, hHsq, smul_smul]
    have hc : (((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * ((r ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hr), Complex.ofReal_one]
    rw [hc, one_smul]
  have hSanti : S * T + T * S = 0 := by
    simp only [S, smul_mul_assoc, mul_smul_comm, ← smul_add, hanti, smul_zero]
  have harg : ∀ s : ℝ, unitaryEvol H s = unitaryEvol S (s * r) := by
    intro s
    unfold unitaryEvol
    congr 1
    rw [Complex.ofReal_mul, smul_smul]
    congr 1
    rw [Complex.ofReal_inv]
    symm
    rw [mul_right_comm ((s : ℂ) * (r : ℂ)), mul_assoc (s : ℂ), mul_inv_cancel₀ hrC, mul_one]
  have hheis : heisenbergEvol H hH t T = heisenbergEvol S hS_sa (t * r) T := by
    rw [heisenbergEvol_apply, heisenbergEvol_apply, harg t, harg (-t), neg_mul]
  rw [hheis, heisenbergEvol_of_anticommute hS_sa hS hSanti (t * r)]
  simp only [S, smul_mul_assoc, smul_smul, Complex.ofReal_mul, mul_assoc]

/-- Self-adjoint elements satisfying `X * Y = (-i) • Z` automatically anticommute. -/
theorem pauli_anticommute_of_mul {X Y Z : B.Alg} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hZ : IsSelfAdjoint Z) (hXY : X * Y = (-Complex.I) • Z) :
    X * Y + Y * X = 0 := by
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hX.star_eq, hY.star_eq, star_smul, hZ.star_eq, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg] at h
    exact h
  rw [hXY, hYX, neg_smul, neg_add_cancel]

/-- Self-adjoint elements satisfying `X * Y = (-i) • Z` obey `X * Y - Y * X = (-2i) • Z`. -/
theorem pauli_comm_of_mul {X Y Z : B.Alg} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hZ : IsSelfAdjoint Z) (hXY : X * Y = (-Complex.I) • Z) :
    X * Y - Y * X = ((-2 : ℂ) * Complex.I) • Z := by
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hX.star_eq, hY.star_eq, star_smul, hZ.star_eq, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg] at h
    exact h
  rw [hXY, hYX, ← sub_smul]
  congr 1
  ring

/-- Rabi oscillation of `Y` under `X` for any self-adjoint Pauli triple `X * Y = (-i) • Z` with
`X * X = 1`. -/
theorem heisenbergEvol_pauli_rabi {X Y Z : B.Alg} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hZ : IsSelfAdjoint Z) (hXsq : X * X = 1) (hXY : X * Y = (-Complex.I) • Z) (θ : ℝ) :
    heisenbergEvol X hX θ Y =
      ((Real.cos (2 * θ) : ℝ) : ℂ) • Y + ((Real.sin (2 * θ) : ℝ) : ℂ) • Z := by
  rw [heisenbergEvol_of_anticommute hX hXsq (pauli_anticommute_of_mul hX hY hZ hXY) θ, hXY,
    smul_smul]
  congr 2
  calc
    Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ) * -Complex.I
      = -(Complex.I * Complex.I) * ((Real.sin (2 * θ) : ℝ) : ℂ) := by ring
    _ = ((Real.sin (2 * θ) : ℝ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]

end GeneralInvolutionDynamics

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` contains a Klein-4-invariant normalized state `ω`, derived Klein-4
symmetries `(flipAut, signAut)`, and a centralizer self-adjoint Pauli triple `(X, Y, Z)`
satisfying the Clifford anticommutation, product, Klein-4 parity, and vanishing-expectation
identities. -/
theorem exists_pauli_triple :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X Y Z : B.Alg),
      ω 1 = 1 ∧
      (∀ a : B.Alg, ω (flipAut a) = ω a) ∧
      (∀ a : B.Alg, ω (signAut a) = ω a) ∧
      X ∈ stateCentralizer ω ∧ Y ∈ stateCentralizer ω ∧ Z ∈ stateCentralizer ω ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Z ∧
      X * X = 1 ∧ Y * Y = 1 ∧ Z * Z = 1 ∧
      X * Y = (-Complex.I) • Z ∧ Z * X = (-Complex.I) • Y ∧
      X * Y + Y * X = 0 ∧ Z * X + X * Z = 0 ∧
      flipAut X = X ∧ flipAut Y = -Y ∧ flipAut Z = -Z ∧
      signAut X = X ∧ signAut Y = Y ∧ signAut Z = Z ∧
      ω X = 0 ∧ ω Y = 0 ∧ ω Z = 0 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, flipAut, signAut, hω1, _, hflip_inv, _, _, _, _, hωflip, hωsign, _, h1, h2, h12,
      h21, hsum, hflip1, hsign1, hsign2, _, hc11, hc22, hc12, _, _, hω12⟩
  have hflip2 : flipAut s₂ = s₁ := by
    rw [← hflip1, hflip_inv]
  let e : B.Alg := s₁ * star s₂
  let X : B.Alg := symGenOf e
  let Y : B.Alg := fluxGenOf e
  let Z : B.Alg := s₁ * star s₁ - s₂ * star s₂
  have hX_sa : IsSelfAdjoint X := isSelfAdjoint_symGenOf e
  have hY_sa : IsSelfAdjoint Y := isSelfAdjoint_fluxGenOf e
  have hZ_sa : IsSelfAdjoint Z := by
    change star (s₁ * star s₁ - s₂ * star s₂) = s₁ * star s₁ - s₂ * star s₂
    rw [star_sub, star_mul, star_mul, star_star, star_star]
  have he2 : e * e = 0 := by
    calc
      e * e = s₁ * (star s₂ * s₁) * star s₂ := by simp only [e, mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  have hes : e * star e = s₁ * star s₁ := by
    calc
      e * star e = s₁ * (star s₂ * s₂) * star s₁ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₁ * star s₁ := by rw [h2, mul_one]
  have hse : star e * e = s₂ * star s₂ := by
    calc
      star e * e = s₂ * (star s₁ * s₁) * star s₂ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₂ * star s₂ := by rw [h1, mul_one]
  have hX_sq : X * X = 1 := by
    change (e + star e) * (e + star e) = 1
    rw [add_mul, mul_add, mul_add, he2, hes2, hes, hse, zero_add, add_zero, hsum]
  have hY_sq : Y * Y = 1 := by
    change (Complex.I • (e - star e)) * (Complex.I • (e - star e)) = 1
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub, he2, hes2,
      hes, hse, zero_sub, sub_zero]
    calc
      -(-(s₁ * star s₁) - s₂ * star s₂) = s₁ * star s₁ + s₂ * star s₂ := by abel
      _ = 1 := hsum
  have hp1 : (s₁ * star s₁) * (s₁ * star s₁) = s₁ * star s₁ := by
    calc
      (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  have hp2 : (s₂ * star s₂) * (s₂ * star s₂) = s₂ * star s₂ := by
    calc
      (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [h2, mul_one]
  have hp12 : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
    calc
      (s₁ * star s₁) * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hp21 : (s₂ * star s₂) * (s₁ * star s₁) = 0 := by
    calc
      (s₂ * star s₂) * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hZ_sq : Z * Z = 1 := by
    rw [show Z = s₁ * star s₁ - s₂ * star s₂ from rfl, sub_mul, mul_sub, mul_sub, hp1, hp2, hp12,
      hp21, sub_zero, zero_sub, sub_neg_eq_add, hsum]
  have hXY : X * Y = (-Complex.I) • Z := by
    change (e + star e) * (Complex.I • (e - star e)) = (-Complex.I) • Z
    rw [mul_smul_comm, add_mul, mul_sub, mul_sub, he2, hes2, hes, hse, zero_sub, sub_zero,
      neg_smul, ← smul_neg]
    congr 1
    dsimp only [Z]
    abel
  have hZX : Z * X = (-Complex.I) • Y := by
    have h1e : (s₁ * star s₁) * e = e := by
      calc
        (s₁ * star s₁) * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
        _ = e := by rw [h1, mul_one]
    have h2e : (s₂ * star s₂) * e = 0 := by
      calc
        (s₂ * star s₂) * (s₁ * star s₂) = s₂ * (star s₂ * s₁) * star s₂ := by simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    have hes_eq : star e = s₂ * star s₁ := by simp only [e, star_mul, star_star]
    have h1es : (s₁ * star s₁) * star e = 0 := by
      rw [hes_eq]
      calc
        (s₁ * star s₁) * (s₂ * star s₁) = s₁ * (star s₁ * s₂) * star s₁ := by simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul]
    have h2es : (s₂ * star s₂) * star e = star e := by
      rw [hes_eq]
      calc
        (s₂ * star s₂) * (s₂ * star s₁) = s₂ * (star s₂ * s₂) * star s₁ := by simp only [mul_assoc]
        _ = s₂ * star s₁ := by rw [h2, mul_one]
    change (s₁ * star s₁ - s₂ * star s₂) * (e + star e) = (-Complex.I) • (Complex.I • (e - star e))
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, sub_mul, mul_add, mul_add,
      h1e, h1es, h2e, h2es, add_zero, zero_add]
  have hflipX : flipAut X = X := by
    change flipAut (e + star e) = e + star e
    rw [map_add, map_star, show flipAut e = star e by
      simp only [e, map_mul, map_star, hflip1, hflip2, star_mul, star_star], star_star, add_comm]
  have hflipY : flipAut Y = -Y := by
    change flipAut (Complex.I • (e - star e)) = -(Complex.I • (e - star e))
    rw [map_smul, map_sub, map_star, show flipAut e = star e by
      simp only [e, map_mul, map_star, hflip1, hflip2, star_mul, star_star], star_star, ← smul_neg,
      neg_sub]
  have hflipZ : flipAut Z = -Z := by
    change flipAut (s₁ * star s₁ - s₂ * star s₂) = -(s₁ * star s₁ - s₂ * star s₂)
    rw [map_sub, map_mul, map_mul, map_star, map_star, hflip1, hflip2, neg_sub]
  have hsign_e : signAut e = e := by
    simp only [e, map_mul, map_star, hsign1, hsign2, star_neg, neg_mul, mul_neg, neg_neg]
  have hsignX : signAut X = X := by
    change signAut (e + star e) = e + star e
    rw [map_add, map_star, hsign_e]
  have hsignY : signAut Y = Y := by
    change signAut (Complex.I • (e - star e)) = Complex.I • (e - star e)
    rw [map_smul, map_sub, map_star, hsign_e]
  have hsignZ : signAut Z = Z := by
    change signAut (s₁ * star s₁ - s₂ * star s₂) = s₁ * star s₁ - s₂ * star s₂
    simp only [map_sub, map_mul, map_star, hsign1, hsign2, star_neg, neg_mul, mul_neg, neg_neg]
  have hωX : ω X = 0 := by
    change ω (e + star e) = 0
    have hωes : ω (star e) = 0 := by
      have h := congrArg star hω12
      rwa [← posMap_star ω, star_zero] at h
    rw [map_add, hω12, hωes, add_zero]
  have hωY : ω Y = 0 := posMap_eq_zero_of_aut_odd hωflip hflipY
  have hωZ : ω Z = 0 := posMap_eq_zero_of_aut_odd hωflip hflipZ
  have hX_cent : X ∈ stateCentralizer ω := add_mem hc12 (star_mem hc12)
  have hY_cent : Y ∈ stateCentralizer ω :=
    SMulMemClass.smul_mem _ (sub_mem hc12 (star_mem hc12))
  have hZ_cent : Z ∈ stateCentralizer ω := sub_mem hc11 hc22
  exact ⟨ω, flipAut, signAut, X, Y, Z, hω1, hωflip, hωsign, hX_cent, hY_cent, hZ_cent, hX_sa,
    hY_sa, hZ_sa, hX_sq, hY_sq, hZ_sq, hXY, hZX, pauli_anticommute_of_mul hX_sa hY_sa hZ_sa hXY,
    pauli_anticommute_of_mul hZ_sa hX_sa hY_sa hZX, hflipX, hflipY, hflipZ,
    hsignX, hsignY, hsignZ, hωX, hωY, hωZ⟩

end BoundedSystem
