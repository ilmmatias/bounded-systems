module

public import BoundedSystem.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
This module develops closed-form involution dynamics and internal Pauli/Clifford triples for
recursive splittings on `BoundedSystem`:

- Euler formula `unitaryEvol S θ = cos θ • 1 + (i * sin θ) • S` for an involution `S * S = 1`, and
  Heisenberg Rabi oscillations for anticommuting involutions and scaled involutions.
- Pauli triple inside `kAryCore 2 (pairTuple s₁ s₂)`:
  `B.pauliX s₁ s₂ = B.symGenOf (s₁ * star s₂)`,
  `B.pauliY s₁ s₂ = B.fluxGenOf (s₁ * star s₂)`, and
  `B.pauliZ s₁ s₂ = s₁ * star s₁ - s₂ * star s₂`.
- Involution identities, Clifford anticommutation relations, Pauli products and commutators,
  Klein-4 transformation laws, vanishing expectations in `splittingVacuum hs`, and Pauli Rabi
  oscillations.
-/

@[expose] public section

open scoped ComplexOrder
open NormedSpace

universe u

section GeneralInvolutionDynamics

variable {A : Type*} [CStarAlgebra A]

/-- Euler formula for any involution `S * S = 1`,
`unitaryEvol S θ = cos θ • 1 + (i * sin θ) • S`. -/
theorem unitaryEvol_of_mul_self_eq_one {S : A} (hS : S * S = 1) (θ : ℝ) :
    unitaryEvol S θ =
      ((Real.cos θ : ℝ) : ℂ) • (1 : A) + (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
  let _ : Module ℚ A := Module.compHom A (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ A := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let Ep : A := ((2 : ℂ)⁻¹) • ((1 : A) + S)
  let Em : A := ((2 : ℂ)⁻¹) • ((1 : A) - S)
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hEpEm_add : Ep + Em = 1 := by
    rw [← smul_add]
    have h : ((1 : A) + S) + ((1 : A) - S) = (2 : ℂ) • (1 : A) := by
      rw [two_smul]
      abel
    rw [h, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hEpEm_sub : Ep - Em = S := by
    rw [← smul_sub]
    have h : ((1 : A) + S) - ((1 : A) - S) = (2 : ℂ) • S := by
      rw [two_smul]
      abel
    rw [h, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hEp_sq : Ep * Ep = Ep := by
    rw [smul_mul_smul_comm]
    have h : ((1 : A) + S) * ((1 : A) + S) = (2 : ℂ) • ((1 : A) + S) := by
      simp only [add_mul, mul_add, mul_one, one_mul, hS, two_smul]
      abel
    rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hEm_sq : Em * Em = Em := by
    rw [smul_mul_smul_comm]
    have h : ((1 : A) - S) * ((1 : A) - S) = (2 : ℂ) • ((1 : A) - S) := by
      simp only [sub_mul, mul_sub, mul_one, one_mul, hS, two_smul]
      abel
    rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hEpEm : Ep * Em = 0 := by
    rw [smul_mul_smul_comm]
    have h : ((1 : A) + S) * ((1 : A) - S) = 0 := by
      simp only [add_mul, mul_sub, mul_one, one_mul, hS]
      abel
    rw [h, smul_zero]
  have hEmEp : Em * Ep = 0 := by
    rw [smul_mul_smul_comm]
    have h : ((1 : A) - S) * ((1 : A) + S) = 0 := by
      simp only [sub_mul, mul_add, mul_one, one_mul, hS]
      abel
    rw [h, smul_zero]
  let φ : ℂ × ℂ →+* A :=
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
    _ = ((Complex.exp z + Complex.exp (-z)) * (2 : ℂ)⁻¹) • (1 : A) +
          ((Complex.exp z - Complex.exp (-z)) * (2 : ℂ)⁻¹) • S := by
        simp only [Ep, Em, smul_add, smul_sub, smul_smul, add_mul, sub_mul, add_smul, sub_smul]
        abel
    _ = ((Real.cos θ : ℝ) : ℂ) • (1 : A) + (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
        rw [hcos, hsin]

/-- Heisenberg Rabi oscillation for any self-adjoint involution `S * S = 1` anticommuting with `T`
(`S * T + T * S = 0`), `heisenbergEvol S hS θ T = cos(2θ) • T + (i * sin(2θ)) • (S * T)`. -/
theorem heisenbergEvol_of_anticommute {S T : A} (hS_sa : IsSelfAdjoint S) (hS : S * S = 1)
    (hanti : S * T + T * S = 0) (θ : ℝ) :
    heisenbergEvol S hS_sa θ T =
      ((Real.cos (2 * θ) : ℝ) : ℂ) • T +
        (Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ)) • (S * T) := by
  have hTS : T * S = -(S * T) := eq_neg_of_add_eq_zero_right hanti
  have hU := unitaryEvol_of_mul_self_eq_one hS θ
  have hUneg : unitaryEvol S (-θ) =
      ((Real.cos θ : ℝ) : ℂ) • (1 : A) - (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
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
theorem heisenbergEvol_of_sq_eq_smul_one_of_anticommute {H T : A} {r : ℝ}
    (hH : IsSelfAdjoint H) (hr : r ≠ 0) (hHsq : H ^ 2 = ((r ^ 2 : ℝ) : ℂ) • (1 : A))
    (hanti : H * T + T * H = 0) (t : ℝ) :
    heisenbergEvol H hH t T =
      ((Real.cos (2 * (t * r)) : ℝ) : ℂ) • T +
        (Complex.I * ((Real.sin (2 * (t * r)) * r⁻¹ : ℝ) : ℂ)) • (H * T) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let S : A := ((r⁻¹ : ℝ) : ℂ) • H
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

end GeneralInvolutionDynamics

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Pauli-X observable `s₁ * s₂* + s₂ * s₁*` attached to a splitting `(s₁, s₂)`. -/
def pauliX (s₁ s₂ : B.Alg) : B.Alg :=
  B.symGenOf (s₁ * star s₂)

/-- Pauli-Y observable `i • (s₁ * s₂* - s₂ * s₁*)` attached to a splitting `(s₁, s₂)`. -/
def pauliY (s₁ s₂ : B.Alg) : B.Alg :=
  B.fluxGenOf (s₁ * star s₂)

/-- Pauli-Z observable `s₁ * s₁* - s₂ * s₂*` attached to a splitting `(s₁, s₂)`. -/
def pauliZ (s₁ s₂ : B.Alg) : B.Alg :=
  s₁ * star s₁ - s₂ * star s₂

section SplittingPauli

variable {B} {s₁ s₂ : B.Alg}

private theorem splitCross_mem_kAryCore (s₁ s₂ : B.Alg) :
    s₁ * star s₂ ∈ kAryCore 2 (pairTuple s₁ s₂) := by
  have h := kAryUnit_mem_kAryCore 2 (pairTuple s₁ s₂) 1 0 1 (by norm_num) (by norm_num)
  simpa [kAryIsom, pairTuple] using h

private theorem splitLeft_proj_mem_kAryCore (s₁ s₂ : B.Alg) :
    s₁ * star s₁ ∈ kAryCore 2 (pairTuple s₁ s₂) := by
  have h := kAryProj_mem_kAryCore 2 (pairTuple s₁ s₂) 1 0 (by norm_num)
  simpa [kAryProj, kAryIsom, pairTuple] using h

private theorem splitRight_proj_mem_kAryCore (s₁ s₂ : B.Alg) :
    s₂ * star s₂ ∈ kAryCore 2 (pairTuple s₁ s₂) := by
  have h := kAryProj_mem_kAryCore 2 (pairTuple s₁ s₂) 1 1 (by norm_num)
  simpa [kAryProj, kAryIsom, pairTuple] using h

theorem pauliX_mem_kAryCore (s₁ s₂ : B.Alg) : B.pauliX s₁ s₂ ∈ kAryCore 2 (pairTuple s₁ s₂) :=
  add_mem (splitCross_mem_kAryCore s₁ s₂) (star_mem (splitCross_mem_kAryCore s₁ s₂))

theorem pauliY_mem_kAryCore (s₁ s₂ : B.Alg) : B.pauliY s₁ s₂ ∈ kAryCore 2 (pairTuple s₁ s₂) :=
  SMulMemClass.smul_mem _
    (sub_mem (splitCross_mem_kAryCore s₁ s₂) (star_mem (splitCross_mem_kAryCore s₁ s₂)))

theorem pauliZ_mem_kAryCore (s₁ s₂ : B.Alg) : B.pauliZ s₁ s₂ ∈ kAryCore 2 (pairTuple s₁ s₂) :=
  sub_mem (splitLeft_proj_mem_kAryCore s₁ s₂) (splitRight_proj_mem_kAryCore s₁ s₂)

theorem isSelfAdjoint_pauliX (s₁ s₂ : B.Alg) : IsSelfAdjoint (B.pauliX s₁ s₂) :=
  B.isSelfAdjoint_symGenOf _

theorem isSelfAdjoint_pauliY (s₁ s₂ : B.Alg) : IsSelfAdjoint (B.pauliY s₁ s₂) :=
  B.isSelfAdjoint_fluxGenOf _

theorem isSelfAdjoint_pauliZ (s₁ s₂ : B.Alg) : IsSelfAdjoint (B.pauliZ s₁ s₂) := by
  change star (s₁ * star s₁ - s₂ * star s₂) = s₁ * star s₁ - s₂ * star s₂
  rw [star_sub, star_mul, star_mul, star_star, star_star]

theorem flipAut_pauliX (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.flipAut (B.pauliX s₁ s₂) = B.pauliX s₁ s₂ := by
  rw [pauliX, symGenOf, map_add, map_star, map_mul, map_star, hs.flipAut_left, hs.flipAut_right,
    star_mul, star_star, star_mul, star_star, add_comm]

theorem flipAut_pauliY (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.flipAut (B.pauliY s₁ s₂) = -B.pauliY s₁ s₂ := by
  rw [pauliY, fluxGenOf, map_smul, map_sub, map_star, map_mul, map_star, hs.flipAut_left,
    hs.flipAut_right, star_mul, star_star, star_mul, star_star, ← smul_neg, neg_sub]

theorem flipAut_pauliZ (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.flipAut (B.pauliZ s₁ s₂) = -B.pauliZ s₁ s₂ := by
  rw [pauliZ, map_sub, map_mul, map_mul, map_star, map_star, hs.flipAut_left, hs.flipAut_right,
    neg_sub]

theorem signAut_pauliX (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.signAut (B.pauliX s₁ s₂) = B.pauliX s₁ s₂ :=
  signAut_eq_self_of_mem_kAryCore_pairTuple hs (pauliX_mem_kAryCore s₁ s₂)

theorem signAut_pauliY (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.signAut (B.pauliY s₁ s₂) = B.pauliY s₁ s₂ :=
  signAut_eq_self_of_mem_kAryCore_pairTuple hs (pauliY_mem_kAryCore s₁ s₂)

theorem signAut_pauliZ (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.signAut (B.pauliZ s₁ s₂) = B.pauliZ s₁ s₂ :=
  signAut_eq_self_of_mem_kAryCore_pairTuple hs (pauliZ_mem_kAryCore s₁ s₂)

theorem splittingVacuum_pauliX (hs : B.IsRecursiveSplitting s₁ s₂) :
    splittingVacuum hs (B.pauliX s₁ s₂) = 0 := by
  rw [pauliX, symGenOf, map_add,
    splittingVacuum_eq_zero_of_mem_dir hs (by simpa using hs.cross_mem_dir 1),
    splittingVacuum_eq_zero_of_star_mem_dir hs (by simpa [star_star] using hs.cross_mem_dir 1),
    add_zero]

theorem splittingVacuum_pauliY (hs : B.IsRecursiveSplitting s₁ s₂) :
    splittingVacuum hs (B.pauliY s₁ s₂) = 0 :=
  posMap_eq_zero_of_aut_odd (splittingVacuum_flipAut hs) (flipAut_pauliY hs)

theorem splittingVacuum_pauliZ (hs : B.IsRecursiveSplitting s₁ s₂) :
    splittingVacuum hs (B.pauliZ s₁ s₂) = 0 :=
  posMap_eq_zero_of_aut_odd (splittingVacuum_flipAut hs) (flipAut_pauliZ hs)

theorem pauliX_mul_self (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.pauliX s₁ s₂ * B.pauliX s₁ s₂ = 1 := by
  let e : B.Alg := s₁ * star s₂
  have he2 : e * e = 0 := by
    calc
      e * e = s₁ * (star s₂ * s₁) * star s₂ := by simp only [e, mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  have hes : e * star e = s₁ * star s₁ := by
    calc
      e * star e = s₁ * (star s₂ * s₂) * star s₁ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₁ * star s₁ := by rw [hs.star_right_mul_right, mul_one]
  have hse : star e * e = s₂ * star s₂ := by
    calc
      star e * e = s₂ * (star s₁ * s₁) * star s₂ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₂ * star s₂ := by rw [hs.star_left_mul_left, mul_one]
  change (e + star e) * (e + star e) = 1
  rw [add_mul, mul_add, mul_add, he2, hes2, hes, hse, zero_add, add_zero, hs.range_add]

theorem pauliY_mul_self (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.pauliY s₁ s₂ * B.pauliY s₁ s₂ = 1 := by
  let e : B.Alg := s₁ * star s₂
  have he2 : e * e = 0 := by
    calc
      e * e = s₁ * (star s₂ * s₁) * star s₂ := by simp only [e, mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  have hes : e * star e = s₁ * star s₁ := by
    calc
      e * star e = s₁ * (star s₂ * s₂) * star s₁ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₁ * star s₁ := by rw [hs.star_right_mul_right, mul_one]
  have hse : star e * e = s₂ * star s₂ := by
    calc
      star e * e = s₂ * (star s₁ * s₁) * star s₂ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₂ * star s₂ := by rw [hs.star_left_mul_left, mul_one]
  change (Complex.I • (e - star e)) * (Complex.I • (e - star e)) = 1
  rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub, he2, hes2,
    hes, hse, zero_sub, sub_zero]
  calc
    -(-(s₁ * star s₁) - s₂ * star s₂) = s₁ * star s₁ + s₂ * star s₂ := by abel
    _ = 1 := hs.range_add

theorem pauliZ_mul_self (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.pauliZ s₁ s₂ * B.pauliZ s₁ s₂ = 1 := by
  have hp1 := hs.isProjection_left.1
  have hp2 := hs.isProjection_right.1
  have h12 : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
    calc
      (s₁ * star s₁) * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hs.star_left_mul_right, mul_zero, zero_mul]
  have h21 : (s₂ * star s₂) * (s₁ * star s₁) = 0 := by
    calc
      (s₂ * star s₂) * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  rw [pauliZ, sub_mul, mul_sub, mul_sub, hp1, hp2, h12, h21, sub_zero, zero_sub, sub_neg_eq_add,
    hs.range_add]

theorem pauliX_sq (hs : B.IsRecursiveSplitting s₁ s₂) : B.pauliX s₁ s₂ ^ 2 = 1 := by
  rw [sq, pauliX_mul_self hs]

theorem pauliY_sq (hs : B.IsRecursiveSplitting s₁ s₂) : B.pauliY s₁ s₂ ^ 2 = 1 := by
  rw [sq, pauliY_mul_self hs]

theorem pauliZ_sq (hs : B.IsRecursiveSplitting s₁ s₂) : B.pauliZ s₁ s₂ ^ 2 = 1 := by
  rw [sq, pauliZ_mul_self hs]

theorem pauliX_mul_pauliY (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.pauliX s₁ s₂ * B.pauliY s₁ s₂ = (-Complex.I) • B.pauliZ s₁ s₂ := by
  let e : B.Alg := s₁ * star s₂
  have he2 : e * e = 0 := by
    calc
      e * e = s₁ * (star s₂ * s₁) * star s₂ := by simp only [e, mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  have hes : e * star e = s₁ * star s₁ := by
    calc
      e * star e = s₁ * (star s₂ * s₂) * star s₁ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₁ * star s₁ := by rw [hs.star_right_mul_right, mul_one]
  have hse : star e * e = s₂ * star s₂ := by
    calc
      star e * e = s₂ * (star s₁ * s₁) * star s₂ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₂ * star s₂ := by rw [hs.star_left_mul_left, mul_one]
  change (e + star e) * (Complex.I • (e - star e)) = (-Complex.I) • B.pauliZ s₁ s₂
  rw [mul_smul_comm, add_mul, mul_sub, mul_sub, he2, hes2, hes, hse, zero_sub, sub_zero,
    neg_smul, ← smul_neg, pauliZ]
  congr 1
  abel

theorem pauliX_anticommute_pauliY (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.pauliX s₁ s₂ * B.pauliY s₁ s₂ + B.pauliY s₁ s₂ * B.pauliX s₁ s₂ = 0 := by
  have hxy := pauliX_mul_pauliY hs
  have hyx : B.pauliY s₁ s₂ * B.pauliX s₁ s₂ = Complex.I • B.pauliZ s₁ s₂ := by
    have h := congrArg star hxy
    rw [star_mul, (isSelfAdjoint_pauliX s₁ s₂).star_eq, (isSelfAdjoint_pauliY s₁ s₂).star_eq,
      star_smul, (isSelfAdjoint_pauliZ s₁ s₂).star_eq, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg] at h
    exact h
  rw [hxy, hyx, neg_smul, neg_add_cancel]

theorem pauliZ_mul_pauliX (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.pauliZ s₁ s₂ * B.pauliX s₁ s₂ = (-Complex.I) • B.pauliY s₁ s₂ := by
  let e : B.Alg := s₁ * star s₂
  have h1e : (s₁ * star s₁) * e = e := by
    calc
      (s₁ * star s₁) * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = e := by rw [hs.star_left_mul_left, mul_one]
  have h2e : (s₂ * star s₂) * e = 0 := by
    calc
      (s₂ * star s₂) * (s₁ * star s₂) = s₂ * (star s₂ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  have hes_eq : star e = s₂ * star s₁ := by simp only [e, star_mul, star_star]
  have h1es : (s₁ * star s₁) * star e = 0 := by
    rw [hes_eq]
    calc
      (s₁ * star s₁) * (s₂ * star s₁) = s₁ * (star s₁ * s₂) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [hs.star_left_mul_right, mul_zero, zero_mul]
  have h2es : (s₂ * star s₂) * star e = star e := by
    rw [hes_eq]
    calc
      (s₂ * star s₂) * (s₂ * star s₁) = s₂ * (star s₂ * s₂) * star s₁ := by simp only [mul_assoc]
      _ = s₂ * star s₁ := by rw [hs.star_right_mul_right, mul_one]
  change (s₁ * star s₁ - s₂ * star s₂) * (e + star e) = (-Complex.I) • (Complex.I • (e - star e))
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, sub_mul, mul_add, mul_add,
    h1e, h1es, h2e, h2es, add_zero, zero_add]

theorem pauliZ_anticommute_pauliX (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.pauliZ s₁ s₂ * B.pauliX s₁ s₂ + B.pauliX s₁ s₂ * B.pauliZ s₁ s₂ = 0 := by
  have hzx := pauliZ_mul_pauliX hs
  have hxz : B.pauliX s₁ s₂ * B.pauliZ s₁ s₂ = Complex.I • B.pauliY s₁ s₂ := by
    have h := congrArg star hzx
    rw [star_mul, (isSelfAdjoint_pauliZ s₁ s₂).star_eq, (isSelfAdjoint_pauliX s₁ s₂).star_eq,
      star_smul, (isSelfAdjoint_pauliY s₁ s₂).star_eq, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg] at h
    exact h
  rw [hzx, hxz, neg_smul, neg_add_cancel]

theorem pauliX_comm_pauliY (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.pauliX s₁ s₂ * B.pauliY s₁ s₂ - B.pauliY s₁ s₂ * B.pauliX s₁ s₂ =
      ((-2 : ℂ) * Complex.I) • B.pauliZ s₁ s₂ := by
  have hxy := pauliX_mul_pauliY hs
  have hyx : B.pauliY s₁ s₂ * B.pauliX s₁ s₂ = Complex.I • B.pauliZ s₁ s₂ := by
    have h := congrArg star hxy
    rw [star_mul, (isSelfAdjoint_pauliX s₁ s₂).star_eq, (isSelfAdjoint_pauliY s₁ s₂).star_eq,
      star_smul, (isSelfAdjoint_pauliZ s₁ s₂).star_eq, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg] at h
    exact h
  rw [hxy, hyx, ← sub_smul]
  congr 1
  ring

theorem unitaryEvol_pauliX (hs : B.IsRecursiveSplitting s₁ s₂) (θ : ℝ) :
    unitaryEvol (B.pauliX s₁ s₂) θ =
      ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • B.pauliX s₁ s₂ :=
  unitaryEvol_of_mul_self_eq_one (pauliX_mul_self hs) θ

theorem unitaryEvol_pauliY (hs : B.IsRecursiveSplitting s₁ s₂) (θ : ℝ) :
    unitaryEvol (B.pauliY s₁ s₂) θ =
      ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • B.pauliY s₁ s₂ :=
  unitaryEvol_of_mul_self_eq_one (pauliY_mul_self hs) θ

/-- Rabi oscillation of `B.pauliY s₁ s₂` under `B.pauliX s₁ s₂` evolution. -/
theorem heisenbergEvol_pauliX_pauliY (hs : B.IsRecursiveSplitting s₁ s₂) (θ : ℝ) :
    heisenbergEvol (B.pauliX s₁ s₂) (isSelfAdjoint_pauliX s₁ s₂) θ (B.pauliY s₁ s₂) =
      ((Real.cos (2 * θ) : ℝ) : ℂ) • B.pauliY s₁ s₂ +
        ((Real.sin (2 * θ) : ℝ) : ℂ) • B.pauliZ s₁ s₂ := by
  rw [heisenbergEvol_of_anticommute (isSelfAdjoint_pauliX s₁ s₂) (pauliX_mul_self hs)
    (pauliX_anticommute_pauliY hs) θ, pauliX_mul_pauliY hs, smul_smul]
  congr 2
  calc
    Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ) * -Complex.I
      = -(Complex.I * Complex.I) * ((Real.sin (2 * θ) : ℝ) : ℂ) := by ring
    _ = ((Real.sin (2 * θ) : ℝ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]

end SplittingPauli

/-- Every `BoundedSystem` contains an internal self-adjoint Pauli triple `(X, Y, Z)` obeying the
Clifford anticommutation and product relations. -/
theorem exists_pauli_triple :
    ∃ X Y Z : B.Alg,
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Z ∧
      X * X = 1 ∧ Y * Y = 1 ∧ Z * Z = 1 ∧
      X * Y = (-Complex.I) • Z ∧ X * Y + Y * X = 0 ∧ Z * X + X * Z = 0 := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  exact ⟨B.pauliX s₁ s₂, B.pauliY s₁ s₂, B.pauliZ s₁ s₂,
    isSelfAdjoint_pauliX s₁ s₂, isSelfAdjoint_pauliY s₁ s₂, isSelfAdjoint_pauliZ s₁ s₂,
    pauliX_mul_self hs, pauliY_mul_self hs, pauliZ_mul_self hs,
    pauliX_mul_pauliY hs, pauliX_anticommute_pauliY hs, pauliZ_anticommute_pauliX hs⟩

end BoundedSystem
