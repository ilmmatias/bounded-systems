module

public import BoundedSystem.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
This module develops the internal Pauli/Clifford triple and closed-form involution dynamics on any
`BoundedSystem` `B`:

- Pauli triple inside `B.dyadicCore`:
  `B.pauliX = B.symGenOf (B.splitLeft * star B.splitRight)`,
  `B.pauliY = B.fluxGenOf (B.splitLeft * star B.splitRight)`, and
  `B.pauliZ = B.splitLeft * star B.splitLeft - B.splitRight * star B.splitRight`.
- Involution identities (`pauliX * pauliX = 1`, `pauliY * pauliY = 1`, `pauliZ * pauliZ = 1`),
  Clifford anticommutation relations, Pauli products and commutators, and Klein-4 transformation
  laws.
- Euler formula `B.unitaryEvol S θ = cos θ • 1 + (i * sin θ) • S` for any involution `S * S = 1`,
  and Heisenberg Rabi oscillations for anticommuting involutions and scaled involutions,
  instantiated on `B.pauliX`, `B.pauliY`, and `B.pauliZ`.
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

/-- Pauli-X involution `s₁ * s₂* + s₂ * s₁*` inside `B.dyadicCore`. -/
noncomputable def pauliX : B.Alg :=
  B.symGenOf (B.splitLeft * star B.splitRight)

/-- Pauli-Y involution `i • (s₁ * s₂* - s₂ * s₁*)` inside `B.dyadicCore`. -/
noncomputable def pauliY : B.Alg :=
  B.fluxGenOf (B.splitLeft * star B.splitRight)

/-- Pauli-Z involution `s₁ * s₁* - s₂ * s₂*` inside `B.dyadicCore`. -/
noncomputable def pauliZ : B.Alg :=
  B.splitLeft * star B.splitLeft - B.splitRight * star B.splitRight

private theorem splitCross_mem_dyadicCore :
    B.splitLeft * star B.splitRight ∈ B.dyadicCore := by
  have h := B.dyadicUnit_mem_dyadicCore 1 0 1 (by norm_num) (by norm_num)
  simpa [dyadicIsom] using h

private theorem splitLeft_proj_mem_dyadicCore :
    B.splitLeft * star B.splitLeft ∈ B.dyadicCore := by
  have h := B.dyadicProj_mem_dyadicCore 1 0 (by norm_num)
  simpa [dyadicProj, dyadicIsom] using h

private theorem splitRight_proj_mem_dyadicCore :
    B.splitRight * star B.splitRight ∈ B.dyadicCore := by
  have h := B.dyadicProj_mem_dyadicCore 1 1 (by norm_num)
  simpa [dyadicProj, dyadicIsom] using h

theorem pauliX_mem_dyadicCore : B.pauliX ∈ B.dyadicCore :=
  add_mem B.splitCross_mem_dyadicCore (star_mem B.splitCross_mem_dyadicCore)

theorem pauliY_mem_dyadicCore : B.pauliY ∈ B.dyadicCore :=
  SMulMemClass.smul_mem _
    (sub_mem B.splitCross_mem_dyadicCore (star_mem B.splitCross_mem_dyadicCore))

theorem pauliZ_mem_dyadicCore : B.pauliZ ∈ B.dyadicCore :=
  sub_mem B.splitLeft_proj_mem_dyadicCore B.splitRight_proj_mem_dyadicCore

theorem isSelfAdjoint_pauliX : IsSelfAdjoint B.pauliX :=
  B.isSelfAdjoint_symGenOf _

theorem isSelfAdjoint_pauliY : IsSelfAdjoint B.pauliY :=
  B.isSelfAdjoint_fluxGenOf _

theorem isSelfAdjoint_pauliZ : IsSelfAdjoint B.pauliZ := by
  change star (B.splitLeft * star B.splitLeft - B.splitRight * star B.splitRight) =
    B.splitLeft * star B.splitLeft - B.splitRight * star B.splitRight
  rw [star_sub, star_mul, star_mul, star_star, star_star]

@[simp]
theorem flipAut_pauliX : B.flipAut B.pauliX = B.pauliX := by
  have hs := B.isRecursiveSplitting_split
  rw [pauliX, symGenOf, map_add, map_star, map_mul, map_star, hs.flipAut_left, hs.flipAut_right,
    star_mul, star_star, star_mul, star_star, add_comm]

@[simp]
theorem flipAut_pauliY : B.flipAut B.pauliY = -B.pauliY := by
  have hs := B.isRecursiveSplitting_split
  rw [pauliY, fluxGenOf, map_smul, map_sub, map_star, map_mul, map_star, hs.flipAut_left,
    hs.flipAut_right, star_mul, star_star, star_mul, star_star, ← smul_neg, neg_sub]

@[simp]
theorem flipAut_pauliZ : B.flipAut B.pauliZ = -B.pauliZ := by
  have hs := B.isRecursiveSplitting_split
  rw [pauliZ, map_sub, map_mul, map_mul, map_star, map_star, hs.flipAut_left, hs.flipAut_right,
    neg_sub]

@[simp]
theorem signAut_pauliX : B.signAut B.pauliX = B.pauliX :=
  B.signAut_eq_self_of_mem_dyadicCore B.pauliX_mem_dyadicCore

@[simp]
theorem signAut_pauliY : B.signAut B.pauliY = B.pauliY :=
  B.signAut_eq_self_of_mem_dyadicCore B.pauliY_mem_dyadicCore

@[simp]
theorem signAut_pauliZ : B.signAut B.pauliZ = B.pauliZ :=
  B.signAut_eq_self_of_mem_dyadicCore B.pauliZ_mem_dyadicCore

@[simp]
theorem vacuum_pauliX : B.vacuum B.pauliX = 0 := by
  have hs := B.isRecursiveSplitting_split
  rw [pauliX, symGenOf, map_add, B.vacuum_eq_zero_of_mem_dir (by simpa using hs.cross_mem_dir 1),
    B.vacuum_eq_zero_of_star_mem_dir (by simpa [star_star] using hs.cross_mem_dir 1), add_zero]

@[simp]
theorem vacuum_pauliY : B.vacuum B.pauliY = 0 :=
  B.vacuum_eq_zero_of_flipAut_odd B.flipAut_pauliY

@[simp]
theorem vacuum_pauliZ : B.vacuum B.pauliZ = 0 :=
  B.vacuum_eq_zero_of_flipAut_odd B.flipAut_pauliZ

theorem pauliX_mul_self : B.pauliX * B.pauliX = 1 := by
  have hs := B.isRecursiveSplitting_split
  let e : B.Alg := B.splitLeft * star B.splitRight
  have he2 : e * e = 0 := by
    calc
      e * e = B.splitLeft * (star B.splitRight * B.splitLeft) * star B.splitRight := by
        simp only [e, mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  have hes : e * star e = B.splitLeft * star B.splitLeft := by
    calc
      e * star e = B.splitLeft * (star B.splitRight * B.splitRight) * star B.splitLeft := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = B.splitLeft * star B.splitLeft := by rw [hs.star_right_mul_right, mul_one]
  have hse : star e * e = B.splitRight * star B.splitRight := by
    calc
      star e * e = B.splitRight * (star B.splitLeft * B.splitLeft) * star B.splitRight := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = B.splitRight * star B.splitRight := by rw [hs.star_left_mul_left, mul_one]
  change (e + star e) * (e + star e) = 1
  rw [add_mul, mul_add, mul_add, he2, hes2, hes, hse, zero_add, add_zero, hs.range_add]

theorem pauliY_mul_self : B.pauliY * B.pauliY = 1 := by
  have hs := B.isRecursiveSplitting_split
  let e : B.Alg := B.splitLeft * star B.splitRight
  have he2 : e * e = 0 := by
    calc
      e * e = B.splitLeft * (star B.splitRight * B.splitLeft) * star B.splitRight := by
        simp only [e, mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  have hes : e * star e = B.splitLeft * star B.splitLeft := by
    calc
      e * star e = B.splitLeft * (star B.splitRight * B.splitRight) * star B.splitLeft := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = B.splitLeft * star B.splitLeft := by rw [hs.star_right_mul_right, mul_one]
  have hse : star e * e = B.splitRight * star B.splitRight := by
    calc
      star e * e = B.splitRight * (star B.splitLeft * B.splitLeft) * star B.splitRight := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = B.splitRight * star B.splitRight := by rw [hs.star_left_mul_left, mul_one]
  change (Complex.I • (e - star e)) * (Complex.I • (e - star e)) = 1
  rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub, he2, hes2,
    hes, hse, zero_sub, sub_zero]
  calc
    -(-(B.splitLeft * star B.splitLeft) - B.splitRight * star B.splitRight)
      = B.splitLeft * star B.splitLeft + B.splitRight * star B.splitRight := by abel
    _ = 1 := hs.range_add

theorem pauliZ_mul_self : B.pauliZ * B.pauliZ = 1 := by
  have hs := B.isRecursiveSplitting_split
  have hp1 := hs.isProjection_left.1
  have hp2 := hs.isProjection_right.1
  have h12 : (B.splitLeft * star B.splitLeft) * (B.splitRight * star B.splitRight) = 0 := by
    calc
      (B.splitLeft * star B.splitLeft) * (B.splitRight * star B.splitRight)
        = B.splitLeft * (star B.splitLeft * B.splitRight) * star B.splitRight := by
            simp only [mul_assoc]
      _ = 0 := by rw [hs.star_left_mul_right, mul_zero, zero_mul]
  have h21 : (B.splitRight * star B.splitRight) * (B.splitLeft * star B.splitLeft) = 0 := by
    calc
      (B.splitRight * star B.splitRight) * (B.splitLeft * star B.splitLeft)
        = B.splitRight * (star B.splitRight * B.splitLeft) * star B.splitLeft := by
            simp only [mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  rw [pauliZ, sub_mul, mul_sub, mul_sub, hp1, hp2, h12, h21, sub_zero, zero_sub, sub_neg_eq_add,
    hs.range_add]

theorem pauliX_sq : B.pauliX ^ 2 = 1 := by
  rw [sq, B.pauliX_mul_self]

theorem pauliY_sq : B.pauliY ^ 2 = 1 := by
  rw [sq, B.pauliY_mul_self]

theorem pauliZ_sq : B.pauliZ ^ 2 = 1 := by
  rw [sq, B.pauliZ_mul_self]

theorem pauliX_mul_pauliY : B.pauliX * B.pauliY = (-Complex.I) • B.pauliZ := by
  have hs := B.isRecursiveSplitting_split
  let e : B.Alg := B.splitLeft * star B.splitRight
  have he2 : e * e = 0 := by
    calc
      e * e = B.splitLeft * (star B.splitRight * B.splitLeft) * star B.splitRight := by
        simp only [e, mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  have hes : e * star e = B.splitLeft * star B.splitLeft := by
    calc
      e * star e = B.splitLeft * (star B.splitRight * B.splitRight) * star B.splitLeft := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = B.splitLeft * star B.splitLeft := by rw [hs.star_right_mul_right, mul_one]
  have hse : star e * e = B.splitRight * star B.splitRight := by
    calc
      star e * e = B.splitRight * (star B.splitLeft * B.splitLeft) * star B.splitRight := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = B.splitRight * star B.splitRight := by rw [hs.star_left_mul_left, mul_one]
  change (e + star e) * (Complex.I • (e - star e)) = (-Complex.I) • B.pauliZ
  rw [mul_smul_comm, add_mul, mul_sub, mul_sub, he2, hes2, hes, hse, zero_sub, sub_zero,
    neg_smul, ← smul_neg, pauliZ]
  congr 1
  abel

theorem pauliX_anticommute_pauliY : B.pauliX * B.pauliY + B.pauliY * B.pauliX = 0 := by
  have hxy := B.pauliX_mul_pauliY
  have hyx : B.pauliY * B.pauliX = Complex.I • B.pauliZ := by
    have h := congrArg star hxy
    rw [star_mul, B.isSelfAdjoint_pauliX.star_eq, B.isSelfAdjoint_pauliY.star_eq, star_smul,
      B.isSelfAdjoint_pauliZ.star_eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  rw [hxy, hyx, neg_smul, neg_add_cancel]

theorem pauliZ_mul_pauliX : B.pauliZ * B.pauliX = (-Complex.I) • B.pauliY := by
  have hs := B.isRecursiveSplitting_split
  let e : B.Alg := B.splitLeft * star B.splitRight
  have h1e : (B.splitLeft * star B.splitLeft) * e = e := by
    calc
      (B.splitLeft * star B.splitLeft) * (B.splitLeft * star B.splitRight)
        = B.splitLeft * (star B.splitLeft * B.splitLeft) * star B.splitRight := by
            simp only [mul_assoc]
      _ = e := by rw [hs.star_left_mul_left, mul_one]
  have h2e : (B.splitRight * star B.splitRight) * e = 0 := by
    calc
      (B.splitRight * star B.splitRight) * (B.splitLeft * star B.splitRight)
        = B.splitRight * (star B.splitRight * B.splitLeft) * star B.splitRight := by
            simp only [mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  have hes_eq : star e = B.splitRight * star B.splitLeft := by
    simp only [e, star_mul, star_star]
  have h1es : (B.splitLeft * star B.splitLeft) * star e = 0 := by
    rw [hes_eq]
    calc
      (B.splitLeft * star B.splitLeft) * (B.splitRight * star B.splitLeft)
        = B.splitLeft * (star B.splitLeft * B.splitRight) * star B.splitLeft := by
            simp only [mul_assoc]
      _ = 0 := by rw [hs.star_left_mul_right, mul_zero, zero_mul]
  have h2es : (B.splitRight * star B.splitRight) * star e = star e := by
    rw [hes_eq]
    calc
      (B.splitRight * star B.splitRight) * (B.splitRight * star B.splitLeft)
        = B.splitRight * (star B.splitRight * B.splitRight) * star B.splitLeft := by
            simp only [mul_assoc]
      _ = B.splitRight * star B.splitLeft := by rw [hs.star_right_mul_right, mul_one]
  change (B.splitLeft * star B.splitLeft - B.splitRight * star B.splitRight) * (e + star e) =
    (-Complex.I) • (Complex.I • (e - star e))
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, sub_mul, mul_add, mul_add,
    h1e, h1es, h2e, h2es, add_zero, zero_add]

theorem pauliZ_anticommute_pauliX : B.pauliZ * B.pauliX + B.pauliX * B.pauliZ = 0 := by
  have hzx := B.pauliZ_mul_pauliX
  have hxz : B.pauliX * B.pauliZ = Complex.I • B.pauliY := by
    have h := congrArg star hzx
    rw [star_mul, B.isSelfAdjoint_pauliZ.star_eq, B.isSelfAdjoint_pauliX.star_eq, star_smul,
      B.isSelfAdjoint_pauliY.star_eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  rw [hzx, hxz, neg_smul, neg_add_cancel]

theorem pauliX_comm_pauliY :
    B.pauliX * B.pauliY - B.pauliY * B.pauliX = ((-2 : ℂ) * Complex.I) • B.pauliZ := by
  have hxy := B.pauliX_mul_pauliY
  have hyx : B.pauliY * B.pauliX = Complex.I • B.pauliZ := by
    have h := congrArg star hxy
    rw [star_mul, B.isSelfAdjoint_pauliX.star_eq, B.isSelfAdjoint_pauliY.star_eq, star_smul,
      B.isSelfAdjoint_pauliZ.star_eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  rw [hxy, hyx, ← sub_smul]
  congr 1
  ring

/-- Euler formula for any involution `S * S = 1`,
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

theorem unitaryEvol_pauliX (θ : ℝ) :
    B.unitaryEvol B.pauliX θ =
      ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) + (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • B.pauliX :=
  B.unitaryEvol_of_mul_self_eq_one B.pauliX_mul_self θ

theorem unitaryEvol_pauliY (θ : ℝ) :
    B.unitaryEvol B.pauliY θ =
      ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) + (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • B.pauliY :=
  B.unitaryEvol_of_mul_self_eq_one B.pauliY_mul_self θ

/-- Heisenberg Rabi oscillation for any self-adjoint involution `S * S = 1` anticommuting with `T`
(`S * T + T * S = 0`), `heisenbergEvol S hS θ T = cos(2θ) • T + (i * sin(2θ)) • (S * T)`. -/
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

/-- Rabi oscillation of `B.pauliY` under `B.pauliX` evolution. -/
theorem heisenbergEvol_pauliX_pauliY (θ : ℝ) :
    B.heisenbergEvol B.pauliX B.isSelfAdjoint_pauliX θ B.pauliY =
      ((Real.cos (2 * θ) : ℝ) : ℂ) • B.pauliY +
        ((Real.sin (2 * θ) : ℝ) : ℂ) • B.pauliZ := by
  rw [B.heisenbergEvol_of_anticommute B.isSelfAdjoint_pauliX B.pauliX_mul_self
    B.pauliX_anticommute_pauliY θ, B.pauliX_mul_pauliY, smul_smul]
  congr 2
  calc
    Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ) * -Complex.I
      = -(Complex.I * Complex.I) * ((Real.sin (2 * θ) : ℝ) : ℂ) := by ring
    _ = ((Real.sin (2 * θ) : ℝ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]

/-- Closed-form Heisenberg Rabi oscillation for any scaled self-adjoint involution
`H ^ 2 = r ^ 2 • 1` (`r ≠ 0`) anticommuting with `T`. -/
theorem heisenbergEvol_of_sq_eq_smul_one_of_anticommute {H T : B.Alg} {r : ℝ}
    (hH : IsSelfAdjoint H) (hr : r ≠ 0) (hHsq : H ^ 2 = ((r ^ 2 : ℝ) : ℂ) • (1 : B.Alg))
    (hanti : H * T + T * H = 0) (t : ℝ) :
    B.heisenbergEvol H hH t T =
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
  have harg : ∀ s : ℝ, B.unitaryEvol H s = B.unitaryEvol S (s * r) := by
    intro s
    unfold unitaryEvol
    congr 1
    rw [Complex.ofReal_mul, smul_smul]
    congr 1
    rw [Complex.ofReal_inv]
    symm
    rw [mul_right_comm ((s : ℂ) * (r : ℂ)), mul_assoc (s : ℂ), mul_inv_cancel₀ hrC, mul_one]
  have hheis : B.heisenbergEvol H hH t T = B.heisenbergEvol S hS_sa (t * r) T := by
    rw [B.heisenbergEvol_apply, B.heisenbergEvol_apply, harg t, harg (-t), neg_mul]
  rw [hheis, B.heisenbergEvol_of_anticommute hS_sa hS hSanti (t * r)]
  simp only [S, smul_mul_assoc, smul_smul, Complex.ofReal_mul, mul_assoc]

end BoundedSystem
