module

public import BoundedSystem.GeneralRelativity

/-!
This module develops non-abelian algebraic Yang–Mills gauge theory inside any `BoundedSystem` `B`:

- Inhomogeneous unitary gauge transformations `B.gaugeTransform D U A = U * (D + A) * star U - D` on
  self-adjoint connections `A : B.Alg`, obeying the group action law, preserving self-adjointness,
  recovering `U * A * star U + U * adOp D (star U)` when `U * star U = 1`, and transforming
  covariant derivatives `adOp (D + A)` covariantly.
- Non-abelian field strength `B.fieldStrength X Y = Complex.I • adOp X Y`, satisfying
  self-adjointness, antisymmetry, vanishing vacuum expectation when `X ∈ B.dyadicCore`, the
  non-abelian decomposition `F(D₁ + A₁, D₂ + A₂) = F(D₁, D₂) + I • (adOp D₁ A₂ - adOp D₂ A₁ +`
  `adOp A₁ A₂)`, gauge covariance, the algebraic Bianchi identity, and non-vanishing
  `B.fieldStrength B.pauliX B.pauliY = (2 : ℂ) • B.pauliZ ≠ 0`.
- Yang–Mills action `B.ymAction X Y = (1 / 2) * B.purity (B.fieldStrength X Y)`, obeying
  non-negativity, symmetry, vanishing on commuting pairs, core unitary and inhomogeneous gauge
  invariance, `B.ymAction B.pauliX B.pauliY = 2`, and invariance along core Heisenberg gauge orbits.
- First variation of `B.ymAction X (Y + t • δA)` equaling `(B.vacuum (B.ymCurrent X Y * δA)).re` for
  `X ∈ B.dyadicCore`, where `B.ymCurrent X Y = (-Complex.I) • adOp X (F X Y)` is self-adjoint,
  gauge-covariant, and zero-mean in `B.vacuum`, yielding `B.purity (B.ymCurrent X Y) = 0` if and
  only if `(X, Y)` is stationary under all self-adjoint variations `δA`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Inhomogeneous unitary gauge transformation `A ↦ U * (D + A) * star U - D` of a connection `A`
relative to a background Dirac operator `D`. -/
noncomputable def gaugeTransform (D U A : B.Alg) : B.Alg :=
  U * (D + A) * star U - D

theorem gaugeTransform_eq_inhomogeneous {U : B.Alg} (hU : U * star U = 1) (D A : B.Alg) :
    B.gaugeTransform D U A = U * A * star U + U * adOp D (star U) := by
  simp only [gaugeTransform, adOp_apply]
  calc
    U * (D + A) * star U - D = U * A * star U + U * D * star U - (U * star U) * D := by
      rw [hU, one_mul]
      noncomm_ring
    _ = U * A * star U + U * (D * star U - star U * D) := by noncomm_ring

theorem add_gaugeTransform (D U A : B.Alg) :
    D + B.gaugeTransform D U A = U * (D + A) * star U := by
  simp only [gaugeTransform, add_sub_cancel]

theorem gaugeTransform_one (D A : B.Alg) : B.gaugeTransform D 1 A = A := by
  simp [gaugeTransform]

theorem gaugeTransform_mul (D U V A : B.Alg) :
    B.gaugeTransform D (U * V) A = B.gaugeTransform D U (B.gaugeTransform D V A) := by
  simp only [gaugeTransform, add_sub_cancel, star_mul, mul_assoc]

theorem isSelfAdjoint_gaugeTransform {D A : B.Alg} (hD : IsSelfAdjoint D)
    (hA : IsSelfAdjoint A) (U : B.Alg) :
    IsSelfAdjoint (B.gaugeTransform D U A) := by
  change star (U * (D + A) * star U - D) = U * (D + A) * star U - D
  rw [star_sub, star_mul, star_mul, star_star, star_add, hD.star_eq, hA.star_eq, mul_assoc]

/-- Covariant derivatives `adOp (D + A)` transform covariantly under `B.gaugeTransform D U A`. -/
theorem adOp_gaugeTransform {U : B.Alg} (hU : star U * U = 1) (D A x : B.Alg) :
    adOp (D + B.gaugeTransform D U A) (U * x * star U) = U * adOp (D + A) x * star U := by
  rw [B.add_gaugeTransform]
  simp only [adOp_apply, mul_assoc]
  rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
  noncomm_ring

/-- Non-abelian field strength `Complex.I • [X, Y]` of a pair of operators `X, Y`. -/
noncomputable def fieldStrength (X Y : B.Alg) : B.Alg :=
  Complex.I • adOp X Y

theorem isSelfAdjoint_fieldStrength {X Y : B.Alg} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (B.fieldStrength X Y) := by
  change star (Complex.I • (X * Y - Y * X)) = Complex.I • (X * Y - Y * X)
  rw [star_smul, star_sub, star_mul, star_mul, hX.star_eq, hY.star_eq, Complex.star_def,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

theorem fieldStrength_antisymm (X Y : B.Alg) : B.fieldStrength Y X = -B.fieldStrength X Y := by
  simp only [fieldStrength, adOp_apply, ← smul_neg, neg_sub]

@[simp]
theorem fieldStrength_self (X : B.Alg) : B.fieldStrength X X = 0 := by
  simp [fieldStrength, adOp_apply]

theorem fieldStrength_eq_zero_iff (X Y : B.Alg) : B.fieldStrength X Y = 0 ↔ Commute X Y := by
  simp only [fieldStrength, smul_eq_zero, Complex.I_ne_zero, false_or, adOp_apply, sub_eq_zero]
  rfl

/-- Vacuum expectation of `B.fieldStrength X Y` vanishes whenever `X ∈ B.dyadicCore`. -/
theorem vacuum_fieldStrength {X : B.Alg} (hX_core : X ∈ B.dyadicCore) (Y : B.Alg) :
    B.vacuum (B.fieldStrength X Y) = 0 := by
  simp only [fieldStrength, adOp_apply, map_smul, map_sub,
    B.vacuum_mul_comm_of_mem_dyadicCore hX_core Y, sub_self, smul_zero]

/-- Non-abelian decomposition of `B.fieldStrength (D₁ + A₁) (D₂ + A₂)` into background curvature,
linearized curl, and non-abelian commutator self-interaction `adOp A₁ A₂`. -/
theorem fieldStrength_add_eq (D₁ D₂ A₁ A₂ : B.Alg) :
    B.fieldStrength (D₁ + A₁) (D₂ + A₂) =
      B.fieldStrength D₁ D₂ + Complex.I • (adOp D₁ A₂ - adOp D₂ A₁ + adOp A₁ A₂) := by
  simp only [fieldStrength, adOp_apply, ← smul_add]
  congr 1
  noncomm_ring

/-- Unitary gauge covariance of `B.fieldStrength`. -/
theorem fieldStrength_unitary_conj {U : B.Alg} (hU : star U * U = 1) (X Y : B.Alg) :
    B.fieldStrength (U * X * star U) (U * Y * star U) = U * B.fieldStrength X Y * star U := by
  simp only [fieldStrength, adOp_apply, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
  noncomm_ring

/-- Gauge covariance of `B.fieldStrength` under inhomogeneous connection transformations. -/
theorem fieldStrength_gaugeTransform {U : B.Alg} (hU : star U * U = 1)
    (D₁ D₂ A₁ A₂ : B.Alg) :
    B.fieldStrength (D₁ + B.gaugeTransform D₁ U A₁) (D₂ + B.gaugeTransform D₂ U A₂) =
      U * B.fieldStrength (D₁ + A₁) (D₂ + A₂) * star U := by
  rw [B.add_gaugeTransform, B.add_gaugeTransform, B.fieldStrength_unitary_conj hU]

/-- Algebraic Bianchi identity `adOp X (F Y Z) + adOp Y (F Z X) + adOp Z (F X Y) = 0`. -/
theorem bianchi_identity (X Y Z : B.Alg) :
    adOp X (B.fieldStrength Y Z) + adOp Y (B.fieldStrength Z X) +
      adOp Z (B.fieldStrength X Y) = 0 := by
  simp only [fieldStrength, map_smul, adOp_apply, ← smul_add]
  have hjac :
      X * (Y * Z - Z * Y) - (Y * Z - Z * Y) * X +
        (Y * (Z * X - X * Z) - (Z * X - X * Z) * Y) +
        (Z * (X * Y - Y * X) - (X * Y - Y * X) * Z) = 0 := by
    noncomm_ring
  rw [hjac, smul_zero]

/-- The Pauli pair `(B.pauliX, B.pauliY)` has field strength `(2 : ℂ) • B.pauliZ`. -/
theorem fieldStrength_pauliX_pauliY :
    B.fieldStrength B.pauliX B.pauliY = (2 : ℂ) • B.pauliZ := by
  rw [fieldStrength, adOp_apply, B.pauliX_comm_pauliY, smul_smul]
  congr 1
  calc
    Complex.I * ((-2 : ℂ) * Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
    _ = 2 := by rw [Complex.I_mul_I]; ring

/-- The Pauli pair `(B.pauliX, B.pauliY)` carries non-zero non-abelian field strength. -/
theorem fieldStrength_pauliX_pauliY_ne_zero :
    B.fieldStrength B.pauliX B.pauliY ≠ 0 := by
  rw [B.fieldStrength_pauliX_pauliY]
  intro h0
  have hz : B.pauliZ = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have h1 : B.pauliZ * B.pauliZ = 0 := by rw [hz, zero_mul]
  rw [B.pauliZ_mul_self] at h1
  exact one_ne_zero h1

/-- Algebraic Yang–Mills action `(1 / 2) * B.purity (B.fieldStrength X Y)`. -/
noncomputable def ymAction (X Y : B.Alg) : ℝ :=
  (1 / 2 : ℝ) * B.purity (B.fieldStrength X Y)

theorem ymAction_nonneg (X Y : B.Alg) : 0 ≤ B.ymAction X Y :=
  mul_nonneg (by norm_num) (B.purity_nonneg _)

theorem ymAction_symm (X Y : B.Alg) : B.ymAction Y X = B.ymAction X Y := by
  rw [ymAction, ymAction, B.fieldStrength_antisymm, purity, purity, star_neg, neg_mul_neg]

theorem ymAction_eq_zero_of_commute {X Y : B.Alg} (h : Commute X Y) : B.ymAction X Y = 0 := by
  rw [ymAction, (B.fieldStrength_eq_zero_iff X Y).mpr h, purity, star_zero, zero_mul, map_zero,
    Complex.zero_re, mul_zero]

/-- Core unitary gauge invariance of `B.ymAction`. -/
theorem ymAction_unitary_conj {U : B.Alg} (hU_core : U ∈ B.dyadicCore) (hU : star U * U = 1)
    (X Y : B.Alg) : B.ymAction (U * X * star U) (U * Y * star U) = B.ymAction X Y := by
  simp only [ymAction, B.fieldStrength_unitary_conj hU, B.purity_unitary_conj hU_core hU]

/-- Core gauge invariance of `B.ymAction` under inhomogeneous connection transformations. -/
theorem ymAction_gaugeTransform {U : B.Alg} (hU_core : U ∈ B.dyadicCore) (hU : star U * U = 1)
    (D₁ D₂ A₁ A₂ : B.Alg) :
    B.ymAction (D₁ + B.gaugeTransform D₁ U A₁) (D₂ + B.gaugeTransform D₂ U A₂) =
      B.ymAction (D₁ + A₁) (D₂ + A₂) := by
  simp only [ymAction, B.fieldStrength_gaugeTransform hU, B.purity_unitary_conj hU_core hU]

/-- Yang–Mills action on `(B.pauliX, B.pauliY)` equals `2`. -/
theorem ymAction_pauliX_pauliY : B.ymAction B.pauliX B.pauliY = 2 := by
  rw [ymAction, B.fieldStrength_pauliX_pauliY, purity, star_smul, smul_mul_smul_comm,
    B.isSelfAdjoint_pauliZ.star_eq, B.pauliZ_mul_self, map_smul, B.vacuum_one, smul_eq_mul,
    mul_one]
  have h2 : (star (2 : ℂ) * (2 : ℂ)).re = 4 := by norm_num
  rw [h2]
  norm_num

/-- Every `BoundedSystem` carries strictly positive Yang–Mills action on `(B.pauliX, B.pauliY)`. -/
theorem ymAction_pauliX_pauliY_pos : 0 < B.ymAction B.pauliX B.pauliY := by
  rw [B.ymAction_pauliX_pauliY]
  norm_num

/-- Gauge-orbit invariance of `B.ymAction` along any core Heisenberg evolution. -/
theorem ymAction_heisenbergEvol {H : B.Alg} (hH_core : H ∈ B.dyadicCore) (hH : IsSelfAdjoint H)
    (t : ℝ) (X Y : B.Alg) :
    B.ymAction (B.heisenbergEvol H hH t X) (B.heisenbergEvol H hH t Y) = B.ymAction X Y := by
  have hU_core : B.unitaryEvol H t ∈ B.dyadicCore := B.unitaryEvol_mem_dyadicCore hH_core t
  have hU : star (B.unitaryEvol H t) * B.unitaryEvol H t = 1 := B.star_unitaryEvol_mul_self hH t
  have h1 : B.heisenbergEvol H hH t X = B.unitaryEvol H t * X * star (B.unitaryEvol H t) := by
    rw [B.heisenbergEvol_apply, B.star_unitaryEvol hH]
  have h2 : B.heisenbergEvol H hH t Y = B.unitaryEvol H t * Y * star (B.unitaryEvol H t) := by
    rw [B.heisenbergEvol_apply, B.star_unitaryEvol hH]
  rw [h1, h2, B.ymAction_unitary_conj hU_core hU]

/-- Infinitesimal gauge-orbit stationarity of `B.ymAction` along any core Heisenberg evolution. -/
theorem hasDerivAt_ymAction_heisenbergEvol {H : B.Alg} (hH_core : H ∈ B.dyadicCore)
    (hH : IsSelfAdjoint H) (X Y : B.Alg) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ B.ymAction (B.heisenbergEvol H hH s X) (B.heisenbergEvol H hH s Y)) 0 t := by
  have hconst :
      (fun s : ℝ ↦ B.ymAction (B.heisenbergEvol H hH s X) (B.heisenbergEvol H hH s Y)) =
        fun _ ↦ B.ymAction X Y := by
    funext s
    exact B.ymAction_heisenbergEvol hH_core hH s X Y
  rw [hconst]
  exact hasDerivAt_const t (B.ymAction X Y)

/-- Covariant Yang–Mills current `(-Complex.I) • adOp X (B.fieldStrength X Y)` entering the
Euler–Lagrange equation `D_X F(X, Y) = 0`. -/
noncomputable def ymCurrent (X Y : B.Alg) : B.Alg :=
  (-Complex.I) • adOp X (B.fieldStrength X Y)

theorem isSelfAdjoint_ymCurrent {X Y : B.Alg} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (B.ymCurrent X Y) := by
  have hF : IsSelfAdjoint (B.fieldStrength X Y) := B.isSelfAdjoint_fieldStrength hX hY
  change star ((-Complex.I) • (X * B.fieldStrength X Y - B.fieldStrength X Y * X)) =
    (-Complex.I) • (X * B.fieldStrength X Y - B.fieldStrength X Y * X)
  rw [star_smul, star_sub, star_mul, star_mul, hX.star_eq, hF.star_eq, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, neg_smul, ← smul_neg, neg_sub]

/-- Vacuum expectation of `B.ymCurrent X Y` vanishes whenever `X ∈ B.dyadicCore`. -/
theorem vacuum_ymCurrent {X : B.Alg} (hX_core : X ∈ B.dyadicCore) (Y : B.Alg) :
    B.vacuum (B.ymCurrent X Y) = 0 := by
  simp only [ymCurrent, adOp_apply, map_smul, map_sub,
    B.vacuum_mul_comm_of_mem_dyadicCore hX_core, sub_self, smul_zero]

/-- Unitary gauge covariance of the Yang–Mills current `B.ymCurrent`. -/
theorem ymCurrent_unitary_conj {U : B.Alg} (hU : star U * U = 1) (X Y : B.Alg) :
    B.ymCurrent (U * X * star U) (U * Y * star U) = U * B.ymCurrent X Y * star U := by
  rw [ymCurrent, ymCurrent, B.fieldStrength_unitary_conj hU]
  simp only [adOp_apply, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
  noncomm_ring

/-- Integration-by-parts identity `B.vacuum (F * (I • adOp X δA)) = B.vacuum (ymCurrent X Y * δA)`
for any `X ∈ B.dyadicCore`. -/
theorem vacuum_fieldStrength_mul_delta {X : B.Alg} (hX_core : X ∈ B.dyadicCore) (Y δA : B.Alg) :
    B.vacuum (B.fieldStrength X Y * B.fieldStrength X δA) =
      B.vacuum (B.ymCurrent X Y * δA) := by
  let F : B.Alg := B.fieldStrength X Y
  have h1 : B.vacuum (F * (Complex.I • (X * δA - δA * X))) =
      Complex.I * (B.vacuum (F * X * δA) - B.vacuum (X * F * δA)) := by
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_sub, map_sub]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ← B.vacuum_mul_comm_of_mem_dyadicCore hX_core (F * δA),
      ← mul_assoc]
  have h2 : B.vacuum (B.ymCurrent X Y * δA) =
      (-Complex.I) * (B.vacuum (X * F * δA) - B.vacuum (F * X * δA)) := by
    simp only [ymCurrent, adOp_apply, smul_mul_assoc, map_smul, smul_eq_mul, sub_mul, map_sub]
    rfl
  change B.vacuum (F * (Complex.I • (X * δA - δA * X))) = _
  rw [h1, h2]
  ring

/-- First variation of the Yang–Mills action `B.ymAction X (Y + t • δA)` at `t = 0` for
`X ∈ B.dyadicCore`. -/
theorem hasDerivAt_ymAction_right {X Y δA : B.Alg} (hX_core : X ∈ B.dyadicCore)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hδ : IsSelfAdjoint δA) :
    HasDerivAt (fun t : ℝ ↦ B.ymAction X (Y + (t : ℂ) • δA))
      (B.vacuum (B.ymCurrent X Y * δA)).re 0 := by
  have hF_lin : ∀ t : ℝ,
      B.fieldStrength X (Y + (t : ℂ) • δA) =
        B.fieldStrength X Y + (t : ℂ) • B.fieldStrength X δA := by
    intro t
    simp only [fieldStrength, map_add, map_smul, smul_add, smul_comm Complex.I (t : ℂ)]
  have hfun : (fun t : ℝ ↦ B.ymAction X (Y + (t : ℂ) • δA)) =
      fun t : ℝ ↦
        (1 / 2 : ℝ) * B.purity (B.fieldStrength X Y + (t : ℂ) • B.fieldStrength X δA) := by
    funext t
    simp only [ymAction, hF_lin]
  rw [hfun]
  have hd := (B.hasDerivAt_purity_perturb (B.isSelfAdjoint_fieldStrength hX hY)
    (B.isSelfAdjoint_fieldStrength hX hδ)).const_mul (1 / 2 : ℝ)
  rw [B.vacuum_fieldStrength_mul_delta hX_core Y δA] at hd
  convert hd using 1
  ring

/-- Vanishing of `B.ymCurrent X Y` implies stationarity of `B.ymAction X (Y + t • δA)` under every
self-adjoint variation `δA`. -/
theorem ymAction_stationary_of_ymCurrent_eq_zero {X Y : B.Alg} (hX_core : X ∈ B.dyadicCore)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hJ0 : B.ymCurrent X Y = 0) :
    ∀ δA : B.Alg, IsSelfAdjoint δA →
      HasDerivAt (fun t : ℝ ↦ B.ymAction X (Y + (t : ℂ) • δA)) 0 0 := by
  intro δA hδ
  have hd := B.hasDerivAt_ymAction_right hX_core hX hY hδ
  simpa [hJ0] using hd

/-- For `X ∈ B.dyadicCore`, `B.purity (B.ymCurrent X Y) = 0` holds if and only if
`B.ymAction X (Y + t • δA)` is stationary at `t = 0` under every self-adjoint variation `δA`. -/
theorem purity_ymCurrent_eq_zero_iff_stationary {X Y : B.Alg} (hX_core : X ∈ B.dyadicCore)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    B.purity (B.ymCurrent X Y) = 0 ↔
      ∀ δA : B.Alg, IsSelfAdjoint δA →
        HasDerivAt (fun t : ℝ ↦ B.ymAction X (Y + (t : ℂ) • δA)) 0 0 := by
  have hJ_sa : IsSelfAdjoint (B.ymCurrent X Y) := B.isSelfAdjoint_ymCurrent hX hY
  constructor
  · intro hpur0 δA hδ
    have hcs := gns_cauchy_schwarz B.vacuum (B.ymCurrent X Y) δA
    rw [hJ_sa.star_eq] at hcs
    have hpur_eq : (B.vacuum (B.ymCurrent X Y * B.ymCurrent X Y)).re =
        B.purity (B.ymCurrent X Y) := by
      unfold purity
      rw [hJ_sa.star_eq]
    rw [hpur_eq, hpur0, zero_mul] at hcs
    have hnorm0 : ‖B.vacuum (B.ymCurrent X Y * δA)‖ = 0 := by
      nlinarith [sq_nonneg ‖B.vacuum (B.ymCurrent X Y * δA)‖,
        norm_nonneg (B.vacuum (B.ymCurrent X Y * δA))]
    have hvac0 : B.vacuum (B.ymCurrent X Y * δA) = 0 := norm_eq_zero.mp hnorm0
    have hd := B.hasDerivAt_ymAction_right hX_core hX hY hδ
    rwa [hvac0, Complex.zero_re] at hd
  · intro hstat
    have hd1 := B.hasDerivAt_ymAction_right hX_core hX hY hJ_sa
    have hd2 := hstat (B.ymCurrent X Y) hJ_sa
    have hre0 : (B.vacuum (B.ymCurrent X Y * B.ymCurrent X Y)).re = 0 := hd1.unique hd2
    unfold purity
    rwa [hJ_sa.star_eq]

end BoundedSystem
