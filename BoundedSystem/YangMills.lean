module

public import BoundedSystem.GeneralRelativity

/-!
This module develops non-abelian algebraic Yang–Mills gauge theory inside any `BoundedSystem` `B`:

- Inhomogeneous unitary gauge transformations `B.gaugeTransform D U A = U * (D + A) * star U - D`
  on self-adjoint connections `A : B.Alg`, obeying the exact group action law, preserving
  self-adjointness, recovering the inhomogeneous formula `U * A * star U + U * adOp D (star U)`, and
  transforming covariant derivatives `adOp (D + A)` covariantly.
- Non-abelian field strength `B.fieldStrength X Y = Complex.I • adOp X Y`, satisfying
  self-adjointness, antisymmetry, tracelessness, the non-abelian decomposition
  `F(D₁ + A₁, D₂ + A₂) = F(D₁, D₂) + I • (adOp D₁ A₂ - adOp D₂ A₁ + adOp A₁ A₂)`, exact gauge
  covariance, the algebraic Bianchi identity, and strict non-vanishing on `(B.symGen, B.fluxGen)`
  whenever `B.fwd ≠ 0`.
- Yang–Mills action `B.ymAction X Y = (1 / 2) * B.purity (B.fieldStrength X Y)`, obeying
  non-negativity, flat-connection characterization (`= 0 ↔ Commute X Y`), exact gauge invariance,
  strict positivity on `(B.symGen, B.fluxGen)` iff `B.fwd ≠ 0`, and invariance along Heisenberg
  gauge orbits.
- The first variation of `B.ymAction X (Y + t • δA)` equals `(B.tracial (B.ymCurrent X Y * δA)).re`
  for the self-adjoint, traceless, gauge-covariant Yang–Mills current
  `B.ymCurrent X Y = (-Complex.I) • adOp X (F X Y)`, yielding `B.ymCurrent X Y = 0` if and only if
  `(X, Y)` is stationary under all self-adjoint variations `δA`.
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

theorem gaugeTransform_eq_inhomogeneous {U : B.Alg} (hU : star U * U = 1) (D A : B.Alg) :
    B.gaugeTransform D U A = U * A * star U + U * adOp D (star U) := by
  have hUs : U * star U = 1 := B.unitary_mul_star_eq_one hU
  simp only [gaugeTransform, adOp_apply]
  calc
    U * (D + A) * star U - D = U * A * star U + U * D * star U - (U * star U) * D := by
      rw [hUs, one_mul]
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

/-- Non-abelian field strength (curvature) `Complex.I • [X, Y]` of a pair of operators `X, Y`. -/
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

@[simp]
theorem tracial_fieldStrength (X Y : B.Alg) : B.tracial (B.fieldStrength X Y) = 0 := by
  simp only [fieldStrength, adOp_apply, map_smul, map_sub, B.tracial_mul_comm X Y, sub_self,
    smul_zero]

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

/-- Exact gauge covariance of `B.fieldStrength` under inhomogeneous connection transformations. -/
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

/-- The canonical causal pair `(B.symGen, B.fluxGen)` has non-zero non-abelian field strength if and
only if `B.fwd ≠ 0`. -/
theorem fieldStrength_symGen_fluxGen_ne_zero_iff :
    B.fieldStrength B.symGen B.fluxGen ≠ 0 ↔ B.fwd ≠ 0 := by
  rw [ne_eq, B.fieldStrength_eq_zero_iff]
  constructor
  · intro hnc hf
    exact hnc (B.commute_of_fwd_eq_zero hf B.symGen B.fluxGen)
  · intro hf hcomm
    exact B.not_commute_symGen_fluxGen_of_fwd_ne_zero hf hcomm

/-- Algebraic Yang–Mills action `(1 / 2) * B.purity (B.fieldStrength X Y)`. -/
noncomputable def ymAction (X Y : B.Alg) : ℝ :=
  (1 / 2 : ℝ) * B.purity (B.fieldStrength X Y)

theorem ymAction_nonneg (X Y : B.Alg) : 0 ≤ B.ymAction X Y := by
  refine mul_nonneg (by norm_num) ?_
  exact (Complex.le_def.mp (B.tracial.map_nonneg (star_mul_self_nonneg _))).1

theorem ymAction_symm (X Y : B.Alg) : B.ymAction Y X = B.ymAction X Y := by
  rw [ymAction, ymAction, B.fieldStrength_antisymm, purity, purity, star_neg, neg_mul_neg]

theorem ymAction_eq_zero_iff (X Y : B.Alg) : B.ymAction X Y = 0 ↔ Commute X Y := by
  rw [← B.fieldStrength_eq_zero_iff]
  constructor
  · intro h0
    have hpur0 : B.purity (B.fieldStrength X Y) = 0 := by
      have : (1 / 2 : ℝ) * B.purity (B.fieldStrength X Y) = 0 := h0
      linarith
    have him0 : (B.tracial (star (B.fieldStrength X Y) * B.fieldStrength X Y)).im = 0 :=
      (Complex.le_def.mp (B.tracial.map_nonneg (star_mul_self_nonneg _))).2.symm
    exact B.tracial_faithful _ (Complex.ext hpur0 him0)
  · intro hF0
    simp [ymAction, hF0, purity]

/-- Exact unitary gauge invariance of `B.ymAction`. -/
theorem ymAction_unitary_conj {U : B.Alg} (hU : star U * U = 1) (X Y : B.Alg) :
    B.ymAction (U * X * star U) (U * Y * star U) = B.ymAction X Y := by
  simp only [ymAction, B.fieldStrength_unitary_conj hU, B.purity_unitary_conj hU]

/-- Exact gauge invariance of `B.ymAction` under inhomogeneous connection transformations. -/
theorem ymAction_gaugeTransform {U : B.Alg} (hU : star U * U = 1) (D₁ D₂ A₁ A₂ : B.Alg) :
    B.ymAction (D₁ + B.gaugeTransform D₁ U A₁) (D₂ + B.gaugeTransform D₂ U A₂) =
      B.ymAction (D₁ + A₁) (D₂ + A₂) := by
  simp only [ymAction, B.fieldStrength_gaugeTransform hU, B.purity_unitary_conj hU]

/-- Every non-trivial `BoundedSystem` carries strictly positive canonical Yang–Mills action on
`(B.symGen, B.fluxGen)`. -/
theorem ymAction_symGen_fluxGen_pos_iff :
    0 < B.ymAction B.symGen B.fluxGen ↔ B.fwd ≠ 0 := by
  rw [← B.fieldStrength_symGen_fluxGen_ne_zero_iff, ne_eq, B.fieldStrength_eq_zero_iff,
    ← B.ymAction_eq_zero_iff]
  constructor
  · exact ne_of_gt
  · intro hne
    exact lt_of_le_of_ne (B.ymAction_nonneg _ _) (Ne.symm hne)

/-- Gauge-orbit invariance of `B.ymAction` along any Heisenberg evolution. -/
theorem ymAction_heisenbergEvol {H : B.Alg} (hH : IsSelfAdjoint H) (t : ℝ) (X Y : B.Alg) :
    B.ymAction (B.heisenbergEvol H hH t X) (B.heisenbergEvol H hH t Y) = B.ymAction X Y := by
  have hU : star (B.unitaryEvol H t) * B.unitaryEvol H t = 1 := B.star_unitaryEvol_mul_self hH t
  have h1 : B.heisenbergEvol H hH t X = B.unitaryEvol H t * X * star (B.unitaryEvol H t) := by
    rw [B.heisenbergEvol_apply, B.star_unitaryEvol hH]
  have h2 : B.heisenbergEvol H hH t Y = B.unitaryEvol H t * Y * star (B.unitaryEvol H t) := by
    rw [B.heisenbergEvol_apply, B.star_unitaryEvol hH]
  rw [h1, h2, B.ymAction_unitary_conj hU]

/-- Infinitesimal gauge-orbit stationarity of `B.ymAction` along any Heisenberg evolution. -/
theorem hasDerivAt_ymAction_heisenbergEvol {H : B.Alg} (hH : IsSelfAdjoint H)
    (X Y : B.Alg) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ B.ymAction (B.heisenbergEvol H hH s X) (B.heisenbergEvol H hH s Y)) 0 t := by
  have hconst :
      (fun s : ℝ ↦ B.ymAction (B.heisenbergEvol H hH s X) (B.heisenbergEvol H hH s Y)) =
        fun _ ↦ B.ymAction X Y := by
    funext s
    exact B.ymAction_heisenbergEvol hH s X Y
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

@[simp]
theorem tracial_ymCurrent (X Y : B.Alg) : B.tracial (B.ymCurrent X Y) = 0 := by
  simp only [ymCurrent, adOp_apply, map_smul, map_sub, B.tracial_mul_comm X, sub_self, smul_zero]

/-- Exact unitary gauge covariance of the Yang–Mills current `B.ymCurrent`. -/
theorem ymCurrent_unitary_conj {U : B.Alg} (hU : star U * U = 1) (X Y : B.Alg) :
    B.ymCurrent (U * X * star U) (U * Y * star U) = U * B.ymCurrent X Y * star U := by
  rw [ymCurrent, ymCurrent, B.fieldStrength_unitary_conj hU]
  simp only [adOp_apply, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
  noncomm_ring

/-- Integration-by-parts identity `B.tracial (F * (I • adOp X δA)) = B.tracial (ymCurrent X Y * δA)`
for the variational Yang–Mills derivative. -/
theorem tracial_fieldStrength_mul_delta (X Y δA : B.Alg) :
    B.tracial (B.fieldStrength X Y * B.fieldStrength X δA) =
      B.tracial (B.ymCurrent X Y * δA) := by
  let F : B.Alg := B.fieldStrength X Y
  have h1 : B.tracial (F * (Complex.I • (X * δA - δA * X))) =
      Complex.I * (B.tracial (F * X * δA) - B.tracial (X * F * δA)) := by
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_sub, map_sub]
    congr 1
    rw [← mul_assoc, ← mul_assoc, B.tracial_mul_comm (F * δA) X, ← mul_assoc]
  have h2 : B.tracial (B.ymCurrent X Y * δA) =
      (-Complex.I) * (B.tracial (X * F * δA) - B.tracial (F * X * δA)) := by
    simp only [ymCurrent, adOp_apply, smul_mul_assoc, map_smul, smul_eq_mul, sub_mul, map_sub]
    rfl
  change B.tracial (F * (Complex.I • (X * δA - δA * X))) = _
  rw [h1, h2]
  ring

/-- Exact first variation of the Yang–Mills action `B.ymAction X (Y + t • δA)` at `t = 0`. -/
theorem hasDerivAt_ymAction_right {X Y δA : B.Alg}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hδ : IsSelfAdjoint δA) :
    HasDerivAt (fun t : ℝ ↦ B.ymAction X (Y + (t : ℂ) • δA))
      (B.tracial (B.ymCurrent X Y * δA)).re 0 := by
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
  rw [B.tracial_fieldStrength_mul_delta X Y δA] at hd
  convert hd using 1
  ring

/-- `B.ymCurrent X Y = 0` holds if and only if `B.ymAction X (Y + t • δA)` is stationary at `t = 0`
under every self-adjoint variation `δA`. -/
theorem ymCurrent_eq_zero_iff_stationary {X Y : B.Alg}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    B.ymCurrent X Y = 0 ↔
      ∀ δA : B.Alg, IsSelfAdjoint δA →
        HasDerivAt (fun t : ℝ ↦ B.ymAction X (Y + (t : ℂ) • δA)) 0 0 := by
  constructor
  · intro hJ0 δA hδ
    have hd := B.hasDerivAt_ymAction_right hX hY hδ
    simpa [hJ0] using hd
  · intro hstat
    have hJ_sa : IsSelfAdjoint (B.ymCurrent X Y) := B.isSelfAdjoint_ymCurrent hX hY
    have hd1 := B.hasDerivAt_ymAction_right hX hY hJ_sa
    have hd2 := hstat (B.ymCurrent X Y) hJ_sa
    have hre0 : (B.tracial (B.ymCurrent X Y * B.ymCurrent X Y)).re = 0 := hd1.unique hd2
    have hsq : star (B.ymCurrent X Y) * B.ymCurrent X Y =
        B.ymCurrent X Y * B.ymCurrent X Y := by
      rw [hJ_sa.star_eq]
    have him0 : (B.tracial (star (B.ymCurrent X Y) * B.ymCurrent X Y)).im = 0 :=
      (Complex.le_def.mp (B.tracial.map_nonneg (star_mul_self_nonneg _))).2.symm
    rw [← hsq] at hre0
    exact B.tracial_faithful _ (Complex.ext hre0 him0)

end BoundedSystem
