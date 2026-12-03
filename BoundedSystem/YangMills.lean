module

public import BoundedSystem.GeneralRelativity

/-!
This module develops non-abelian algebraic Yang–Mills gauge theory:

- Inhomogeneous unitary gauge transformations `gaugeTransform D U a = U * (D + a) * star U - D` on
  self-adjoint connections `a`, obeying the group action law, preserving self-adjointness,
  recovering `U * a * star U + U * adOp D (star U)` when `U * star U = 1`, and transforming
  covariant derivatives `adOp (D + a)` covariantly.
- Non-abelian field strength `fieldStrength X Y = Complex.I • adOp X Y`, satisfying
  self-adjointness, antisymmetry, vanishing expectation when `X ∈ stateCentralizer ω`, the
  non-abelian decomposition `F(D₁ + a₁, D₂ + a₂) = F(D₁, D₂) + I • (adOp D₁ a₂ - adOp D₂ a₁ +`
  `adOp a₁ a₂)`, gauge covariance, and the algebraic Bianchi identity.
- Yang–Mills action `ymAction ω X Y = (1 / 2) * purity ω (fieldStrength X Y)`, obeying
  non-negativity, symmetry, vanishing on commuting pairs, centralizer unitary and inhomogeneous
  gauge invariance, and invariance along centralizer Heisenberg gauge orbits.
- First variation of `ymAction ω X (Y + t • δa)` equaling `(ω (ymCurrent X Y * δa)).re` for
  `X ∈ stateCentralizer ω`, where `ymCurrent X Y = (-Complex.I) • adOp X (F X Y)` is self-adjoint,
  gauge-covariant, and zero-mean under `ω`, yielding `purity ω (ymCurrent X Y) = 0` if and only if
  `(X, Y)` is stationary under all self-adjoint variations `δa`.
- Realization of non-vanishing field strength with `ymAction ω X Y = 2` on `BoundedSystem`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralYangMillsAlgebra

variable {A : Type*} [CStarAlgebra A]

/-- Inhomogeneous unitary gauge transformation `a ↦ U * (D + a) * star U - D` of a connection `a`
relative to a background Dirac operator `D`. -/
noncomputable def gaugeTransform (D U a : A) : A :=
  U * (D + a) * star U - D

theorem gaugeTransform_eq_inhomogeneous {U : A} (hU : U * star U = 1) (D a : A) :
    gaugeTransform D U a = U * a * star U + U * adOp D (star U) := by
  simp only [gaugeTransform, adOp_apply]
  calc
    U * (D + a) * star U - D = U * a * star U + U * D * star U - (U * star U) * D := by
      rw [hU, one_mul]
      noncomm_ring
    _ = U * a * star U + U * (D * star U - star U * D) := by noncomm_ring

theorem add_gaugeTransform (D U a : A) :
    D + gaugeTransform D U a = U * (D + a) * star U := by
  simp only [gaugeTransform, add_sub_cancel]

theorem gaugeTransform_one (D a : A) : gaugeTransform D 1 a = a := by
  simp [gaugeTransform]

theorem gaugeTransform_mul (D U V a : A) :
    gaugeTransform D (U * V) a = gaugeTransform D U (gaugeTransform D V a) := by
  simp only [gaugeTransform, add_sub_cancel, star_mul, mul_assoc]

theorem isSelfAdjoint_gaugeTransform {D a : A} (hD : IsSelfAdjoint D) (ha : IsSelfAdjoint a)
    (U : A) : IsSelfAdjoint (gaugeTransform D U a) := by
  change star (U * (D + a) * star U - D) = U * (D + a) * star U - D
  rw [star_sub, star_mul, star_mul, star_star, star_add, hD.star_eq, ha.star_eq, mul_assoc]

/-- Covariant derivatives `adOp (D + a)` transform covariantly under `gaugeTransform D U a`. -/
theorem adOp_gaugeTransform {U : A} (hU : star U * U = 1) (D a x : A) :
    adOp (D + gaugeTransform D U a) (U * x * star U) = U * adOp (D + a) x * star U := by
  rw [add_gaugeTransform]
  simp only [adOp_apply, mul_assoc]
  rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
  noncomm_ring

/-- Non-abelian field strength `Complex.I • [X, Y]` of a pair of operators `X, Y`. -/
noncomputable def fieldStrength (X Y : A) : A :=
  Complex.I • adOp X Y

theorem isSelfAdjoint_fieldStrength {X Y : A} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (fieldStrength X Y) := by
  change star (Complex.I • (X * Y - Y * X)) = Complex.I • (X * Y - Y * X)
  rw [star_smul, star_sub, star_mul, star_mul, hX.star_eq, hY.star_eq, Complex.star_def,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

theorem fieldStrength_antisymm (X Y : A) : fieldStrength Y X = -fieldStrength X Y := by
  simp only [fieldStrength, adOp_apply, ← smul_neg, neg_sub]

@[simp]
theorem fieldStrength_self (X : A) : fieldStrength X X = 0 := by
  simp [fieldStrength, adOp_apply]

theorem fieldStrength_eq_zero_iff (X Y : A) : fieldStrength X Y = 0 ↔ Commute X Y := by
  simp only [fieldStrength, smul_eq_zero, Complex.I_ne_zero, false_or, adOp_apply, sub_eq_zero]
  rfl

/-- Non-abelian decomposition of `fieldStrength (D₁ + a₁) (D₂ + a₂)` into background curvature,
linearized curl, and non-abelian commutator self-interaction `adOp a₁ a₂`. -/
theorem fieldStrength_add_eq (D₁ D₂ a₁ a₂ : A) :
    fieldStrength (D₁ + a₁) (D₂ + a₂) =
      fieldStrength D₁ D₂ + Complex.I • (adOp D₁ a₂ - adOp D₂ a₁ + adOp a₁ a₂) := by
  simp only [fieldStrength, adOp_apply, ← smul_add]
  congr 1
  noncomm_ring

/-- Unitary gauge covariance of `fieldStrength`. -/
theorem fieldStrength_unitary_conj {U : A} (hU : star U * U = 1) (X Y : A) :
    fieldStrength (U * X * star U) (U * Y * star U) = U * fieldStrength X Y * star U := by
  simp only [fieldStrength, adOp_apply, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
  noncomm_ring

/-- Gauge covariance of `fieldStrength` under inhomogeneous connection transformations. -/
theorem fieldStrength_gaugeTransform {U : A} (hU : star U * U = 1) (D₁ D₂ a₁ a₂ : A) :
    fieldStrength (D₁ + gaugeTransform D₁ U a₁) (D₂ + gaugeTransform D₂ U a₂) =
      U * fieldStrength (D₁ + a₁) (D₂ + a₂) * star U := by
  rw [add_gaugeTransform, add_gaugeTransform, fieldStrength_unitary_conj hU]

/-- Algebraic Bianchi identity `adOp X (F Y Z) + adOp Y (F Z X) + adOp Z (F X Y) = 0`. -/
theorem bianchi_identity (X Y Z : A) :
    adOp X (fieldStrength Y Z) + adOp Y (fieldStrength Z X) + adOp Z (fieldStrength X Y) = 0 := by
  simp only [fieldStrength, map_smul, adOp_apply, ← smul_add]
  have hjac :
      X * (Y * Z - Z * Y) - (Y * Z - Z * Y) * X +
        (Y * (Z * X - X * Z) - (Z * X - X * Z) * Y) +
        (Z * (X * Y - Y * X) - (X * Y - Y * X) * Z) = 0 := by
    noncomm_ring
  rw [hjac, smul_zero]

/-- Covariant Yang–Mills current `(-Complex.I) • adOp X (fieldStrength X Y)` entering the
Euler–Lagrange equation `D_X F(X, Y) = 0`. -/
noncomputable def ymCurrent (X Y : A) : A :=
  (-Complex.I) • adOp X (fieldStrength X Y)

theorem isSelfAdjoint_ymCurrent {X Y : A} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (ymCurrent X Y) := by
  have hF : IsSelfAdjoint (fieldStrength X Y) := isSelfAdjoint_fieldStrength hX hY
  change star ((-Complex.I) • (X * fieldStrength X Y - fieldStrength X Y * X)) =
    (-Complex.I) • (X * fieldStrength X Y - fieldStrength X Y * X)
  rw [star_smul, star_sub, star_mul, star_mul, hX.star_eq, hF.star_eq, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, neg_smul, ← smul_neg, neg_sub]

/-- Unitary gauge covariance of the Yang–Mills current `ymCurrent`. -/
theorem ymCurrent_unitary_conj {U : A} (hU : star U * U = 1) (X Y : A) :
    ymCurrent (U * X * star U) (U * Y * star U) = U * ymCurrent X Y * star U := by
  rw [ymCurrent, ymCurrent, fieldStrength_unitary_conj hU]
  simp only [adOp_apply, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
  noncomm_ring

end GeneralYangMillsAlgebra

section StateCovariantYangMills

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- State expectation of `fieldStrength X Y` vanishes whenever `X ∈ stateCentralizer ω`. -/
theorem posMap_fieldStrength {ω : A →ₚ[ℂ] ℂ} {X : A} (hX_cent : X ∈ stateCentralizer ω) (Y : A) :
    ω (fieldStrength X Y) = 0 := by
  simp only [fieldStrength, adOp_apply, map_smul, map_sub, hX_cent Y, sub_self, smul_zero]

/-- State-covariant Yang–Mills action `(1 / 2) * purity ω (fieldStrength X Y)`. -/
noncomputable def ymAction (ω : A →ₚ[ℂ] ℂ) (X Y : A) : ℝ :=
  (1 / 2 : ℝ) * purity ω (fieldStrength X Y)

theorem ymAction_nonneg (ω : A →ₚ[ℂ] ℂ) (X Y : A) : 0 ≤ ymAction ω X Y :=
  mul_nonneg (by norm_num) (purity_nonneg ω _)

omit [StarOrderedRing A] in
theorem ymAction_symm (ω : A →ₚ[ℂ] ℂ) (X Y : A) : ymAction ω Y X = ymAction ω X Y := by
  rw [ymAction, ymAction, fieldStrength_antisymm, purity, purity, star_neg, neg_mul_neg]

omit [StarOrderedRing A] in
theorem ymAction_eq_zero_of_commute (ω : A →ₚ[ℂ] ℂ) {X Y : A} (h : Commute X Y) :
    ymAction ω X Y = 0 := by
  rw [ymAction, (fieldStrength_eq_zero_iff X Y).mpr h, purity, star_zero, zero_mul, map_zero,
    Complex.zero_re, mul_zero]

/-- Centralizer unitary gauge invariance of `ymAction ω`. -/
theorem ymAction_unitary_conj {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (X Y : A) :
    ymAction ω (U * X * star U) (U * Y * star U) = ymAction ω X Y := by
  simp only [ymAction, fieldStrength_unitary_conj hU, purity_unitary_conj hU_cent hU]

/-- Centralizer gauge invariance of `ymAction ω` under inhomogeneous connection transformations. -/
theorem ymAction_gaugeTransform {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (D₁ D₂ a₁ a₂ : A) :
    ymAction ω (D₁ + gaugeTransform D₁ U a₁) (D₂ + gaugeTransform D₂ U a₂) =
      ymAction ω (D₁ + a₁) (D₂ + a₂) := by
  simp only [ymAction, fieldStrength_gaugeTransform hU, purity_unitary_conj hU_cent hU]

/-- Gauge-orbit invariance of `ymAction ω` along any centralizer Heisenberg evolution. -/
theorem ymAction_heisenbergEvol {ω : A →ₚ[ℂ] ℂ} {H : A} (hH_cent : H ∈ stateCentralizer ω)
    (hH : IsSelfAdjoint H) (t : ℝ) (X Y : A) :
    ymAction ω (heisenbergEvol H hH t X) (heisenbergEvol H hH t Y) = ymAction ω X Y := by
  have hU_cent : unitaryEvol H t ∈ stateCentralizer ω := unitaryEvol_mem_stateCentralizer hH_cent t
  have hU : star (unitaryEvol H t) * unitaryEvol H t = 1 := star_unitaryEvol_mul_self hH t
  have h1 : heisenbergEvol H hH t X = unitaryEvol H t * X * star (unitaryEvol H t) := by
    rw [heisenbergEvol_apply, star_unitaryEvol hH]
  have h2 : heisenbergEvol H hH t Y = unitaryEvol H t * Y * star (unitaryEvol H t) := by
    rw [heisenbergEvol_apply, star_unitaryEvol hH]
  rw [h1, h2, ymAction_unitary_conj hU_cent hU]

/-- Infinitesimal gauge-orbit stationarity of `ymAction ω` along any centralizer Heisenberg
evolution. -/
theorem hasDerivAt_ymAction_heisenbergEvol {ω : A →ₚ[ℂ] ℂ} {H : A}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (X Y : A) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ymAction ω (heisenbergEvol H hH s X) (heisenbergEvol H hH s Y)) 0 t := by
  have hconst :
      (fun s : ℝ ↦ ymAction ω (heisenbergEvol H hH s X) (heisenbergEvol H hH s Y)) =
        fun _ ↦ ymAction ω X Y := by
    funext s
    exact ymAction_heisenbergEvol hH_cent hH s X Y
  rw [hconst]
  exact hasDerivAt_const t (ymAction ω X Y)

/-- State expectation of `ymCurrent X Y` vanishes whenever `X ∈ stateCentralizer ω`. -/
theorem posMap_ymCurrent {ω : A →ₚ[ℂ] ℂ} {X : A} (hX_cent : X ∈ stateCentralizer ω) (Y : A) :
    ω (ymCurrent X Y) = 0 := by
  simp only [ymCurrent, adOp_apply, map_smul, map_sub, hX_cent (fieldStrength X Y), sub_self,
    smul_zero]

/-- Integration-by-parts identity `ω (F * (I • adOp X δa)) = ω (ymCurrent X Y * δa)` for any
`X ∈ stateCentralizer ω`. -/
theorem posMap_fieldStrength_mul_delta {ω : A →ₚ[ℂ] ℂ} {X : A} (hX_cent : X ∈ stateCentralizer ω)
    (Y δa : A) :
    ω (fieldStrength X Y * fieldStrength X δa) = ω (ymCurrent X Y * δa) := by
  let F : A := fieldStrength X Y
  have h1 : ω (F * (Complex.I • (X * δa - δa * X))) =
      Complex.I * (ω (F * X * δa) - ω (X * F * δa)) := by
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_sub, map_sub]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ← hX_cent (F * δa), ← mul_assoc]
  have h2 : ω (ymCurrent X Y * δa) = (-Complex.I) * (ω (X * F * δa) - ω (F * X * δa)) := by
    simp only [ymCurrent, adOp_apply, smul_mul_assoc, map_smul, smul_eq_mul, sub_mul, map_sub]
    rfl
  change ω (F * (Complex.I • (X * δa - δa * X))) = _
  rw [h1, h2]
  ring

/-- First variation of the Yang–Mills action `ymAction ω X (Y + t • δa)` at `t = 0` for
`X ∈ stateCentralizer ω`. -/
theorem hasDerivAt_ymAction_right {ω : A →ₚ[ℂ] ℂ} {X Y δa : A} (hX_cent : X ∈ stateCentralizer ω)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hδ : IsSelfAdjoint δa) :
    HasDerivAt (fun t : ℝ ↦ ymAction ω X (Y + (t : ℂ) • δa)) (ω (ymCurrent X Y * δa)).re 0 := by
  have hF_lin : ∀ t : ℝ,
      fieldStrength X (Y + (t : ℂ) • δa) = fieldStrength X Y + (t : ℂ) • fieldStrength X δa := by
    intro t
    simp only [fieldStrength, map_add, map_smul, smul_add, smul_comm Complex.I (t : ℂ)]
  have hfun : (fun t : ℝ ↦ ymAction ω X (Y + (t : ℂ) • δa)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * purity ω (fieldStrength X Y + (t : ℂ) • fieldStrength X δa) := by
    funext t
    simp only [ymAction, hF_lin]
  rw [hfun]
  have hd := (hasDerivAt_purity_perturb ω (isSelfAdjoint_fieldStrength hX hY)
    (isSelfAdjoint_fieldStrength hX hδ)).const_mul (1 / 2 : ℝ)
  rw [posMap_fieldStrength_mul_delta hX_cent Y δa] at hd
  convert hd using 1
  ring

/-- Vanishing of `ymCurrent X Y` implies stationarity of `ymAction ω X (Y + t • δa)` under every
self-adjoint variation `δa`. -/
theorem ymAction_stationary_of_ymCurrent_eq_zero {ω : A →ₚ[ℂ] ℂ} {X Y : A}
    (hX_cent : X ∈ stateCentralizer ω) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hJ0 : ymCurrent X Y = 0) :
    ∀ δa : A, IsSelfAdjoint δa → HasDerivAt (fun t : ℝ ↦ ymAction ω X (Y + (t : ℂ) • δa)) 0 0 := by
  intro δa hδ
  have hd := hasDerivAt_ymAction_right hX_cent hX hY hδ
  simpa [hJ0] using hd

/-- For `X ∈ stateCentralizer ω`, `purity ω (ymCurrent X Y) = 0` holds if and only if
`ymAction ω X (Y + t • δa)` is stationary at `t = 0` under every self-adjoint variation `δa`. -/
theorem purity_ymCurrent_eq_zero_iff_stationary {ω : A →ₚ[ℂ] ℂ} {X Y : A}
    (hX_cent : X ∈ stateCentralizer ω) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    purity ω (ymCurrent X Y) = 0 ↔
      ∀ δa : A, IsSelfAdjoint δa →
        HasDerivAt (fun t : ℝ ↦ ymAction ω X (Y + (t : ℂ) • δa)) 0 0 := by
  have hJ_sa : IsSelfAdjoint (ymCurrent X Y) := isSelfAdjoint_ymCurrent hX hY
  constructor
  · intro hpur0 δa hδ
    have hcs := gns_cauchy_schwarz ω (ymCurrent X Y) δa
    rw [hJ_sa.star_eq] at hcs
    have hpur_eq : (ω (ymCurrent X Y * ymCurrent X Y)).re = purity ω (ymCurrent X Y) := by
      unfold purity
      rw [hJ_sa.star_eq]
    rw [hpur_eq, hpur0, zero_mul] at hcs
    have hnorm0 : ‖ω (ymCurrent X Y * δa)‖ = 0 := by
      nlinarith [sq_nonneg ‖ω (ymCurrent X Y * δa)‖, norm_nonneg (ω (ymCurrent X Y * δa))]
    have hvac0 : ω (ymCurrent X Y * δa) = 0 := norm_eq_zero.mp hnorm0
    have hd := hasDerivAt_ymAction_right hX_cent hX hY hδ
    rwa [hvac0, Complex.zero_re] at hd
  · intro hstat
    have hd1 := hasDerivAt_ymAction_right hX_cent hX hY hJ_sa
    have hd2 := hstat (ymCurrent X Y) hJ_sa
    have hre0 : (ω (ymCurrent X Y * ymCurrent X Y)).re = 0 := hd1.unique hd2
    unfold purity
    rwa [hJ_sa.star_eq]

omit [StarOrderedRing A] in
/-- Whenever `fieldStrength X Y = 2 • Z` for a self-adjoint involution `Z * Z = 1`, the Yang–Mills
action equals `2` in every normalized state `ω`. -/
theorem ymAction_eq_two_of_fieldStrength_eq_two_smul {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {X Y Z : A}
    (hZ_sa : IsSelfAdjoint Z) (hZ : Z * Z = 1) (hF : fieldStrength X Y = (2 : ℂ) • Z) :
    ymAction ω X Y = 2 := by
  rw [ymAction, hF, purity, star_smul, smul_mul_smul_comm, hZ_sa.star_eq, hZ, map_smul, h1,
    smul_eq_mul, mul_one]
  have h2 : (star (2 : ℂ) * (2 : ℂ)).re = 4 := by norm_num
  rw [h2]
  norm_num

end StateCovariantYangMills

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- The Pauli pair `(B.pauliX s₁ s₂, B.pauliY s₁ s₂)` has field strength `(2 : ℂ) • B.pauliZ s₁ s₂`.
-/
theorem fieldStrength_pauliX_pauliY {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) :
    fieldStrength (B.pauliX s₁ s₂) (B.pauliY s₁ s₂) = (2 : ℂ) • B.pauliZ s₁ s₂ := by
  rw [fieldStrength, adOp_apply, pauliX_comm_pauliY hs, smul_smul]
  congr 1
  calc
    Complex.I * ((-2 : ℂ) * Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
    _ = 2 := by rw [Complex.I_mul_I]; ring

/-- The Pauli pair `(B.pauliX s₁ s₂, B.pauliY s₁ s₂)` carries non-zero field strength. -/
theorem fieldStrength_pauliX_pauliY_ne_zero {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) :
    fieldStrength (B.pauliX s₁ s₂) (B.pauliY s₁ s₂) ≠ 0 := by
  rw [B.fieldStrength_pauliX_pauliY hs]
  intro h0
  have hz : B.pauliZ s₁ s₂ = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have h1 : B.pauliZ s₁ s₂ * B.pauliZ s₁ s₂ = 0 := by rw [hz, zero_mul]
  rw [pauliZ_mul_self hs] at h1
  exact one_ne_zero h1

/-- Yang–Mills action on `(B.pauliX s₁ s₂, B.pauliY s₁ s₂)` equals `2` in `splittingVacuum hs`. -/
theorem ymAction_pauliX_pauliY {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) :
    ymAction (splittingVacuum hs) (B.pauliX s₁ s₂) (B.pauliY s₁ s₂) = 2 :=
  ymAction_eq_two_of_fieldStrength_eq_two_smul (splittingVacuum_one hs)
    (isSelfAdjoint_pauliZ s₁ s₂) (pauliZ_mul_self hs) (B.fieldStrength_pauliX_pauliY hs)

/-- `splittingVacuum hs` carries strictly positive Yang–Mills action on the Pauli pair. -/
theorem ymAction_pauliX_pauliY_pos {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) :
    0 < ymAction (splittingVacuum hs) (B.pauliX s₁ s₂) (B.pauliY s₁ s₂) := by
  rw [B.ymAction_pauliX_pauliY hs]
  norm_num

/-- Every `BoundedSystem` contains self-adjoint operators `X, Y` with non-zero non-abelian field
strength whose Yang–Mills action equals `2` in every normalized state `ω : B.Alg →ₚ[ℂ] ℂ`. -/
theorem exists_nonzero_fieldStrength :
    ∃ X Y : B.Alg, IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ fieldStrength X Y ≠ 0 ∧
      ∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 → ymAction ω X Y = 2 := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  exact ⟨B.pauliX s₁ s₂, B.pauliY s₁ s₂, isSelfAdjoint_pauliX s₁ s₂, isSelfAdjoint_pauliY s₁ s₂,
    B.fieldStrength_pauliX_pauliY_ne_zero hs, fun ω h1 ↦
      ymAction_eq_two_of_fieldStrength_eq_two_smul h1 (isSelfAdjoint_pauliZ s₁ s₂)
        (pauliZ_mul_self hs) (B.fieldStrength_pauliX_pauliY hs)⟩

end BoundedSystem
