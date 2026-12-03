module

public import BoundedSystem.GeneralRelativity

/-!
This module develops non-abelian algebraic Yang–Mills gauge theory for any `BoundedSystem`:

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

variable {B : BoundedSystem.{u}}

/-- Inhomogeneous unitary gauge transformation `a ↦ U * (D + a) * star U - D` of a connection `a`
relative to a background Dirac operator `D`. -/
noncomputable def gaugeTransform (D U a : B.Alg) : B.Alg :=
  U * (D + a) * star U - D

theorem gaugeTransform_eq_inhomogeneous {U : B.Alg} (hU : U * star U = 1) (D a : B.Alg) :
    gaugeTransform D U a = U * a * star U + U * adOp D (star U) := by
  simp only [gaugeTransform, adOp_apply]
  calc
    U * (D + a) * star U - D = U * a * star U + U * D * star U - (U * star U) * D := by
      rw [hU, one_mul]
      noncomm_ring
    _ = U * a * star U + U * (D * star U - star U * D) := by noncomm_ring

theorem add_gaugeTransform (D U a : B.Alg) :
    D + gaugeTransform D U a = U * (D + a) * star U := by
  simp only [gaugeTransform, add_sub_cancel]

theorem gaugeTransform_one (D a : B.Alg) : gaugeTransform D 1 a = a := by
  simp [gaugeTransform]

theorem gaugeTransform_mul (D U V a : B.Alg) :
    gaugeTransform D (U * V) a = gaugeTransform D U (gaugeTransform D V a) := by
  simp only [gaugeTransform, add_sub_cancel, star_mul, mul_assoc]

theorem isSelfAdjoint_gaugeTransform {D a : B.Alg} (hD : IsSelfAdjoint D) (ha : IsSelfAdjoint a)
    (U : B.Alg) : IsSelfAdjoint (gaugeTransform D U a) := by
  change star (U * (D + a) * star U - D) = U * (D + a) * star U - D
  rw [star_sub, star_mul, star_mul, star_star, star_add, hD.star_eq, ha.star_eq, mul_assoc]

/-- Covariant derivatives `adOp (D + a)` transform covariantly under `gaugeTransform D U a`. -/
theorem adOp_gaugeTransform {U : B.Alg} (hU : star U * U = 1) (D a x : B.Alg) :
    adOp (D + gaugeTransform D U a) (U * x * star U) = U * adOp (D + a) x * star U := by
  rw [add_gaugeTransform]
  simp only [adOp_apply, mul_assoc]
  rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
  noncomm_ring

/-- Non-abelian field strength `Complex.I • [X, Y]` of a pair of operators `X, Y`. -/
noncomputable def fieldStrength (X Y : B.Alg) : B.Alg :=
  Complex.I • adOp X Y

theorem isSelfAdjoint_fieldStrength {X Y : B.Alg} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (fieldStrength X Y) := by
  change star (Complex.I • (X * Y - Y * X)) = Complex.I • (X * Y - Y * X)
  rw [star_smul, star_sub, star_mul, star_mul, hX.star_eq, hY.star_eq, Complex.star_def,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

theorem fieldStrength_antisymm (X Y : B.Alg) : fieldStrength Y X = -fieldStrength X Y := by
  simp only [fieldStrength, adOp_apply, ← smul_neg, neg_sub]

@[simp]
theorem fieldStrength_self (X : B.Alg) : fieldStrength X X = 0 := by
  simp [fieldStrength, adOp_apply]

theorem fieldStrength_eq_zero_iff (X Y : B.Alg) : fieldStrength X Y = 0 ↔ Commute X Y := by
  simp only [fieldStrength, smul_eq_zero, Complex.I_ne_zero, false_or, adOp_apply, sub_eq_zero]
  rfl

/-- Non-abelian decomposition of `fieldStrength (D₁ + a₁) (D₂ + a₂)` into background curvature,
linearized curl, and non-abelian commutator self-interaction `adOp a₁ a₂`. -/
theorem fieldStrength_add_eq (D₁ D₂ a₁ a₂ : B.Alg) :
    fieldStrength (D₁ + a₁) (D₂ + a₂) =
      fieldStrength D₁ D₂ + Complex.I • (adOp D₁ a₂ - adOp D₂ a₁ + adOp a₁ a₂) := by
  simp only [fieldStrength, adOp_apply, ← smul_add]
  congr 1
  noncomm_ring

/-- Unitary gauge covariance of `fieldStrength`. -/
theorem fieldStrength_unitary_conj {U : B.Alg} (hU : star U * U = 1) (X Y : B.Alg) :
    fieldStrength (U * X * star U) (U * Y * star U) = U * fieldStrength X Y * star U := by
  simp only [fieldStrength, adOp_apply, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
  noncomm_ring

/-- Gauge covariance of `fieldStrength` under inhomogeneous connection transformations. -/
theorem fieldStrength_gaugeTransform {U : B.Alg} (hU : star U * U = 1) (D₁ D₂ a₁ a₂ : B.Alg) :
    fieldStrength (D₁ + gaugeTransform D₁ U a₁) (D₂ + gaugeTransform D₂ U a₂) =
      U * fieldStrength (D₁ + a₁) (D₂ + a₂) * star U := by
  rw [add_gaugeTransform, add_gaugeTransform, fieldStrength_unitary_conj hU]

/-- Algebraic Bianchi identity `adOp X (F Y Z) + adOp Y (F Z X) + adOp Z (F X Y) = 0`. -/
theorem bianchi_identity (X Y Z : B.Alg) :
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
noncomputable def ymCurrent (X Y : B.Alg) : B.Alg :=
  (-Complex.I) • adOp X (fieldStrength X Y)

theorem isSelfAdjoint_ymCurrent {X Y : B.Alg} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (ymCurrent X Y) := by
  have hF : IsSelfAdjoint (fieldStrength X Y) := isSelfAdjoint_fieldStrength hX hY
  change star ((-Complex.I) • (X * fieldStrength X Y - fieldStrength X Y * X)) =
    (-Complex.I) • (X * fieldStrength X Y - fieldStrength X Y * X)
  rw [star_smul, star_sub, star_mul, star_mul, hX.star_eq, hF.star_eq, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, neg_smul, ← smul_neg, neg_sub]

/-- Unitary gauge covariance of the Yang–Mills current `ymCurrent`. -/
theorem ymCurrent_unitary_conj {U : B.Alg} (hU : star U * U = 1) (X Y : B.Alg) :
    ymCurrent (U * X * star U) (U * Y * star U) = U * ymCurrent X Y * star U := by
  rw [ymCurrent, ymCurrent, fieldStrength_unitary_conj hU]
  simp only [adOp_apply, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
  noncomm_ring

/-- Self-adjoint Pauli operators with `X * Y = (-i) • Z` carry field strength `(2 : ℂ) • Z`. -/
theorem fieldStrength_pauli {X Y Z : B.Alg} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hZ : IsSelfAdjoint Z) (hXY : X * Y = (-Complex.I) • Z) :
    fieldStrength X Y = (2 : ℂ) • Z := by
  rw [fieldStrength, adOp_apply, pauli_comm_of_mul hX hY hZ hXY, smul_smul]
  congr 1
  calc
    Complex.I * ((-2 : ℂ) * Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
    _ = 2 := by rw [Complex.I_mul_I]; ring

end GeneralYangMillsAlgebra

section StateCovariantYangMills

variable {B : BoundedSystem.{u}}

/-- State expectation of `fieldStrength X Y` vanishes whenever `X ∈ stateCentralizer ω`. -/
theorem posMap_fieldStrength {ω : B.Alg →ₚ[ℂ] ℂ} {X : B.Alg} (hX_cent :
    X ∈ stateCentralizer ω) (Y : B.Alg) :
    ω (fieldStrength X Y) = 0 := by
  simp only [fieldStrength, adOp_apply, map_smul, map_sub, hX_cent Y, sub_self, smul_zero]

/-- State-covariant Yang–Mills action `(1 / 2) * purity ω (fieldStrength X Y)`. -/
noncomputable def ymAction (ω : B.Alg →ₚ[ℂ] ℂ) (X Y : B.Alg) : ℝ :=
  (1 / 2 : ℝ) * purity ω (fieldStrength X Y)

theorem ymAction_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (X Y : B.Alg) : 0 ≤ ymAction ω X Y :=
  mul_nonneg (by norm_num) (purity_nonneg ω _)

theorem ymAction_symm (ω : B.Alg →ₚ[ℂ] ℂ) (X Y : B.Alg) : ymAction ω Y X = ymAction ω X Y := by
  rw [ymAction, ymAction, fieldStrength_antisymm, purity, purity, star_neg, neg_mul_neg]

theorem ymAction_eq_zero_of_commute (ω : B.Alg →ₚ[ℂ] ℂ) {X Y : B.Alg} (h : Commute X Y) :
    ymAction ω X Y = 0 := by
  rw [ymAction, (fieldStrength_eq_zero_iff X Y).mpr h, purity, star_zero, zero_mul, map_zero,
    Complex.zero_re, mul_zero]

/-- Centralizer unitary gauge invariance of `ymAction ω`. -/
theorem ymAction_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (X Y : B.Alg) :
    ymAction ω (U * X * star U) (U * Y * star U) = ymAction ω X Y := by
  simp only [ymAction, fieldStrength_unitary_conj hU, purity_unitary_conj hU_cent hU]

/-- Centralizer gauge invariance of `ymAction ω` under inhomogeneous connection transformations. -/
theorem ymAction_gaugeTransform {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (D₁ D₂ a₁ a₂ : B.Alg) :
    ymAction ω (D₁ + gaugeTransform D₁ U a₁) (D₂ + gaugeTransform D₂ U a₂) =
      ymAction ω (D₁ + a₁) (D₂ + a₂) := by
  simp only [ymAction, fieldStrength_gaugeTransform hU, purity_unitary_conj hU_cent hU]

/-- Gauge-orbit invariance of `ymAction ω` along any centralizer Heisenberg evolution. -/
theorem ymAction_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg} (hH_cent : H ∈ stateCentralizer ω)
    (hH : IsSelfAdjoint H) (t : ℝ) (X Y : B.Alg) :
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
theorem hasDerivAt_ymAction_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (X Y : B.Alg) (t : ℝ) :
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
theorem posMap_ymCurrent {ω : B.Alg →ₚ[ℂ] ℂ} {X : B.Alg} (hX_cent : X ∈ stateCentralizer ω) (Y :
    B.Alg) :
    ω (ymCurrent X Y) = 0 := by
  simp only [ymCurrent, adOp_apply, map_smul, map_sub, hX_cent (fieldStrength X Y), sub_self,
    smul_zero]

/-- Integration-by-parts identity `ω (F * (I • adOp X δa)) = ω (ymCurrent X Y * δa)` for any
`X ∈ stateCentralizer ω`. -/
theorem posMap_fieldStrength_mul_delta {ω : B.Alg →ₚ[ℂ] ℂ} {X : B.Alg} (hX_cent :
    X ∈ stateCentralizer ω)
    (Y δa : B.Alg) :
    ω (fieldStrength X Y * fieldStrength X δa) = ω (ymCurrent X Y * δa) := by
  let F : B.Alg := fieldStrength X Y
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
theorem hasDerivAt_ymAction_right {ω : B.Alg →ₚ[ℂ] ℂ} {X Y δa : B.Alg} (hX_cent :
    X ∈ stateCentralizer ω)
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
theorem ymAction_stationary_of_ymCurrent_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {X Y : B.Alg}
    (hX_cent : X ∈ stateCentralizer ω) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hJ0 : ymCurrent X Y = 0) :
    ∀ δa : B.Alg, IsSelfAdjoint δa → HasDerivAt (fun t : ℝ ↦ ymAction ω X (Y + (t :
      ℂ) • δa)) 0 0 := by
  intro δa hδ
  have hd := hasDerivAt_ymAction_right hX_cent hX hY hδ
  simpa [hJ0] using hd

/-- For `X ∈ stateCentralizer ω`, `purity ω (ymCurrent X Y) = 0` holds if and only if
`ymAction ω X (Y + t • δa)` is stationary at `t = 0` under every self-adjoint variation `δa`. -/
theorem purity_ymCurrent_eq_zero_iff_stationary {ω : B.Alg →ₚ[ℂ] ℂ} {X Y : B.Alg}
    (hX_cent : X ∈ stateCentralizer ω) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    purity ω (ymCurrent X Y) = 0 ↔
      ∀ δa : B.Alg, IsSelfAdjoint δa →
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

/-- Whenever `fieldStrength X Y = 2 • Z` for a self-adjoint involution `Z * Z = 1`, the Yang–Mills
action equals `2` in every normalized state `ω`. -/
theorem ymAction_eq_two_of_fieldStrength_eq_two_smul {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {X Y Z :
    B.Alg}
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

/-- Every `BoundedSystem` contains self-adjoint operators `X, Y` with non-zero non-abelian field
strength whose Yang–Mills action equals `2` in every normalized state `ω : B.Alg →ₚ[ℂ] ℂ`. -/
theorem exists_nonzero_fieldStrength :
    ∃ X Y : B.Alg, IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ fieldStrength X Y ≠ 0 ∧
      ∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 → ymAction ω X Y = 2 := by
  rcases B.exists_pauli_triple with
    ⟨_, _, _, X, Y, Z, _, _, _, _, _, _, hX, hY, hZ, _, _, hZsq, hXY, _⟩
  have hF : fieldStrength X Y = (2 : ℂ) • Z := fieldStrength_pauli hX hY hZ hXY
  have hF_ne : fieldStrength X Y ≠ 0 := by
    rw [hF]
    intro h0
    have hz : Z = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have h1 : Z * Z = 0 := by rw [hz, zero_mul]
    rw [hZsq] at h1
    exact one_ne_zero h1
  exact ⟨X, Y, hX, hY, hF_ne, fun ω h1 ↦
    ymAction_eq_two_of_fieldStrength_eq_two_smul h1 hZ hZsq hF⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, non-commuting self-adjoint background
operators `D₁, D₂`, and nontrivial centralizer two-sided unitaries `U, V ≠ 1` exhibiting a
non-vanishing self-adjoint inhomogeneous pure-gauge shift
`gaugeTransform D₁ U 0 = U * adOp D₁ (star U) ≠ 0`, the gauge-group composition law, covariant
transformation of `adOp`, `fieldStrength`, and `ymCurrent`, inhomogeneous gauge invariance of
`ymAction ω` (at value `2`), and invariance with zero time derivative along the nontrivial
Heisenberg gauge orbit generated by `U`. -/
theorem exists_yang_mills_gauge_covariance :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (D₁ D₂ U V : B.Alg) (hU_sa : IsSelfAdjoint U),
      ω 1 = 1 ∧
      IsSelfAdjoint D₁ ∧ IsSelfAdjoint D₂ ∧
      U ∈ stateCentralizer ω ∧ star U * U = 1 ∧ U * star U = 1 ∧ U ≠ 1 ∧
      V ∈ stateCentralizer ω ∧ star V * V = 1 ∧ V * star V = 1 ∧ V ≠ 1 ∧
      gaugeTransform D₁ U 0 ≠ 0 ∧
      IsSelfAdjoint (gaugeTransform D₁ U 0) ∧
      gaugeTransform D₁ U 0 = U * adOp D₁ (star U) ∧
      gaugeTransform D₁ (U * V) 0 = gaugeTransform D₁ U (gaugeTransform D₁ V 0) ∧
      adOp (D₁ + gaugeTransform D₁ U 0) (U * D₂ * star U) = U * adOp (D₁ + 0) D₂ * star U ∧
      fieldStrength (D₁ + gaugeTransform D₁ U 0) (D₂ + gaugeTransform D₂ U 0) =
        U * fieldStrength (D₁ + 0) (D₂ + 0) * star U ∧
      ymCurrent (U * D₁ * star U) (U * D₂ * star U) = U * ymCurrent D₁ D₂ * star U ∧
      ymAction ω (D₁ + gaugeTransform D₁ U 0) (D₂ + gaugeTransform D₂ U 0) = 2 ∧
      innerDeriv U D₁ ≠ 0 ∧
      ∀ t : ℝ,
        ymAction ω (heisenbergEvol U hU_sa t D₁) (heisenbergEvol U hU_sa t D₂) = 2 ∧
        HasDerivAt
          (fun s : ℝ ↦ ymAction ω (heisenbergEvol U hU_sa s D₁) (heisenbergEvol U hU_sa s D₂))
          0 t := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, _, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, _, _, _, _, _, _, _, _, _, hωY, hωZ⟩
  have hU1 : star Z * Z = 1 := by rw [hZ_sa.star_eq, hZsq]
  have hU2 : Z * star Z = 1 := by rw [hZ_sa.star_eq, hZsq]
  have hU_ne : Z ≠ 1 := by
    intro h1
    have h := congrArg ω h1
    rw [hωZ, hω1] at h
    exact zero_ne_one h
  have hV1 : star Y * Y = 1 := by rw [hY_sa.star_eq, hYsq]
  have hV2 : Y * star Y = 1 := by rw [hY_sa.star_eq, hYsq]
  have hV_ne : Y ≠ 1 := by
    intro h1
    have h := congrArg ω h1
    rw [hωY, hω1] at h
    exact zero_ne_one h
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hZY : Z * Y = Complex.I • X := by
    calc
      Z * Y = (Complex.I • (X * Y)) * Y := by
        rw [hXY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      _ = Complex.I • (X * (Y * Y)) := by rw [smul_mul_assoc, mul_assoc]
      _ = Complex.I • X := by rw [hYsq, mul_one]
  have hZXZ : Z * X * Z = -X := by
    calc
      Z * X * Z = Z * (Complex.I • Y) := by rw [mul_assoc, hXZ]
      _ = Complex.I • (Z * Y) := by rw [mul_smul_comm]
      _ = Complex.I • (Complex.I • X) := by rw [hZY]
      _ = -X := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hgauge_eq : gaugeTransform X Z 0 = (-2 : ℂ) • X := by
    simp only [gaugeTransform, add_zero, hZ_sa.star_eq, hZXZ]
    rw [neg_smul, two_smul]
    abel
  have hgauge_ne : gaugeTransform X Z 0 ≠ 0 := by
    rw [hgauge_eq]
    intro h0
    have hX0 : X = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have h1 : X * X = 0 := by rw [hX0, zero_mul]
    rw [hXsq] at h1
    exact one_ne_zero h1
  have hgauge_sa : IsSelfAdjoint (gaugeTransform X Z 0) :=
    isSelfAdjoint_gaugeTransform hX_sa (star_zero B.Alg) Z
  have hgauge_inhom : gaugeTransform X Z 0 = Z * adOp X (star Z) := by
    rw [gaugeTransform_eq_inhomogeneous hU2 X 0, mul_zero, zero_mul, zero_add]
  have hF : fieldStrength X Y = (2 : ℂ) • Z := fieldStrength_pauli hX_sa hY_sa hZ_sa hXY
  have hact : ymAction ω X Y = 2 := ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hZ_sa hZsq hF
  have hact_gt : ymAction ω (X + gaugeTransform X Z 0) (Y + gaugeTransform Y Z 0) = 2 := by
    rw [ymAction_gaugeTransform hZ_cent hU1 X Y 0 0, add_zero, add_zero, hact]
  have hY_ne : Y ≠ 0 := by
    intro h0
    have h1 : Y * Y = 0 := by rw [h0, zero_mul]
    rw [hYsq] at h1
    exact one_ne_zero h1
  have hd_ZX : innerDeriv Z X ≠ 0 := by
    intro h0
    have hcomm : Z * X - X * Z = ((-2 : ℂ) * Complex.I) • Y := by
      rw [hZX, hXZ, ← sub_smul]
      congr 1
      ring
    rw [innerDeriv_apply, hcomm, smul_smul] at h0
    have hc : Complex.I * ((-2 : ℂ) * Complex.I) = 2 := by
      calc
        Complex.I * ((-2 : ℂ) * Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; ring
    rw [hc] at h0
    exact hY_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  exact ⟨ω, X, Y, Z, Y, hZ_sa, hω1, hX_sa, hY_sa, hZ_cent, hU1, hU2, hU_ne,
    hY_cent, hV1, hV2, hV_ne, hgauge_ne, hgauge_sa, hgauge_inhom,
    gaugeTransform_mul X Z Y 0,
    adOp_gaugeTransform hU1 X 0 Y,
    fieldStrength_gaugeTransform hU1 X Y 0 0,
    ymCurrent_unitary_conj hU1 X Y,
    hact_gt, hd_ZX,
    fun t ↦ ⟨by rw [ymAction_heisenbergEvol hZ_cent hZ_sa t X Y, hact],
      hasDerivAt_ymAction_heisenbergEvol hZ_cent hZ_sa X Y t⟩⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a centralizer self-adjoint operator `X`,
self-adjoint partners `Y, Z`, and a nontrivial commuting projection `P` witnessing non-vanishing
zero-mean field strength (`ymAction ω X Y = 2`) and nontrivial cancellation in the algebraic Bianchi
identity (`adOp X (fieldStrength (X + Y) (Y + Z)) ≠ 0`), alongside a non-vanishing zero-mean
self-adjoint Yang–Mills current (`purity ω (ymCurrent X Y) = 16`) with nonzero first variation `4`
along `Y` and vanishing variation along `Z`, and a nontrivial stationary Yang–Mills solution
`(X, P)` with `ymCurrent X P = 0` whose action has zero first variation under every self-adjoint
perturbation `δa`. -/
theorem exists_yang_mills_euler_lagrange_and_bianchi :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Z P : B.Alg),
      ω 1 = 1 ∧
      X ∈ stateCentralizer ω ∧ IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Z ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      fieldStrength X Y ≠ 0 ∧ ω (fieldStrength X Y) = 0 ∧ ymAction ω X Y = 2 ∧
      adOp X (fieldStrength (X + Y) (Y + Z)) ≠ 0 ∧
      adOp X (fieldStrength (X + Y) (Y + Z)) +
        adOp (X + Y) (fieldStrength (Y + Z) X) +
        adOp (Y + Z) (fieldStrength X (X + Y)) = 0 ∧
      IsSelfAdjoint (ymCurrent X Y) ∧ ymCurrent X Y ≠ 0 ∧ ω (ymCurrent X Y) = 0 ∧
      purity ω (ymCurrent X Y) = 16 ∧
      HasDerivAt (fun t : ℝ ↦ ymAction ω X (Y + (t : ℂ) • Y)) 4 0 ∧
      HasDerivAt (fun t : ℝ ↦ ymAction ω X (Y + (t : ℂ) • Z)) 0 0 ∧
      fieldStrength X P = 0 ∧ ymAction ω X P = 0 ∧ ymCurrent X P = 0 ∧
      purity ω (ymCurrent X P) = 0 ∧
      (∀ δa : B.Alg, star δa = δa →
        HasDerivAt (fun t : ℝ ↦ ymAction ω X (P + (t : ℂ) • δa)) 0 0) := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, hX_cent, _, _, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, _, _, _, _, _, _, _, _, hωX, hωY, hωZ⟩
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2s : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
  let P : B.Alg := ((2 : ℂ)⁻¹) • (1 + X)
  have hP : IsProjection P :=
    ⟨by
      simp only [P, smul_mul_smul_comm]
      have h : ((1 : B.Alg) + X) * ((1 : B.Alg) + X) = (2 : ℂ) • ((1 : B.Alg) + X) := by
        simp only [add_mul, mul_add, mul_one, one_mul, hXsq, two_smul]; abel
      rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one],
     by
      change star (((2 : ℂ)⁻¹) • ((1 : B.Alg) + X)) = ((2 : ℂ)⁻¹) • ((1 : B.Alg) + X)
      rw [star_smul, h2s, star_add, star_one, hX_sa.star_eq]⟩
  have hωP : ω P = (2 : ℂ)⁻¹ := by
    simp only [P, map_smul, map_add, hω1, hωX, add_zero, smul_eq_mul, mul_one]
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have h := congrArg ω h0
    rw [hωP, map_zero] at h
    norm_num at h
  have hP_ne1 : P ≠ 1 := by
    intro h1
    have h := congrArg ω h1
    rw [hωP, hω1] at h
    norm_num at h
  have hXP : Commute X P := by
    change X * (((2 : ℂ)⁻¹) • (1 + X)) = (((2 : ℂ)⁻¹) • (1 + X)) * X
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
  have hF_XP : fieldStrength X P = 0 := (fieldStrength_eq_zero_iff X P).mpr hXP
  have hact_XP : ymAction ω X P = 0 := ymAction_eq_zero_of_commute ω hXP
  have hJ_XP : ymCurrent X P = 0 := by simp [ymCurrent, hF_XP]
  have hpur_JXP : purity ω (ymCurrent X P) = 0 := by rw [hJ_XP]; simp [purity]
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hZY : Z * Y = Complex.I • X := by
    calc
      Z * Y = (Complex.I • (X * Y)) * Y := by
        rw [hXY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      _ = Complex.I • (X * (Y * Y)) := by rw [smul_mul_assoc, mul_assoc]
      _ = Complex.I • X := by rw [hYsq, mul_one]
  have hYZ : Y * Z = (-Complex.I) • X := by
    have h := congrArg star hZY
    rw [star_mul, hY_sa.star_eq, hZ_sa.star_eq, star_smul, hX_sa.star_eq, Complex.star_def,
      Complex.conj_I] at h
    exact h
  have hF : fieldStrength X Y = (2 : ℂ) • Z := fieldStrength_pauli hX_sa hY_sa hZ_sa hXY
  have hFYZ : fieldStrength Y Z = (2 : ℂ) • X := fieldStrength_pauli hY_sa hZ_sa hX_sa hYZ
  have hFZX : fieldStrength Z X = (2 : ℂ) • Y := fieldStrength_pauli hZ_sa hX_sa hY_sa hZX
  have hFXZ : fieldStrength X Z = -((2 : ℂ) • Y) := by rw [fieldStrength_antisymm, hFZX]
  have hF_ne : fieldStrength X Y ≠ 0 := by
    rw [hF]
    intro h0
    have hZ0 : Z = 0 := (smul_eq_zero.mp h0).resolve_left h2ne
    have h1 : Z * Z = 0 := by rw [hZ0, zero_mul]
    rw [hZsq] at h1
    exact one_ne_zero h1
  have hcomm_XZ : adOp X Z = ((2 : ℂ) * Complex.I) • Y := by
    rw [adOp_apply, hXZ, hZX, neg_smul, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  have hcomm_XY : adOp X Y = ((-2 : ℂ) * Complex.I) • Z := by
    rw [adOp_apply, pauli_comm_of_mul hX_sa hY_sa hZ_sa hXY]
  have hFsum : fieldStrength (X + Y) (Y + Z) = (2 : ℂ) • Z - (2 : ℂ) • Y + (2 : ℂ) • X := by
    rw [fieldStrength_add_eq X Y Y Z, show adOp Y Y = 0 by simp [adOp_apply], sub_zero, smul_add]
    change fieldStrength X Y + (fieldStrength X Z + fieldStrength Y Z) = _
    rw [hF, hFXZ, hFYZ]
    abel
  have hbianchi_ne : adOp X (fieldStrength (X + Y) (Y + Z)) ≠ 0 := by
    have hterm : adOp X (fieldStrength (X + Y) (Y + Z)) =
        ((4 : ℂ) * Complex.I) • Y + ((4 : ℂ) * Complex.I) • Z := by
      rw [hFsum, map_add, map_sub, map_smul, map_smul, map_smul,
        show adOp X X = 0 by simp [adOp_apply], smul_zero, add_zero, hcomm_XZ, hcomm_XY,
        smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hterm]
    intro h0
    have h1 := congrArg (fun u : B.Alg ↦ ω (u * Y)) h0
    rw [zero_mul, map_zero, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul,
      hYsq, hZY, map_smul, hω1, hωX, smul_zero, smul_zero, add_zero, smul_eq_mul, mul_one] at h1
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero h1
  have hJ_XY : ymCurrent X Y = (4 : ℂ) • Y := by
    rw [ymCurrent, hF, map_smul, hcomm_XZ, smul_smul, smul_smul]
    congr 1
    calc
      (-Complex.I) * (2 : ℂ) * ((2 : ℂ) * Complex.I)
        = (-4 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 4 := by rw [Complex.I_mul_I]; ring
  have hJ_ne : ymCurrent X Y ≠ 0 := by
    rw [hJ_XY]
    intro h0
    have hY0 : Y = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have h1 : Y * Y = 0 := by rw [hY0, zero_mul]
    rw [hYsq] at h1
    exact one_ne_zero h1
  have hpur_JXY : purity ω (ymCurrent X Y) = 16 := by
    rw [hJ_XY, purity, star_smul, smul_mul_smul_comm, hY_sa.star_eq, hYsq, map_smul, hω1,
      smul_eq_mul, mul_one]
    norm_num
  have hωJY : ω (ymCurrent X Y * Y) = 4 := by
    rw [hJ_XY, smul_mul_assoc, hYsq, map_smul, hω1, smul_eq_mul, mul_one]
  have hωJZ : ω (ymCurrent X Y * Z) = 0 := by
    rw [hJ_XY, smul_mul_assoc, hYZ, map_smul, map_smul, hωX, smul_zero, smul_zero]
  exact ⟨ω, X, Y, Z, P, hω1, hX_cent, hX_sa, hY_sa, hZ_sa, hP, hP_ne0, hP_ne1,
    hF_ne, posMap_fieldStrength hX_cent Y,
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hZ_sa hZsq hF,
    hbianchi_ne, bianchi_identity X (X + Y) (Y + Z),
    isSelfAdjoint_ymCurrent hX_sa hY_sa, hJ_ne, posMap_ymCurrent hX_cent Y, hpur_JXY,
    by simpa [hωJY] using hasDerivAt_ymAction_right hX_cent hX_sa hY_sa hY_sa,
    by simpa [hωJZ] using hasDerivAt_ymAction_right hX_cent hX_sa hY_sa hZ_sa,
    hF_XP, hact_XP, hJ_XP, hpur_JXP,
    fun δa hδ ↦ ymAction_stationary_of_ymCurrent_eq_zero hX_cent hX_sa hP.2 hJ_XP δa hδ⟩

end BoundedSystem
