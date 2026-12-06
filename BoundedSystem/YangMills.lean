module

public import BoundedSystem.GeneralRelativity

/-!
This module develops non-abelian algebraic Yang–Mills gauge theory for any `BoundedSystem`:

- Inhomogeneous unitary gauge transformations `gaugeTransform D U a = U * (D + a) * star U - D`,
  field strength `fieldStrength X Y = Complex.I • adOp X Y`, Bianchi identity, and Yang–Mills
  current `ymCurrent X Y = (-Complex.I) • adOp X (F X Y)`.
- Yang–Mills action `ymAction ω X Y = gnsNormSq ω (fieldStrength X Y)` with centralizer unitary
  and gauge invariance, `*-endomorphism` covariance, branch-normalized compression invariance,
  norm rescaling, current orthogonality `gnsNormSq_ymCurrent_eq_zero_iff_ortho`, off-fixed-point RG
  action running (`exists_rg_running_ymAction_witness`), and unification of non-Abelian Yang–Mills
  curvature/action with full-GNS Connes inner fluctuations alongside state–geometry back-reaction
  (`exists_full_gns_connes_ym_unification_witness`).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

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

end GeneralYangMillsAlgebra

section StateCovariantYangMills

variable {B : BoundedSystem.{u}}

/-- State expectation of `fieldStrength X Y` vanishes whenever `X ∈ stateCentralizer ω`. -/
theorem posMap_fieldStrength {ω : B.Alg →ₚ[ℂ] ℂ} {X : B.Alg} (hX_cent :
    X ∈ stateCentralizer ω) (Y : B.Alg) :
    ω (fieldStrength X Y) = 0 := by
  simp only [fieldStrength, adOp_apply, map_smul, map_sub, hX_cent Y, sub_self, smul_zero]

/-- State-covariant Yang–Mills action `gnsNormSq ω (fieldStrength X Y)`. -/
noncomputable def ymAction (ω : B.Alg →ₚ[ℂ] ℂ) (X Y : B.Alg) : ℝ :=
  gnsNormSq ω (fieldStrength X Y)

/-- Self-adjoint Pauli operators with `X * Y = (-i) • Z` and `Z * Z = 1` have positive
Yang–Mills action in every normalized state `ω`. -/
theorem ymAction_pauli_pos {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {X Y Z : B.Alg}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z)
    (hZsq : Z * Z = 1) (hXY : X * Y = (-Complex.I) • Z) :
    0 < ymAction ω X Y := by
  have hF : fieldStrength X Y = (2 : ℂ) • Z := by
    rw [fieldStrength, adOp_apply, hXY, pauli_mul_rev hX hY hZ hXY, ← sub_smul, smul_smul]
    congr 1
    calc Complex.I * (-Complex.I - Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  rw [ymAction, hF, gnsNormSq, star_smul, smul_mul_smul_comm, hZ.star_eq, hZsq, map_smul, h1,
    smul_eq_mul, mul_one]
  norm_num

theorem ymAction_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (X Y : B.Alg) : 0 ≤ ymAction ω X Y :=
  gnsNormSq_nonneg ω _

theorem ymAction_symm (ω : B.Alg →ₚ[ℂ] ℂ) (X Y : B.Alg) : ymAction ω Y X = ymAction ω X Y := by
  rw [ymAction, ymAction, fieldStrength_antisymm, gnsNormSq, gnsNormSq, star_neg, neg_mul_neg]

theorem ymAction_eq_zero_of_commute (ω : B.Alg →ₚ[ℂ] ℂ) {X Y : B.Alg} (h : Commute X Y) :
    ymAction ω X Y = 0 := by
  rw [ymAction, (fieldStrength_eq_zero_iff X Y).mpr h, gnsNormSq, star_zero, zero_mul, map_zero,
    Complex.zero_re]

/-- Centralizer unitary gauge invariance of `ymAction ω`. -/
theorem ymAction_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (X Y : B.Alg) :
    ymAction ω (U * X * star U) (U * Y * star U) = ymAction ω X Y := by
  simp only [ymAction, fieldStrength_unitary_conj hU, gnsNormSq_unitary_conj hU_cent hU]

/-- Centralizer gauge invariance of `ymAction ω` under inhomogeneous connection transformations. -/
theorem ymAction_gaugeTransform {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (D₁ D₂ a₁ a₂ : B.Alg) :
    ymAction ω (D₁ + gaugeTransform D₁ U a₁) (D₂ + gaugeTransform D₂ U a₂) =
      ymAction ω (D₁ + a₁) (D₂ + a₂) := by
  simp only [ymAction, fieldStrength_gaugeTransform hU, gnsNormSq_unitary_conj hU_cent hU]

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

/-- `gnsNormSq ω (ymCurrent X Y) = 0` holds if and only if `ymCurrent X Y` is `ω`-orthogonal to
every self-adjoint variation `δa`. -/
theorem gnsNormSq_ymCurrent_eq_zero_iff_ortho {ω : B.Alg →ₚ[ℂ] ℂ} {X Y : B.Alg}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    gnsNormSq ω (ymCurrent X Y) = 0 ↔
      ∀ δa : B.Alg, IsSelfAdjoint δa → (ω (ymCurrent X Y * δa)).re = 0 := by
  have hJ_sa : IsSelfAdjoint (ymCurrent X Y) := isSelfAdjoint_ymCurrent hX hY
  constructor
  · intro hpur0 δa _
    have hcs := gns_cauchy_schwarz ω (ymCurrent X Y) δa
    rw [hJ_sa.star_eq] at hcs
    have hpur_eq : (ω (ymCurrent X Y * ymCurrent X Y)).re = gnsNormSq ω (ymCurrent X Y) := by
      unfold gnsNormSq
      rw [hJ_sa.star_eq]
    rw [hpur_eq, hpur0, zero_mul] at hcs
    have hnorm0 : ‖ω (ymCurrent X Y * δa)‖ = 0 := by
      nlinarith [sq_nonneg ‖ω (ymCurrent X Y * δa)‖, norm_nonneg (ω (ymCurrent X Y * δa))]
    rw [norm_eq_zero.mp hnorm0, Complex.zero_re]
  · intro hortho
    have hre0 := hortho (ymCurrent X Y) hJ_sa
    unfold gnsNormSq
    rwa [hJ_sa.star_eq]

/-- Any unital `*-endomorphism` `Φ` is covariant on `gaugeTransform`, `fieldStrength`, and
`ymCurrent`, and preserves `ymAction ω` whenever `ω ∘ Φ = ω`. -/
theorem gaugeTransform_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (D U a : B.Alg) :
    Φ (gaugeTransform D U a) = gaugeTransform (Φ D) (Φ U) (Φ a) := by
  simp [gaugeTransform, map_star]

theorem fieldStrength_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (X Y : B.Alg) :
    Φ (fieldStrength X Y) = fieldStrength (Φ X) (Φ Y) := by
  simp [fieldStrength, adOp_apply]

theorem ymCurrent_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (X Y : B.Alg) :
    Φ (ymCurrent X Y) = ymCurrent (Φ X) (Φ Y) := by
  simp [ymCurrent, fieldStrength_starAlgHom, adOp_apply]

theorem ymAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (X Y : B.Alg) :
    ymAction ω (Φ X) (Φ Y) = ymAction ω X Y := by
  rw [ymAction, ymAction, ← fieldStrength_starAlgHom, gnsNormSq_starAlgHom_of_invariant hinv]

/-- For an isometry `s` with factorizing branch compression and `(ω (s * star s)).re ≠ 0`, the
branch-normalized Yang–Mills action is invariant under `x ↦ s * x * star s`. -/
theorem ymAction_branch_shift_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {s : B.Alg} (hs : star s * s = 1)
    (hbranch : ∀ x : B.Alg, ω (s * x * star s) = ω (s * star s) * ω x)
    (hre : (ω (s * star s)).re ≠ 0) (X Y : B.Alg) :
    ymAction ω (s * X * star s) (s * Y * star s) / (ω (s * star s)).re = ymAction ω X Y := by
  have hF : fieldStrength (s * X * star s) (s * Y * star s) = s * fieldStrength X Y * star s := by
    simp only [fieldStrength, adOp_apply, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    congr 1
    have h1 : (s * X * star s) * (s * Y * star s) = s * (X * Y) * star s := by
      calc (s * X * star s) * (s * Y * star s) = s * X * (star s * s) * Y * star s := by
            simp only [mul_assoc]
        _ = s * (X * Y) * star s := by rw [hs, mul_one]; simp only [mul_assoc]
    have h2 : (s * Y * star s) * (s * X * star s) = s * (Y * X) * star s := by
      calc (s * Y * star s) * (s * X * star s) = s * Y * (star s * s) * X * star s := by
            simp only [mul_assoc]
        _ = s * (Y * X) * star s := by rw [hs, mul_one]; simp only [mul_assoc]
    rw [h1, h2]
  have hsq : star (s * fieldStrength X Y * star s) * (s * fieldStrength X Y * star s) =
      s * (star (fieldStrength X Y) * fieldStrength X Y) * star s := by
    rw [star_mul, star_mul, star_star]
    calc s * (star (fieldStrength X Y) * star s) * (s * fieldStrength X Y * star s)
        = s * star (fieldStrength X Y) * (star s * s) * fieldStrength X Y * star s := by
          simp only [mul_assoc]
      _ = s * (star (fieldStrength X Y) * fieldStrength X Y) * star s := by
          rw [hs, mul_one]; simp only [mul_assoc]
  have him : (ω (s * star s)).im = 0 := by
    have hnn : (0 : ℂ) ≤ ω (s * star s) := by
      have hss : s * star s = star (star s) * star s := by rw [star_star]
      rw [hss]; exact posMap_nonneg ω (star_mul_self_nonneg (star s))
    exact (Complex.nonneg_iff.mp hnn).2.symm
  rw [ymAction, ymAction, hF, gnsNormSq, gnsNormSq, hsq, hbranch, Complex.mul_re, him, zero_mul,
    sub_zero, mul_div_cancel_left₀ _ hre]

/-- Rescaling `(X, Y)` by norms `(‖s₁‖, ‖s₂‖)` scales `ymAction` by `(‖s₁‖ * ‖s₂‖)^2`. -/
theorem ymAction_rescale (ω : B.Alg →ₚ[ℂ] ℂ) {s₁ s₂ : B.Alg} (_hs₁ : s₁ ≠ 0) (_hs₂ : s₂ ≠ 0)
    (X Y : B.Alg) :
    ymAction ω (((‖s₁‖ : ℝ) : ℂ) • X) (((‖s₂‖ : ℝ) : ℂ) • Y) =
      (‖s₁‖ * ‖s₂‖) * (‖s₁‖ * ‖s₂‖) * ymAction ω X Y := by
  have hF : fieldStrength (((‖s₁‖ : ℝ) : ℂ) • X) (((‖s₂‖ : ℝ) : ℂ) • Y) =
      ((‖s₁‖ * ‖s₂‖ : ℝ) : ℂ) • fieldStrength X Y := by
    simp only [fieldStrength, adOp_apply]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((‖s₂‖ : ℝ) : ℂ), ← smul_sub,
      smul_comm, ← Complex.ofReal_mul]
  unfold ymAction gnsNormSq
  rw [hF, star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
    ← Complex.ofReal_mul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

end StateCovariantYangMills

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` contains self-adjoint operators `X, Y` with non-zero non-abelian field
strength and positive `ymAction ω X Y` in every normalized state `ω : B.Alg →ₚ[ℂ] ℂ`. -/
theorem exists_nonzero_fieldStrength :
    ∃ X Y : B.Alg, IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ fieldStrength X Y ≠ 0 ∧
      ∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 → 0 < ymAction ω X Y := by
  rcases B.exists_pauli_triple with
    ⟨_, _, _, X, Y, Z, _, _, _, _, _, _, hX, hY, hZ, _, _, hZsq, hXY, _⟩
  have hF : fieldStrength X Y = (2 : ℂ) • Z := by
    rw [fieldStrength, adOp_apply, hXY, pauli_mul_rev hX hY hZ hXY, ← sub_smul, smul_smul]
    congr 1
    calc Complex.I * (-Complex.I - Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  have hF_ne : fieldStrength X Y ≠ 0 := by
    rw [hF]
    intro h0
    have hz : Z = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have h1 : Z * Z = 0 := by rw [hz, zero_mul]
    rw [hZsq] at h1
    exact one_ne_zero h1
  refine ⟨X, Y, hX, hY, hF_ne, fun ω h1 ↦ ?_⟩
  rw [ymAction, hF, gnsNormSq, star_smul, smul_mul_smul_comm, hZ.star_eq, hZsq, map_smul, h1,
    smul_eq_mul, mul_one]
  norm_num

/-- Every `BoundedSystem` admits a normalized state `ω`, non-commuting self-adjoint background
operators `D₁, D₂`, and nontrivial centralizer two-sided unitaries `U, V ≠ 1` exhibiting a
non-vanishing self-adjoint inhomogeneous pure-gauge shift
`gaugeTransform D₁ U 0 = U * adOp D₁ (star U) ≠ 0`, the gauge-group composition law, covariant
transformation of `adOp`, `fieldStrength`, and `ymCurrent`, inhomogeneous gauge invariance of
`ymAction ω` (with `0 < ymAction ω D₁ D₂`), and invariance under unitary conjugation by `U`. -/
theorem exists_yang_mills_gauge_covariance :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (D₁ D₂ U V : B.Alg),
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
      0 < ymAction ω D₁ D₂ ∧
      ymAction ω (D₁ + gaugeTransform D₁ U 0) (D₂ + gaugeTransform D₂ U 0) = ymAction ω D₁ D₂ ∧
      innerDeriv U D₁ ≠ 0 ∧
      ymAction ω (U * D₁ * star U) (U * D₂ * star U) = ymAction ω D₁ D₂ := by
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
  have hF : fieldStrength X Y = (2 : ℂ) • Z := by
    rw [fieldStrength, adOp_apply, hXY, pauli_mul_rev hX_sa hY_sa hZ_sa hXY, ← sub_smul, smul_smul]
    congr 1
    calc Complex.I * (-Complex.I - Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  have hact_pos : 0 < ymAction ω X Y := by
    rw [ymAction, hF, gnsNormSq, star_smul, smul_mul_smul_comm, hZ_sa.star_eq, hZsq, map_smul,
      hω1, smul_eq_mul, mul_one]
    norm_num
  have hact_gt : ymAction ω (X + gaugeTransform X Z 0) (Y + gaugeTransform Y Z 0) =
      ymAction ω X Y := by
    rw [ymAction_gaugeTransform hZ_cent hU1 X Y 0 0, add_zero, add_zero]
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
  exact ⟨ω, X, Y, Z, Y, hω1, hX_sa, hY_sa, hZ_cent, hU1, hU2, hU_ne,
    hY_cent, hV1, hV2, hV_ne, hgauge_ne, hgauge_sa, hgauge_inhom,
    gaugeTransform_mul X Z Y 0,
    adOp_gaugeTransform hU1 X 0 Y,
    fieldStrength_gaugeTransform hU1 X Y 0 0,
    ymCurrent_unitary_conj hU1 X Y,
    hact_pos, hact_gt, hd_ZX,
    ymAction_unitary_conj hZ_cent hU1 X Y⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a centralizer self-adjoint operator `X`,
self-adjoint partners `Y, Z`, and a nontrivial commuting projection `P` witnessing non-vanishing
zero-mean field strength (`0 < ymAction ω X Y`) and nontrivial cancellation in the algebraic Bianchi
identity (`adOp X (fieldStrength (X + Y) (Y + Z)) ≠ 0`), alongside a non-vanishing zero-mean
self-adjoint Yang–Mills current (`0 < gnsNormSq ω (ymCurrent X Y)`) with positive first variation
along `Y` and vanishing variation along `Z`, and a nontrivial stationary solution `(X, P)` with
`ymCurrent X P = 0` whose action has zero first variation under every self-adjoint perturbation
`δa`. -/
theorem exists_yang_mills_euler_lagrange_and_bianchi :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Z P : B.Alg),
      ω 1 = 1 ∧
      X ∈ stateCentralizer ω ∧ IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Z ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      fieldStrength X Y ≠ 0 ∧ ω (fieldStrength X Y) = 0 ∧ 0 < ymAction ω X Y ∧
      adOp X (fieldStrength (X + Y) (Y + Z)) ≠ 0 ∧
      adOp X (fieldStrength (X + Y) (Y + Z)) +
        adOp (X + Y) (fieldStrength (Y + Z) X) +
        adOp (Y + Z) (fieldStrength X (X + Y)) = 0 ∧
      IsSelfAdjoint (ymCurrent X Y) ∧ ymCurrent X Y ≠ 0 ∧ ω (ymCurrent X Y) = 0 ∧
      0 < gnsNormSq ω (ymCurrent X Y) ∧
      0 < (ω (ymCurrent X Y * Y)).re ∧
      (ω (ymCurrent X Y * Z)).re = 0 ∧
      fieldStrength X P = 0 ∧ ymAction ω X P = 0 ∧ ymCurrent X P = 0 ∧
      gnsNormSq ω (ymCurrent X P) = 0 ∧
      (∀ δa : B.Alg, IsSelfAdjoint δa → (ω (ymCurrent X P * δa)).re = 0) := by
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
  have hpur_JXP : gnsNormSq ω (ymCurrent X P) = 0 := by rw [hJ_XP]; simp [gnsNormSq]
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
  have hF_of : ∀ {A C D : B.Alg}, IsSelfAdjoint A → IsSelfAdjoint C → IsSelfAdjoint D →
      A * C = (-Complex.I) • D → fieldStrength A C = (2 : ℂ) • D := fun hA hC hD hAC ↦ by
    rw [fieldStrength, adOp_apply, hAC, pauli_mul_rev hA hC hD hAC, ← sub_smul, smul_smul]
    congr 1
    calc Complex.I * (-Complex.I - Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  have hF : fieldStrength X Y = (2 : ℂ) • Z := hF_of hX_sa hY_sa hZ_sa hXY
  have hFYZ : fieldStrength Y Z = (2 : ℂ) • X := hF_of hY_sa hZ_sa hX_sa hYZ
  have hFZX : fieldStrength Z X = (2 : ℂ) • Y := hF_of hZ_sa hX_sa hY_sa hZX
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
    rw [adOp_apply, hXY, pauli_mul_rev hX_sa hY_sa hZ_sa hXY, ← sub_smul]
    have hc : (-Complex.I - Complex.I : ℂ) = (-2 : ℂ) * Complex.I := by ring
    rw [hc]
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
  have hpur_JXY : gnsNormSq ω (ymCurrent X Y) = 16 := by
    rw [hJ_XY, gnsNormSq, star_smul, smul_mul_smul_comm, hY_sa.star_eq, hYsq, map_smul, hω1,
      smul_eq_mul, mul_one]
    norm_num
  have hωJY : ω (ymCurrent X Y * Y) = 4 := by
    rw [hJ_XY, smul_mul_assoc, hYsq, map_smul, hω1, smul_eq_mul, mul_one]
  have hωJZ : ω (ymCurrent X Y * Z) = 0 := by
    rw [hJ_XY, smul_mul_assoc, hYZ, map_smul, map_smul, hωX, smul_zero, smul_zero]
  exact ⟨ω, X, Y, Z, P, hω1, hX_cent, hX_sa, hY_sa, hZ_sa, hP, hP_ne0, hP_ne1,
    hF_ne, posMap_fieldStrength hX_cent Y,
    by rw [ymAction, hF, gnsNormSq, star_smul, smul_mul_smul_comm, hZ_sa.star_eq, hZsq, map_smul,
      hω1, smul_eq_mul, mul_one]; norm_num,
    hbianchi_ne, bianchi_identity X (X + Y) (Y + Z),
    isSelfAdjoint_ymCurrent hX_sa hY_sa, hJ_ne, posMap_ymCurrent hX_cent Y,
    by rw [hpur_JXY]; norm_num,
    by rw [hωJY]; norm_num,
    by rw [hωJZ, Complex.zero_re],
    hF_XP, hact_XP, hJ_XP, hpur_JXP,
    (gnsNormSq_ymCurrent_eq_zero_iff_ortho hX_sa hP.2).mp hpur_JXP⟩

/-- Every `BoundedSystem` admits an asymmetric RG-fixed state `ω`, an off-fixed-point state `ψ`, and
localized self-adjoint generators `X, Y` supported on a depth-2 projection `R` whose non-abelian
Yang–Mills action `ymAction φ X Y` runs downward across two RG coarse-graining steps to the IR
fixed-point value. -/
theorem exists_rg_running_ymAction_witness :
    ∃ (s₁ s₂ R X Y : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection R ∧ IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      R * X = X ∧ R * Y = Y ∧ fieldStrength X Y ≠ 0 ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ ≠ ψ ∧
      let L := B.weightedCoarseMap s₁ s₂ ω
      let ψ₁ := B.rgPullback L ψ
      let ψ₂ := B.rgPullback L ψ₁
      0 < ymAction ω X Y ∧
      ymAction ψ₂ X Y = ymAction ω X Y ∧
      ymAction ω X Y < ymAction ψ₁ X Y ∧
      ymAction ψ₁ X Y < ymAction ψ X Y := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, R, ω, ψ, h1, h2, hsum, _, hR, hReq, hω1, hψ1, _, _, _, hωfix, hψ_ne,
      hωR_pos, hψ2R_eq, hωR_lt_ψ1, hψ1R_lt_ψ⟩
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : s₁ * star s₁ * (s₁ * star s₁) = s₁ * star s₁ := by
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    have hprod : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
      have h := congrArg (fun u ↦ (s₁ * star s₁) * u) hsum
      rw [mul_add, mul_one, hP1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * ((s₁ * star s₁) * (s₂ * star s₂)) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  let u : B.Alg := s₁ * s₁
  have hu_iso : star u * u = 1 := by
    dsimp only [u]; rw [star_mul]
    calc star s₁ * star s₁ * (s₁ * s₁) = star s₁ * (star s₁ * s₁) * s₁ := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, h1]
  have hR_u : R = u * star u := by
    rw [hReq]; dsimp only [u]; rw [star_mul]; simp only [mul_assoc]
  let w₁ : B.Alg := u * s₁
  let w₂ : B.Alg := u * s₂
  have hw1 : star w₁ * w₁ = 1 := by
    dsimp only [w₁]; rw [star_mul]
    calc star s₁ * star u * (u * s₁) = star s₁ * (star u * u) * s₁ := by simp only [mul_assoc]
      _ = 1 := by rw [hu_iso, mul_one, h1]
  have hw2 : star w₂ * w₂ = 1 := by
    dsimp only [w₂]; rw [star_mul]
    calc star s₂ * star u * (u * s₂) = star s₂ * (star u * u) * s₂ := by simp only [mul_assoc]
      _ = 1 := by rw [hu_iso, mul_one, h2]
  have hw12 : star w₁ * w₂ = 0 := by
    dsimp only [w₁, w₂]; rw [star_mul]
    calc star s₁ * star u * (u * s₂) = star s₁ * (star u * u) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hu_iso, mul_one, h12]
  have hw21 : star w₂ * w₁ = 0 := by
    have h := congrArg star hw12; simpa [star_mul, star_star] using h
  let Q₁ : B.Alg := w₁ * star w₁
  let Q₂ : B.Alg := w₂ * star w₂
  let e : B.Alg := w₁ * star w₂
  have hQsum : Q₁ + Q₂ = R := by
    rw [hR_u]; dsimp only [Q₁, Q₂, w₁, w₂]; rw [star_mul u s₁, star_mul u s₂]
    calc u * s₁ * (star s₁ * star u) + u * s₂ * (star s₂ * star u)
        = u * (s₁ * star s₁ + s₂ * star s₂) * star u := by noncomm_ring
      _ = u * star u := by rw [hsum, mul_one]
  have he_sq : e * e = 0 := by
    dsimp only [e]
    calc w₁ * star w₂ * (w₁ * star w₂) = w₁ * (star w₂ * w₁) * star w₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hw21, mul_zero, zero_mul]
  have hse_sq : star e * star e = 0 := by
    have h := congrArg star he_sq; simpa [star_mul] using h
  have he_se : e * star e = Q₁ := by
    dsimp only [e, Q₁]; rw [star_mul w₁ (star w₂), star_star]
    calc w₁ * star w₂ * (w₂ * star w₁) = w₁ * (star w₂ * w₂) * star w₁ := by simp only [mul_assoc]
      _ = w₁ * star w₁ := by rw [hw2, mul_one]
  have hse_e : star e * e = Q₂ := by
    dsimp only [e, Q₂]; rw [star_mul, star_star]
    calc w₂ * star w₁ * (w₁ * star w₂) = w₂ * (star w₁ * w₁) * star w₂ := by simp only [mul_assoc]
      _ = w₂ * star w₂ := by rw [hw1, mul_one]
  let X : B.Alg := e + star e
  let Y : B.Alg := Complex.I • (e - star e)
  let Z : B.Alg := Q₁ - Q₂
  have hX_sa : IsSelfAdjoint X := by
    change star (e + star e) = e + star e; rw [star_add, star_star, add_comm]
  have hY_sa : IsSelfAdjoint Y := by
    change star (Complex.I • (e - star e)) = Complex.I • (e - star e)
    rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      neg_sub]
  have hZ_sa : IsSelfAdjoint Z := by
    change star (Q₁ - Q₂) = Q₁ - Q₂
    dsimp only [Q₁, Q₂]
    rw [star_sub, star_mul w₁ (star w₁), star_mul w₂ (star w₂), star_star, star_star]
  have hRe : R * e = e := by
    rw [hR_u]; dsimp only [e, w₁]
    calc u * star u * (u * s₁ * star w₂) = u * (star u * u) * s₁ * star w₂ := by
          simp only [mul_assoc]
      _ = u * s₁ * star w₂ := by rw [hu_iso, mul_one]
  have hRse : R * star e = star e := by
    rw [hR_u]; dsimp only [e]; rw [star_mul w₁ (star w₂), star_star]; dsimp only [w₂]
    calc u * star u * (u * s₂ * star w₁) = u * (star u * u) * s₂ * star w₁ := by
          simp only [mul_assoc]
      _ = u * s₂ * star w₁ := by rw [hu_iso, mul_one]
  have hRX : R * X = X := by dsimp only [X]; rw [mul_add, hRe, hRse]
  have hRY : R * Y = Y := by dsimp only [Y]; rw [mul_smul_comm, mul_sub, hRe, hRse]
  have hXY : X * Y = (-Complex.I) • Z := by
    dsimp only [X, Y, Z]
    rw [mul_smul_comm, add_mul, mul_sub, mul_sub, he_sq, he_se, hse_e, hse_sq, zero_sub, sub_zero,
      neg_smul, ← smul_neg, neg_sub]
    congr 1; abel
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hY_sa.star_eq, hX_sa.star_eq, star_smul, hZ_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hF : fieldStrength X Y = (2 : ℂ) • Z := by
    rw [fieldStrength, adOp_apply, hXY, hYX, ← sub_smul, smul_smul]
    congr 1
    calc Complex.I * (-Complex.I - Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  have hZsq : Z * Z = R := by
    have hQ1sq : Q₁ * Q₁ = Q₁ := by
      dsimp only [Q₁]
      calc w₁ * star w₁ * (w₁ * star w₁) = w₁ * (star w₁ * w₁) * star w₁ := by
            simp only [mul_assoc]
        _ = w₁ * star w₁ := by rw [hw1, mul_one]
    have hQ2sq : Q₂ * Q₂ = Q₂ := by
      dsimp only [Q₂]
      calc w₂ * star w₂ * (w₂ * star w₂) = w₂ * (star w₂ * w₂) * star w₂ := by
            simp only [mul_assoc]
        _ = w₂ * star w₂ := by rw [hw2, mul_one]
    have hQ12 : Q₁ * Q₂ = 0 := by
      dsimp only [Q₁, Q₂]
      calc w₁ * star w₁ * (w₂ * star w₂) = w₁ * (star w₁ * w₂) * star w₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [hw12, mul_zero, zero_mul]
    have hQ21 : Q₂ * Q₁ = 0 := by
      dsimp only [Q₁, Q₂]
      calc w₂ * star w₂ * (w₁ * star w₁) = w₂ * (star w₂ * w₁) * star w₁ := by
            simp only [mul_assoc]
        _ = 0 := by rw [hw21, mul_zero, zero_mul]
    dsimp only [Z]
    rw [sub_mul, mul_sub, mul_sub, hQ1sq, hQ12, hQ21, hQ2sq, sub_zero, zero_sub, sub_neg_eq_add,
      hQsum]
  have hym : ∀ φ : B.Alg →ₚ[ℂ] ℂ, ymAction φ X Y = 4 * (φ R).re := fun φ ↦ by
    rw [ymAction, hF, gnsNormSq, star_smul, smul_mul_smul_comm, hZ_sa.star_eq, hZsq, map_smul,
      smul_eq_mul]
    have h4 : star (2 : ℂ) * (2 : ℂ) = ((4 : ℝ) : ℂ) := by
      simp; norm_num
    rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hF_ne : fieldStrength X Y ≠ 0 := by
    intro h0
    have hact0 : ymAction ω X Y = 0 := by rw [ymAction, h0, gnsNormSq]; simp
    rw [hym ω] at hact0
    linarith
  refine ⟨s₁, s₂, R, X, Y, ω, ψ, h1, h2, hsum, hR, hX_sa, hY_sa, hRX, hRY, hF_ne,
    hω1, hψ1, hωfix, hψ_ne, ?_, ?_, ?_, ?_⟩
  · rw [hym ω]; linarith
  · rw [hym, hym, hψ2R_eq]
  · rw [hym, hym]; linarith
  · rw [hym, hym]; linarith

/-- The depth-2 non-Abelian gauge generators `X, Y` supported in `P₁ = s₁ s₁*` generate both nonzero
Yang–Mills curvature (`¬ Commute X Y`, `fieldStrength X Y ≠ 0`, `0 < ymAction ω X Y`) and the curved
self-adjoint Connes inner fluctuation `A` (`1 = ‖R_D‖ < ‖R_A‖`, unitary gauge covariance
`R_{D + A^u} = U R_A U*`), whose resolvent-dressed back-reaction `ψ_A` shifts the Yang–Mills action
`0 < ymAction ω X Y < ymAction ψ_A X Y = ymAction ω_A X Y` onto a distinct self-consistent IR fixed
point `ω_A ≠ ω`. -/
theorem exists_full_gns_connes_ym_unification_witness :
    ∃ (s₁ s₂ P₁ u X Y : B.Alg) (ω ψ_A ω_A : B.Alg →ₚ[ℂ] ℂ)
      (R_D R_A U C_u C_X C_Y A M : ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧
      ω 1 = 1 ∧ ψ_A 1 = 1 ∧ ω_A 1 = 1 ∧
      B.selfConsistentRG s₁ s₂ ω = ω ∧
      B.selfConsistentRG s₁ s₂ ω_A = ω_A ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧ ¬ Function.Surjective R_D ∧
      ‖R_D‖ = 1 ∧
      star u = u ∧ u * u = 1 ∧ U = ω.gnsStarAlgHom u ∧
      (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      (R_D.comp C_u).comp R_D = -B.gnsComm ω R_D u ∧
      B.connesFluctResolvent ω R_D (U.comp C_u) = (U.comp R_D).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (U.comp C_u)‖ = ‖R_D‖ ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      P₁ * X = X ∧ P₁ * Y = Y ∧
      ¬ Commute X Y ∧ fieldStrength X Y ≠ 0 ∧
      (R_D.comp C_X).comp R_D = -B.gnsComm ω R_D X ∧
      (R_D.comp C_Y).comp R_D = -B.gnsComm ω R_D Y ∧
      IsSelfAdjoint A ∧ M.comp (1 + A.comp R_D) = 1 ∧ (1 + A.comp R_D).comp M = 1 ∧
      R_A = B.connesFluctResolvent ω R_D A ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A).comp R_A) ∧
      R_A - R_D = -((R_A.comp A).comp R_D) ∧
      (⟪gnsCyclicVector ω, A (gnsCyclicVector ω)⟫_ℂ).re < 0 ∧
      ‖R_D‖ < ‖R_A‖ ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A) =
        (U.comp R_A).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A)‖ = ‖R_A‖ ∧
      ψ_A = B.resolventState ω R_A ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ_A ≠ ψ_A ∧
      ω_A ≠ ω ∧
      0 < ymAction ω X Y ∧
      ymAction ω X Y < ymAction ψ_A X Y ∧
      ymAction ψ_A X Y = ymAction ω_A X Y := by
  rcases B.exists_full_gns_inner_fluctuation_backreaction_witness with
    ⟨s₁, s₂, u, X, Y, ω, ψ_A, ω_A, _, _, _, _, _, R_D, R_A, U,
      _, _, _, _, C_u, C_X, C_Y, A, M,
      h1, h2, hsum, _, hω1, hωsc, _, hw1_pos, _, _,
      hRD_sa, hRD_inj, hRD_not_surj, _, _, hRD_norm,
      _, _, _, _, _, _, _, _, _, _, _,
      _, hu_star, hu_sq, hU_eq, hU1, hU2, hCu_id, hpg_eq, hpg_norm,
      hX_eq, hY_eq, hX_sa, hY_sa, hCX_id, hCY_id,
      hA_sa, hML, hMR, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hAvac, hRD_lt_RA,
      hgauge_eq, hgauge_norm,
      hψA_eq, hψA1, hψA_p1_gt, _, _,
      _, _, _, _, hnot_frozen,
      hωA1, hωA_sc, _, hωA_ne, hωA_p1, _, _, _, _, _⟩
  let P₁ : B.Alg := s₁ * star s₁
  have hP₁ : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have h12 : star s₁ * s₂ = 0 := by
    have hprod : P₁ * (s₂ * star s₂) = 0 := by
      have h : P₁ * (P₁ + s₂ * star s₂) = P₁ := by dsimp only [P₁]; rw [hsum, mul_one]
      rw [mul_add, hP₁.1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * (s₂ * star s₂)) * s₂ := by dsimp only [P₁]; simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  let u₁ : B.Alg := s₁ * s₁
  let u₂ : B.Alg := s₁ * s₂
  have hu1 : star u₁ * u₁ = 1 := by
    dsimp only [u₁]; rw [star_mul, mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul, h1]
  have hu2 : star u₂ * u₂ = 1 := by
    dsimp only [u₂]; rw [star_mul, mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul, h2]
  have hu12 : star u₁ * u₂ = 0 := by
    dsimp only [u₁, u₂]; rw [star_mul, mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul, h12]
  have hu21 : star u₂ * u₁ = 0 := by
    have h := congrArg star hu12; simpa [star_mul, star_star] using h
  let A₁ : B.Alg := u₁ * star u₁
  let A₂ : B.Alg := u₂ * star u₂
  let eR : B.Alg := u₁ * star u₂
  have heR_eq : eR = s₁ * s₁ * star s₂ * star s₁ := by
    dsimp only [eR, u₁, u₂]; rw [star_mul]; simp only [mul_assoc]
  have hseR_eq : star eR = s₁ * s₂ * star s₁ * star s₁ := by
    dsimp only [eR, u₁, u₂]; rw [star_mul, star_star, star_mul]; simp only [mul_assoc]
  have hAsum : A₁ + A₂ = P₁ := by
    dsimp only [A₁, A₂, u₁, u₂, P₁]; rw [star_mul s₁ s₁, star_mul s₁ s₂]
    calc s₁ * s₁ * (star s₁ * star s₁) + s₁ * s₂ * (star s₂ * star s₁)
        = s₁ * (s₁ * star s₁ + s₂ * star s₂) * star s₁ := by noncomm_ring
      _ = s₁ * star s₁ := by rw [hsum, mul_one]
  have heR_sq : eR * eR = 0 := by
    dsimp only [eR]
    calc u₁ * star u₂ * (u₁ * star u₂) = u₁ * (star u₂ * u₁) * star u₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hu21, mul_zero, zero_mul]
  have hseR_sq : star eR * star eR = 0 := by
    have h := congrArg star heR_sq; simpa [star_mul] using h
  have heR_seR : eR * star eR = A₁ := by
    dsimp only [eR, A₁]; rw [star_mul u₁ (star u₂), star_star]
    calc u₁ * star u₂ * (u₂ * star u₁) = u₁ * (star u₂ * u₂) * star u₁ := by simp only [mul_assoc]
      _ = u₁ * star u₁ := by rw [hu2, mul_one]
  have hseR_eR : star eR * eR = A₂ := by
    dsimp only [eR, A₂]; rw [star_mul u₁ (star u₂), star_star]
    calc u₂ * star u₁ * (u₁ * star u₂) = u₂ * (star u₁ * u₁) * star u₂ := by simp only [mul_assoc]
      _ = u₂ * star u₂ := by rw [hu1, mul_one]
  have hX_eR : X = eR + star eR := by rw [hX_eq, hseR_eq, heR_eq]
  have hY_eR : Y = Complex.I • (eR - star eR) := by rw [hY_eq, hseR_eq, heR_eq]
  have hP1_eR : P₁ * eR = eR := by
    rw [heR_eq]; dsimp only [P₁]
    calc s₁ * star s₁ * (s₁ * s₁ * star s₂ * star s₁)
        = s₁ * (star s₁ * s₁) * s₁ * star s₂ * star s₁ := by simp only [mul_assoc]
      _ = s₁ * s₁ * star s₂ * star s₁ := by rw [h1, mul_one]
  have hP1_seR : P₁ * star eR = star eR := by
    rw [hseR_eq]; dsimp only [P₁]
    calc s₁ * star s₁ * (s₁ * s₂ * star s₁ * star s₁)
        = s₁ * (star s₁ * s₁) * s₂ * star s₁ * star s₁ := by simp only [mul_assoc]
      _ = s₁ * s₂ * star s₁ * star s₁ := by rw [h1, mul_one]
  have hP1_X : P₁ * X = X := by rw [hX_eR, mul_add, hP1_eR, hP1_seR]
  have hP1_Y : P₁ * Y = Y := by rw [hY_eR, mul_smul_comm, mul_sub, hP1_eR, hP1_seR]
  let Z : B.Alg := A₁ - A₂
  have hZ_sa : IsSelfAdjoint Z := by
    change star (A₁ - A₂) = A₁ - A₂
    dsimp only [A₁, A₂]
    rw [star_sub, star_mul u₁ (star u₁), star_mul u₂ (star u₂), star_star, star_star]
  have hXY : X * Y = (-Complex.I) • Z := by
    rw [hX_eR, hY_eR]; dsimp only [Z]
    rw [mul_smul_comm, add_mul, mul_sub, mul_sub, heR_sq, heR_seR, hseR_eR, hseR_sq, zero_sub,
      sub_zero, neg_smul, ← smul_neg, neg_sub]
    congr 1; abel
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hY_sa.star_eq, hX_sa.star_eq, star_smul, hZ_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hF : fieldStrength X Y = (2 : ℂ) • Z := by
    rw [fieldStrength, adOp_apply, hXY, hYX, ← sub_smul, smul_smul]
    congr 1
    calc Complex.I * (-Complex.I - Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  have hZsq : Z * Z = P₁ := by
    have hA1sq : A₁ * A₁ = A₁ := by
      dsimp only [A₁]
      calc u₁ * star u₁ * (u₁ * star u₁) = u₁ * (star u₁ * u₁) * star u₁ := by simp only [mul_assoc]
        _ = u₁ * star u₁ := by rw [hu1, mul_one]
    have hA2sq : A₂ * A₂ = A₂ := by
      dsimp only [A₂]
      calc u₂ * star u₂ * (u₂ * star u₂) = u₂ * (star u₂ * u₂) * star u₂ := by simp only [mul_assoc]
        _ = u₂ * star u₂ := by rw [hu2, mul_one]
    have hA12 : A₁ * A₂ = 0 := by
      dsimp only [A₁, A₂]
      calc u₁ * star u₁ * (u₂ * star u₂) = u₁ * (star u₁ * u₂) * star u₂ := by simp only [mul_assoc]
        _ = 0 := by rw [hu12, mul_zero, zero_mul]
    have hA21 : A₂ * A₁ = 0 := by
      dsimp only [A₁, A₂]
      calc u₂ * star u₂ * (u₁ * star u₁) = u₂ * (star u₂ * u₁) * star u₁ := by simp only [mul_assoc]
        _ = 0 := by rw [hu21, mul_zero, zero_mul]
    dsimp only [Z]
    rw [sub_mul, mul_sub, mul_sub, hA1sq, hA12, hA21, hA2sq, sub_zero, zero_sub, sub_neg_eq_add,
      hAsum]
  have hym : ∀ φ : B.Alg →ₚ[ℂ] ℂ, ymAction φ X Y = 4 * (φ P₁).re := fun φ ↦ by
    rw [ymAction, hF, gnsNormSq, star_smul, smul_mul_smul_comm, hZ_sa.star_eq, hZsq, map_smul,
      smul_eq_mul]
    have h4 : star (2 : ℂ) * (2 : ℂ) = ((4 : ℝ) : ℂ) := by simp; norm_num
    rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hym_pos : 0 < ymAction ω X Y := by rw [hym ω]; linarith
  have hF_ne : fieldStrength X Y ≠ 0 := by
    intro h0
    have hact0 : ymAction ω X Y = 0 := by rw [ymAction, h0, gnsNormSq]; simp
    linarith
  have hnc : ¬ Commute X Y := fun hc ↦ hF_ne ((fieldStrength_eq_zero_iff X Y).mpr hc)
  have hym_lt : ymAction ω X Y < ymAction ψ_A X Y := by rw [hym ω, hym ψ_A]; linarith
  have hym_eq : ymAction ψ_A X Y = ymAction ω_A X Y := by
    rw [hym ψ_A, hym ω_A, show ω_A P₁ = ψ_A P₁ from hωA_p1]
  exact ⟨s₁, s₂, P₁, u, X, Y, ω, ψ_A, ω_A, R_D, R_A, U, C_u, C_X, C_Y, A, M,
    h1, h2, hsum, hP₁, rfl, hω1, hψA1, hωA1, hωsc, hωA_sc,
    hRD_sa, hRD_inj, hRD_not_surj, hRD_norm,
    hu_star, hu_sq, hU_eq, hU1, hU2, hCu_id, hpg_eq, hpg_norm,
    hX_sa, hY_sa, hP1_X, hP1_Y, hnc, hF_ne, hCX_id, hCY_id,
    hA_sa, hML, hMR, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hAvac, hRD_lt_RA,
    hgauge_eq, hgauge_norm, hψA_eq, hnot_frozen, hωA_ne, hym_pos, hym_lt, hym_eq⟩

end BoundedSystem
