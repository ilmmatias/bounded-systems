module

public import BoundedSystem.QuantumFieldTheory
public import BoundedSystem.GeneralRelativity
public import BoundedSystem.YangMills
public import BoundedSystem.Fractional

/-!
This module combines `QuantumMechanics`, `QuantumFieldTheory`, `GeneralRelativity`, `YangMills`,
and `Dissipation` into coupled cross-domain equations on any `BoundedSystem`:

- Coupled matter–gauge action `unifiedAction ω ρ X Y = ymAction ω X Y + (expectation ω ρ Y).re`,
  closed-universe Gauss neutrality (`gauss_law_closed_universe`), no-monopole obstruction, and Ward
  identities.
- Spectral action `spectralAction ω D`, coupled `spectralMatterAction ω ρ D`, Yang–Mills–Higgs
  action `ymHiggsAction ω X Y Φ`, and their reference-scale forms `relSpectralAction`,
  `relSpectralMatterAction`, and `relYmHiggsAction` relative to an internal scale `D₀ : B.Alg`.
- Spacelike gauge decoupling (`exists_spacelike_gauge_decoupling`), multi-scale holographic gauge
  nets (`exists_multiscale_holographic_gauge_net`), proper state centralizer
  (`exists_state_and_forall_stateCentralizer_lt_top`), off-fixed-point unified RG running
  (`exists_rg_unified_field_witness`), the full-GNS dynamical back-reaction UFT witness
  (`exists_full_gns_dynamical_uft_backreaction_witness`), and the unified Higgs, heat-kernel, and
  open-system GKSL/fractional dissipation witness
  (`exists_full_gns_higgs_heat_dissipation_uft_witness`) combining the full-GNS `θ`-summable
  `(N, G)` spectral triple, unified gauge and charged `k = ±1` Higgs inner fluctuations with
  spontaneous `ℤ₂` charge-parity breaking, pure-gauge vs curved heat-kernel spectral-action
  response, Powers modular KMS skew-commutation, horizon-capacity and Yang–Mills action
  back-reaction, and GKSL/fractional relaxation of `ψ_A` toward `ω_A`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

universe u

section GeneralUnifiedAlgebra

variable {B : BoundedSystem.{u}}

/-- Local gauge transformations preserve membership in `localizedSubalgebra P hP`. -/
private theorem gaugeTransform_mem_localizedSubalgebra {P D U a : B.Alg} (hP : IsProjection P)
    (hD : D ∈ localizedSubalgebra P hP) (hU : U ∈ localizedSubalgebra P hP)
    (ha : a ∈ localizedSubalgebra P hP) :
    gaugeTransform D U a ∈ localizedSubalgebra P hP := by
  unfold gaugeTransform
  exact sub_mem (mul_mem (mul_mem hU (add_mem hD ha)) (star_mem hU)) hD

/-- Local field strength `fieldStrength X Y` remains inside `localizedSubalgebra P hP`. -/
private theorem fieldStrength_mem_localizedSubalgebra {P X Y : B.Alg} (hP : IsProjection P)
    (hX : X ∈ localizedSubalgebra P hP) (hY : Y ∈ localizedSubalgebra P hP) :
    fieldStrength X Y ∈ localizedSubalgebra P hP := by
  unfold fieldStrength
  rw [adOp_apply]
  exact SMulMemClass.smul_mem Complex.I (sub_mem (mul_mem hX hY) (mul_mem hY hX))

/-- Local Yang–Mills current `ymCurrent X Y` remains inside `localizedSubalgebra P hP`. -/
private theorem ymCurrent_mem_localizedSubalgebra {P X Y : B.Alg} (hP : IsProjection P)
    (hX : X ∈ localizedSubalgebra P hP) (hY : Y ∈ localizedSubalgebra P hP) :
    ymCurrent X Y ∈ localizedSubalgebra P hP := by
  unfold ymCurrent
  have hF := fieldStrength_mem_localizedSubalgebra hP hX hY
  rw [adOp_apply]
  exact SMulMemClass.smul_mem (-Complex.I) (sub_mem (mul_mem hX hF) (mul_mem hF hX))

/-- Local gauge fields supported on orthogonal projections (`P * Q = 0`) have zero mutual field
strength. -/
private theorem fieldStrength_eq_zero_of_orthogonal_proj {P Q X Y : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (horth : P * Q = 0)
    (hX : X ∈ localizedSubalgebra P hP) (hY : Y ∈ localizedSubalgebra Q hQ) :
    fieldStrength X Y = 0 := by
  rw [fieldStrength_eq_zero_iff]
  exact (localizedSubalgebra_subset_algComplement hP hQ horth hX Y hY).symm

/-- Local gauge fields supported on orthogonal projections (`P * Q = 0`) exert zero Yang–Mills
current on one another. -/
private theorem ymCurrent_eq_zero_of_orthogonal_proj {P Q X Y : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (horth : P * Q = 0)
    (hX : X ∈ localizedSubalgebra P hP) (hY : Y ∈ localizedSubalgebra Q hQ) :
    ymCurrent X Y = 0 := by
  rw [ymCurrent, fieldStrength_eq_zero_of_orthogonal_proj hP hQ horth hX hY, map_zero, smul_zero]

/-- Chiral splitting of a self-adjoint involution `Φ` into complementary projections `P, Q` with
`P + Q = 1` and `P - Q = Φ`. -/
def IsChiralSplit (Φ P Q : B.Alg) : Prop :=
  IsProjection P ∧ IsProjection Q ∧ P + Q = 1 ∧ P - Q = Φ

/-- Any `*-algebra` automorphism `Φ` is covariant on `gaugeTransform`. -/
private theorem aut_gaugeTransform (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (D U a : B.Alg) :
    Φ (gaugeTransform D U a) = gaugeTransform (Φ D) (Φ U) (Φ a) := by
  simp [gaugeTransform, map_sub, map_mul, map_add, map_star]

/-- Any `*-algebra` automorphism `Φ` is covariant on `fieldStrength`. -/
private theorem aut_fieldStrength (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X Y : B.Alg) :
    Φ (fieldStrength X Y) = fieldStrength (Φ X) (Φ Y) := by
  simp [fieldStrength, adOp_apply, map_smul, map_sub, map_mul]

/-- Any `*-algebra` automorphism `Φ` is covariant on `ymCurrent`. -/
private theorem aut_ymCurrent (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X Y : B.Alg) :
    Φ (ymCurrent X Y) = ymCurrent (Φ X) (Φ Y) := by
  simp [ymCurrent, aut_fieldStrength, adOp_apply, map_smul, map_sub, map_mul]

/-- Unit Clifford/Spin bivector generator `i • (E₁ * E₂)` for anticommuting involutions. -/
noncomputable def spinBivector (E₁ E₂ : B.Alg) : B.Alg :=
  Complex.I • (E₁ * E₂)

/-- Even-Clifford chirality grading `(-i) • (E₁ * E₂)` for a pair of anticommuting involutions. -/
noncomputable def chiralGrading (E₁ E₂ : B.Alg) : B.Alg :=
  (-Complex.I) • (E₁ * E₂)

private theorem isSelfAdjoint_spinBivector {E₁ E₂ : B.Alg} (hE₁ : IsSelfAdjoint E₁)
    (hE₂ : IsSelfAdjoint E₂)
    (hanti : E₁ * E₂ + E₂ * E₁ = 0) : IsSelfAdjoint (spinBivector E₁ E₂) := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  change star (Complex.I • (E₁ * E₂)) = Complex.I • (E₁ * E₂)
  rw [star_smul, Complex.star_def, Complex.conj_I, star_mul, hE₁.star_eq, hE₂.star_eq, h21,
    smul_neg, neg_smul, neg_neg]

private theorem spinBivector_sq {E₁ E₂ : B.Alg} (h1 : E₁ * E₁ = 1) (h2 : E₂ * E₂ = 1)
    (hanti : E₁ * E₂ + E₂ * E₁ = 0) :
    spinBivector E₁ E₂ * spinBivector E₁ E₂ = 1 := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  have hprod : (E₁ * E₂) * (E₁ * E₂) = -(1 : B.Alg) := by
    calc
      (E₁ * E₂) * (E₁ * E₂) = E₁ * (E₂ * E₁) * E₂ := by simp only [mul_assoc]
      _ = E₁ * (-(E₁ * E₂)) * E₂ := by rw [h21]
      _ = -((E₁ * E₁) * (E₂ * E₂)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(1 : B.Alg) := by rw [h1, h2, mul_one]
  simp only [spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul, hprod, smul_neg,
    Complex.I_mul_I, neg_one_smul, neg_neg]

/-- Shared-index `spin(d)` bivector product and anticommutation for three pairwise anticommuting
involutions. -/
private theorem spinBivector_mul_shared {E₁ E₂ E₃ : B.Alg} (h2 : E₂ * E₂ = 1)
    (h12 : E₁ * E₂ + E₂ * E₁ = 0) (h23 : E₂ * E₃ + E₃ * E₂ = 0) (h13 : E₁ * E₃ + E₃ * E₁ = 0) :
    spinBivector E₁ E₂ * spinBivector E₂ E₃ = Complex.I • spinBivector E₁ E₃ ∧
    spinBivector E₁ E₂ * spinBivector E₂ E₃ + spinBivector E₂ E₃ * spinBivector E₁ E₂ = 0 := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right h12
  have h32 : E₃ * E₂ = -(E₂ * E₃) := eq_neg_of_add_eq_zero_right h23
  have h31 : E₃ * E₁ = -(E₁ * E₃) := eq_neg_of_add_eq_zero_right h13
  have hL : (E₁ * E₂) * (E₂ * E₃) = E₁ * E₃ := by
    calc
      (E₁ * E₂) * (E₂ * E₃) = E₁ * (E₂ * E₂) * E₃ := by simp only [mul_assoc]
      _ = E₁ * E₃ := by rw [h2, mul_one]
  have hR : (E₂ * E₃) * (E₁ * E₂) = -(E₁ * E₃) := by
    calc
      (E₂ * E₃) * (E₁ * E₂) = E₂ * (E₃ * E₁) * E₂ := by simp only [mul_assoc]
      _ = -(E₂ * E₁ * E₃ * E₂) := by rw [h31]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = E₁ * E₂ * (E₃ * E₂) := by rw [h21]; simp only [neg_mul, neg_neg, mul_assoc]
      _ = -(E₁ * (E₂ * E₂) * E₃) := by rw [h32]; simp only [mul_neg, mul_assoc]
      _ = -(E₁ * E₃) := by rw [h2, mul_one]
  refine ⟨?_, ?_⟩
  · simp only [spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul, hL]
  · simp only [spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul, hL, hR, smul_neg,
      add_neg_cancel]

/-- Disjoint-index `so(d)` / `spin(d)` commutativity `[S₁₂, S₃₄] = 0` for four pairwise
anticommuting Clifford generators. -/
private theorem spinBivector_comm_disjoint {E₁ E₂ E₃ E₄ : B.Alg}
    (h13 : E₁ * E₃ + E₃ * E₁ = 0) (h14 : E₁ * E₄ + E₄ * E₁ = 0)
    (h23 : E₂ * E₃ + E₃ * E₂ = 0) (h24 : E₂ * E₄ + E₄ * E₂ = 0) :
    Commute (spinBivector E₁ E₂) (spinBivector E₃ E₄) := by
  have h31 : E₃ * E₁ = -(E₁ * E₃) := eq_neg_of_add_eq_zero_right h13
  have h41 : E₄ * E₁ = -(E₁ * E₄) := eq_neg_of_add_eq_zero_right h14
  have h32 : E₃ * E₂ = -(E₂ * E₃) := eq_neg_of_add_eq_zero_right h23
  have h42 : E₄ * E₂ = -(E₂ * E₄) := eq_neg_of_add_eq_zero_right h24
  have hcomm : (E₃ * E₄) * (E₁ * E₂) = (E₁ * E₂) * (E₃ * E₄) := by
    calc
      (E₃ * E₄) * (E₁ * E₂) = E₃ * (E₄ * E₁) * E₂ := by simp only [mul_assoc]
      _ = -(E₃ * E₁ * (E₄ * E₂)) := by rw [h41]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = E₃ * E₁ * (E₂ * E₄) := by rw [h42]; simp only [mul_neg, neg_neg, mul_assoc]
      _ = -(E₁ * (E₃ * E₂) * E₄) := by rw [h31]; simp only [neg_mul, mul_assoc]
      _ = (E₁ * E₂) * (E₃ * E₄) := by rw [h32]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  change spinBivector E₁ E₂ * spinBivector E₃ E₄ = spinBivector E₃ E₄ * spinBivector E₁ E₂
  simp only [spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul, hcomm]

private theorem isSelfAdjoint_chiralGrading {E₁ E₂ : B.Alg} (hE₁ : IsSelfAdjoint E₁)
    (hE₂ : IsSelfAdjoint E₂)
    (hanti : E₁ * E₂ + E₂ * E₁ = 0) : IsSelfAdjoint (chiralGrading E₁ E₂) := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  change star ((-Complex.I) • (E₁ * E₂)) = (-Complex.I) • (E₁ * E₂)
  rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_mul, hE₁.star_eq,
    hE₂.star_eq, h21, smul_neg, ← neg_smul]

private theorem chiralGrading_sq {E₁ E₂ : B.Alg} (h1 : E₁ * E₁ = 1) (h2 : E₂ * E₂ = 1)
    (hanti : E₁ * E₂ + E₂ * E₁ = 0) : chiralGrading E₁ E₂ * chiralGrading E₁ E₂ = 1 := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  have hprod : (E₁ * E₂) * (E₁ * E₂) = -(1 : B.Alg) := by
    calc
      (E₁ * E₂) * (E₁ * E₂) = E₁ * (E₂ * E₁) * E₂ := by simp only [mul_assoc]
      _ = E₁ * (-(E₁ * E₂)) * E₂ := by rw [h21]
      _ = -((E₁ * E₁) * (E₂ * E₂)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(1 : B.Alg) := by rw [h1, h2, mul_one]
  simp only [chiralGrading, smul_mul_assoc, mul_smul_comm, smul_smul, hprod, smul_neg, neg_mul,
    mul_neg, neg_neg, Complex.I_mul_I, neg_one_smul, neg_neg]

private theorem chiralGrading_anticommute_left {E₁ E₂ : B.Alg} (hanti : E₁ * E₂ + E₂ * E₁ = 0) :
    chiralGrading E₁ E₂ * E₁ + E₁ * chiralGrading E₁ E₂ = 0 := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  simp only [chiralGrading, smul_mul_assoc, mul_smul_comm, ← smul_add]
  have h0 : E₁ * E₂ * E₁ + E₁ * (E₁ * E₂) = 0 := by
    rw [mul_assoc E₁ E₂ E₁, h21, mul_neg, ← mul_assoc, neg_add_cancel]
  rw [h0, smul_zero]

private theorem chiralGrading_anticommute_right {E₁ E₂ : B.Alg} (hanti : E₁ * E₂ + E₂ * E₁ = 0) :
    chiralGrading E₁ E₂ * E₂ + E₂ * chiralGrading E₁ E₂ = 0 := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  simp only [chiralGrading, smul_mul_assoc, mul_smul_comm, ← smul_add]
  have h0 : E₁ * E₂ * E₂ + E₂ * (E₁ * E₂) = 0 := by
    rw [← mul_assoc E₂ E₁ E₂, h21, neg_mul, add_neg_cancel]
  rw [h0, smul_zero]

private theorem commute_chiralGrading_spinBivector (E₁ E₂ : B.Alg) :
    Commute (chiralGrading E₁ E₂) (spinBivector E₁ E₂) := by
  change chiralGrading E₁ E₂ * spinBivector E₁ E₂ = spinBivector E₁ E₂ * chiralGrading E₁ E₂
  simp only [chiralGrading, spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

end GeneralUnifiedAlgebra

section StateCovariantUnifiedFieldTheory

variable {B : BoundedSystem.{u}}

private theorem posMap_mul_eq_zero_of_gnsNormSq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {R : B.Alg} (hR :
    IsSelfAdjoint R)
    (hpur : gnsNormSq ω R = 0) (δ : B.Alg) : ω (R * δ) = 0 := by
  have hcs := gns_cauchy_schwarz ω R δ
  rw [hR.star_eq] at hcs
  have hp : (ω (R * R)).re = gnsNormSq ω R := by
    unfold gnsNormSq
    rw [hR.star_eq]
  rw [hp, hpur, zero_mul] at hcs
  have hnorm0 : ‖ω (R * δ)‖ = 0 := by
    nlinarith [sq_nonneg ‖ω (R * δ)‖, norm_nonneg (ω (R * δ))]
  exact norm_eq_zero.mp hnorm0

/-- State-covariant coupled matter–gauge action `ymAction ω X Y + (expectation ω ρ Y).re`. -/
noncomputable def unifiedAction (ω : B.Alg →ₚ[ℂ] ℂ) (ρ X Y : B.Alg) : ℝ :=
  ymAction ω X Y + (expectation ω ρ Y).re

/-- Simultaneous centralizer unitary gauge invariance of `unifiedAction ω`. -/
private theorem unifiedAction_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg}
    (hU_cent : U ∈ stateCentralizer ω) (hU : star U * U = 1) (ρ X Y : B.Alg) :
    unifiedAction ω (U * ρ * star U) (U * X * star U) (U * Y * star U) =
      unifiedAction ω ρ X Y := by
  have hexp : expectation ω (U * ρ * star U) (U * Y * star U) = expectation ω ρ Y := by
    change ω ((U * ρ * star U) * (U * Y * star U)) = ω (ρ * Y)
    have hmul : (U * ρ * star U) * (U * Y * star U) = U * (ρ * Y) * star U := by
      simp only [mul_assoc]; rw [← mul_assoc (star U) U, hU, one_mul]
    rw [hmul, posMap_unitary_conj hU_cent hU]
  simp only [unifiedAction, ymAction_unitary_conj hU_cent hU, hexp]

/-- Simultaneous centralizer gauge invariance of `unifiedAction ω` under inhomogeneous connection
transformations `gaugeTransform`. -/
private theorem unifiedAction_gaugeTransform {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg}
    (hU_cent : U ∈ stateCentralizer ω) (hU : star U * U = 1) (ρ D₁ D₂ a₁ a₂ : B.Alg) :
    unifiedAction ω (U * ρ * star U)
      (D₁ + gaugeTransform D₁ U a₁) (D₂ + gaugeTransform D₂ U a₂) =
      unifiedAction ω ρ (D₁ + a₁) (D₂ + a₂) := by
  rw [add_gaugeTransform, add_gaugeTransform, unifiedAction_unitary_conj hU_cent hU]

/-- Every source `J` solving `ymCurrent X Y + J = 0` with `X ∈ stateCentralizer ω` must have zero
net charge `ω J = 0` (closed-universe Gauss law). -/
private theorem gauss_law_closed_universe {ω : B.Alg →ₚ[ℂ] ℂ} {J X Y : B.Alg}
    (hX_cent : X ∈ stateCentralizer ω) (hsol : ymCurrent X Y + J = 0) :
    ω J = 0 := by
  have hω := congrArg ω hsol
  rw [map_add, posMap_ymCurrent hX_cent, zero_add, map_zero] at hω
  exact hω

/-- No density state `IsDensityState ω ρ` can act as an unscreened monopole source for
`ymCurrent X Y + ρ = 0` with `X ∈ stateCentralizer ω`. -/
private theorem no_monopole_density_source {ω : B.Alg →ₚ[ℂ] ℂ} {ρ X : B.Alg}
    (hX_cent : X ∈ stateCentralizer ω) (hρ : IsDensityState ω ρ) (Y : B.Alg) :
    ymCurrent X Y + ρ ≠ 0 := by
  intro hsol
  have h0 : ω ρ = 0 := gauss_law_closed_universe hX_cent hsol
  rw [hρ.posMap_eq_one] at h0
  exact one_ne_zero h0

/-- Local gauge fields supported on orthogonal projections (`P * Q = 0`) have zero mutual Yang–Mills
action. -/
private theorem ymAction_eq_zero_of_orthogonal_proj (ω : B.Alg →ₚ[ℂ] ℂ) {P Q X Y : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (horth : P * Q = 0)
    (hX : X ∈ localizedSubalgebra P hP) (hY : Y ∈ localizedSubalgebra Q hQ) :
    ymAction ω X Y = 0 :=
  ymAction_eq_zero_of_commute ω (localizedSubalgebra_subset_algComplement hP hQ horth hX Y hY).symm

/-- Robertson–Heisenberg uncertainty bound linking `fieldStrength X Y` to the variance product in
every positive centralizer density state `ρ ∈ stateCentralizer ω`. -/
private theorem uncertainty_lower_bound_by_fieldStrength {ω : B.Alg →ₚ[ℂ] ℂ} {ρ X Y : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    expectation ω ρ (fieldStrength X Y) =
        Complex.I * (expectation ω ρ ((X - expectation ω ρ X • (1 : B.Alg)) *
          (Y - expectation ω ρ Y • (1 : B.Alg))) -
          star (expectation ω ρ ((X - expectation ω ρ X • (1 : B.Alg)) *
            (Y - expectation ω ρ Y • (1 : B.Alg))))) ∧
    (expectation ω ρ ((X - expectation ω ρ X • (1 : B.Alg)) *
        (Y - expectation ω ρ Y • (1 : B.Alg)))).im *
      (expectation ω ρ ((X - expectation ω ρ X • (1 : B.Alg)) *
        (Y - expectation ω ρ Y • (1 : B.Alg)))).im ≤
      stateVariance (densityPosMap ω ρ hρ_cent hρ) X *
        stateVariance (densityPosMap ω ρ hρ_cent hρ) Y := by
  rcases density_robertson_heisenberg_uncertainty hρ_cent hρ hX hY with ⟨hcomm, _, _, hbound⟩
  refine ⟨?_, hbound⟩
  change ω (ρ * (Complex.I • adOp X Y)) = _
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  exact congrArg (Complex.I * ·) hcomm

/-- Any non-commuting pair `(X, Y)` lower-bounds `spectralDist ω X` inversely by its non-abelian
field-strength norm `‖fieldStrength X Y‖`. -/
private theorem spectralDist_lower_bound_by_fieldStrength (ω : B.Alg →ₚ[ℂ] ℂ) (X Y ρ₁ ρ₂ : B.Alg)
    (hF : fieldStrength X Y ≠ 0) :
    ENNReal.ofReal (‖ω ((ρ₁ - ρ₂) * Y)‖ / ‖fieldStrength X Y‖) ≤ spectralDist ω X ρ₁ ρ₂ := by
  have hnorm : ‖fieldStrength X Y‖ = lipNorm X Y := by
    simp only [fieldStrength, lipNorm, norm_smul, Complex.norm_I, one_mul]
  have hlip : lipNorm X Y ≠ 0 := by
    rw [← hnorm]
    exact norm_ne_zero_iff.mpr hF
  rw [hnorm]
  exact ofReal_div_lipNorm_le_spectralDist ω X ρ₁ ρ₂ Y hlip

/-- Skew-adjointness of `adOp X` under `ω` whenever `X ∈ stateCentralizer ω`. -/
private theorem posMap_adOp_skew {ω : B.Alg →ₚ[ℂ] ℂ} {X : B.Alg} (hX_cent : X ∈ stateCentralizer ω)
    (Y Z : B.Alg) :
    ω (Z * adOp X Y) + ω (adOp X Z * Y) = 0 := by
  simp only [adOp_apply, mul_sub, sub_mul, map_sub]
  have h1 : ω (Z * (X * Y)) = ω ((Z * X) * Y) := by rw [mul_assoc]
  have h2 : ω (Z * (Y * X)) = ω ((X * Z) * Y) := by
    rw [← mul_assoc, ← hX_cent (Z * Y), ← mul_assoc]
  rw [h1, h2]
  abel

/-- For `X, Y ∈ stateCentralizer ω`, `ymCurrent X Y` is `ω`-orthogonal to `fieldStrength X Y`. -/
private theorem posMap_fieldStrength_mul_ymCurrent {ω : B.Alg →ₚ[ℂ] ℂ} {X Y : B.Alg}
    (hX_cent : X ∈ stateCentralizer ω) (hY_cent : Y ∈ stateCentralizer ω) :
    ω (fieldStrength X Y * ymCurrent X Y) = 0 := by
  let F : B.Alg := fieldStrength X Y
  have hF_cent : F ∈ stateCentralizer ω :=
    SMulMemClass.smul_mem Complex.I (sub_mem (mul_mem hX_cent hY_cent) (mul_mem hY_cent hX_cent))
  change ω (F * ((-Complex.I) • (X * F - F * X))) = 0
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_sub, map_sub, ← mul_assoc,
    ← hF_cent (F * X), ← mul_assoc, sub_self, mul_zero]

/-- For any solution of `ymCurrent X Y + ρ = 0` with `X, Y ∈ stateCentralizer ω`,
`expectation ω ρ (fieldStrength X Y) = 0` (on-shell Ward identity). -/
private theorem expectation_fieldStrength_eq_zero_of_sourced_ym {ω : B.Alg →ₚ[ℂ] ℂ}
    {ρ X Y : B.Alg} (hX_cent : X ∈ stateCentralizer ω) (hY_cent : Y ∈ stateCentralizer ω)
    (hsol : ymCurrent X Y + ρ = 0) :
    expectation ω ρ (fieldStrength X Y) = 0 := by
  have hF_cent : fieldStrength X Y ∈ stateCentralizer ω :=
    SMulMemClass.smul_mem Complex.I (sub_mem (mul_mem hX_cent hY_cent) (mul_mem hY_cent hX_cent))
  have hρ : ρ = -ymCurrent X Y := eq_neg_of_add_eq_zero_right hsol
  change ω (ρ * fieldStrength X Y) = 0
  rw [hρ, neg_mul, map_neg, ← hF_cent (ymCurrent X Y),
    posMap_fieldStrength_mul_ymCurrent hX_cent hY_cent, neg_zero]

/-- State-covariant spectral action `hsDistSq ω (D ^ 2) 1 = gnsNormSq ω (D ^ 2 - 1)` measuring the
involution defect of a Dirac operator `D : B.Alg`. -/
noncomputable def spectralAction (ω : B.Alg →ₚ[ℂ] ℂ) (D : B.Alg) : ℝ :=
  hsDistSq ω (D * D) 1

private theorem spectralAction_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (D : B.Alg) :
    0 ≤ spectralAction ω D := gnsNormSq_nonneg ω _

private theorem spectralAction_eq_zero_of_sq_eq_one (ω : B.Alg →ₚ[ℂ] ℂ) {D : B.Alg}
    (hsq : D * D = 1) : spectralAction ω D = 0 := by
  rw [spectralAction, hsDistSq, hsq, sub_self, mul_zero, map_zero, Complex.zero_re]

private theorem spectralAction_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg}
    (hU_cent : U ∈ stateCentralizer ω) (hU : star U * U = 1) (hUR : U * star U = 1) (D : B.Alg) :
    spectralAction ω (U * D * star U) = spectralAction ω D := by
  have hsq : (U * D * star U) * (U * D * star U) - 1 = U * (D * D - 1) * star U := by
    have h2 : (U * D * star U) * (U * D * star U) = U * (D * D) * star U := by
      simp only [mul_assoc]; rw [← mul_assoc (star U) U, hU, one_mul]
    rw [h2, mul_sub, sub_mul, mul_one, hUR]
  change gnsNormSq ω ((U * D * star U) * (U * D * star U) - 1) = gnsNormSq ω (D * D - 1)
  rw [hsq, gnsNormSq_unitary_conj hU_cent hU]

private theorem spectralAction_gaugeTransform {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg}
    (hU_cent : U ∈ stateCentralizer ω) (hU : star U * U = 1) (hUR : U * star U = 1) (D a : B.Alg) :
    spectralAction ω (D + gaugeTransform D U a) = spectralAction ω (D + a) := by
  rw [add_gaugeTransform, spectralAction_unitary_conj hU_cent hU hUR]

/-- Coupled spectral and matter action `spectralAction ω D + (expectation ω ρ D).re`. -/
noncomputable def spectralMatterAction (ω : B.Alg →ₚ[ℂ] ℂ) (ρ D : B.Alg) : ℝ :=
  spectralAction ω D + (expectation ω ρ D).re

/-- Coupled Yang–Mills–Higgs action. -/
noncomputable def ymHiggsAction (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Φ : B.Alg) : ℝ :=
  ymAction ω X Y + ymAction ω Φ X + ymAction ω Φ Y + spectralAction ω Φ

private theorem ymHiggsAction_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg}
    (hU_cent : U ∈ stateCentralizer ω) (hU : star U * U = 1) (hUR : U * star U = 1)
    (X Y Φ : B.Alg) :
    ymHiggsAction ω (U * X * star U) (U * Y * star U) (U * Φ * star U) =
      ymHiggsAction ω X Y Φ := by
  simp only [ymHiggsAction, ymAction_unitary_conj hU_cent hU,
    spectralAction_unitary_conj hU_cent hU hUR]

private theorem ymHiggsAction_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Φ : B.Alg) :
    0 ≤ ymHiggsAction ω X Y Φ := by
  have h1' := ymAction_nonneg ω X Y
  have h2 := ymAction_nonneg ω Φ X
  have h3 := ymAction_nonneg ω Φ Y
  have h4 := spectralAction_nonneg ω Φ
  rw [ymHiggsAction]; linarith

private theorem ymHiggsAction_eq_zero_iff_gnsNormSq_zero (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Φ : B.Alg) :
    ymHiggsAction ω X Y Φ = 0 ↔
      ymAction ω X Y = 0 ∧ ymAction ω Φ X = 0 ∧ ymAction ω Φ Y = 0 ∧
        gnsNormSq ω (Φ * Φ - (1 : B.Alg)) = 0 := by
  constructor
  · intro heq
    have h1' := ymAction_nonneg ω X Y
    have h2 := ymAction_nonneg ω Φ X
    have h3 := ymAction_nonneg ω Φ Y
    have h4 := spectralAction_nonneg ω Φ
    rw [ymHiggsAction] at heq
    exact ⟨by linarith, by linarith, by linarith, by change spectralAction ω Φ = 0; linarith⟩
  · rintro ⟨hz1, hz2, hz3, hpur⟩
    rw [ymHiggsAction, hz1, hz2, hz3]
    change 0 + 0 + 0 + gnsNormSq ω (Φ * Φ - 1) = 0; rw [hpur]; ring

private theorem ymHiggsAction_eq_zero_of_flat_unbroken (ω : B.Alg →ₚ[ℂ] ℂ) {X Y Φ : B.Alg}
    (hXY : Commute X Y) (hΦX : Commute Φ X) (hΦY : Commute Φ Y) (hvac : Φ * Φ = 1) :
    ymHiggsAction ω X Y Φ = 0 := by
  rw [ymHiggsAction, ymAction_eq_zero_of_commute ω hXY, ymAction_eq_zero_of_commute ω hΦX,
    ymAction_eq_zero_of_commute ω hΦY, spectralAction_eq_zero_of_sq_eq_one ω hvac]; ring

/-- Any `ω`-preserving `*-algebra` automorphism preserves `ymAction ω`. -/
private theorem ymAction_aut_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (X Y : B.Alg) :
    ymAction ω (Φ X) (Φ Y) = ymAction ω X Y := by
  rw [ymAction, ymAction, ← aut_fieldStrength, gnsNormSq_aut_of_invariant hinv]

/-- Any `ω`-preserving `*-algebra` automorphism preserves `unifiedAction ω`. -/
private theorem unifiedAction_aut_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (ρ X Y : B.Alg) :
    unifiedAction ω (Φ ρ) (Φ X) (Φ Y) = unifiedAction ω ρ X Y := by
  have hexp : expectation ω (Φ ρ) (Φ Y) = expectation ω ρ Y := by
    change ω (Φ ρ * Φ Y) = ω (ρ * Y); rw [← map_mul, hinv]
  rw [unifiedAction, unifiedAction, ymAction_aut_of_invariant hinv, hexp]

private theorem spectralAction_aut_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (D : B.Alg) :
    spectralAction ω (Φ D) = spectralAction ω D := by
  have hsub : Φ (D * D - 1) = (Φ D) * (Φ D) - 1 := by rw [map_sub, map_mul, map_one]
  change gnsNormSq ω ((Φ D) * (Φ D) - 1) = gnsNormSq ω (D * D - 1)
  rw [← hsub, gnsNormSq_aut_of_invariant hinv]

private theorem spectralMatterAction_aut_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (ρ D : B.Alg) :
    spectralMatterAction ω (Φ ρ) (Φ D) = spectralMatterAction ω ρ D := by
  have hexp : expectation ω (Φ ρ) (Φ D) = expectation ω ρ D := by
    change ω (Φ ρ * Φ D) = ω (ρ * D); rw [← map_mul, hinv]
  rw [spectralMatterAction, spectralMatterAction, spectralAction_aut_of_invariant hinv, hexp]

private theorem ymHiggsAction_aut_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (X Y H : B.Alg) :
    ymHiggsAction ω (Φ X) (Φ Y) (Φ H) = ymHiggsAction ω X Y H := by
  rw [ymHiggsAction, ymHiggsAction, ymAction_aut_of_invariant hinv,
    ymAction_aut_of_invariant hinv, ymAction_aut_of_invariant hinv,
    spectralAction_aut_of_invariant hinv]

/-- Any `ω`-preserving unital `*-endomorphism` `Φ` preserves `unifiedAction ω`, `spectralAction ω`,
`spectralMatterAction ω`, and `ymHiggsAction ω`. -/
private theorem unifiedAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ}
    {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (ρ X Y : B.Alg) :
    unifiedAction ω (Φ ρ) (Φ X) (Φ Y) = unifiedAction ω ρ X Y := by
  have hexp : expectation ω (Φ ρ) (Φ Y) = expectation ω ρ Y := by
    change ω (Φ ρ * Φ Y) = ω (ρ * Y); rw [← map_mul, hinv]
  rw [unifiedAction, unifiedAction, ymAction_starAlgHom_of_invariant hinv, hexp]

private theorem spectralAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ}
    {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (D : B.Alg) :
    spectralAction ω (Φ D) = spectralAction ω D := by
  have hsub : Φ (D * D - 1) = (Φ D) * (Φ D) - 1 := by rw [map_sub, map_mul, map_one]
  change gnsNormSq ω ((Φ D) * (Φ D) - 1) = gnsNormSq ω (D * D - 1)
  rw [← hsub, gnsNormSq_starAlgHom_of_invariant hinv]

private theorem spectralMatterAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ}
    {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (ρ D : B.Alg) :
    spectralMatterAction ω (Φ ρ) (Φ D) = spectralMatterAction ω ρ D := by
  have hexp : expectation ω (Φ ρ) (Φ D) = expectation ω ρ D := by
    change ω (Φ ρ * Φ D) = ω (ρ * D); rw [← map_mul, hinv]
  rw [spectralMatterAction, spectralMatterAction, spectralAction_starAlgHom_of_invariant hinv, hexp]

private theorem ymHiggsAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ}
    {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (X Y H : B.Alg) :
    ymHiggsAction ω (Φ X) (Φ Y) (Φ H) = ymHiggsAction ω X Y H := by
  rw [ymHiggsAction, ymHiggsAction, ymAction_starAlgHom_of_invariant hinv,
    ymAction_starAlgHom_of_invariant hinv, ymAction_starAlgHom_of_invariant hinv,
    spectralAction_starAlgHom_of_invariant hinv]

end StateCovariantUnifiedFieldTheory

section RelativeUnitsUFT

variable {B : BoundedSystem.{u}}

/-- Spectral action `hsDistSq ω (D * D) (D₀ * D₀)` relative to a reference scale `D₀ : B.Alg`,
reducing to `spectralAction ω D` at `D₀ = 1`. -/
noncomputable def relSpectralAction (ω : B.Alg →ₚ[ℂ] ℂ) (D D₀ : B.Alg) : ℝ :=
  hsDistSq ω (D * D) (D₀ * D₀)

/-- Coupled spectral–matter action `relSpectralAction ω D D₀ + Re ω(J D)` relative to `D₀`. -/
noncomputable def relSpectralMatterAction (ω : B.Alg →ₚ[ℂ] ℂ) (J D D₀ : B.Alg) : ℝ :=
  relSpectralAction ω D D₀ + (expectation ω J D).re

/-- Yang–Mills–Higgs action relative to a reference scale `D₀`. -/
noncomputable def relYmHiggsAction (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Φ D₀ : B.Alg) : ℝ :=
  ymAction ω X Y + ymAction ω Φ X + ymAction ω Φ Y + relSpectralAction ω Φ D₀

theorem relSpectralAction_one (ω : B.Alg →ₚ[ℂ] ℂ) (D : B.Alg) :
    relSpectralAction ω D 1 = spectralAction ω D := by
  simp only [relSpectralAction, spectralAction, mul_one]

theorem relYmHiggsAction_one (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Φ : B.Alg) :
    relYmHiggsAction ω X Y Φ 1 = ymHiggsAction ω X Y Φ := by
  simp only [relYmHiggsAction, ymHiggsAction, relSpectralAction_one]

theorem relSpectralAction_eq_zero_of_sq_eq (ω : B.Alg →ₚ[ℂ] ℂ) {D D₀ : B.Alg}
    (h : D * D = D₀ * D₀) : relSpectralAction ω D D₀ = 0 := by
  simp only [relSpectralAction, hsDistSq, h, sub_self, star_zero, mul_zero, map_zero,
    Complex.zero_re]

theorem relSpectralAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ}
    {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (D D₀ : B.Alg) :
    relSpectralAction ω (Φ D) (Φ D₀) = relSpectralAction ω D D₀ := by
  unfold relSpectralAction
  rw [← map_mul, ← map_mul, hsDistSq_starAlgHom_of_invariant hinv]

theorem relYmHiggsAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ}
    {Ψ : B.Alg →⋆ₐ[ℂ] B.Alg} (hinv : ∀ x : B.Alg, ω (Ψ x) = ω x) (X Y Φ D₀ : B.Alg) :
    relYmHiggsAction ω (Ψ X) (Ψ Y) (Ψ Φ) (Ψ D₀) = relYmHiggsAction ω X Y Φ D₀ := by
  unfold relYmHiggsAction
  rw [ymAction_starAlgHom_of_invariant hinv, ymAction_starAlgHom_of_invariant hinv,
    ymAction_starAlgHom_of_invariant hinv, relSpectralAction_starAlgHom_of_invariant hinv]

/-- Quadratic expansion of `relSpectralAction ω D D₀` for self-adjoint `D, D₀`. -/
theorem relSpectralAction_eq_gnsNormSq_sub (ω : B.Alg →ₚ[ℂ] ℂ) {D D₀ : B.Alg}
    (hD : IsSelfAdjoint D) (hD₀ : IsSelfAdjoint D₀) :
    relSpectralAction ω D D₀ =
      gnsNormSq ω (D * D) - (ω (D * D * (D₀ * D₀))).re - (ω (D₀ * D₀ * (D * D))).re +
        gnsNormSq ω (D₀ * D₀) := by
  have hD2 : IsSelfAdjoint (D * D) := by
    change star (D * D) = D * D; rw [star_mul, hD.star_eq]
  have h02 : IsSelfAdjoint (D₀ * D₀) := by
    change star (D₀ * D₀) = D₀ * D₀; rw [star_mul, hD₀.star_eq]
  have hsub_sa : IsSelfAdjoint (D * D - D₀ * D₀) := by
    change star (D * D - D₀ * D₀) = D * D - D₀ * D₀
    rw [star_sub, hD2.star_eq, h02.star_eq]
  have hsq : star (D * D - D₀ * D₀) * (D * D - D₀ * D₀) =
      star (D * D) * (D * D) - D * D * (D₀ * D₀) - D₀ * D₀ * (D * D) +
        star (D₀ * D₀) * (D₀ * D₀) := by
    rw [hsub_sa.star_eq, hD2.star_eq, h02.star_eq]
    simp only [sub_mul, mul_sub]
    abel
  change (ω (star (D * D - D₀ * D₀) * (D * D - D₀ * D₀))).re = _
  rw [hsq, map_add, map_sub, map_sub, Complex.add_re, Complex.sub_re, Complex.sub_re]
  rfl

/-- Under any `ω`-preserving `*-automorphism` `Ψ` with `Ψ D = -D` and `Ψ J = J`, the matter coupling
`expectation ω J D` vanishes by parity and `relSpectralMatterAction` decouples to the pure relative
spectral action `relSpectralAction ω D D₀`. -/
theorem relSpectralMatter_parity_selection {ω : B.Alg →ₚ[ℂ] ℂ} {Ψ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    {J D : B.Alg} (hinv : ∀ x : B.Alg, ω (Ψ x) = ω x)
    (hD : Ψ D = -D) (hJ : Ψ J = J) (D₀ : B.Alg) :
    expectation ω J D = 0 ∧ relSpectralMatterAction ω J D D₀ = relSpectralAction ω D D₀ := by
  have hodd : Ψ (J * D) = -(J * D) := by rw [map_mul, hJ, hD, mul_neg]
  have h0 : expectation ω J D = 0 := posMap_eq_zero_of_aut_odd hinv hodd
  exact ⟨h0, by unfold relSpectralMatterAction; rw [h0, Complex.zero_re, add_zero]⟩

theorem relSpectralMatterAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ}
    {Ψ : B.Alg →⋆ₐ[ℂ] B.Alg} (hinv : ∀ x : B.Alg, ω (Ψ x) = ω x) (J D D₀ : B.Alg) :
    relSpectralMatterAction ω (Ψ J) (Ψ D) (Ψ D₀) = relSpectralMatterAction ω J D D₀ := by
  unfold relSpectralMatterAction expectation
  rw [relSpectralAction_starAlgHom_of_invariant hinv, ← map_mul, hinv]

/-- Linear `L¹` relative spectral action `gnsL1Norm ω (D * D - D₀ * D₀)` gauged from quadratic
`relSpectralAction` via `opSqrt (opAbs _)`. -/
noncomputable def relFracSpectralAction (ω : B.Alg →ₚ[ℂ] ℂ) (D D₀ : B.Alg) : ℝ :=
  gnsL1Norm ω (D * D - D₀ * D₀)

theorem relFracSpectralAction_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (D D₀ : B.Alg) :
    0 ≤ relFracSpectralAction ω D D₀ :=
  gnsL1Norm_nonneg ω _

/-- Gauging `D * D - D₀ * D₀` through `opSqrt (opAbs _)` maps quadratic `gnsNormSq` into linear
`relFracSpectralAction`. -/
theorem gnsNormSq_opSqrt_opAbs_eq_relFracSpectralAction (ω : B.Alg →ₚ[ℂ] ℂ) (D D₀ : B.Alg) :
    gnsNormSq ω (opSqrt (opAbs (D * D - D₀ * D₀))) = relFracSpectralAction ω D D₀ :=
  gnsNormSq_opSqrt_opAbs_eq_gnsL1Norm ω (D * D - D₀ * D₀)

theorem relFracSpectralAction_eq_zero_of_sq_eq (ω : B.Alg →ₚ[ℂ] ℂ) {D D₀ : B.Alg}
    (h : D * D = D₀ * D₀) : relFracSpectralAction ω D D₀ = 0 := by
  unfold relFracSpectralAction
  rw [h, sub_self, gnsL1Norm_zero]

theorem relFracSpectralAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ}
    {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (D D₀ : B.Alg) :
    relFracSpectralAction ω (Φ D) (Φ D₀) = relFracSpectralAction ω D D₀ := by
  unfold relFracSpectralAction
  have hsub : Φ D * Φ D - Φ D₀ * Φ D₀ = Φ (D * D - D₀ * D₀) := by
    rw [map_sub, map_mul, map_mul]
  rw [hsub, gnsL1Norm_starAlgHom_of_invariant hinv]

/-- Continuous Heisenberg evolution generated by a centralizer self-adjoint `H` conserves
`relSpectralAction`. -/
theorem relSpectralAction_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (D D₀ : B.Alg) :
    relSpectralAction ω (heisenbergEvol H hH D) (heisenbergEvol H hH D₀) =
      relSpectralAction ω D D₀ :=
  relSpectralAction_starAlgHom_of_invariant (Φ := (heisenbergEvol H hH).toStarAlgHom)
    (posMap_heisenbergEvol hH_cent hH) D D₀

/-- Continuous Heisenberg evolution generated by a centralizer self-adjoint `H` conserves
`relSpectralMatterAction`. -/
theorem relSpectralMatterAction_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (J D D₀ : B.Alg) :
    relSpectralMatterAction ω (heisenbergEvol H hH J) (heisenbergEvol H hH D)
      (heisenbergEvol H hH D₀) = relSpectralMatterAction ω J D D₀ :=
  relSpectralMatterAction_starAlgHom_of_invariant (Ψ := (heisenbergEvol H hH).toStarAlgHom)
    (posMap_heisenbergEvol hH_cent hH) J D D₀

/-- Continuous Heisenberg evolution generated by a centralizer self-adjoint `H` conserves
`relYmHiggsAction`. -/
theorem relYmHiggsAction_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (X Y Φ D₀ : B.Alg) :
    relYmHiggsAction ω (heisenbergEvol H hH X) (heisenbergEvol H hH Y)
      (heisenbergEvol H hH Φ) (heisenbergEvol H hH D₀) = relYmHiggsAction ω X Y Φ D₀ :=
  relYmHiggsAction_starAlgHom_of_invariant (Ψ := (heisenbergEvol H hH).toStarAlgHom)
    (posMap_heisenbergEvol hH_cent hH) X Y Φ D₀

/-- Continuous Heisenberg evolution generated by a centralizer self-adjoint `H` conserves
`relFracSpectralAction`. -/
theorem relFracSpectralAction_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (D D₀ : B.Alg) :
    relFracSpectralAction ω (heisenbergEvol H hH D) (heisenbergEvol H hH D₀) =
      relFracSpectralAction ω D D₀ :=
  relFracSpectralAction_starAlgHom_of_invariant (Φ := (heisenbergEvol H hH).toStarAlgHom)
    (posMap_heisenbergEvol hH_cent hH) D D₀

/-- `gnsNormSq ω` scales quadratically under `((‖s‖ : ℝ) : ℂ) • ·`. -/
theorem gnsNormSq_rescale (ω : B.Alg →ₚ[ℂ] ℂ) (s x : B.Alg) :
    gnsNormSq ω (((‖s‖ : ℝ) : ℂ) • x) = (‖s‖ * ‖s‖) * gnsNormSq ω x := by
  unfold gnsNormSq
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, ← Complex.ofReal_mul,
    map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

/-- The dimensionless relative spectral action ratio
`relSpectralAction ω D D₀ / gnsNormSq ω (D₀ * D₀)` is invariant under positive rescaling of
`(D, D₀)` by any nonzero element's norm `‖s‖`. -/
theorem relSpectralAction_ratio_rescale (ω : B.Alg →ₚ[ℂ] ℂ) {s : B.Alg} (hs : s ≠ 0)
    (D : B.Alg) {D₀ : B.Alg} (_hD₀ : 0 < gnsNormSq ω (D₀ * D₀)) :
    relSpectralAction ω (((‖s‖ : ℝ) : ℂ) • D) (((‖s‖ : ℝ) : ℂ) • D₀) /
        gnsNormSq ω ((((‖s‖ : ℝ) : ℂ) • D₀) * (((‖s‖ : ℝ) : ℂ) • D₀)) =
      relSpectralAction ω D D₀ / gnsNormSq ω (D₀ * D₀) := by
  have hne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hnum : relSpectralAction ω (((‖s‖ : ℝ) : ℂ) • D) (((‖s‖ : ℝ) : ℂ) • D₀) =
      (‖s‖ * ‖s‖) * (‖s‖ * ‖s‖) * relSpectralAction ω D D₀ := by
    unfold relSpectralAction hsDistSq
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← Complex.ofReal_mul]
    have h := gnsNormSq_rescale ω (((‖s‖ : ℝ) : ℂ) • s) (D * D - D₀ * D₀)
    have hcn : ‖((‖s‖ : ℝ) : ℂ) • s‖ = ‖s‖ * ‖s‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg s)]
    rw [hcn] at h
    exact h
  have hden : gnsNormSq ω ((((‖s‖ : ℝ) : ℂ) • D₀) * (((‖s‖ : ℝ) : ℂ) • D₀)) =
      (‖s‖ * ‖s‖) * (‖s‖ * ‖s‖) * gnsNormSq ω (D₀ * D₀) := by
    rw [smul_mul_smul_comm, ← Complex.ofReal_mul]
    have h := gnsNormSq_rescale ω (((‖s‖ : ℝ) : ℂ) • s) (D₀ * D₀)
    have hcn : ‖((‖s‖ : ℝ) : ℂ) • s‖ = ‖s‖ * ‖s‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg s)]
    rw [hcn] at h
    exact h
  rw [hnum, hden]
  have h4 : (‖s‖ * ‖s‖) * (‖s‖ * ‖s‖) ≠ 0 := mul_ne_zero (mul_ne_zero hne hne) (mul_ne_zero hne hne)
  exact mul_div_mul_left _ _ h4

/-- The dimensionless fractional spectral action ratio
`relFracSpectralAction ω D D₀ / gnsL1Norm ω (D₀ * D₀)` is invariant under positive rescaling of
`(D, D₀)` by any nonzero element's norm `‖s‖`. -/
theorem relFracSpectralAction_ratio_rescale (ω : B.Alg →ₚ[ℂ] ℂ) {s : B.Alg} (hs : s ≠ 0)
    (D : B.Alg) {D₀ : B.Alg} (_hD₀ : 0 < gnsL1Norm ω (D₀ * D₀)) :
    relFracSpectralAction ω (((‖s‖ : ℝ) : ℂ) • D) (((‖s‖ : ℝ) : ℂ) • D₀) /
        gnsL1Norm ω ((((‖s‖ : ℝ) : ℂ) • D₀) * (((‖s‖ : ℝ) : ℂ) • D₀)) =
      relFracSpectralAction ω D D₀ / gnsL1Norm ω (D₀ * D₀) := by
  have hne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hcn : ‖((‖s‖ : ℝ) : ℂ) • s‖ = ‖s‖ * ‖s‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg s)]
  have hnum : relFracSpectralAction ω (((‖s‖ : ℝ) : ℂ) • D) (((‖s‖ : ℝ) : ℂ) • D₀) =
      (‖s‖ * ‖s‖) * relFracSpectralAction ω D D₀ := by
    unfold relFracSpectralAction
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← Complex.ofReal_mul]
    have h := gnsL1Norm_rescale ω (((‖s‖ : ℝ) : ℂ) • s) (D * D - D₀ * D₀)
    rwa [hcn] at h
  have hden : gnsL1Norm ω ((((‖s‖ : ℝ) : ℂ) • D₀) * (((‖s‖ : ℝ) : ℂ) • D₀)) =
      (‖s‖ * ‖s‖) * gnsL1Norm ω (D₀ * D₀) := by
    rw [smul_mul_smul_comm, ← Complex.ofReal_mul]
    have h := gnsL1Norm_rescale ω (((‖s‖ : ℝ) : ℂ) • s) (D₀ * D₀)
    rwa [hcn] at h
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (mul_ne_zero hne hne)

/-- For nonnegative `a, a₀`, replacing `(a, a₀)` by `(opSqrt a, opSqrt a₀)` gauges
`relSpectralAction` down to `hsDistSq ω a a₀`. -/
theorem relSpectralAction_opSqrt (ω : B.Alg →ₚ[ℂ] ℂ) {a a₀ : B.Alg}
    (ha : (0 : B.Alg) ≤ a) (ha₀ : (0 : B.Alg) ≤ a₀) :
    relSpectralAction ω (opSqrt a) (opSqrt a₀) = hsDistSq ω a a₀ := by
  unfold relSpectralAction
  rw [opSqrt_mul_self ha, opSqrt_mul_self ha₀]

/-- Replacing `(D, D₀)` by `(opSqrt (opAbs D), opSqrt (opAbs D₀))` gauges the inner quadratic
exponent of `relSpectralAction` down to `hsDistSq ω (opAbs D) (opAbs D₀)`. -/
theorem relSpectralAction_opSqrt_opAbs (ω : B.Alg →ₚ[ℂ] ℂ) (D D₀ : B.Alg) :
    relSpectralAction ω (opSqrt (opAbs D)) (opSqrt (opAbs D₀)) =
      hsDistSq ω (opAbs D) (opAbs D₀) :=
  relSpectralAction_opSqrt ω (opAbs_nonneg D) (opAbs_nonneg D₀)

/-- Replacing `(D, D₀)` by `(opSqrt (opAbs D), opSqrt (opAbs D₀))` gauges the inner quadratic
exponent of `relFracSpectralAction` down to `gnsL1Norm ω (opAbs D - opAbs D₀)`. -/
theorem relFracSpectralAction_opSqrt_opAbs (ω : B.Alg →ₚ[ℂ] ℂ) (D D₀ : B.Alg) :
    relFracSpectralAction ω (opSqrt (opAbs D)) (opSqrt (opAbs D₀)) =
      gnsL1Norm ω (opAbs D - opAbs D₀) := by
  unfold relFracSpectralAction
  rw [opSqrt_mul_self (opAbs_nonneg D), opSqrt_mul_self (opAbs_nonneg D₀)]

/-- Applying `opSqrt` twice gauges `relSpectralAction` to operator Hellinger distance
`hellingerDistSq ω a a₀`. -/
theorem relSpectralAction_opSqrt_opSqrt (ω : B.Alg →ₚ[ℂ] ℂ) (a a₀ : B.Alg) :
    relSpectralAction ω (opSqrt (opSqrt a)) (opSqrt (opSqrt a₀)) =
      hellingerDistSq ω a a₀ :=
  relSpectralAction_opSqrt ω (opSqrt_nonneg a) (opSqrt_nonneg a₀)

/-- Independent positive field redefinitions `(X, Y, Φ, D₀) ↦ (‖sX‖ X, ‖sY‖ Y, ‖sΦ‖ Φ, ‖sΦ‖ D₀)`
(`sX, sY, sΦ ≠ 0`) span the 3-parameter coupling orbit `(c₁, c₂, c₃, c₄)` constrained by
`c₂ * c₃ = c₁ * c₄`. -/
theorem relYmHiggsAction_field_redef (ω : B.Alg →ₚ[ℂ] ℂ) {sX sY sΦ : B.Alg}
    (hsX : sX ≠ 0) (hsY : sY ≠ 0) (hsΦ : sΦ ≠ 0) (X Y Φ D₀ : B.Alg) :
    relYmHiggsAction ω (((‖sX‖ : ℝ) : ℂ) • X) (((‖sY‖ : ℝ) : ℂ) • Y)
        (((‖sΦ‖ : ℝ) : ℂ) • Φ) (((‖sΦ‖ : ℝ) : ℂ) • D₀) =
      (‖sX‖ * ‖sY‖) * (‖sX‖ * ‖sY‖) * ymAction ω X Y +
      (‖sΦ‖ * ‖sX‖) * (‖sΦ‖ * ‖sX‖) * ymAction ω Φ X +
      (‖sΦ‖ * ‖sY‖) * (‖sΦ‖ * ‖sY‖) * ymAction ω Φ Y +
      (‖sΦ‖ * ‖sΦ‖) * (‖sΦ‖ * ‖sΦ‖) * relSpectralAction ω Φ D₀ := by
  unfold relYmHiggsAction
  rw [ymAction_rescale ω hsX hsY, ymAction_rescale ω hsΦ hsX, ymAction_rescale ω hsΦ hsY]
  have hS : relSpectralAction ω (((‖sΦ‖ : ℝ) : ℂ) • Φ) (((‖sΦ‖ : ℝ) : ℂ) • D₀) =
      (‖sΦ‖ * ‖sΦ‖) * (‖sΦ‖ * ‖sΦ‖) * relSpectralAction ω Φ D₀ := by
    unfold relSpectralAction hsDistSq
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← Complex.ofReal_mul]
    have h := gnsNormSq_rescale ω (((‖sΦ‖ : ℝ) : ℂ) • sΦ) (Φ * Φ - D₀ * D₀)
    have hcn : ‖((‖sΦ‖ : ℝ) : ℂ) • sΦ‖ = ‖sΦ‖ * ‖sΦ‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg sΦ)]
    rwa [hcn] at h
  rw [hS]

/-- The dimensionless Yang–Mills–Higgs ratio `relYmHiggsAction ω X Y Φ D₀ / gnsNormSq ω (D₀ * D₀)`
is invariant under uniform positive rescaling of `(X, Y, Φ, D₀)` by any nonzero element's norm
`‖s‖`. -/
theorem relYmHiggsAction_ratio_rescale (ω : B.Alg →ₚ[ℂ] ℂ) {s : B.Alg} (hs : s ≠ 0)
    (X Y Φ : B.Alg) {D₀ : B.Alg} (_hD₀ : 0 < gnsNormSq ω (D₀ * D₀)) :
    relYmHiggsAction ω (((‖s‖ : ℝ) : ℂ) • X) (((‖s‖ : ℝ) : ℂ) • Y)
        (((‖s‖ : ℝ) : ℂ) • Φ) (((‖s‖ : ℝ) : ℂ) • D₀) /
      gnsNormSq ω ((((‖s‖ : ℝ) : ℂ) • D₀) * (((‖s‖ : ℝ) : ℂ) • D₀)) =
    relYmHiggsAction ω X Y Φ D₀ / gnsNormSq ω (D₀ * D₀) := by
  have hne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hnum : relYmHiggsAction ω (((‖s‖ : ℝ) : ℂ) • X) (((‖s‖ : ℝ) : ℂ) • Y)
      (((‖s‖ : ℝ) : ℂ) • Φ) (((‖s‖ : ℝ) : ℂ) • D₀) =
      (‖s‖ * ‖s‖) * (‖s‖ * ‖s‖) * relYmHiggsAction ω X Y Φ D₀ := by
    rw [relYmHiggsAction_field_redef ω hs hs hs]
    unfold relYmHiggsAction
    ring
  have hden : gnsNormSq ω ((((‖s‖ : ℝ) : ℂ) • D₀) * (((‖s‖ : ℝ) : ℂ) • D₀)) =
      (‖s‖ * ‖s‖) * (‖s‖ * ‖s‖) * gnsNormSq ω (D₀ * D₀) := by
    rw [smul_mul_smul_comm, ← Complex.ofReal_mul]
    have h := gnsNormSq_rescale ω (((‖s‖ : ℝ) : ℂ) • s) (D₀ * D₀)
    have hcn : ‖((‖s‖ : ℝ) : ℂ) • s‖ = ‖s‖ * ‖s‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg s)]
    rwa [hcn] at h
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hne hne) (mul_ne_zero hne hne))

end RelativeUnitsUFT

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a normalized state `ω` and a nonzero self-adjoint centralizer
fluctuation `J` obeying closed-universe Gauss neutrality `ω J = 0`. -/
theorem exists_neutral_centralizer_fluctuation :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (J : B.Alg),
      ω 1 = 1 ∧ IsSelfAdjoint J ∧ J ≠ 0 ∧ J ∈ stateCentralizer ω ∧ ω J = 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, _, _, Z, hω1, _, _, _, _, hZ_cent, _, _, hZ_sa, _, _, hZsq, _, _, _, _, _, _, _, _,
      _, _, _, _, hωZ⟩
  have hZne : Z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hZsq
    exact zero_ne_one hZsq
  exact ⟨ω, Z, hω1, hZ_sa, hZne, hZ_cent, hωZ⟩
/-- Every `BoundedSystem` admits a normalized state `ω`, orthogonal centralizer horizon projections
`P₁, P₂` (`P₁ * P₂ = 0`, `P₁ + P₂ = 1`) with equal positive holographic weights and uniform horizon
states `ρ₁, ρ₂` saturating `(ω P).re * gnsNormSq ω ρ = 1`, together with localized non-abelian gauge
fields `(H₁, X₁)` in `P₁` and `(H₂, X₂)` in `P₂` that decouple across `P₁, P₂`. -/
theorem exists_multiscale_holographic_gauge_net :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P₁ P₂ : B.Alg) (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂)
      (ρ₁ ρ₂ H₁ X₁ H₂ X₂ : B.Alg),
      ω 1 = 1 ∧
      P₁ ∈ stateCentralizer ω ∧ P₂ ∈ stateCentralizer ω ∧
      P₁ * P₂ = 0 ∧ P₁ + P₂ = 1 ∧
      (ω P₁).re = (ω P₂).re ∧ 0 < (ω P₁).re ∧
      IsDensityState ω ρ₁ ∧ P₁ * ρ₁ = ρ₁ ∧ (ω P₁).re * gnsNormSq ω ρ₁ = 1 ∧
      hsDistSq ω ρ₁ ((((ω P₁).re⁻¹ : ℝ) : ℂ) • P₁) = 0 ∧
      IsDensityState ω ρ₂ ∧ P₂ * ρ₂ = ρ₂ ∧ (ω P₂).re * gnsNormSq ω ρ₂ = 1 ∧
      hsDistSq ω ρ₂ ((((ω P₂).re⁻¹ : ℝ) : ℂ) • P₂) = 0 ∧
      H₁ ∈ localizedSubalgebra P₁ hP₁ ∧ X₁ ∈ localizedSubalgebra P₁ hP₁ ∧
      fieldStrength H₁ X₁ ≠ 0 ∧
      fieldStrength H₁ X₁ ∈ localizedSubalgebra P₁ hP₁ ∧
      ymCurrent H₁ X₁ ∈ localizedSubalgebra P₁ hP₁ ∧
      H₂ ∈ localizedSubalgebra P₂ hP₂ ∧ X₂ ∈ localizedSubalgebra P₂ hP₂ ∧
      fieldStrength H₂ X₂ ≠ 0 ∧
      fieldStrength H₂ X₂ ∈ localizedSubalgebra P₂ hP₂ ∧
      ymCurrent H₂ X₂ ∈ localizedSubalgebra P₂ hP₂ ∧
      fieldStrength H₁ X₂ = 0 ∧ ymCurrent H₁ X₂ = 0 ∧ ymAction ω H₁ X₂ = 0 := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, α, P₁, P₂, e, _, hω1, _, _, _, _, _,
      hP₁, hP₂, hP₁₂, hPsum, he_star, hstar_e, he_sq, hP₁_cent, hP₂_cent, _,
      hωeq, hωP₁_pos, _, hωP₂_pos, _, hP₁α, hP₂α, _, hωP₁α, hωP₂α, _⟩
  have hproj_eq : ∀ {E : B.Alg}, IsProjection E → ω E = ((ω E).re : ℂ) := fun {E} hE ↦ by
    have hnn : (0 : ℂ) ≤ ω E := by
      have h0 : (0 : B.Alg) ≤ star E * E := star_mul_self_nonneg E
      rw [hE.2.star_eq, hE.1] at h0; exact posMap_nonneg ω h0
    exact Complex.ext rfl (by simp [(Complex.le_def.mp hnn).2.symm])
  have hmk_ds : ∀ {E : B.Alg}, IsProjection E → E ∈ stateCentralizer ω → 0 < (ω E).re →
      IsDensityState ω ((((ω E).re⁻¹ : ℝ) : ℂ) • E) := fun {E} hE hEc hEpos ↦ by
    refine ⟨SMulMemClass.smul_mem _ hEc, ?_, ?_⟩
    · let r : ℂ := ((Real.sqrt (ω E).re⁻¹ : ℝ) : ℂ)
      have hrr : star r * r = (((ω E).re⁻¹ : ℝ) : ℂ) := by
        dsimp only [r]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (inv_nonneg.mpr hEpos.le)]
      have heq : ((((ω E).re⁻¹ : ℝ) : ℂ) • E) = star (r • E) * (r • E) := by
        rw [star_smul, smul_mul_smul_comm, hrr, hE.2.star_eq, hE.1]
      rw [heq]; exact star_mul_self_nonneg _
    · rw [map_smul, hproj_eq hE, Complex.ofReal_re, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hEpos.ne', Complex.ofReal_one]
  let ρ₁ : B.Alg := (((ω P₁).re⁻¹ : ℝ) : ℂ) • P₁
  let ρ₂ : B.Alg := (((ω P₂).re⁻¹ : ℝ) : ℂ) • P₂
  have hds₁ : IsDensityState ω ρ₁ := hmk_ds hP₁ hP₁_cent hωP₁_pos
  have hds₂ : IsDensityState ω ρ₂ := hmk_ds hP₂ hP₂_cent hωP₂_pos
  have hsupp₁ : P₁ * ρ₁ = ρ₁ := by simp only [ρ₁, mul_smul_comm, hP₁.1]
  have hsupp₂ : P₂ * ρ₂ = ρ₂ := by simp only [ρ₂, mul_smul_comm, hP₂.1]
  have hhs₁ : hsDistSq ω ρ₁ ((((ω P₁).re⁻¹ : ℝ) : ℂ) • P₁) = 0 := by
    dsimp only [ρ₁]; simp [hsDistSq]
  have hhs₂ : hsDistSq ω ρ₂ ((((ω P₂).re⁻¹ : ℝ) : ℂ) • P₂) = 0 := by
    dsimp only [ρ₂]; simp [hsDistSq]
  have hsat₁ : (ω P₁).re * gnsNormSq ω ρ₁ = 1 :=
    (posMap_mul_gnsNormSq_eq_one_iff_hsDistSq_zero hP₁ hωP₁_pos
      hds₁.isSelfAdjoint hds₁.2.2 hsupp₁).mpr hhs₁
  have hsat₂ : (ω P₂).re * gnsNormSq ω ρ₂ = 1 :=
    (posMap_mul_gnsNormSq_eq_one_iff_hsDistSq_zero hP₂ hωP₂_pos
      hds₂.isSelfAdjoint hds₂.2.2 hsupp₂).mpr hhs₂
  have hse_sq : star e * star e = 0 := by
    have hs := congrArg star he_sq; simpa [star_mul] using hs
  have hcomm_e : symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e =
      ((-2 : ℂ) * Complex.I) • (P₁ - P₂) := by
    change (e + star e) * (Complex.I • (e - star e)) -
      (Complex.I • (e - star e)) * (e + star e) = _
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have h1 : (e + star e) * (e - star e) = -P₁ + P₂ := by
      simp only [add_mul, mul_sub, he_sq, hse_sq, he_star, hstar_e]; abel
    have h2 : (e - star e) * (e + star e) = P₁ - P₂ := by
      simp only [sub_mul, mul_add, he_sq, hse_sq, he_star, hstar_e]; abel
    rw [h1, h2]
    have halg : (-P₁ + P₂) - (P₁ - P₂) = (-2 : ℂ) • (P₁ - P₂) := by
      rw [neg_smul, two_smul]; abel
    rw [halg, smul_smul, mul_comm Complex.I (-2 : ℂ)]
  have mkCell : ∀ (E : B.Alg) (hE : IsProjection E),
      (∀ x : B.Alg, E * α x = α x * E) →
      (∀ x : B.Alg, ω (E * α x) = ω E * ω x) →
      0 < (ω E).re →
      ∃ H X : B.Alg,
        H ∈ localizedSubalgebra E hE ∧ X ∈ localizedSubalgebra E hE ∧
        fieldStrength H X ≠ 0 ∧
        fieldStrength H X ∈ localizedSubalgebra E hE ∧
        ymCurrent H X ∈ localizedSubalgebra E hE := by
    intro E hE hEα hωEα hωE_pos
    let H : B.Alg := E * α (symGenOf e)
    let X : B.Alg := E * α (fluxGenOf e)
    have hH_loc : H ∈ localizedSubalgebra E hE := by
      have h := corner_mem_localizedSubalgebra hE H
      have hEH : E * H * E = H := by
        dsimp only [H]
        calc E * (E * α (symGenOf e)) * E = E * (α (symGenOf e) * E) := by
              rw [← mul_assoc E E, hE.1, mul_assoc]
          _ = E * α (symGenOf e) := by rw [← hEα, ← mul_assoc, hE.1]
      rwa [hEH] at h
    have hX_loc : X ∈ localizedSubalgebra E hE := by
      have h := corner_mem_localizedSubalgebra hE X
      have hEX : E * X * E = X := by
        dsimp only [X]
        calc E * (E * α (fluxGenOf e)) * E = E * (α (fluxGenOf e) * E) := by
              rw [← mul_assoc E E, hE.1, mul_assoc]
          _ = E * α (fluxGenOf e) := by rw [← hEα, ← mul_assoc, hE.1]
      rwa [hEX] at h
    have hF_ne : fieldStrength H X ≠ 0 := by
      intro h0
      have hcomm : H * X = X * H := ((fieldStrength_eq_zero_iff H X).mp h0).eq
      have hmul : H * X - X * H = ((-2 : ℂ) * Complex.I) • (E * α (P₁ - P₂)) := by
        dsimp only [H, X]
        have hL : (E * α (symGenOf e)) * (E * α (fluxGenOf e)) =
            E * α (symGenOf e * fluxGenOf e) := by
          calc (E * α (symGenOf e)) * (E * α (fluxGenOf e))
              = E * (α (symGenOf e) * E) * α (fluxGenOf e) := by simp only [mul_assoc]
            _ = (E * E) * (α (symGenOf e) * α (fluxGenOf e)) := by
                  rw [← hEα]; simp only [mul_assoc]
            _ = E * α (symGenOf e * fluxGenOf e) := by rw [hE.1, ← map_mul]
        have hR : (E * α (fluxGenOf e)) * (E * α (symGenOf e)) =
            E * α (fluxGenOf e * symGenOf e) := by
          calc (E * α (fluxGenOf e)) * (E * α (symGenOf e))
              = E * (α (fluxGenOf e) * E) * α (symGenOf e) := by simp only [mul_assoc]
            _ = (E * E) * (α (fluxGenOf e) * α (symGenOf e)) := by
                  rw [← hEα]; simp only [mul_assoc]
            _ = E * α (fluxGenOf e * symGenOf e) := by rw [hE.1, ← map_mul]
        rw [hL, hR, ← mul_sub, ← map_sub, hcomm_e, map_smul, mul_smul_comm]
      rw [hcomm, sub_self] at hmul
      have hzero : E * α (P₁ - P₂) = 0 :=
        (smul_eq_zero.mp hmul.symm).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      have hω0 : ω (E * α (P₁ - P₂) * α P₁) = 0 := by rw [hzero, zero_mul, map_zero]
      have hsub : (P₁ - P₂) * P₁ = P₁ := by
        have hP21 : P₂ * P₁ = 0 := by
          have h := congrArg star hP₁₂
          simpa [star_mul, hP₁.2.star_eq, hP₂.2.star_eq] using h
        rw [sub_mul, hP₁.1, hP21, sub_zero]
      rw [mul_assoc, ← map_mul, hsub, hωEα] at hω0
      have hEne : ω E ≠ 0 := fun h ↦ by
        rw [h, Complex.zero_re] at hωE_pos; exact lt_irrefl 0 hωE_pos
      have hP1ne : ω P₁ ≠ 0 := fun h ↦ by
        rw [h, Complex.zero_re] at hωP₁_pos; exact lt_irrefl 0 hωP₁_pos
      exact mul_ne_zero hEne hP1ne hω0
    exact ⟨H, X, hH_loc, hX_loc, hF_ne,
      fieldStrength_mem_localizedSubalgebra hE hH_loc hX_loc,
      ymCurrent_mem_localizedSubalgebra hE hH_loc hX_loc⟩
  rcases mkCell P₁ hP₁ hP₁α hωP₁α hωP₁_pos with ⟨H₁, X₁, hH₁, hX₁, hF₁, hFloc₁, hJloc₁⟩
  rcases mkCell P₂ hP₂ hP₂α hωP₂α hωP₂_pos with ⟨H₂, X₂, hH₂, hX₂, hF₂, hFloc₂, hJloc₂⟩
  exact ⟨ω, P₁, P₂, hP₁, hP₂, ρ₁, ρ₂, H₁, X₁, H₂, X₂, hω1, hP₁_cent, hP₂_cent, hP₁₂, hPsum,
    by rw [hωeq], hωP₁_pos,
    hds₁, hsupp₁, hsat₁, hhs₁, hds₂, hsupp₂, hsat₂, hhs₂,
    hH₁, hX₁, hF₁, hFloc₁, hJloc₁, hH₂, hX₂, hF₂, hFloc₂, hJloc₂,
    fieldStrength_eq_zero_of_orthogonal_proj hP₁ hP₂ hP₁₂ hH₁ hX₂,
    ymCurrent_eq_zero_of_orthogonal_proj hP₁ hP₂ hP₁₂ hH₁ hX₂,
    ymAction_eq_zero_of_orthogonal_proj ω hP₁ hP₂ hP₁₂ hH₁ hX₂⟩

/-- Every `BoundedSystem` admits complementary orthogonal projections `P, Q` (`P * Q = 0`,
`P + Q = 1`) carrying non-abelian local gauge fields `(H₁, X₁) ∈ localizedSubalgebra P hP` and
`(H₂, X₂) ∈ localizedSubalgebra Q hQ` whose `fieldStrength` and `ymCurrent` remain localized in
their respective subalgebras while all cross-region `fieldStrength`, `ymCurrent`, and `ymAction`
vanish. -/
theorem exists_spacelike_gauge_decoupling :
    ∃ (P Q : B.Alg) (hP : IsProjection P) (hQ : IsProjection Q) (H₁ X₁ H₂ X₂ : B.Alg),
      P * Q = 0 ∧ P + Q = 1 ∧
      H₁ ∈ localizedSubalgebra P hP ∧ X₁ ∈ localizedSubalgebra P hP ∧
      fieldStrength H₁ X₁ ≠ 0 ∧
      fieldStrength H₁ X₁ ∈ localizedSubalgebra P hP ∧
      ymCurrent H₁ X₁ ∈ localizedSubalgebra P hP ∧
      H₂ ∈ localizedSubalgebra Q hQ ∧ X₂ ∈ localizedSubalgebra Q hQ ∧
      fieldStrength H₂ X₂ ≠ 0 ∧
      fieldStrength H₂ X₂ ∈ localizedSubalgebra Q hQ ∧
      ymCurrent H₂ X₂ ∈ localizedSubalgebra Q hQ ∧
      fieldStrength H₁ X₂ = 0 ∧
      ymCurrent H₁ X₂ = 0 ∧
      ∀ ω : B.Alg →ₚ[ℂ] ℂ, ymAction ω H₁ X₂ = 0 := by
  rcases B.exists_multiscale_holographic_gauge_net with ⟨_, P, Q, hP, hQ, _, _, h⟩
  rcases h with ⟨H₁, X₁, H₂, X₂, _, _, _, hPQ, hsum, h⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  rcases h with ⟨hH₁, hX₁, hF₁, hFloc₁, hJloc₁, hH₂, hX₂, hF₂, hFloc₂, hJloc₂, hF12, hJ12, _⟩
  exact ⟨P, Q, hP, hQ, H₁, X₁, H₂, X₂, hPQ, hsum, hH₁, hX₁, hF₁, hFloc₁, hJloc₁,
    hH₂, hX₂, hF₂, hFloc₂, hJloc₂, hF12, hJ12,
    fun ω ↦ ymAction_eq_zero_of_orthogonal_proj ω hP hQ hPQ hH₁ hX₂⟩

/-- Every `BoundedSystem` admits a normalized state, and for every normalized state `ω`, its tracial
gauge centralizer `stateCentralizer ω` is a proper closed `*-subalgebra` of `B.Alg`. -/
theorem exists_state_and_forall_stateCentralizer_lt_top :
    (∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1) ∧
    ∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 → stateCentralizer ω < ⊤ := by
  refine ⟨?_, fun ω hω1 ↦ lt_top_iff_ne_top.mpr fun htop ↦ B.not_exists_tracial_linearMap ?_⟩
  · rcases B.exists_state with ⟨ω, hω1, _⟩
    exact ⟨ω, hω1⟩
  · refine ⟨posMapCLM ω, hω1, fun x y ↦ ?_⟩
    have hx : x ∈ stateCentralizer ω := by
      rw [htop]
      trivial
    exact hx y
/-- Every `BoundedSystem` admits a single Cuntz pair `(s₁, s₂)`, asymmetric RG-fixed state `ω`,
and off-fixed-point state `ψ` simultaneously witnessing Powers-type modular KMS skew-commutation
with `s₁ * star s₂ ∉ stateCentralizer ω`, a positive finite RG scale-metric distance
`1 ≤ rgScaleDist ρ₁ ρ₂ < ⊤`, an interacting forward QFT two-point correlator
`twoPointFwd φ c R (star c)` whose free part vanishes and whose interacting value runs downward
across two RG steps, and coupled non-commuting localized gauge–Dirac generators `X, Y`
(`¬ Commute X Y`, `fieldStrength X Y ≠ 0`) whose `ymAction` runs downward across two RG steps. -/
theorem exists_rg_unified_field_witness :
    ∃ (s₁ s₂ R c X Y ρ₁ ρ₂ : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection R ∧ c * c = 0 ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ ¬ Commute X Y ∧ fieldStrength X Y ≠ 0 ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧ ω ρ₁ = 1 ∧ ω ρ₂ = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ ≠ ψ ∧
      (∀ y : B.Alg,
        ω (s₂ * star s₂) * ω ((s₁ * star s₂) * y) =
          ω (s₁ * star s₁) * ω (y * (s₁ * star s₂))) ∧
      s₁ * star s₂ ∉ stateCentralizer ω ∧
      1 ≤ B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ ∧
      B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ < ⊤ ∧
      let L := B.weightedCoarseMap s₁ s₂ ω
      let ψ₁ := B.rgPullback L ψ
      let ψ₂ := B.rgPullback L ψ₁
      twoPointFwd ψ 0 R (star c) = 0 ∧
      twoPointFwd ω 0 R (star c) = 0 ∧
      0 < (twoPointFwd ω c R (star c)).re ∧
      (twoPointFwd ψ₂ c R (star c)).re = (twoPointFwd ω c R (star c)).re ∧
      (twoPointFwd ω c R (star c)).re < (twoPointFwd ψ₁ c R (star c)).re ∧
      (twoPointFwd ψ₁ c R (star c)).re < (twoPointFwd ψ c R (star c)).re ∧
      0 < ymAction ω X Y ∧
      ymAction ψ₂ X Y = ymAction ω X Y ∧
      ymAction ω X Y < ymAction ψ₁ X Y ∧
      ymAction ψ₁ X Y < ymAction ψ X Y := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, R, ω, ψ, h1, h2, hsum, _, hR, hReq, hω1, hψ1, hw1_pos, hw1_lt_w2, hw2_lt1, hωfix,
      hψ_ne, hωR_pos, hψ2R_eq, hωR_lt_ψ1, hψ1R_lt_ψ⟩
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : P₁ * P₁ = P₁ := by
      dsimp only [P₁]
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    have hprod : P₁ * P₂ = 0 := by
      have h := congrArg (fun u ↦ P₁ * u) hsum
      rw [mul_add, mul_one, hP1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * P₂) * s₂ := by dsimp only [P₁, P₂]; simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  have hP₁_proj : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hP₂P₁ : P₂ * P₁ = 0 := by
    dsimp only [P₁, P₂]
    calc s₂ * star s₂ * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  let w₁ : ℂ := ω P₁
  let w₂ : ℂ := ω P₂
  have hw2_pos : 0 < w₂.re := lt_trans hw1_pos hw1_lt_w2
  have hnn_p : ∀ t : B.Alg, (0 : ℂ) ≤ ω (t * star t) := fun t ↦ by
    have h0 : (0 : B.Alg) ≤ star (star t) * (star t) := star_mul_self_nonneg (star t)
    rw [star_star] at h0
    have hle : ω 0 ≤ ω (t * star t) := ω.monotone h0
    rwa [map_zero] at hle
  have hw₁_eq : w₁ = (w₁.re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₁)).2.symm, w₁, P₁])
  have hw₁_ne : w₁ ≠ 0 := by rw [hw₁_eq]; exact Complex.ofReal_ne_zero.mpr hw1_pos.ne'
  have hw₂_eq : w₂ = (w₂.re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₂)).2.symm, w₂, P₂])
  have hw₂_ne : w₂ ≠ 0 := by rw [hw₂_eq]; exact Complex.ofReal_ne_zero.mpr hw2_pos.ne'
  have hnot_cent : s₁ * star s₂ ∉ stateCentralizer ω := by
    intro hmem
    have heq := hmem (s₂ * star s₁)
    have hl : (s₁ * star s₂) * (s₂ * star s₁) = P₁ := by
      dsimp only [P₁]
      calc (s₁ * star s₂) * (s₂ * star s₁) = s₁ * (star s₂ * s₂) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h2, mul_one]
    have hr : (s₂ * star s₁) * (s₁ * star s₂) = P₂ := by
      dsimp only [P₂]
      calc (s₂ * star s₁) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by
            simp only [mul_assoc]
        _ = s₂ * star s₂ := by rw [h1, mul_one]
    rw [hl, hr] at heq
    exact hw1_lt_w2.ne (congrArg Complex.re heq)
  let ρ₁ : B.Alg := w₁⁻¹ • P₁
  let ρ₂ : B.Alg := w₂⁻¹ • P₂
  have hωρ₁ : ω ρ₁ = 1 := by
    dsimp only [ρ₁]; rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hw₁_ne
  have hωρ₂ : ω ρ₂ = 1 := by
    dsimp only [ρ₂]; rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hw₂_ne
  have hproj_norm_le : ∀ P : B.Alg, IsProjection P → ‖P‖ ≤ 1 := fun P hP ↦ by
    have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
      rw [← CStarRing.norm_star_mul_self, hP.2.star_eq, hP.1]
    nlinarith [norm_nonneg P]
  have hlip_P₁ : B.rgLipNorm s₁ s₂ ω P₁ ≤ 1 := by
    let L := B.weightedCoarseMap s₁ s₂ ω
    have hL1 : L 1 = 1 := B.weightedCoarseMap_one h1 h2 hsum hω1
    have hLP₁ : L P₁ = w₁ • (1 : B.Alg) := by
      dsimp only [L, w₁]; rw [weightedCoarseMap_apply]
      have ha : star s₁ * P₁ * s₁ = 1 := by
        dsimp only [P₁]
        calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = 1 := by rw [h1, mul_one]
      have hb : star s₂ * P₁ * s₂ = 0 := by
        dsimp only [P₁]
        calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul]
      rw [ha, hb, smul_zero, add_zero]
    refine iSup₂_le fun z hz ↦ ?_
    have hmem : z ∈ ({P₁ - w₁ • (1 : B.Alg), 0} : Set B.Alg) := by
      refine hz _ (by simp [w₁]) ?_
      intro u hu
      rcases hu with rfl | rfl
      · right
        change w₁⁻¹ • L (P₁ - w₁ • (1 : B.Alg)) = 0
        rw [map_sub, map_smul, hLP₁, hL1, sub_self, smul_zero]
      · right
        change w₁⁻¹ • L 0 = 0
        rw [map_zero, smul_zero]
    rcases hmem with rfl | rfl
    · rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hw₁_eq]
      have hsplit : P₁ - (w₁.re : ℂ) • (1 : B.Alg) =
          ((1 - w₁.re : ℝ) : ℂ) • P₁ + ((-w₁.re : ℝ) : ℂ) • (1 - P₁) := by
        push_cast; rw [sub_smul, one_smul, neg_smul, smul_sub]; abel
      rw [hsplit]
      have hw1_le1 : w₁.re ≤ 1 := by linarith
      calc ‖((1 - w₁.re : ℝ) : ℂ) • P₁ + ((-w₁.re : ℝ) : ℂ) • (1 - P₁)‖
          ≤ ‖((1 - w₁.re : ℝ) : ℂ) • P₁‖ + ‖((-w₁.re : ℝ) : ℂ) • (1 - P₁)‖ := norm_add_le _ _
        _ = |1 - w₁.re| * ‖P₁‖ + |-w₁.re| * ‖1 - P₁‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ = (1 - w₁.re) * ‖P₁‖ + w₁.re * ‖1 - P₁‖ := by
            rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg hw1_pos.le]
        _ ≤ (1 - w₁.re) * 1 + w₁.re * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hproj_norm_le P₁ hP₁_proj) (by linarith))
              (mul_le_mul_of_nonneg_left (hproj_norm_le (1 - P₁) hP₁_proj.complement) hw1_pos.le)
        _ = 1 := by ring
    · simp
  have hdist_ge : 1 ≤ B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ := by
    have heval : ω ((ρ₁ - ρ₂) * P₁) = 1 := by
      dsimp only [ρ₁, ρ₂]
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, hP₁_proj.1, hP₂P₁, smul_zero, sub_zero,
        map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hw₁_ne
    calc (1 : ENNReal) = ENNReal.ofReal ‖ω ((ρ₁ - ρ₂) * P₁)‖ := by
          rw [heval, norm_one, ENNReal.ofReal_one]
      _ ≤ B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ := le_iSup₂_of_le P₁ hlip_P₁ le_rfl
  have hdist_lt : B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ < ⊤ :=
    (B.rgScaleDist_le_norm_sub hω1 (hωρ₁.trans hωρ₂.symm)).trans_lt ENNReal.ofReal_lt_top
  let c : B.Alg := s₁ * (s₁ * star s₂) * star s₁
  have hc_sq : c * c = 0 := by
    dsimp only [c]
    calc (s₁ * (s₁ * star s₂) * star s₁) * (s₁ * (s₁ * star s₂) * star s₁)
        = s₁ * s₁ * (star s₂ * (star s₁ * s₁) * s₁) * star s₂ * star s₁ := by
          simp only [mul_assoc]
      _ = s₁ * s₁ * (star s₂ * s₁) * star s₂ * star s₁ := by rw [h1, mul_one]
      _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
  have hR_sc : R * star c = 0 := by
    rw [hReq]; dsimp only [c]; rw [star_mul, star_mul, star_mul, star_star, star_star]
    calc s₁ * (s₁ * star s₁) * star s₁ * (s₁ * (s₂ * star s₁ * star s₁))
        = s₁ * s₁ * (star s₁ * (star s₁ * s₁) * s₂) * star s₁ * star s₁ := by
          simp only [mul_assoc]
      _ = s₁ * s₁ * (star s₁ * s₂) * star s₁ * star s₁ := by rw [h1, mul_one]
      _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
  have hR_c_sc : R * c * star c = R := by
    rw [hReq]; dsimp only [c]; rw [star_mul, star_mul, star_mul, star_star, star_star]
    have hmid1 : star s₁ * ((star s₁ * s₁) * s₁) = 1 := by rw [h1, one_mul, h1]
    have hmid2 : star s₂ * ((star s₁ * s₁) * s₂) = 1 := by rw [h1, one_mul, h2]
    calc s₁ * (s₁ * star s₁) * star s₁ * (s₁ * (s₁ * star s₂) * star s₁) *
          (s₁ * (s₂ * star s₁ * star s₁))
        = s₁ * s₁ * (star s₁ * ((star s₁ * s₁) * s₁)) *
            (star s₂ * ((star s₁ * s₁) * s₂)) * star s₁ * star s₁ := by
          simp only [mul_assoc]
      _ = s₁ * (s₁ * star s₁) * star s₁ := by
        rw [hmid1, hmid2, mul_one, mul_one]; simp only [mul_assoc]
  have h2pt : ∀ φ : B.Alg →ₚ[ℂ] ℂ, twoPointFwd φ c R (star c) = φ R := fun φ ↦ by
    unfold twoPointFwd
    rw [dirPropagator_eq_one_add_of_sq_eq_zero hc_sq, mul_add, add_mul, mul_one, hR_sc, zero_add,
      hR_c_sc]
  have hfree : ∀ φ : B.Alg →ₚ[ℂ] ℂ, twoPointFwd φ 0 R (star c) = 0 := fun φ ↦ by
    rw [twoPointFwd_zero, hR_sc, map_zero]
  let u : B.Alg := s₁ * s₁
  have hu_iso : star u * u = 1 := by
    dsimp only [u]; rw [star_mul]
    calc star s₁ * star s₁ * (s₁ * s₁) = star s₁ * (star s₁ * s₁) * s₁ := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, h1]
  have hR_u : R = u * star u := by
    rw [hReq]; dsimp only [u]; rw [star_mul]; simp only [mul_assoc]
  let u₁ : B.Alg := u * s₁
  let u₂ : B.Alg := u * s₂
  have hu1 : star u₁ * u₁ = 1 := by
    dsimp only [u₁]; rw [star_mul]
    calc star s₁ * star u * (u * s₁) = star s₁ * (star u * u) * s₁ := by simp only [mul_assoc]
      _ = 1 := by rw [hu_iso, mul_one, h1]
  have hu2 : star u₂ * u₂ = 1 := by
    dsimp only [u₂]; rw [star_mul]
    calc star s₂ * star u * (u * s₂) = star s₂ * (star u * u) * s₂ := by simp only [mul_assoc]
      _ = 1 := by rw [hu_iso, mul_one, h2]
  have hu12 : star u₁ * u₂ = 0 := by
    dsimp only [u₁, u₂]; rw [star_mul]
    calc star s₁ * star u * (u * s₂) = star s₁ * (star u * u) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hu_iso, mul_one, h12]
  have hu21 : star u₂ * u₁ = 0 := by
    have h := congrArg star hu12; simpa [star_mul, star_star] using h
  let Q₁ : B.Alg := u₁ * star u₁
  let Q₂ : B.Alg := u₂ * star u₂
  let eR : B.Alg := u₁ * star u₂
  have hQsum : Q₁ + Q₂ = R := by
    rw [hR_u]; dsimp only [Q₁, Q₂, u₁, u₂]; rw [star_mul u s₁, star_mul u s₂]
    calc u * s₁ * (star s₁ * star u) + u * s₂ * (star s₂ * star u)
        = u * (s₁ * star s₁ + s₂ * star s₂) * star u := by noncomm_ring
      _ = u * star u := by rw [hsum, mul_one]
  have heR_sq : eR * eR = 0 := by
    dsimp only [eR]
    calc u₁ * star u₂ * (u₁ * star u₂) = u₁ * (star u₂ * u₁) * star u₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hu21, mul_zero, zero_mul]
  have hseR_sq : star eR * star eR = 0 := by
    have h := congrArg star heR_sq; simpa [star_mul] using h
  have heR_seR : eR * star eR = Q₁ := by
    dsimp only [eR, Q₁]; rw [star_mul u₁ (star u₂), star_star]
    calc u₁ * star u₂ * (u₂ * star u₁) = u₁ * (star u₂ * u₂) * star u₁ := by simp only [mul_assoc]
      _ = u₁ * star u₁ := by rw [hu2, mul_one]
  have hseR_eR : star eR * eR = Q₂ := by
    dsimp only [eR, Q₂]; rw [star_mul u₁ (star u₂), star_star]
    calc u₂ * star u₁ * (u₁ * star u₂) = u₂ * (star u₁ * u₁) * star u₂ := by simp only [mul_assoc]
      _ = u₂ * star u₂ := by rw [hu1, mul_one]
  let X : B.Alg := eR + star eR
  let Y : B.Alg := Complex.I • (eR - star eR)
  let Z : B.Alg := Q₁ - Q₂
  have hX_sa : IsSelfAdjoint X := by
    change star (eR + star eR) = eR + star eR; rw [star_add, star_star, add_comm]
  have hY_sa : IsSelfAdjoint Y := by
    change star (Complex.I • (eR - star eR)) = Complex.I • (eR - star eR)
    rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      neg_sub]
  have hZ_sa : IsSelfAdjoint Z := by
    change star (Q₁ - Q₂) = Q₁ - Q₂
    dsimp only [Q₁, Q₂]
    rw [star_sub, star_mul u₁ (star u₁), star_mul u₂ (star u₂), star_star, star_star]
  have hXY : X * Y = (-Complex.I) • Z := by
    dsimp only [X, Y, Z]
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
  have hZsq : Z * Z = R := by
    have hQ1sq : Q₁ * Q₁ = Q₁ := by
      dsimp only [Q₁]
      calc u₁ * star u₁ * (u₁ * star u₁) = u₁ * (star u₁ * u₁) * star u₁ := by
            simp only [mul_assoc]
        _ = u₁ * star u₁ := by rw [hu1, mul_one]
    have hQ2sq : Q₂ * Q₂ = Q₂ := by
      dsimp only [Q₂]
      calc u₂ * star u₂ * (u₂ * star u₂) = u₂ * (star u₂ * u₂) * star u₂ := by
            simp only [mul_assoc]
        _ = u₂ * star u₂ := by rw [hu2, mul_one]
    have hQ12 : Q₁ * Q₂ = 0 := by
      dsimp only [Q₁, Q₂]
      calc u₁ * star u₁ * (u₂ * star u₂) = u₁ * (star u₁ * u₂) * star u₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [hu12, mul_zero, zero_mul]
    have hQ21 : Q₂ * Q₁ = 0 := by
      dsimp only [Q₁, Q₂]
      calc u₂ * star u₂ * (u₁ * star u₁) = u₂ * (star u₂ * u₁) * star u₁ := by
            simp only [mul_assoc]
        _ = 0 := by rw [hu21, mul_zero, zero_mul]
    dsimp only [Z]
    rw [sub_mul, mul_sub, mul_sub, hQ1sq, hQ12, hQ21, hQ2sq, sub_zero, zero_sub, sub_neg_eq_add,
      hQsum]
  have hym : ∀ φ : B.Alg →ₚ[ℂ] ℂ, ymAction φ X Y = 4 * (φ R).re := fun φ ↦ by
    rw [ymAction, hF, gnsNormSq, star_smul, smul_mul_smul_comm, hZ_sa.star_eq, hZsq, map_smul,
      smul_eq_mul]
    have h4 : star (2 : ℂ) * (2 : ℂ) = ((4 : ℝ) : ℂ) := by simp; norm_num
    rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hF_ne : fieldStrength X Y ≠ 0 := by
    intro h0
    have hact0 : ymAction ω X Y = 0 := by rw [ymAction, h0, gnsNormSq]; simp
    rw [hym ω] at hact0
    linarith
  have hnc : ¬ Commute X Y := fun hc ↦ hF_ne ((fieldStrength_eq_zero_iff X Y).mpr hc)
  refine ⟨s₁, s₂, R, c, X, Y, ρ₁, ρ₂, ω, ψ, h1, h2, hsum, hR, hc_sq, hX_sa, hY_sa, hnc, hF_ne,
    hω1, hψ1, hωρ₁, hωρ₂, hωfix, hψ_ne, B.weighted_kms_offdiag_skew h1 h2 hsum hωfix, hnot_cent,
    hdist_ge, hdist_lt, hfree ψ, hfree ω, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2pt ω]; exact hωR_pos
  · rw [h2pt, h2pt]; exact hψ2R_eq
  · rw [h2pt, h2pt]; exact hωR_lt_ψ1
  · rw [h2pt, h2pt]; exact hψ1R_lt_ψ
  · rw [hym ω]; linarith
  · rw [hym, hym, hψ2R_eq]
  · rw [hym, hym]; linarith
  · rw [hym, hym]; linarith
/-- Unification of the full-GNS `θ`-summable `(N, G)` spectral triple (trivial kernel
`Function.Injective R_D`, unbounded inverse `¬ Function.Surjective R_D`, bounded directional
commutators `C_s₁, C_s₂, C_s₁Star, C_s₂Star`, trace-class heat kernel `H_t, τ_t`), Powers modular
KMS skew-commutation and non-centrality, pure-gauge vs curved non-Abelian Connes inner fluctuations
(`‖R_{D + U C_u}‖ = ‖R_D‖ = 1 < ‖R_A‖`, unitary gauge covariance `R_{D + A^u} = U R_A U*`), coupled
non-Abelian Yang–Mills curvature and action shift (`0 < ymAction ω X Y < ymAction ψ_A X Y`),
coupled holographic horizon-capacity back-reaction (`1 < gnsNormSq ψ_A ρ_ψA < gnsNormSq ω ρ_ω`),
spectral-dimension increase, modular-temperature decrease, departure from the frozen-background RG
fixed point, and selection of a distinct self-consistent IR fixed point `ω_A ≠ ω`. -/
theorem exists_full_gns_dynamical_uft_backreaction_witness :
    ∃ (s₁ s₂ P₁ ρ_ω ρ_ψA ρ_ωA u X Y : B.Alg) (ω ψ_A ω_A : B.Alg →ₚ[ℂ] ℂ)
      (Q₀₀ Q₁₀ Q₁₁ Q₁m₁ Q₂₀ R_D R_A U C_s₁ C_s₂ C_s₁Star C_s₂Star C_u C_X C_Y A M :
        ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧
      ω 1 = 1 ∧ ψ_A 1 = 1 ∧ ω_A 1 = 1 ∧
      B.selfConsistentRG s₁ s₂ ω = ω ∧
      B.scaleShiftPullback s₁ s₂ ω = ω ∧
      B.selfConsistentRG s₁ s₂ ω_A = ω_A ∧
      B.scaleShiftPullback s₁ s₂ ω_A = ω_A ∧
      (∀ y : B.Alg, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁)) ∧
      s₁ ∉ stateCentralizer ω ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧ ¬ Function.Surjective R_D ∧
      R_D (gnsCyclicVector ω) = gnsCyclicVector ω ∧
      B.resolventState ω R_D = ω ∧
      ‖R_D‖ = 1 ∧
      (R_D.comp C_s₁).comp R_D = -B.gnsComm ω R_D s₁ ∧
      (R_D.comp C_s₂).comp R_D = -B.gnsComm ω R_D s₂ ∧
      (R_D.comp C_s₁Star).comp R_D = -B.gnsComm ω R_D (star s₁) ∧
      (R_D.comp C_s₂Star).comp R_D = -B.gnsComm ω R_D (star s₂) ∧
      (∀ s : B.Alg, s ≠ 0 →
        ∃ (H_t : ω.GNS →L[ℂ] ω.GNS) (τ_t : B.Alg →ₚ[ℂ] ℂ),
          IsSelfAdjoint H_t ∧
          Function.Injective H_t ∧
          H_t.comp Q₀₀ = Q₀₀ ∧
          ‖H_t.comp Q₁₀‖ =
            NormedSpace.exp (-(‖s‖ * ((‖R_D.comp Q₁₀‖ * ‖R_D.comp Q₁₀‖)⁻¹ - 1))) ∧
          ‖H_t.comp Q₁₁‖ =
            NormedSpace.exp (-(‖s‖ * ((‖R_D.comp Q₁₁‖ * ‖R_D.comp Q₁₁‖)⁻¹ - 1))) ∧
          ‖H_t.comp Q₁m₁‖ =
            NormedSpace.exp (-(‖s‖ * ((‖R_D.comp Q₁m₁‖ * ‖R_D.comp Q₁m₁‖)⁻¹ - 1))) ∧
          ‖H_t.comp Q₂₀‖ =
            NormedSpace.exp (-(‖s‖ * ((‖R_D.comp Q₂₀‖ * ‖R_D.comp Q₂₀‖)⁻¹ - 1))) ∧
          (∀ ξ : ω.GNS, ⟪ξ, H_t (Q₁₀ ξ)⟫_ℂ = ((‖H_t.comp Q₁₀‖ : ℝ) : ℂ) * ⟪ξ, Q₁₀ ξ⟫_ℂ) ∧
          (∀ ξ : ω.GNS, ⟪ξ, H_t (Q₁₁ ξ)⟫_ℂ = ((‖H_t.comp Q₁₁‖ : ℝ) : ℂ) * ⟪ξ, Q₁₁ ξ⟫_ℂ) ∧
          (∀ ξ : ω.GNS, ⟪ξ, H_t (Q₁m₁ ξ)⟫_ℂ = ((‖H_t.comp Q₁m₁‖ : ℝ) : ℂ) * ⟪ξ, Q₁m₁ ξ⟫_ℂ) ∧
          (∀ ξ : ω.GNS, ⟪ξ, H_t (Q₂₀ ξ)⟫_ℂ = ((‖H_t.comp Q₂₀‖ : ℝ) : ℂ) * ⟪ξ, Q₂₀ ξ⟫_ℂ) ∧
          1 < (τ_t 1).re ∧
          (∀ a : B.Alg, 0 ≤ a → (ω a).re ≤ (τ_t a).re) ∧
          (∀ v : ω.GNS, 0 ≤ (⟪v, H_t v⟫_ℂ).re ∧ (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re * (⟪v, v⟫_ℂ).re) ∧
          (∀ a b : B.Alg, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
            (⟪ω.gnsStarAlgHom a (gnsCyclicVector ω),
                H_t (ω.gnsStarAlgHom a (gnsCyclicVector ω))⟫_ℂ +
              ⟪ω.gnsStarAlgHom b (gnsCyclicVector ω),
                H_t (ω.gnsStarAlgHom b (gnsCyclicVector ω))⟫_ℂ).re ≤ (τ_t 1).re)) ∧
      star u = u ∧ u * u = 1 ∧ U = ω.gnsStarAlgHom u ∧
      (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      (R_D.comp C_u).comp R_D = -B.gnsComm ω R_D u ∧
      B.connesFluctResolvent ω R_D (U.comp C_u) = (U.comp R_D).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (U.comp C_u)‖ = ‖R_D‖ ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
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
      ymAction ψ_A X Y = ymAction ω_A X Y ∧
      ω ρ_ω = 1 ∧ ψ_A ρ_ψA = 1 ∧ ω_A ρ_ωA = 1 ∧
      P₁ * ρ_ω = ρ_ω ∧ P₁ * ρ_ψA = ρ_ψA ∧ P₁ * ρ_ωA = ρ_ωA ∧
      (ω P₁).re * gnsNormSq ω ρ_ω = 1 ∧
      (ψ_A P₁).re * gnsNormSq ψ_A ρ_ψA = 1 ∧
      (ω_A P₁).re * gnsNormSq ω_A ρ_ωA = 1 ∧
      1 < gnsNormSq ψ_A ρ_ψA ∧
      gnsNormSq ψ_A ρ_ψA = gnsNormSq ω_A ρ_ωA ∧
      gnsNormSq ψ_A ρ_ψA < gnsNormSq ω ρ_ω ∧
      0 < B.spectralDim s₁ s₂ ω ∧
      B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ_A ∧
      B.spectralDim s₁ s₂ ω_A = B.spectralDim s₁ s₂ ψ_A ∧
      0 < B.modularBeta s₁ s₂ ω_A ∧
      B.modularBeta s₁ s₂ ω_A = B.modularBeta s₁ s₂ ψ_A ∧
      B.modularBeta s₁ s₂ ψ_A < B.modularBeta s₁ s₂ ω := by
  rcases B.exists_full_gns_inner_fluctuation_backreaction_witness with
    ⟨s₁, s₂, u, X, Y, ω, ψ_A, ω_A, h⟩
  rcases h with ⟨Q₀₀, Q₁₀, Q₁₁, Q₁m₁, Q₂₀, R_D, R_A, U, h⟩
  rcases h with ⟨C_s₁, C_s₂, C_s₁Star, C_s₂Star, C_u, C_X, C_Y, A, M, h⟩
  rcases h with ⟨h1, h2, hsum, _, hω1, hωsc, hωsh, hw1_pos, hw1_lt_w2, hw2_lt1, h⟩
  rcases h with ⟨hRD_sa, hRD_inj, hRD_not_surj, hRD_Ω, hRD_state, hRD_norm, h⟩
  rcases h with ⟨hCs₁_id, hCs₂_id, hCs₁Star_id, hCs₂Star_id, _, _, _, _, _, _, htheta, h⟩
  rcases h with ⟨_, hu_star, hu_sq, hU_eq, hU1, hU2, hCu_id, hpg_eq, hpg_norm, h⟩
  rcases h with ⟨hX_eq, hY_eq, hX_sa, hY_sa, hCX_id, hCY_id, h⟩
  rcases h with ⟨hA_sa, hML, hMR, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hAvac, hRD_lt_RA,
    hgauge_eq, hgauge_norm, h⟩
  rcases h with ⟨hψA_eq, hψA1, hψA_p1_gt, hψA_p1_lt_p2, _, h⟩
  rcases h with ⟨hdim_ω_pos, hdim_lt, hβ_ψA_pos, hβ_lt, hnot_frozen, h⟩
  rcases h with ⟨hωA1, hωA_sc, hωA_sh, hωA_ne, hωA_p1, _, hωA_dim, hωA_β, _, _⟩
  let P₁ : B.Alg := s₁ * star s₁
  have hP₁ : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hkms : ∀ y : B.Alg, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁) :=
    (B.weighted_pair_kms h1 h2 hsum hωsc).2.2.2.2.1
  have hnot_cent : s₁ ∉ stateCentralizer ω := by
    intro hc
    have heq := hc (star s₁)
    rw [h1, hω1] at heq
    have hre := congrArg Complex.re heq
    rw [Complex.one_re] at hre
    linarith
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
  let Z : B.Alg := A₁ - A₂
  have hZ_sa : IsSelfAdjoint Z := by
    change star (A₁ - A₂) = A₁ - A₂
    dsimp only [A₁, A₂]
    rw [star_sub, star_mul u₁ (star u₁), star_mul u₂ (star u₂), star_star, star_star]
  have hXY : X * Y = (-Complex.I) • Z := by
    rw [hX_eq, hY_eq, ← heR_eq, ← hseR_eq]; dsimp only [Z]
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
  have hP₁_nonneg : (0 : B.Alg) ≤ P₁ := by
    have hsq : star P₁ * P₁ = P₁ := by rw [hP₁.2.star_eq, hP₁.1]
    rw [← hsq]; exact star_mul_self_nonneg P₁
  have hsat : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), 0 < (φ P₁).re →
      let ρ : B.Alg := (φ P₁)⁻¹ • P₁
      φ ρ = 1 ∧ P₁ * ρ = ρ ∧ gnsNormSq φ ρ = (φ P₁).re⁻¹ ∧ (φ P₁).re * gnsNormSq φ ρ = 1 := by
    intro φ hpos
    have hφP_eq : φ P₁ = ((φ P₁).re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg φ hP₁_nonneg)).2.symm])
    have hφP_ne : φ P₁ ≠ 0 := by rw [hφP_eq]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hinv_eq : (φ P₁)⁻¹ = (((φ P₁).re⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [hφP_eq]
      push_cast; rfl
    have hinv_star : star (φ P₁)⁻¹ = (φ P₁)⁻¹ := by
      rw [hinv_eq, Complex.star_def, Complex.conj_ofReal]
    have hφρ : φ ((φ P₁)⁻¹ • P₁) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφP_ne]
    have hPρ : P₁ * ((φ P₁)⁻¹ • P₁) = (φ P₁)⁻¹ • P₁ := by
      rw [mul_smul_comm, hP₁.1]
    have hgns : gnsNormSq φ ((φ P₁)⁻¹ • P₁) = (φ P₁).re⁻¹ := by
      unfold gnsNormSq
      rw [star_smul, hinv_star, smul_mul_smul_comm, hP₁.2.star_eq, hP₁.1, map_smul, smul_eq_mul,
        hinv_eq, hφP_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.ofReal_re]
      field_simp [hpos.ne']
    exact ⟨hφρ, hPρ, hgns, by rw [hgns, mul_inv_cancel₀ hpos.ne']⟩
  have hψA_p1_pos : 0 < (ψ_A P₁).re := lt_trans hw1_pos hψA_p1_gt
  have hωA_p1_pos : 0 < (ω_A P₁).re := by rw [show ω_A P₁ = ψ_A P₁ from hωA_p1]; exact hψA_p1_pos
  have hsω := hsat ω hw1_pos
  have hsψ := hsat ψ_A hψA_p1_pos
  have hsωA := hsat ω_A hωA_p1_pos
  have hψA_p1_lt1 : (ψ_A P₁).re < 1 := by
    have hs : (ψ_A (s₁ * star s₁)).re + (ψ_A (s₂ * star s₂)).re = 1 := by
      have h := congrArg Complex.re (by rw [← map_add, hsum, hψA1] :
        ψ_A (s₁ * star s₁) + ψ_A (s₂ * star s₂) = 1)
      simpa only [Complex.add_re, Complex.one_re] using h
    linarith
  have hgt1 : 1 < gnsNormSq ψ_A ((ψ_A P₁)⁻¹ • P₁) := by
    rw [hsψ.2.2.1]; exact (one_lt_inv₀ hψA_p1_pos).mpr hψA_p1_lt1
  have heq_gns : gnsNormSq ψ_A ((ψ_A P₁)⁻¹ • P₁) = gnsNormSq ω_A ((ω_A P₁)⁻¹ • P₁) := by
    rw [hsψ.2.2.1, hsωA.2.2.1, show ω_A P₁ = ψ_A P₁ from hωA_p1]
  have hmono := B.horizon_capacity_spectralDim_anti_of_weight_lt h1 h2 hsum hω1 hψA1
    hw1_pos hψA_p1_gt hψA_p1_lt_p2 hsω.2.2.2 hsψ.2.2.2
  exact ⟨s₁, s₂, P₁, (ω P₁)⁻¹ • P₁, (ψ_A P₁)⁻¹ • P₁, (ω_A P₁)⁻¹ • P₁, u, X, Y, ω, ψ_A, ω_A,
    Q₀₀, Q₁₀, Q₁₁, Q₁m₁, Q₂₀, R_D, R_A, U, C_s₁, C_s₂, C_s₁Star, C_s₂Star, C_u, C_X, C_Y, A, M,
    h1, h2, hsum, hP₁, rfl, hω1, hψA1, hωA1, hωsc, hωsh, hωA_sc, hωA_sh, hkms, hnot_cent,
    hRD_sa, hRD_inj, hRD_not_surj, hRD_Ω, hRD_state, hRD_norm,
    hCs₁_id, hCs₂_id, hCs₁Star_id, hCs₂Star_id, htheta,
    hu_star, hu_sq, hU_eq, hU1, hU2, hCu_id, hpg_eq, hpg_norm,
    hX_sa, hY_sa, hnc, hF_ne, hCX_id, hCY_id,
    hA_sa, hML, hMR, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hAvac, hRD_lt_RA,
    hgauge_eq, hgauge_norm, hψA_eq, hnot_frozen, hωA_ne,
    hym_pos, hym_lt, hym_eq,
    hsω.1, hsψ.1, hsωA.1, hsω.2.1, hsψ.2.1, hsωA.2.1,
    hsω.2.2.2, hsψ.2.2.2, hsωA.2.2.2, hgt1, heq_gns, hmono.1,
    hdim_ω_pos, hdim_lt, hωA_dim, by rwa [hωA_β], hωA_β, hβ_lt⟩

/-- The self-consistent coarse-graining map `weightedCoarseMap s₁ s₂ ω` of a Cuntz pair `(s₁, s₂)`
at a fixed state `ω` is a unital, `*-preserving`, `ω`-invariant Kadison–Schwarz channel, and
`H = s₁ s₁* - s₂ s₂*` lies in `stateCentralizer ω`. -/
private theorem weightedCoarseMap_gksl_props {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1) (hωsc : B.selfConsistentRG s₁ s₂ ω = ω)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re) :
    let Φ := B.weightedCoarseMap s₁ s₂ ω
    let H := s₁ * star s₁ - s₂ * star s₂
    Φ 1 = 1 ∧
    (∀ x : B.Alg, star (Φ x) = Φ (star x)) ∧
    (∀ x : B.Alg, ω (Φ x) = ω x) ∧
    (∀ x : B.Alg, Φ (star x) * Φ x ≤ Φ (star x * x)) ∧
    IsSelfAdjoint H ∧
    H ∈ stateCentralizer ω := by
  intro Φ H
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  have hP1_nn : (0 : B.Alg) ≤ P₁ := by
    have h : star (star s₁) * star s₁ = P₁ := by dsimp only [P₁]; rw [star_star]
    rw [← h]; exact star_mul_self_nonneg (star s₁)
  have hP2_nn : (0 : B.Alg) ≤ P₂ := by
    have h : star (star s₂) * star s₂ = P₂ := by dsimp only [P₂]; rw [star_star]
    rw [← h]; exact star_mul_self_nonneg (star s₂)
  let p : ℝ := (ω P₁).re
  let q : ℝ := (ω P₂).re
  have hωP1 : ω P₁ = (p : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg ω hP1_nn)).2.symm])
  have hωP2 : ω P₂ = (q : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg ω hP2_nn)).2.symm])
  have hpq : p + q = 1 := by
    have h := congrArg Complex.re (by rw [← map_add, hsum, hω1] : ω P₁ + ω P₂ = 1)
    simpa only [Complex.add_re, Complex.one_re] using h
  have hP1_idem : P₁ * P₁ = P₁ := by
    dsimp only [P₁]
    calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  have h12 : star s₁ * s₂ = 0 := by
    have hprod : P₁ * P₂ = 0 := by
      have h : P₁ * (P₁ + P₂) = P₁ := by dsimp only [P₁, P₂]; rw [hsum, mul_one]
      rw [mul_add, hP1_idem] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * P₂) * s₂ := by dsimp only [P₁, P₂]; simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  have hΦ1 : Φ 1 = 1 := by
    dsimp only [Φ]
    rw [weightedCoarseMap_apply, mul_one, mul_one, h1, h2, ← add_smul, ← map_add, hsum, hω1,
      one_smul]
  have hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x) := fun x ↦ by
    dsimp only [Φ]
    rw [weightedCoarseMap_apply, weightedCoarseMap_apply, star_add, star_smul, star_smul,
      hωP1, hωP2, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    simp only [star_mul, star_star, mul_assoc]
  have hinv : ∀ x : B.Alg, ω (Φ x) = ω x := fun x ↦ by
    have h := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hωsc
    exact h
  have hKS : ∀ x : B.Alg, Φ (star x) * Φ x ≤ Φ (star x * x) := fun x ↦ by
    let x₁ : B.Alg := star s₁ * x * s₁
    let x₂ : B.Alg := star s₂ * x * s₂
    let a₁ : B.Alg := ((Real.sqrt p : ℝ) : ℂ) • (star s₂ * x * s₁)
    let a₂ : B.Alg := ((Real.sqrt q : ℝ) : ℂ) • (star s₁ * x * s₂)
    let a₃ : B.Alg := ((Real.sqrt (p * q) : ℝ) : ℂ) • (x₁ - x₂)
    have ha1_sq : star a₁ * a₁ = (p : ℂ) • (star s₁ * (star x * x) * s₁ - star x₁ * x₁) := by
      have hsq : star (star s₂ * x * s₁) * (star s₂ * x * s₁) =
          star s₁ * (star x * x) * s₁ - star x₁ * x₁ := by
        have hP2_eq : s₂ * star s₂ = 1 - s₁ * star s₁ := by rw [← hsum]; abel
        dsimp only [x₁]
        calc star (star s₂ * x * s₁) * (star s₂ * x * s₁)
            = star s₁ * star x * (s₂ * star s₂) * x * s₁ := by
                simp only [star_mul, star_star, mul_assoc]
          _ = star s₁ * star x * (1 - s₁ * star s₁) * x * s₁ := by rw [hP2_eq]
          _ = star s₁ * (star x * x) * s₁ - star (star s₁ * x * s₁) * (star s₁ * x * s₁) := by
                simp only [mul_sub, sub_mul, mul_one, star_mul, star_star, mul_assoc]
      dsimp only [a₁]
      rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hw1_pos.le, hsq]
    have ha2_sq : star a₂ * a₂ = (q : ℂ) • (star s₂ * (star x * x) * s₂ - star x₂ * x₂) := by
      have hsq : star (star s₁ * x * s₂) * (star s₁ * x * s₂) =
          star s₂ * (star x * x) * s₂ - star x₂ * x₂ := by
        have hP1_eq : s₁ * star s₁ = 1 - s₂ * star s₂ := by rw [← hsum]; abel
        dsimp only [x₂]
        calc star (star s₁ * x * s₂) * (star s₁ * x * s₂)
            = star s₂ * star x * (s₁ * star s₁) * x * s₂ := by
                simp only [star_mul, star_star, mul_assoc]
          _ = star s₂ * star x * (1 - s₂ * star s₂) * x * s₂ := by rw [hP1_eq]
          _ = star s₂ * (star x * x) * s₂ - star (star s₂ * x * s₂) * (star s₂ * x * s₂) := by
                simp only [mul_sub, sub_mul, mul_one, star_mul, star_star, mul_assoc]
      dsimp only [a₂]
      rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hw2_pos.le, hsq]
    have ha3_sq : star a₃ * a₃ =
        ((p : ℂ) • (star x₁ * x₁) + (q : ℂ) • (star x₂ * x₂)) - Φ (star x) * Φ x := by
      have hΦx : Φ x = (p : ℂ) • x₁ + (q : ℂ) • x₂ := by
        dsimp only [Φ, x₁, x₂]; rw [weightedCoarseMap_apply, hωP1, hωP2]
      have hΦsx : Φ (star x) = (p : ℂ) • star x₁ + (q : ℂ) • star x₂ := by
        rw [← hΦstar, hΦx, star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_ofReal]
      have hp1 : ((p : ℂ) - (p : ℂ) * (p : ℂ)) = ((p * q : ℝ) : ℂ) := by
        push_cast
        rw [show (q : ℂ) = 1 - (p : ℂ) by exact_mod_cast (by linarith only [hpq] : q = 1 - p)]
        ring
      have hq1 : ((q : ℂ) - (q : ℂ) * (q : ℂ)) = ((p * q : ℝ) : ℂ) := by
        push_cast
        rw [show (p : ℂ) = 1 - (q : ℂ) by exact_mod_cast (by linarith only [hpq] : p = 1 - q)]
        ring
      dsimp only [a₃]
      have hsq_sub : star (x₁ - x₂) * (x₁ - x₂) =
          star x₁ * x₁ - star x₁ * x₂ - star x₂ * x₁ + star x₂ * x₂ := by
        rw [star_sub, sub_mul, mul_sub, mul_sub]; abel
      have hmul_Φ : Φ (star x) * Φ x =
          ((p : ℂ) * (p : ℂ)) • (star x₁ * x₁) + ((p : ℂ) * (q : ℂ)) • (star x₁ * x₂) +
          ((p : ℂ) * (q : ℂ)) • (star x₂ * x₁) + ((q : ℂ) * (q : ℂ)) • (star x₂ * x₂) := by
        rw [hΦsx, hΦx, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
          smul_mul_smul_comm, smul_mul_smul_comm]
        rw [show (q : ℂ) * (p : ℂ) = (p : ℂ) * (q : ℂ) by ring]
        abel
      rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hw1_pos hw2_pos).le, hsq_sub, hmul_Φ,
        smul_add, smul_sub, smul_sub]
      rw [show ((p * q : ℝ) : ℂ) • (star x₁ * x₁) = ((p : ℂ) - (p : ℂ) * (p : ℂ)) • (star x₁ * x₁)
            by rw [hp1],
        show ((p * q : ℝ) : ℂ) • (star x₂ * x₂) = ((q : ℂ) - (q : ℂ) * (q : ℂ)) • (star x₂ * x₂)
            by rw [hq1],
        show ((p * q : ℝ) : ℂ) = (p : ℂ) * (q : ℂ) by push_cast; rfl,
        sub_smul, sub_smul]
      abel
    have hdiff : Φ (star x * x) - Φ (star x) * Φ x =
        star a₁ * a₁ + star a₂ * a₂ + star a₃ * a₃ := by
      rw [ha1_sq, ha2_sq, ha3_sq]
      have hΦxx : Φ (star x * x) =
          (p : ℂ) • (star s₁ * (star x * x) * s₁) + (q : ℂ) • (star s₂ * (star x * x) * s₂) := by
        dsimp only [Φ]; rw [weightedCoarseMap_apply, hωP1, hωP2]
      rw [hΦxx, smul_sub, smul_sub]
      abel
    exact sub_nonneg.mp (by
      rw [hdiff]
      exact add_nonneg (add_nonneg (star_mul_self_nonneg a₁) (star_mul_self_nonneg a₂))
        (star_mul_self_nonneg a₃))
  have hH_sa : IsSelfAdjoint H := by
    change star (s₁ * star s₁ - s₂ * star s₂) = s₁ * star s₁ - s₂ * star s₂
    rw [star_sub, star_mul, star_mul, star_star, star_star]
  have hH_cent : H ∈ stateCentralizer ω := by
    have hP1_cent : P₁ ∈ stateCentralizer ω := fun y ↦ by
      have hΦeq : Φ (P₁ * y) = Φ (y * P₁) := by
        dsimp only [Φ, P₁]
        rw [weightedCoarseMap_apply, weightedCoarseMap_apply]
        have hl1 : star s₁ * (s₁ * star s₁ * y) * s₁ = star s₁ * y * s₁ := by
          calc star s₁ * (s₁ * star s₁ * y) * s₁ = (star s₁ * s₁) * star s₁ * y * s₁ := by
                simp only [mul_assoc]
            _ = star s₁ * y * s₁ := by rw [h1, one_mul]
        have hl2 : star s₂ * (s₁ * star s₁ * y) * s₂ = 0 := by
          calc star s₂ * (s₁ * star s₁ * y) * s₂ = (star s₂ * s₁) * star s₁ * y * s₂ := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul, zero_mul, zero_mul]
        have hr1 : star s₁ * (y * (s₁ * star s₁)) * s₁ = star s₁ * y * s₁ := by
          calc star s₁ * (y * (s₁ * star s₁)) * s₁ = star s₁ * y * s₁ * (star s₁ * s₁) := by
                simp only [mul_assoc]
            _ = star s₁ * y * s₁ := by rw [h1, mul_one]
        have hr2 : star s₂ * (y * (s₁ * star s₁)) * s₂ = 0 := by
          calc star s₂ * (y * (s₁ * star s₁)) * s₂ = star s₂ * y * s₁ * (star s₁ * s₂) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h12, mul_zero]
        rw [hl1, hl2, hr1, hr2]
      rw [← hinv (P₁ * y), ← hinv (y * P₁), hΦeq]
    have hP2_cent : P₂ ∈ stateCentralizer ω := by
      have h : P₂ = 1 - P₁ := by dsimp only [P₁, P₂]; rw [← hsum]; abel
      rw [h]; exact sub_mem (one_mem (stateCentralizer ω)) hP1_cent
    exact sub_mem hP1_cent hP2_cent
  exact ⟨hΦ1, hΦstar, hinv, hKS, hH_sa, hH_cent⟩

/-- Open-system GKSL and fractional relaxation of a back-reacted depth-2 non-equilibrium state
`ψ_A` toward its self-consistent IR fixed point `ω_A` under the channel
`Φ_A = weightedCoarseMap s₁ s₂ ω_A` and centralizer Hamiltonian `H_A = s₁ s₁* - s₂ s₂*`. -/
private theorem backreacted_gksl_fractional_relaxation {s₁ s₂ : B.Alg}
    {ψ_A ω_A : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hωA1 : ω_A 1 = 1) (hωA_sc : B.selfConsistentRG s₁ s₂ ω_A = ω_A)
    (hψA1 : ψ_A 1 = 1)
    (hωA_p1 : ω_A (s₁ * star s₁) = ψ_A (s₁ * star s₁))
    (hωA_p2 : ω_A (s₂ * star s₂) = ψ_A (s₂ * star s₂))
    (hp_pos : 0 < (ψ_A (s₁ * star s₁)).re)
    (hp_lt_q : (ψ_A (s₁ * star s₁)).re < (ψ_A (s₂ * star s₂)).re)
    (ha_pos : 0 < (ψ_A (s₁ * (s₁ * star s₁) * star s₁)).re)
    (ha_lt : (ψ_A (s₁ * (s₁ * star s₁) * star s₁)).re <
      (ψ_A (s₁ * star s₁)).re * (ψ_A (s₁ * star s₁)).re) :
    let P₁ := s₁ * star s₁
    let P₂ := s₂ * star s₂
    let P₁₁ := s₁ * P₁ * star s₁
    let P₁₂ := s₁ * P₂ * star s₁
    let Φ_A := B.weightedCoarseMap s₁ s₂ ω_A
    let H_A := P₁ - P₂
    Φ_A 1 = 1 ∧
    (∀ x : B.Alg, star (Φ_A x) = Φ_A (star x)) ∧
    (∀ x : B.Alg, ω_A (Φ_A x) = ω_A x) ∧
    (∀ x : B.Alg, Φ_A (star x) * Φ_A x ≤ Φ_A (star x * x)) ∧
    IsSelfAdjoint H_A ∧
    H_A ∈ stateCentralizer ω_A ∧
    (∀ x : B.Alg, (0 : B.Alg) ≤ carreDuChamp H_A Φ_A x x) ∧
    (∀ x : B.Alg, ω_A (lindbladGen H_A Φ_A x) = 0) ∧
    ψ_A ≠ ω_A ∧
    0 < (ψ_A (lindbladGen H_A Φ_A P₁₁)).re ∧
    (ψ_A (lindbladGen H_A Φ_A P₁₁)).re = (ω_A P₁₁).re - (ψ_A P₁₁).re ∧
    B.rgPullback Φ_A ψ_A ≠ ψ_A ∧
    B.rgPullback Φ_A ψ_A P₁ = ω_A P₁ ∧
    B.rgPullback Φ_A ψ_A P₂ = ω_A P₂ ∧
    B.rgPullback Φ_A ψ_A P₁₁ = ω_A P₁₁ ∧
    B.rgPullback Φ_A ψ_A P₁₂ = ω_A P₁₂ ∧
    ∃ ρ₀ ρ₁ ρ₂ : B.Alg,
      (0 : B.Alg) ≤ ρ₀ ∧ (0 : B.Alg) ≤ ρ₁ ∧ ρ₁ = Φ_A ρ₀ ∧ ρ₂ = Φ_A ρ₁ ∧ ρ₂ = 1 ∧
      ω_A ρ₀ = 1 ∧ ω_A ρ₁ = 1 ∧
      ω_A (ρ₀ * P₁₁) = ψ_A P₁₁ ∧ ω_A (ρ₀ * P₁₂) = ψ_A P₁₂ ∧ ω_A (ρ₀ * P₂) = ψ_A P₂ ∧
      0 < (ω_A (carreDuChamp H_A Φ_A ρ₀ ρ₀)).re ∧
      (ω_A (ρ₀ * lindbladGen H_A Φ_A ρ₀)).re < 0 ∧
      0 < (ω_A (carreDuChamp H_A Φ_A ρ₁ ρ₁)).re ∧
      (ω_A (ρ₁ * lindbladGen H_A Φ_A ρ₁)).re < 0 ∧
      lindbladGen H_A Φ_A ρ₂ = 0 ∧
      carreDuChamp H_A Φ_A ρ₂ ρ₂ = 0 ∧
      opFidelity ω_A ρ₀ 1 < opFidelity ω_A ρ₁ 1 ∧
      opFidelity ω_A ρ₁ 1 < opFidelity ω_A ρ₂ 1 ∧
      opFidelity ω_A ρ₂ 1 = 1 ∧
      hellingerDistSq ω_A ρ₂ 1 = 0 ∧
      0 < hellingerDistSq ω_A ρ₁ 1 ∧
      hellingerDistSq ω_A ρ₁ 1 < hellingerDistSq ω_A ρ₀ 1 ∧
      gnsNormSq ω_A (ρ₂ - 1) = 0 ∧
      0 < gnsNormSq ω_A (ρ₁ - 1) ∧
      gnsNormSq ω_A (ρ₁ - 1) < gnsNormSq ω_A (ρ₀ - 1) ∧
      gnsL1Norm ω_A (ρ₂ - 1) = 0 ∧
      0 < gnsL1Norm ω_A (ρ₁ - 1) ∧
      gnsL1Norm ω_A (ρ₁ - 1) = gnsL1Norm ω_A (ρ₀ - 1) := by
  intro P₁ P₂ P₁₁ P₁₂ Φ_A H_A
  have hq_pos : 0 < (ψ_A P₂).re := lt_trans hp_pos hp_lt_q
  have hωA_p1_pos : 0 < (ω_A P₁).re := by rw [hωA_p1]; exact hp_pos
  have hωA_p2_pos : 0 < (ω_A P₂).re := by rw [hωA_p2]; exact hq_pos
  rcases B.weightedCoarseMap_gksl_props h1 h2 hsum hωA1 hωA_sc hωA_p1_pos hωA_p2_pos with
    ⟨hΦ1, hΦstar, hinv, hKS, hH_sa, hH_cent⟩
  have hP1_idem : P₁ * P₁ = P₁ := by
    dsimp only [P₁]
    calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  have hP2_idem : P₂ * P₂ = P₂ := by
    dsimp only [P₂]
    calc s₂ * star s₂ * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [h2, mul_one]
  have hP1P2 : P₁ * P₂ = 0 := by
    have h : P₁ * (P₁ + P₂) = P₁ := by dsimp only [P₁, P₂]; rw [hsum, mul_one]
    rw [mul_add, hP1_idem] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hP2P1 : P₂ * P₁ = 0 := by
    have h := congrArg star hP1P2
    simpa only [P₁, P₂, star_mul, star_star, star_zero, mul_assoc] using h
  have h12 : star s₁ * s₂ = 0 := by
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * P₂) * s₂ := by dsimp only [P₁, P₂]; simp only [mul_assoc]
      _ = 0 := by rw [hP1P2, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  have hP11_sa : star P₁₁ = P₁₁ := by
    dsimp only [P₁₁, P₁]; simp only [star_mul, star_star, mul_assoc]
  have hP12_sa : star P₁₂ = P₁₂ := by
    dsimp only [P₁₂, P₂]; simp only [star_mul, star_star, mul_assoc]
  have hP1_sa : star P₁ = P₁ := by dsimp only [P₁]; rw [star_mul, star_star]
  have hP2_sa : star P₂ = P₂ := by dsimp only [P₂]; rw [star_mul, star_star]
  have hP11_idem : P₁₁ * P₁₁ = P₁₁ := by
    dsimp only [P₁₁]
    calc s₁ * P₁ * star s₁ * (s₁ * P₁ * star s₁)
        = s₁ * P₁ * (star s₁ * s₁) * P₁ * star s₁ := by simp only [mul_assoc]
      _ = s₁ * (P₁ * P₁) * star s₁ := by rw [h1, mul_one]; simp only [mul_assoc]
      _ = s₁ * P₁ * star s₁ := by rw [hP1_idem]
  have hP12_idem : P₁₂ * P₁₂ = P₁₂ := by
    dsimp only [P₁₂]
    calc s₁ * P₂ * star s₁ * (s₁ * P₂ * star s₁)
        = s₁ * P₂ * (star s₁ * s₁) * P₂ * star s₁ := by simp only [mul_assoc]
      _ = s₁ * (P₂ * P₂) * star s₁ := by rw [h1, mul_one]; simp only [mul_assoc]
      _ = s₁ * P₂ * star s₁ := by rw [hP2_idem]
  have hP11_12 : P₁₁ * P₁₂ = 0 := by
    dsimp only [P₁₁, P₁₂]
    calc s₁ * P₁ * star s₁ * (s₁ * P₂ * star s₁)
        = s₁ * P₁ * (star s₁ * s₁) * P₂ * star s₁ := by simp only [mul_assoc]
      _ = s₁ * (P₁ * P₂) * star s₁ := by rw [h1, mul_one]; simp only [mul_assoc]
      _ = 0 := by rw [hP1P2, mul_zero, zero_mul]
  have hP12_11 : P₁₂ * P₁₁ = 0 := by
    have h := congrArg star hP11_12; rwa [star_mul, hP11_sa, hP12_sa, star_zero] at h
  have hP11_2 : P₁₁ * P₂ = 0 := by
    dsimp only [P₁₁, P₂]
    calc s₁ * P₁ * star s₁ * (s₂ * star s₂) = s₁ * P₁ * (star s₁ * s₂) * star s₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hP2_11 : P₂ * P₁₁ = 0 := by
    have h := congrArg star hP11_2; rwa [star_mul, hP11_sa, hP2_sa, star_zero] at h
  have hP12_2 : P₁₂ * P₂ = 0 := by
    dsimp only [P₁₂, P₂]
    calc s₁ * P₂ * star s₁ * (s₂ * star s₂) = s₁ * P₂ * (star s₁ * s₂) * star s₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hP2_12 : P₂ * P₁₂ = 0 := by
    have h := congrArg star hP12_2; rwa [star_mul, hP12_sa, hP2_sa, star_zero] at h
  have hP11_add_P12 : P₁₁ + P₁₂ = P₁ := by
    dsimp only [P₁₁, P₁₂, P₁, P₂]
    calc s₁ * (s₁ * star s₁) * star s₁ + s₁ * (s₂ * star s₂) * star s₁
        = s₁ * (s₁ * star s₁ + s₂ * star s₂) * star s₁ := by rw [← add_mul, ← mul_add]
      _ = s₁ * star s₁ := by rw [hsum, mul_one]
  have hpart : P₁₁ + P₁₂ + P₂ = 1 := by rw [hP11_add_P12]; exact hsum
  have hproj_nn : ∀ {Q : B.Alg}, Q * Q = Q → star Q = Q → (0 : B.Alg) ≤ Q := fun {Q} hq hs ↦ by
    have h : star Q * Q = Q := by rw [hs, hq]
    rw [← h]; exact star_mul_self_nonneg Q
  have hP1_nn := hproj_nn hP1_idem hP1_sa
  have hP2_nn := hproj_nn hP2_idem hP2_sa
  have hP11_nn := hproj_nn hP11_idem hP11_sa
  have hP12_nn := hproj_nn hP12_idem hP12_sa
  have hreal_val : ∀ (φ : B.Alg →ₚ[ℂ] ℂ) {Q : B.Alg}, (0 : B.Alg) ≤ Q → φ Q = ((φ Q).re : ℂ) :=
    fun φ {_} hQ ↦ Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg φ hQ)).2.symm])
  let p : ℝ := (ψ_A P₁).re
  let q : ℝ := (ψ_A P₂).re
  let a : ℝ := (ψ_A P₁₁).re
  let b : ℝ := (ψ_A P₁₂).re
  have hψP1 : ψ_A P₁ = (p : ℂ) := hreal_val ψ_A hP1_nn
  have hψP2 : ψ_A P₂ = (q : ℂ) := hreal_val ψ_A hP2_nn
  have hψP11 : ψ_A P₁₁ = (a : ℂ) := hreal_val ψ_A hP11_nn
  have hψP12 : ψ_A P₁₂ = (b : ℂ) := hreal_val ψ_A hP12_nn
  have hωP1 : ω_A P₁ = (p : ℂ) := by rw [hωA_p1]; exact hψP1
  have hωP2 : ω_A P₂ = (q : ℂ) := by rw [hωA_p2]; exact hψP2
  have hpq : p + q = 1 := by
    have h := congrArg Complex.re (by rw [← map_add, hsum, hψA1] : ψ_A P₁ + ψ_A P₂ = 1)
    simpa only [Complex.add_re, Complex.one_re] using h
  have hab : a + b = p := by
    have h := congrArg Complex.re (by rw [← map_add, hP11_add_P12] : ψ_A P₁₁ + ψ_A P₁₂ = ψ_A P₁)
    simpa only [Complex.add_re] using h
  have hb_gt : p * q < b := by
    have h1' : p * p + p * q = p := by
      calc p * p + p * q = p * (p + q) := by ring
        _ = p := by rw [hpq, mul_one]
    linarith only [h1', hab, ha_lt]
  have hb_pos : 0 < b := lt_trans (mul_pos hp_pos hq_pos) hb_gt
  have hp_lt1 : p < 1 := by linarith only [hpq, hq_pos]
  have hωA_c11 : ∀ y : B.Alg, ω_A (s₁ * y * star s₁) = ω_A P₁ * ω_A y :=
    (B.weighted_pair_kms h1 h2 hsum hωA_sc).1
  have hωP11 : ω_A P₁₁ = ((p * p : ℝ) : ℂ) := by
    dsimp only [P₁₁]; rw [hωA_c11, hωP1]; push_cast; rfl
  have hωP12 : ω_A P₁₂ = ((p * q : ℝ) : ℂ) := by
    dsimp only [P₁₂]; rw [hωA_c11, hωP1, hωP2]; push_cast; rfl
  have hΦ_P1 : Φ_A P₁ = (p : ℂ) • (1 : B.Alg) := by
    dsimp only [Φ_A, P₁]
    rw [weightedCoarseMap_apply, hωP1]
    have ht1 : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    have ht2 : star s₂ * (s₁ * star s₁) * s₂ = 0 := by
      calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [ht1, ht2, smul_zero, add_zero]
  have hΦ_P2 : Φ_A P₂ = (q : ℂ) • (1 : B.Alg) := by
    dsimp only [Φ_A, P₂]
    rw [weightedCoarseMap_apply, hωP2]
    have ht1 : star s₁ * (s₂ * star s₂) * s₁ = 0 := by
      calc star s₁ * (s₂ * star s₂) * s₁ = (star s₁ * s₂) * (star s₂ * s₁) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul]
    have ht2 : star s₂ * (s₂ * star s₂) * s₂ = 1 := by
      calc star s₂ * (s₂ * star s₂) * s₂ = (star s₂ * s₂) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one]
    rw [ht1, ht2, smul_zero, zero_add]
  have hΦ_P11 : Φ_A P₁₁ = (p : ℂ) • P₁ := by
    dsimp only [Φ_A, P₁₁]
    rw [weightedCoarseMap_apply, hωP1]
    have ht1 : star s₁ * (s₁ * P₁ * star s₁) * s₁ = P₁ := by
      calc star s₁ * (s₁ * P₁ * star s₁) * s₁ = (star s₁ * s₁) * P₁ * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = P₁ := by rw [h1, one_mul, mul_one]
    have ht2 : star s₂ * (s₁ * P₁ * star s₁) * s₂ = 0 := by
      calc star s₂ * (s₁ * P₁ * star s₁) * s₂ = (star s₂ * s₁) * P₁ * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul, zero_mul]
    rw [ht1, ht2, smul_zero, add_zero]
  have hΦ_P12 : Φ_A P₁₂ = (p : ℂ) • P₂ := by
    dsimp only [Φ_A, P₁₂]
    rw [weightedCoarseMap_apply, hωP1]
    have ht1 : star s₁ * (s₁ * P₂ * star s₁) * s₁ = P₂ := by
      calc star s₁ * (s₁ * P₂ * star s₁) * s₁ = (star s₁ * s₁) * P₂ * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = P₂ := by rw [h1, one_mul, mul_one]
    have ht2 : star s₂ * (s₁ * P₂ * star s₁) * s₂ = 0 := by
      calc star s₂ * (s₁ * P₂ * star s₁) * s₂ = (star s₂ * s₁) * P₂ * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul, zero_mul]
    rw [ht1, ht2, smul_zero, add_zero]
  have hH_P11 : innerDeriv H_A P₁₁ = 0 := by
    have hP1_11 : P₁ * P₁₁ = P₁₁ := by
      rw [← hP11_add_P12, add_mul, hP11_idem, hP12_11, add_zero]
    have h11_P1 : P₁₁ * P₁ = P₁₁ := by
      rw [← hP11_add_P12, mul_add, hP11_idem, hP11_12, add_zero]
    simp only [innerDeriv_apply, H_A, sub_mul, mul_sub, hP1_11, h11_P1, hP2_11, hP11_2,
      sub_zero, sub_self, smul_zero]
  have hL_P11 : lindbladGen H_A Φ_A P₁₁ = (p : ℂ) • P₁ - P₁₁ := by
    rw [lindbladGen, hH_P11, zero_add, markovDissipator, hΦ_P11]
  have hψA_L_P11 : (ψ_A (lindbladGen H_A Φ_A P₁₁)).re = (ω_A P₁₁).re - (ψ_A P₁₁).re := by
    rw [hL_P11, map_sub, map_smul, hψP1, hψP11, hωP11, smul_eq_mul]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hψA_L_pos : 0 < (ψ_A (lindbladGen H_A Φ_A P₁₁)).re := by
    rw [hψA_L_P11, hωP11, Complex.ofReal_re]; linarith only [ha_lt]
  have hψA_ne_ωA : ψ_A ≠ ω_A := fun h ↦ by
    have hv := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ (φ P₁₁).re) h
    rw [hωP11, Complex.ofReal_re] at hv; linarith only [hv, ha_lt]
  have hpb_P1 : B.rgPullback Φ_A ψ_A P₁ = ω_A P₁ := by
    rw [rgPullback_apply, hΦ_P1, map_smul, hψA1, smul_eq_mul, mul_one, hωP1]
  have hpb_P2 : B.rgPullback Φ_A ψ_A P₂ = ω_A P₂ := by
    rw [rgPullback_apply, hΦ_P2, map_smul, hψA1, smul_eq_mul, mul_one, hωP2]
  have hpb_P11 : B.rgPullback Φ_A ψ_A P₁₁ = ω_A P₁₁ := by
    rw [rgPullback_apply, hΦ_P11, map_smul, hψP1, smul_eq_mul, hωP11]; push_cast; rfl
  have hpb_P12 : B.rgPullback Φ_A ψ_A P₁₂ = ω_A P₁₂ := by
    rw [rgPullback_apply, hΦ_P12, map_smul, hψP2, smul_eq_mul, hωP12]; push_cast; rfl
  have hpb_ne : B.rgPullback Φ_A ψ_A ≠ ψ_A := fun h ↦ by
    have hv := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ (φ P₁₁).re) h
    rw [hpb_P11, hωP11, Complex.ofReal_re] at hv; linarith only [hv, ha_lt]
  let c₁ : ℝ := a / (p * p)
  let c₂ : ℝ := b / (p * q)
  have hc1_pos : 0 < c₁ := div_pos ha_pos (mul_pos hp_pos hp_pos)
  have hc1_lt1 : c₁ < 1 := (div_lt_one (mul_pos hp_pos hp_pos)).mpr ha_lt
  have hc2_gt1 : 1 < c₂ := (one_lt_div (mul_pos hp_pos hq_pos)).mpr hb_gt
  have hc2_pos : 0 < c₂ := lt_trans zero_lt_one hc2_gt1
  have hc_sum : p * c₁ + q * c₂ = 1 := by
    dsimp only [c₁, c₂]
    have h1' : p * (a / (p * p)) = a / p := by field_simp [hp_pos.ne']
    have h2' : q * (b / (p * q)) = b / p := by
      rw [div_eq_mul_inv, mul_inv, mul_comm q, mul_assoc, mul_assoc p⁻¹,
        inv_mul_cancel₀ hq_pos.ne', mul_one, ← div_eq_mul_inv]
    rw [h1', h2', ← add_div, hab, div_self hp_pos.ne']
  let d₁ : ℝ := p * c₁ + q
  let d₂ : ℝ := p * c₂ + q
  have hd1_pos : 0 < d₁ := by dsimp only [d₁]; positivity
  have hd1_lt1 : d₁ < 1 := by dsimp only [d₁]; nlinarith only [hc1_lt1, hp_pos, hpq]
  have hd2_gt1 : 1 < d₂ := by dsimp only [d₂]; nlinarith only [hc2_gt1, hp_pos, hpq]
  have hd2_pos : 0 < d₂ := lt_trans zero_lt_one hd2_gt1
  have hd_sum : p * d₁ + q * d₂ = 1 := by
    dsimp only [d₁, d₂]
    calc p * (p * c₁ + q) + q * (p * c₂ + q) = p * (p * c₁ + q * c₂) + q * (p + q) := by ring
      _ = 1 := by rw [hc_sum, hpq]; linarith only [hpq]
  let ρ₀ : B.Alg := (c₁ : ℂ) • P₁₁ + (c₂ : ℂ) • P₁₂ + P₂
  let ρ₁ : B.Alg := (d₁ : ℂ) • P₁ + (d₂ : ℂ) • P₂
  have hsmul_proj_nn : ∀ {r : ℝ} {Q : B.Alg}, 0 ≤ r → Q * Q = Q → star Q = Q →
      (0 : B.Alg) ≤ (r : ℂ) • Q := fun {r} {Q} hr hq hs ↦ by
    have h : star (((Real.sqrt r : ℝ) : ℂ) • Q) * (((Real.sqrt r : ℝ) : ℂ) • Q) = (r : ℂ) • Q := by
      rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hr, hs, hq]
    rw [← h]; exact star_mul_self_nonneg _
  have hρ0_nn : (0 : B.Alg) ≤ ρ₀ :=
    add_nonneg (add_nonneg (hsmul_proj_nn hc1_pos.le hP11_idem hP11_sa)
      (hsmul_proj_nn hc2_pos.le hP12_idem hP12_sa)) hP2_nn
  have hρ1_nn : (0 : B.Alg) ≤ ρ₁ :=
    add_nonneg (hsmul_proj_nn hd1_pos.le hP1_idem hP1_sa)
      (hsmul_proj_nn hd2_pos.le hP2_idem hP2_sa)
  have hρ0_sa : IsSelfAdjoint ρ₀ := IsSelfAdjoint.of_nonneg hρ0_nn
  have hρ1_sa : IsSelfAdjoint ρ₁ := IsSelfAdjoint.of_nonneg hρ1_nn
  have hΦ_ρ0 : Φ_A ρ₀ = ρ₁ := by
    dsimp only [ρ₀, ρ₁, d₁, d₂]
    rw [map_add, map_add, map_smul, map_smul, hΦ_P11, hΦ_P12, hΦ_P2]
    rw [show (1 : B.Alg) = P₁ + P₂ from hsum.symm, smul_add, smul_smul, smul_smul]
    push_cast; rw [add_smul, add_smul]
    rw [show (c₁ : ℂ) * (p : ℂ) = (p : ℂ) * (c₁ : ℂ) by ring,
      show (c₂ : ℂ) * (p : ℂ) = (p : ℂ) * (c₂ : ℂ) by ring]
    abel
  have hΦ_ρ1 : Φ_A ρ₁ = 1 := by
    dsimp only [ρ₁]
    rw [map_add, map_smul, map_smul, hΦ_P1, hΦ_P2, smul_smul, smul_smul, ← add_smul]
    have hcoeff : (d₁ : ℂ) * (p : ℂ) + (d₂ : ℂ) * (q : ℂ) = 1 := by
      exact_mod_cast (by linarith only [hd_sum] : d₁ * p + d₂ * q = 1)
    rw [hcoeff, one_smul]
  have hω_ρ0 : ω_A ρ₀ = 1 := by
    dsimp only [ρ₀]
    rw [map_add, map_add, map_smul, map_smul, hωP11, hωP12, hωP2, smul_eq_mul, smul_eq_mul]
    have h1' : (c₁ : ℂ) * ((p * p : ℝ) : ℂ) + (c₂ : ℂ) * ((p * q : ℝ) : ℂ) + (q : ℂ) =
        ((p * (p * c₁ + q * c₂) + q : ℝ) : ℂ) := by push_cast; ring
    rw [h1', hc_sum, mul_one, hpq, Complex.ofReal_one]
  have hω_ρ1 : ω_A ρ₁ = 1 := by rw [← hΦ_ρ0, hinv, hω_ρ0]
  have hρ0_P11 : ω_A (ρ₀ * P₁₁) = ψ_A P₁₁ := by
    dsimp only [ρ₀]
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, hP11_idem, hP12_11, hP2_11,
      smul_zero, add_zero, add_zero, map_smul, hωP11, hψP11, smul_eq_mul]
    have h1' : c₁ * (p * p) = a := div_mul_cancel₀ a (mul_pos hp_pos hp_pos).ne'
    rw [← Complex.ofReal_mul, h1']
  have hρ0_P12 : ω_A (ρ₀ * P₁₂) = ψ_A P₁₂ := by
    dsimp only [ρ₀]
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, hP11_12, hP12_idem, hP2_12,
      smul_zero, zero_add, add_zero, map_smul, hωP12, hψP12, smul_eq_mul]
    have h1' : c₂ * (p * q) = b := div_mul_cancel₀ b (mul_pos hp_pos hq_pos).ne'
    rw [← Complex.ofReal_mul, h1']
  have hρ0_P2 : ω_A (ρ₀ * P₂) = ψ_A P₂ := by
    dsimp only [ρ₀]
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, hP11_2, hP12_2, hP2_idem,
      smul_zero, smul_zero, zero_add, zero_add, hωP2, hψP2]
  have hpart_normSq : ∀ r₁ r₂ r₃ : ℝ,
      gnsNormSq ω_A ((r₁ : ℂ) • P₁₁ + (r₂ : ℂ) • P₁₂ + (r₃ : ℂ) • P₂) =
        p * p * (r₁ * r₁) + p * q * (r₂ * r₂) + q * (r₃ * r₃) := fun r₁ r₂ r₃ ↦ by
    unfold gnsNormSq
    have hst : star ((r₁ : ℂ) • P₁₁ + (r₂ : ℂ) • P₁₂ + (r₃ : ℂ) • P₂) =
        (r₁ : ℂ) • P₁₁ + (r₂ : ℂ) • P₁₂ + (r₃ : ℂ) • P₂ := by
      rw [star_add, star_add, star_smul, star_smul, star_smul, hP11_sa, hP12_sa, hP2_sa]
      simp only [Complex.star_def, Complex.conj_ofReal]
    rw [hst]
    have hsq : ((r₁ : ℂ) • P₁₁ + (r₂ : ℂ) • P₁₂ + (r₃ : ℂ) • P₂) *
        ((r₁ : ℂ) • P₁₁ + (r₂ : ℂ) • P₁₂ + (r₃ : ℂ) • P₂) =
        ((r₁ * r₁ : ℝ) : ℂ) • P₁₁ + ((r₂ * r₂ : ℝ) : ℂ) • P₁₂ + ((r₃ * r₃ : ℝ) : ℂ) • P₂ := by
      simp only [add_mul, mul_add, smul_mul_smul_comm, hP11_idem, hP12_idem, hP2_idem,
        hP11_12, hP12_11, hP11_2, hP2_11, hP12_2, hP2_12, smul_zero, add_zero, zero_add]
      push_cast; rfl
    rw [hsq, map_add, map_add, map_smul, map_smul, map_smul, hωP11, hωP12, hωP2]
    simp only [smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    ring
  have hpart2_normSq : ∀ r₁ r₂ : ℝ,
      gnsNormSq ω_A ((r₁ : ℂ) • P₁ + (r₂ : ℂ) • P₂) = p * (r₁ * r₁) + q * (r₂ * r₂) :=
    fun r₁ r₂ ↦ by
      have heq : (r₁ : ℂ) • P₁ + (r₂ : ℂ) • P₂ =
          (r₁ : ℂ) • P₁₁ + (r₁ : ℂ) • P₁₂ + (r₂ : ℂ) • P₂ := by
        rw [← hP11_add_P12, smul_add]
      rw [heq, hpart_normSq]
      calc p * p * (r₁ * r₁) + p * q * (r₁ * r₁) + q * (r₂ * r₂)
          = p * (p + q) * (r₁ * r₁) + q * (r₂ * r₂) := by ring
        _ = p * (r₁ * r₁) + q * (r₂ * r₂) := by rw [hpq, mul_one]
  have hρ0_sub1 :
      ρ₀ - 1 = ((c₁ - 1 : ℝ) : ℂ) • P₁₁ + ((c₂ - 1 : ℝ) : ℂ) • P₁₂ + ((0 : ℝ) : ℂ) • P₂ := by
    dsimp only [ρ₀]; rw [Complex.ofReal_zero, zero_smul, add_zero]
    conv_lhs => rw [← hpart]
    push_cast; rw [sub_smul, sub_smul, one_smul, one_smul]; abel
  have hρ1_sub1 : ρ₁ - 1 = ((d₁ - 1 : ℝ) : ℂ) • P₁ + ((d₂ - 1 : ℝ) : ℂ) • P₂ := by
    dsimp only [ρ₁]
    conv_lhs => rw [← hsum]
    push_cast; rw [sub_smul, sub_smul, one_smul, one_smul]; abel
  have hL2_ρ0 : gnsNormSq ω_A (ρ₀ - 1) =
      p * p * ((c₁ - 1) * (c₁ - 1)) + p * q * ((c₂ - 1) * (c₂ - 1)) := by
    rw [hρ0_sub1, hpart_normSq]; ring
  have hL2_ρ1 : gnsNormSq ω_A (ρ₁ - 1) = p * gnsNormSq ω_A (ρ₀ - 1) := by
    rw [hρ1_sub1, hpart2_normSq, hL2_ρ0]
    have hd1' : d₁ - 1 = p * (c₁ - 1) := by dsimp only [d₁]; linarith only [hpq]
    have hd2' : d₂ - 1 = p * (c₂ - 1) := by dsimp only [d₂]; linarith only [hpq]
    rw [hd1', hd2']; ring
  have hL2_ρ0_pos : 0 < gnsNormSq ω_A (ρ₀ - 1) := by
    rw [hL2_ρ0]
    have ht1 : 0 < p * p * ((c₁ - 1) * (c₁ - 1)) :=
      mul_pos (mul_pos hp_pos hp_pos) (mul_self_pos.mpr (by linarith only [hc1_lt1]))
    have ht2 : 0 ≤ p * q * ((c₂ - 1) * (c₂ - 1)) :=
      mul_nonneg (mul_pos hp_pos hq_pos).le (mul_self_nonneg _)
    linarith only [ht1, ht2]
  have hL2_ρ1_pos : 0 < gnsNormSq ω_A (ρ₁ - 1) := by rw [hL2_ρ1]; exact mul_pos hp_pos hL2_ρ0_pos
  have hL2_lt : gnsNormSq ω_A (ρ₁ - 1) < gnsNormSq ω_A (ρ₀ - 1) := by
    rw [hL2_ρ1]; nlinarith only [hp_lt1, hL2_ρ0_pos]
  have hL2_ρ2 : gnsNormSq ω_A ((1 : B.Alg) - 1) = 0 := by simp [gnsNormSq]
  have hcdc_decay : ∀ {X : B.Alg}, IsSelfAdjoint X →
      0 < gnsNormSq ω_A (Φ_A X - X) →
      0 < (ω_A (carreDuChamp H_A Φ_A X X)).re ∧
      (ω_A (X * lindbladGen H_A Φ_A X)).re < 0 := fun {X} hX hpos ↦ by
    have hle := gnsNormSq_sub_le_re_posMap_carreDuChamp hH_cent hH_sa hX hinv hΦstar hKS
    have hcdc_pos : 0 < (ω_A (carreDuChamp H_A Φ_A X X)).re := lt_of_lt_of_le hpos hle
    have hsymL : (ω_A (star (lindbladGen H_A Φ_A X) * X)).re =
        (ω_A (X * lindbladGen H_A Φ_A X)).re := by
      have hst : star (X * lindbladGen H_A Φ_A X) = star (lindbladGen H_A Φ_A X) * X := by
        rw [star_mul, hX.star_eq]
      rw [← hst, posMap_star ω_A, Complex.star_def, Complex.conj_re]
    have hcdc_re : (ω_A (carreDuChamp H_A Φ_A X X)).re =
        -((ω_A (X * lindbladGen H_A Φ_A X)).re + (ω_A (X * lindbladGen H_A Φ_A X)).re) := by
      unfold carreDuChamp
      rw [map_sub, map_sub, posMap_lindbladGen_eq_zero hH_cent hinv, hX.star_eq,
        Complex.sub_re, Complex.sub_re, Complex.zero_re, zero_sub, hsymL]
      ring
    exact ⟨hcdc_pos, by linarith only [hcdc_pos, hcdc_re]⟩
  have hdiff0_pos : 0 < gnsNormSq ω_A (Φ_A ρ₀ - ρ₀) := by
    have heq : Φ_A ρ₀ - ρ₀ =
        ((d₁ - c₁ : ℝ) : ℂ) • P₁₁ + ((d₁ - c₂ : ℝ) : ℂ) • P₁₂ + ((d₂ - 1 : ℝ) : ℂ) • P₂ := by
      rw [hΦ_ρ0]; dsimp only [ρ₀, ρ₁]
      rw [← hP11_add_P12, smul_add]; push_cast
      rw [sub_smul, sub_smul, sub_smul, one_smul]; abel
    rw [heq, hpart_normSq]
    have ht3 : 0 < q * ((d₂ - 1) * (d₂ - 1)) :=
      mul_pos hq_pos (mul_self_pos.mpr (by linarith only [hd2_gt1]))
    have ht1 : 0 ≤ p * p * ((d₁ - c₁) * (d₁ - c₁)) :=
      mul_nonneg (mul_pos hp_pos hp_pos).le (mul_self_nonneg _)
    have ht2 : 0 ≤ p * q * ((d₁ - c₂) * (d₁ - c₂)) :=
      mul_nonneg (mul_pos hp_pos hq_pos).le (mul_self_nonneg _)
    linarith only [ht1, ht2, ht3]
  have hdiff1_pos : 0 < gnsNormSq ω_A (Φ_A ρ₁ - ρ₁) := by
    rw [hΦ_ρ1]
    have hneg : gnsNormSq ω_A ((1 : B.Alg) - ρ₁) = gnsNormSq ω_A (ρ₁ - 1) := by
      unfold gnsNormSq
      rw [show (1 : B.Alg) - ρ₁ = -(ρ₁ - 1) by abel, star_neg, neg_mul_neg]
    rw [hneg]; exact hL2_ρ1_pos
  have hdec0 := hcdc_decay hρ0_sa hdiff0_pos
  have hdec1 := hcdc_decay hρ1_sa hdiff1_pos
  have hL_1 : lindbladGen H_A Φ_A (1 : B.Alg) = 0 := lindbladGen_one H_A hΦ1
  have hcdc_1 : carreDuChamp H_A Φ_A (1 : B.Alg) 1 = 0 := by
    unfold carreDuChamp; rw [star_one, mul_one, hL_1, star_zero, zero_mul, mul_zero, sub_zero,
      sub_zero]
  let sρ₀ : B.Alg :=
    ((Real.sqrt c₁ : ℝ) : ℂ) • P₁₁ + ((Real.sqrt c₂ : ℝ) : ℂ) • P₁₂ + P₂
  let sρ₁ : B.Alg :=
    ((Real.sqrt d₁ : ℝ) : ℂ) • P₁ + ((Real.sqrt d₂ : ℝ) : ℂ) • P₂
  have hsqrt_ρ0 : opSqrt ρ₀ = sρ₀ := by
    refine (opSqrt_unique ?_ ?_).symm
    · exact add_nonneg (add_nonneg (hsmul_proj_nn (Real.sqrt_nonneg _) hP11_idem hP11_sa)
        (hsmul_proj_nn (Real.sqrt_nonneg _) hP12_idem hP12_sa)) hP2_nn
    · dsimp only [sρ₀, ρ₀]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        hP11_idem, hP12_idem, hP2_idem, hP11_12, hP12_11, hP11_2, hP2_11, hP12_2, hP2_12,
        smul_zero, add_zero, zero_add]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc1_pos.le,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hc2_pos.le]
  have hsqrt_ρ1 : opSqrt ρ₁ = sρ₁ := by
    refine (opSqrt_unique ?_ ?_).symm
    · exact add_nonneg (hsmul_proj_nn (Real.sqrt_nonneg _) hP1_idem hP1_sa)
        (hsmul_proj_nn (Real.sqrt_nonneg _) hP2_idem hP2_sa)
    · dsimp only [sρ₁, ρ₁]
      simp only [add_mul, mul_add, smul_mul_smul_comm, hP1_idem, hP2_idem, hP1P2, hP2P1,
        smul_zero, add_zero, zero_add]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd1_pos.le,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hd2_pos.le]
  have hfid0 : opFidelity ω_A ρ₀ 1 =
      p * (p * Real.sqrt c₁ + q) + q * (p * Real.sqrt c₂ + q) := by
    unfold opFidelity; rw [hsqrt_ρ0, opSqrt_one, mul_one]; dsimp only [sρ₀]
    rw [map_add, map_add, map_smul, map_smul, hωP11, hωP12, hωP2]
    simp only [smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    calc Real.sqrt c₁ * (p * p) + Real.sqrt c₂ * (p * q) + q
        = Real.sqrt c₁ * (p * p) + Real.sqrt c₂ * (p * q) + q * (p + q) := by rw [hpq, mul_one]
      _ = p * (p * Real.sqrt c₁ + q) + q * (p * Real.sqrt c₂ + q) := by ring
  have hfid1 : opFidelity ω_A ρ₁ 1 = p * Real.sqrt d₁ + q * Real.sqrt d₂ := by
    unfold opFidelity; rw [hsqrt_ρ1, opSqrt_one, mul_one]; dsimp only [sρ₁]
    rw [map_add, map_smul, map_smul, hωP1, hωP2]
    simp only [smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    ring
  have hfid2 : opFidelity ω_A (1 : B.Alg) 1 = 1 := by
    unfold opFidelity; rw [opSqrt_one, mul_one, hωA1, Complex.one_re]
  have hconcave : ∀ x : ℝ, 0 < x → x ≠ 1 → p * Real.sqrt x + q < Real.sqrt (p * x + q) := by
    intro x hx hne
    have hsq_x : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hrt_ne : Real.sqrt x ≠ 1 := fun h ↦ hne (by nlinarith only [h, hsq_x])
    have hgap : 0 < (p * x + q) - (p * Real.sqrt x + q) * (p * Real.sqrt x + q) := by
      have hid : (p * x + q) - (p * Real.sqrt x + q) * (p * Real.sqrt x + q) =
          p * q * ((Real.sqrt x - 1) * (Real.sqrt x - 1)) := by
        calc (p * x + q) - (p * Real.sqrt x + q) * (p * Real.sqrt x + q)
            = (p + q) * (p * (Real.sqrt x * Real.sqrt x) + q) -
                (p * Real.sqrt x + q) * (p * Real.sqrt x + q) := by rw [hpq, one_mul, hsq_x]
          _ = p * q * ((Real.sqrt x - 1) * (Real.sqrt x - 1)) := by ring
      rw [hid]; exact mul_pos (mul_pos hp_pos hq_pos) (mul_self_pos.mpr (sub_ne_zero.mpr hrt_ne))
    have hpxq_pos : 0 < p * x + q := by positivity
    have hsq_pxq : Real.sqrt (p * x + q) * Real.sqrt (p * x + q) = p * x + q :=
      Real.mul_self_sqrt hpxq_pos.le
    nlinarith only [hgap, hsq_pxq, Real.sqrt_nonneg (p * x + q), Real.sqrt_nonneg x, hp_pos, hq_pos]
  have hfid0_lt_fid1 : opFidelity ω_A ρ₀ 1 < opFidelity ω_A ρ₁ 1 := by
    rw [hfid0, hfid1]
    have hlt1 := hconcave c₁ hc1_pos hc1_lt1.ne
    have hlt2 := hconcave c₂ hc2_pos hc2_gt1.ne'
    change p * Real.sqrt c₁ + q < Real.sqrt d₁ at hlt1
    change p * Real.sqrt c₂ + q < Real.sqrt d₂ at hlt2
    nlinarith only [hlt1, hlt2, hp_pos, hq_pos]
  have hfid1_lt_1 : opFidelity ω_A ρ₁ 1 < 1 := by
    rw [hfid1]
    have hsq1 : Real.sqrt d₁ * Real.sqrt d₁ = d₁ := Real.mul_self_sqrt hd1_pos.le
    have hsq2 : Real.sqrt d₂ * Real.sqrt d₂ = d₂ := Real.mul_self_sqrt hd2_pos.le
    have hrt_ne : Real.sqrt d₁ ≠ Real.sqrt d₂ := fun h ↦ by
      have heq : d₁ = d₂ := by rw [← hsq1, ← hsq2, h]
      linarith only [heq, hd1_lt1, hd2_gt1]
    have hgap : 0 < 1 - (p * Real.sqrt d₁ + q * Real.sqrt d₂) *
        (p * Real.sqrt d₁ + q * Real.sqrt d₂) := by
      have hid : 1 - (p * Real.sqrt d₁ + q * Real.sqrt d₂) *
          (p * Real.sqrt d₁ + q * Real.sqrt d₂) =
          p * q * ((Real.sqrt d₁ - Real.sqrt d₂) * (Real.sqrt d₁ - Real.sqrt d₂)) := by
        calc 1 - (p * Real.sqrt d₁ + q * Real.sqrt d₂) * (p * Real.sqrt d₁ + q * Real.sqrt d₂)
            = (p + q) *
                (p * (Real.sqrt d₁ * Real.sqrt d₁) + q * (Real.sqrt d₂ * Real.sqrt d₂)) -
                (p * Real.sqrt d₁ + q * Real.sqrt d₂) * (p * Real.sqrt d₁ + q * Real.sqrt d₂) := by
                rw [hpq, hsq1, hsq2, hd_sum, mul_one]
          _ = p * q * ((Real.sqrt d₁ - Real.sqrt d₂) * (Real.sqrt d₁ - Real.sqrt d₂)) := by ring
      rw [hid]; exact mul_pos (mul_pos hp_pos hq_pos) (mul_self_pos.mpr (sub_ne_zero.mpr hrt_ne))
    nlinarith only [hgap, Real.sqrt_nonneg d₁, Real.sqrt_nonneg d₂, hp_pos, hq_pos]
  have hhell_eq : ∀ {ρ : B.Alg}, (0 : B.Alg) ≤ ρ → ω_A ρ = 1 →
      hellingerDistSq ω_A ρ 1 = 2 * (1 - opFidelity ω_A ρ 1) := fun hρ hωρ ↦ by
    rw [hellingerDistSq_eq_sub_opSqrt_mul ω_A hρ (show (0 : B.Alg) ≤ 1 by simp), hωρ, hωA1,
      Complex.one_re, opSqrt_one, mul_one, one_mul]
    unfold opFidelity; rw [opSqrt_one, mul_one]; ring
  have hhell0 : hellingerDistSq ω_A ρ₀ 1 = 2 * (1 - opFidelity ω_A ρ₀ 1) := hhell_eq hρ0_nn hω_ρ0
  have hhell1 : hellingerDistSq ω_A ρ₁ 1 = 2 * (1 - opFidelity ω_A ρ₁ 1) := hhell_eq hρ1_nn hω_ρ1
  have hhell2 : hellingerDistSq ω_A (1 : B.Alg) 1 = 0 := hellingerDistSq_self ω_A 1
  have hhell1_pos : 0 < hellingerDistSq ω_A ρ₁ 1 := by rw [hhell1]; linarith only [hfid1_lt_1]
  have hhell1_lt_0 : hellingerDistSq ω_A ρ₁ 1 < hellingerDistSq ω_A ρ₀ 1 := by
    rw [hhell0, hhell1]; linarith only [hfid0_lt_fid1]
  have habs0 : opAbs (ρ₀ - 1) =
      ((1 - c₁ : ℝ) : ℂ) • P₁₁ + ((c₂ - 1 : ℝ) : ℂ) • P₁₂ := by
    unfold opAbs
    refine (opSqrt_unique ?_ ?_).symm
    · exact add_nonneg (hsmul_proj_nn (by linarith only [hc1_lt1]) hP11_idem hP11_sa)
        (hsmul_proj_nn (by linarith only [hc2_gt1]) hP12_idem hP12_sa)
    · rw [hρ0_sub1, Complex.ofReal_zero, zero_smul, add_zero]
      have hst : star (((c₁ - 1 : ℝ) : ℂ) • P₁₁ + ((c₂ - 1 : ℝ) : ℂ) • P₁₂) =
          ((c₁ - 1 : ℝ) : ℂ) • P₁₁ + ((c₂ - 1 : ℝ) : ℂ) • P₁₂ := by
        rw [star_add, star_smul, star_smul, hP11_sa, hP12_sa]
        simp only [Complex.star_def, Complex.conj_ofReal]
      rw [hst]
      simp only [add_mul, mul_add, smul_mul_smul_comm, hP11_idem, hP12_idem, hP11_12, hP12_11,
        smul_zero, add_zero, zero_add]
      congr 1; congr 1; push_cast; ring
  have habs1 : opAbs (ρ₁ - 1) =
      ((1 - d₁ : ℝ) : ℂ) • P₁ + ((d₂ - 1 : ℝ) : ℂ) • P₂ := by
    unfold opAbs
    refine (opSqrt_unique ?_ ?_).symm
    · exact add_nonneg (hsmul_proj_nn (by linarith only [hd1_lt1]) hP1_idem hP1_sa)
        (hsmul_proj_nn (by linarith only [hd2_gt1]) hP2_idem hP2_sa)
    · rw [hρ1_sub1]
      have hst : star (((d₁ - 1 : ℝ) : ℂ) • P₁ + ((d₂ - 1 : ℝ) : ℂ) • P₂) =
          ((d₁ - 1 : ℝ) : ℂ) • P₁ + ((d₂ - 1 : ℝ) : ℂ) • P₂ := by
        rw [star_add, star_smul, star_smul, hP1_sa, hP2_sa]
        simp only [Complex.star_def, Complex.conj_ofReal]
      rw [hst]
      simp only [add_mul, mul_add, smul_mul_smul_comm, hP1_idem, hP2_idem, hP1P2, hP2P1,
        smul_zero, add_zero, zero_add]
      congr 1; congr 1; push_cast; ring
  have hL1_0 : gnsL1Norm ω_A (ρ₀ - 1) = p * p * (1 - c₁) + p * q * (c₂ - 1) := by
    unfold gnsL1Norm; rw [habs0, map_add, map_smul, map_smul, hωP11, hωP12]
    simp only [smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    ring
  have hL1_1 : gnsL1Norm ω_A (ρ₁ - 1) = gnsL1Norm ω_A (ρ₀ - 1) := by
    unfold gnsL1Norm; rw [habs1, map_add, map_smul, map_smul, hωP1, hωP2]
    simp only [smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    rw [show (ω_A (opAbs (ρ₀ - 1))).re = gnsL1Norm ω_A (ρ₀ - 1) from rfl, hL1_0]
    dsimp only [d₁, d₂]
    calc (1 - (p * c₁ + q)) * p + (p * c₂ + q - 1) * q
        = ((p + q) - (p * c₁ + q)) * p + (p * c₂ + q - (p + q)) * q := by rw [hpq]
      _ = p * p * (1 - c₁) + p * q * (c₂ - 1) := by ring
  have hL1_1_pos : 0 < gnsL1Norm ω_A (ρ₁ - 1) := by
    rw [hL1_1, hL1_0]
    have ht1 : 0 < p * p * (1 - c₁) := mul_pos (mul_pos hp_pos hp_pos) (by linarith only [hc1_lt1])
    have ht2 : 0 < p * q * (c₂ - 1) := mul_pos (mul_pos hp_pos hq_pos) (by linarith only [hc2_gt1])
    linarith only [ht1, ht2]
  have hL1_2 : gnsL1Norm ω_A ((1 : B.Alg) - 1) = 0 := by rw [sub_self, gnsL1Norm_zero]
  exact ⟨hΦ1, hΦstar, hinv, hKS, hH_sa, hH_cent,
    fun x ↦ carreDuChamp_self_nonneg hH_sa hΦstar hKS x,
    fun x ↦ posMap_lindbladGen_eq_zero hH_cent hinv x,
    hψA_ne_ωA, hψA_L_pos, hψA_L_P11, hpb_ne, hpb_P1, hpb_P2, hpb_P11, hpb_P12,
    ρ₀, ρ₁, 1, hρ0_nn, hρ1_nn, hΦ_ρ0.symm, hΦ_ρ1.symm, rfl,
    hω_ρ0, hω_ρ1, hρ0_P11, hρ0_P12, hρ0_P2,
    hdec0.1, hdec0.2, hdec1.1, hdec1.2, hL_1, hcdc_1,
    hfid0_lt_fid1, by rwa [hfid2], hfid2,
    hhell2, hhell1_pos, hhell1_lt_0,
    hL2_ρ2, hL2_ρ1_pos, hL2_lt,
    hL1_2, hL1_1_pos, hL1_1⟩

/-- Every `BoundedSystem` carries a single full-GNS witness unifying (1) the `θ`-summable `(N, G)`
spectral triple with `ℤ₂` charge-parity grading `Γ`, (2) non-Abelian Yang–Mills curvature and
horizon-capacity back-reaction under the even `k = 0` inner fluctuation `A`, (3) an odd charged
`k = ±1` NCG Higgs/scalar inner fluctuation `Φ` unified with `A` in `connesFluctResolvent` that
spontaneously breaks `ℤ₂` charge parity (`0 < (ψ_tot (s₁ + star s₁)).re` vs
`ω (s₁ + star s₁) = 0` and `ψ_A (s₁ + star s₁) = 0`), (4) pure-gauge vs curved heat-kernel
spectral-action response with IR threshold, and (5) open-system GKSL and fractional relaxation of
the back-reacted state `ψ_A` toward its self-consistent IR fixed point `ω_A` along a two-step
density trajectory `ρ₀ → ρ₁ → ρ₂ = 1` contracting `gnsNormSq`, `hellingerDistSq`, and `gnsL1Norm`
while increasing `opFidelity`. -/
theorem exists_full_gns_higgs_heat_dissipation_uft_witness :
    ∃ (s₁ s₂ P₁ P₂ P₁₁ P₁₂ ρ_ω ρ_ψA ρ_ωA u X Y : B.Alg)
      (ω ψ_A ω_A ψ_tot ω_tot : B.Alg →ₚ[ℂ] ℂ)
      (Q₀₀ Q₁₁ Q₁m₁ R_D Γ U C_s₁ C_s₂ C_s₁Star C_s₂Star C_u C_X C_Y : ω.GNS →L[ℂ] ω.GNS)
      (A M R_A Φ M_tot R_tot : ω.GNS →L[ℂ] ω.GNS),
      (star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧ P₂ = s₂ * star s₂ ∧
      P₁₁ = s₁ * P₁ * star s₁ ∧ P₁₂ = s₁ * P₂ * star s₁ ∧
      ω 1 = 1 ∧ ψ_A 1 = 1 ∧ ω_A 1 = 1 ∧ ψ_tot 1 = 1 ∧ ω_tot 1 = 1 ∧
      B.selfConsistentRG s₁ s₂ ω = ω ∧ B.scaleShiftPullback s₁ s₂ ω = ω ∧
      B.selfConsistentRG s₁ s₂ ω_A = ω_A ∧ B.scaleShiftPullback s₁ s₂ ω_A = ω_A ∧
      B.selfConsistentRG s₁ s₂ ω_tot = ω_tot ∧ B.scaleShiftPullback s₁ s₂ ω_tot = ω_tot ∧
      (∀ y : B.Alg, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁)) ∧
      s₁ ∉ stateCentralizer ω ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧ ¬ Function.Surjective R_D ∧
      R_D (gnsCyclicVector ω) = gnsCyclicVector ω ∧ B.resolventState ω R_D = ω ∧ ‖R_D‖ = 1 ∧
      IsSelfAdjoint Γ ∧ Γ.comp Γ = 1 ∧ Γ.comp R_D = R_D.comp Γ ∧
      Γ (gnsCyclicVector ω) = gnsCyclicVector ω ∧ Γ.comp Q₁₁ = -Q₁₁ ∧ Γ.comp Q₁m₁ = -Q₁m₁ ∧
      (R_D.comp C_s₁).comp R_D = -B.gnsComm ω R_D s₁ ∧
      (R_D.comp C_s₂).comp R_D = -B.gnsComm ω R_D s₂ ∧
      (R_D.comp C_s₁Star).comp R_D = -B.gnsComm ω R_D (star s₁) ∧
      (R_D.comp C_s₂Star).comp R_D = -B.gnsComm ω R_D (star s₂) ∧
      star u = u ∧ u * u = 1 ∧ U = ω.gnsStarAlgHom u ∧
      (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      (R_D.comp C_u).comp R_D = -B.gnsComm ω R_D u ∧
      B.connesFluctResolvent ω R_D (U.comp C_u) = (U.comp R_D).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (U.comp C_u)‖ = ‖R_D‖) ∧
      (IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ ¬ Commute X Y ∧ fieldStrength X Y ≠ 0 ∧
      (R_D.comp C_X).comp R_D = -B.gnsComm ω R_D X ∧
      (R_D.comp C_Y).comp R_D = -B.gnsComm ω R_D Y ∧
      IsSelfAdjoint A ∧ Γ.comp A = A.comp Γ ∧
      M.comp (1 + A.comp R_D) = 1 ∧ (1 + A.comp R_D).comp M = 1 ∧
      R_A = B.connesFluctResolvent ω R_D A ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A).comp R_A) ∧ R_A - R_D = -((R_A.comp A).comp R_D) ∧
      (⟪gnsCyclicVector ω, A (gnsCyclicVector ω)⟫_ℂ).re < 0 ∧ ‖R_D‖ < ‖R_A‖ ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A) =
        (U.comp R_A).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A)‖ = ‖R_A‖ ∧
      Γ.comp R_A = R_A.comp Γ ∧
      Q₁₁ (R_A (gnsCyclicVector ω)) = 0 ∧ Q₁m₁ (R_A (gnsCyclicVector ω)) = 0 ∧
      ω (s₁ + star s₁) = 0 ∧ ψ_A (s₁ + star s₁) = 0 ∧
      ψ_A = B.resolventState ω R_A ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ_A ≠ ψ_A ∧ ω_A ≠ ω ∧
      0 < ymAction ω X Y ∧ ymAction ω X Y < ymAction ψ_A X Y ∧
      ymAction ψ_A X Y = ymAction ω_A X Y ∧
      ω ρ_ω = 1 ∧ ψ_A ρ_ψA = 1 ∧ ω_A ρ_ωA = 1 ∧
      P₁ * ρ_ω = ρ_ω ∧ P₁ * ρ_ψA = ρ_ψA ∧ P₁ * ρ_ωA = ρ_ωA ∧
      (ω P₁).re * gnsNormSq ω ρ_ω = 1 ∧ (ψ_A P₁).re * gnsNormSq ψ_A ρ_ψA = 1 ∧
      (ω_A P₁).re * gnsNormSq ω_A ρ_ωA = 1 ∧
      1 < gnsNormSq ψ_A ρ_ψA ∧ gnsNormSq ψ_A ρ_ψA = gnsNormSq ω_A ρ_ωA ∧
      gnsNormSq ψ_A ρ_ψA < gnsNormSq ω ρ_ω ∧
      0 < B.spectralDim s₁ s₂ ω ∧ B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ_A ∧
      B.spectralDim s₁ s₂ ω_A = B.spectralDim s₁ s₂ ψ_A ∧
      0 < B.modularBeta s₁ s₂ ω_A ∧ B.modularBeta s₁ s₂ ω_A = B.modularBeta s₁ s₂ ψ_A ∧
      B.modularBeta s₁ s₂ ψ_A < B.modularBeta s₁ s₂ ω) ∧
      (IsSelfAdjoint Φ ∧ Γ.comp Φ = -(Φ.comp Γ) ∧
      Q₀₀ (Φ (gnsCyclicVector ω)) = 0 ∧
      Φ (gnsCyclicVector ω) = Q₁₁ (Φ (gnsCyclicVector ω)) + Q₁m₁ (Φ (gnsCyclicVector ω)) ∧
      Q₁₁ (Φ (gnsCyclicVector ω)) ≠ 0 ∧ Q₁m₁ (Φ (gnsCyclicVector ω)) ≠ 0 ∧
      M_tot.comp (1 + (A + Φ).comp R_D) = 1 ∧ (1 + (A + Φ).comp R_D).comp M_tot = 1 ∧
      R_tot = B.connesFluctResolvent ω R_D (A + Φ) ∧
      IsSelfAdjoint R_tot ∧ Function.Injective R_tot ∧
      R_tot - R_D = -((R_D.comp (A + Φ)).comp R_tot) ∧
      R_tot - R_D = -((R_tot.comp (A + Φ)).comp R_D) ∧
      R_tot - R_A = -((R_A.comp Φ).comp R_tot) ∧
      R_tot - R_A = -((R_tot.comp Φ).comp R_A) ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u (A + Φ)) =
        (U.comp R_tot).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u (A + Φ))‖ = ‖R_tot‖ ∧
      Q₁₁ (R_tot (gnsCyclicVector ω)) ≠ 0 ∧ Q₁m₁ (R_tot (gnsCyclicVector ω)) ≠ 0 ∧
      R_tot ≠ R_A ∧ R_tot ≠ R_D ∧ ‖R_D‖ < ‖R_tot‖ ∧
      ψ_tot = B.resolventState ω R_tot ∧ 0 < (ψ_tot (s₁ + star s₁)).re ∧
      ymAction ω X Y < ymAction ψ_tot X Y ∧ ymAction ψ_tot X Y = ymAction ω_tot X Y ∧
      B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ_tot ∧
      B.spectralDim s₁ s₂ ω_tot = B.spectralDim s₁ s₂ ψ_tot ∧
      0 < B.modularBeta s₁ s₂ ω_tot ∧ B.modularBeta s₁ s₂ ω_tot = B.modularBeta s₁ s₂ ψ_tot ∧
      B.modularBeta s₁ s₂ ψ_tot < B.modularBeta s₁ s₂ ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ_tot ≠ ψ_tot ∧ ω_tot ≠ ω) ∧
      (∃ s₀ : B.Alg, s₀ ≠ 0 ∧
        ∀ s : B.Alg, s ≠ 0 →
          ∃ (H_t H_pg H_A H_tot : ω.GNS →L[ℂ] ω.GNS) (τ_t τ_pg τ_A τ_tot : B.Alg →ₚ[ℂ] ℂ),
            IsSelfAdjoint H_t ∧ IsSelfAdjoint H_pg ∧ IsSelfAdjoint H_A ∧ IsSelfAdjoint H_tot ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, H_t v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, H_pg v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, H_A v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, H_tot v⟫_ℂ).re) ∧
            H_pg = (U.comp H_t).comp (star U) ∧
            ‖H_pg‖ = ‖H_t‖ ∧ ‖H_t‖ = 1 ∧
            ‖H_A‖ = NormedSpace.exp (‖s‖ * (1 - (‖R_A‖ * ‖R_A‖)⁻¹)) ∧
            ‖H_t‖ < ‖H_A‖ ∧
            ‖H_tot‖ = NormedSpace.exp (‖s‖ * (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹)) ∧
            ‖H_t‖ < ‖H_tot‖ ∧
            (∀ a : B.Alg, τ_pg a = τ_t (star u * a * u)) ∧
            τ_pg 1 = τ_t 1 ∧
            1 < (τ_t 1).re ∧
            (∀ a : B.Alg, 0 ≤ a → (ω a).re ≤ (τ_t a).re) ∧
            (∀ v : ω.GNS, (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, (⟪v, H_pg v⟫_ℂ).re ≤ (τ_pg 1).re * (⟪v, v⟫_ℂ).re) ∧
            1 < (τ_A 1).re ∧ 1 < (τ_tot 1).re ∧
            (∀ a : B.Alg, 0 ≤ a → (ψ_A a).re ≤ (τ_A a).re) ∧
            (∀ a : B.Alg, 0 ≤ a → (ψ_tot a).re ≤ (τ_tot a).re) ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, ((star M).comp (H_t.comp M)) v⟫_ℂ).re ∧
              (⟪v, ((star M).comp (H_t.comp M)) v⟫_ℂ).re ≤ (τ_A 1).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, ((star M_tot).comp (H_t.comp M_tot)) v⟫_ℂ).re ∧
              (⟪v, ((star M_tot).comp (H_t.comp M_tot)) v⟫_ℂ).re ≤
                (τ_tot 1).re * (⟪v, v⟫_ℂ).re) ∧
            (‖s₀‖ ≤ ‖s‖ →
              (τ_t 1).re < (τ_A 1).re ∧
              (τ_t 1).re < (τ_tot 1).re ∧
              (τ_t 1).re < ‖H_A‖ ∧
              (τ_t 1).re < ‖H_tot‖ ∧
              (∀ τ' : B.Alg →ₚ[ℂ] ℂ, (τ' 1).re ≤ (τ_t 1).re →
                ∃ v : ω.GNS, (τ' 1).re * (⟪v, v⟫_ℂ).re < (⟪v, H_A v⟫_ℂ).re) ∧
              (∀ τ' : B.Alg →ₚ[ℂ] ℂ, (τ' 1).re ≤ (τ_t 1).re →
                ∃ v : ω.GNS, (τ' 1).re * (⟪v, v⟫_ℂ).re < (⟪v, H_tot v⟫_ℂ).re))) ∧
      (let Φ_A := B.weightedCoarseMap s₁ s₂ ω_A
       let H_A := P₁ - P₂
       Φ_A 1 = 1 ∧
       (∀ x : B.Alg, star (Φ_A x) = Φ_A (star x)) ∧
       (∀ x : B.Alg, ω_A (Φ_A x) = ω_A x) ∧
       (∀ x : B.Alg, Φ_A (star x) * Φ_A x ≤ Φ_A (star x * x)) ∧
       IsSelfAdjoint H_A ∧ H_A ∈ stateCentralizer ω_A ∧
       (∀ x : B.Alg, (0 : B.Alg) ≤ carreDuChamp H_A Φ_A x x) ∧
       (∀ x : B.Alg, ω_A (lindbladGen H_A Φ_A x) = 0) ∧
       ψ_A ≠ ω_A ∧
       0 < (ψ_A (lindbladGen H_A Φ_A P₁₁)).re ∧
       (ψ_A (lindbladGen H_A Φ_A P₁₁)).re = (ω_A P₁₁).re - (ψ_A P₁₁).re ∧
       B.rgPullback Φ_A ψ_A ≠ ψ_A ∧
       B.rgPullback Φ_A ψ_A P₁ = ω_A P₁ ∧
       B.rgPullback Φ_A ψ_A P₂ = ω_A P₂ ∧
       B.rgPullback Φ_A ψ_A P₁₁ = ω_A P₁₁ ∧
       B.rgPullback Φ_A ψ_A P₁₂ = ω_A P₁₂ ∧
       ∃ ρ₀ ρ₁ ρ₂ : B.Alg,
         (0 : B.Alg) ≤ ρ₀ ∧ (0 : B.Alg) ≤ ρ₁ ∧ ρ₁ = Φ_A ρ₀ ∧ ρ₂ = Φ_A ρ₁ ∧ ρ₂ = 1 ∧
         ω_A ρ₀ = 1 ∧ ω_A ρ₁ = 1 ∧
         ω_A (ρ₀ * P₁₁) = ψ_A P₁₁ ∧ ω_A (ρ₀ * P₁₂) = ψ_A P₁₂ ∧ ω_A (ρ₀ * P₂) = ψ_A P₂ ∧
         0 < (ω_A (carreDuChamp H_A Φ_A ρ₀ ρ₀)).re ∧
         (ω_A (ρ₀ * lindbladGen H_A Φ_A ρ₀)).re < 0 ∧
         0 < (ω_A (carreDuChamp H_A Φ_A ρ₁ ρ₁)).re ∧
         (ω_A (ρ₁ * lindbladGen H_A Φ_A ρ₁)).re < 0 ∧
         lindbladGen H_A Φ_A ρ₂ = 0 ∧
         carreDuChamp H_A Φ_A ρ₂ ρ₂ = 0 ∧
         opFidelity ω_A ρ₀ 1 < opFidelity ω_A ρ₁ 1 ∧
         opFidelity ω_A ρ₁ 1 < opFidelity ω_A ρ₂ 1 ∧
         opFidelity ω_A ρ₂ 1 = 1 ∧
         hellingerDistSq ω_A ρ₂ 1 = 0 ∧
         0 < hellingerDistSq ω_A ρ₁ 1 ∧
         hellingerDistSq ω_A ρ₁ 1 < hellingerDistSq ω_A ρ₀ 1 ∧
         gnsNormSq ω_A (ρ₂ - 1) = 0 ∧
         0 < gnsNormSq ω_A (ρ₁ - 1) ∧
         gnsNormSq ω_A (ρ₁ - 1) < gnsNormSq ω_A (ρ₀ - 1) ∧
         gnsL1Norm ω_A (ρ₂ - 1) = 0 ∧
         0 < gnsL1Norm ω_A (ρ₁ - 1) ∧
         gnsL1Norm ω_A (ρ₁ - 1) = gnsL1Norm ω_A (ρ₀ - 1)) := by
  refine B.exists_full_gns_higgs_and_heat_action_witness.elim fun s₁ h ↦
    h.elim fun s₂ h ↦ h.elim fun u h ↦ h.elim fun X h ↦ h.elim fun Y h ↦
    h.elim fun ω h ↦ h.elim fun ψ_A h ↦ h.elim fun ω_A h ↦ h.elim fun ψ_tot h ↦
    h.elim fun ω_tot h ↦ h.elim fun Q₀₀ h ↦ h.elim fun Q₁₁ h ↦ h.elim fun Q₁m₁ h ↦
    h.elim fun R_D h ↦ h.elim fun Γ h ↦ h.elim fun U h ↦ h.elim fun C_s₁ h ↦
    h.elim fun C_s₂ h ↦ h.elim fun C_s₁Star h ↦ h.elim fun C_s₂Star h ↦
    h.elim fun C_u h ↦ h.elim fun C_X h ↦ h.elim fun C_Y h ↦ h.elim fun A h ↦
    h.elim fun M h ↦ h.elim fun R_A h ↦ h.elim fun Φ h ↦ h.elim fun M_tot h ↦
    h.elim fun R_tot h ↦ ?_
  have h1 := h.1
  have h2 := h.2.1
  have hsum := h.2.2.1
  have h := h.2.2.2.2
  have hω1 := h.1
  have hωsc := h.2.1
  have hωsh := h.2.2.1
  have hw1_pos := h.2.2.2.1
  have hw1_lt_w2 := h.2.2.2.2.1
  have hw2_lt1 := h.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2
  have hRD_sa := h.1
  have hRD_inj := h.2.1
  have hRD_not_surj := h.2.2.1
  have hRD_Ω := h.2.2.2.1
  have hRD_state := h.2.2.2.2.1
  have hRD_norm := h.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2
  have hΓ_sa := h.1
  have hΓ_sq := h.2.1
  have hΓ_RD := h.2.2.1
  have hΓ_Ω := h.2.2.2.1
  have hΓ_Q11 := h.2.2.2.2.1
  have hΓ_Q1m1 := h.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2
  have hCs₁_id := h.1
  have hCs₂_id := h.2.1
  have hCs₁Star_id := h.2.2.1
  have hCs₂Star_id := h.2.2.2.1
  have h := h.2.2.2.2.2.2
  have hu_star := h.2.1
  have hu_sq := h.2.2.1
  have hU_eq := h.2.2.2.1
  have hU1 := h.2.2.2.2.1
  have hU2 := h.2.2.2.2.2.1
  have hCu_id := h.2.2.2.2.2.2.1
  have hpg_eq := h.2.2.2.2.2.2.2.1
  have hpg_norm := h.2.2.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2.2.2
  have hX_eq := h.1
  have hY_eq := h.2.1
  have hX_sa := h.2.2.1
  have hY_sa := h.2.2.2.1
  have hCX_id := h.2.2.2.2.1
  have hCY_id := h.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2
  have hA_sa := h.1
  have hΓ_A := h.2.1
  have hML := h.2.2.1
  have hMR := h.2.2.2.1
  have hRA_eq := h.2.2.2.2.1
  have hRA_sa := h.2.2.2.2.2.1
  have hRA_inj := h.2.2.2.2.2.2.1
  have hres_r := h.2.2.2.2.2.2.2.1
  have hres_l := h.2.2.2.2.2.2.2.2.1
  have hAvac := h.2.2.2.2.2.2.2.2.2.1
  have hRD_lt_RA := h.2.2.2.2.2.2.2.2.2.2.1
  have hgaugeA_eq := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hgaugeA_norm := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hΓ_RA := h.1
  have hQ11_vA := h.2.1
  have hQ1m1_vA := h.2.2.1
  have hω_odd0 := h.2.2.2.1
  have hψA_odd0 := h.2.2.2.2.1
  have hψA_eq := h.2.2.2.2.2.1
  have hψA1 := h.2.2.2.2.2.2.1
  have hψA_p1_gt := h.2.2.2.2.2.2.2.1
  have hψA_p1_lt_p2 := h.2.2.2.2.2.2.2.2.1
  have hψA_P11_pos := h.2.2.2.2.2.2.2.2.2.2.1
  have hψA_P11_lt := h.2.2.2.2.2.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hdim_ω_pos := h.1
  have hdimA_lt := h.2.1
  have hβA_pos := h.2.2.1
  have hβA_lt := h.2.2.2.1
  have hnot_frozenA := h.2.2.2.2.1
  have hωA1 := h.2.2.2.2.2.1
  have hωA_sc := h.2.2.2.2.2.2.1
  have hωA_sh := h.2.2.2.2.2.2.2.1
  have hωA_ne := h.2.2.2.2.2.2.2.2.1
  have hωA_p1 := h.2.2.2.2.2.2.2.2.2.1
  have hωA_p2 := h.2.2.2.2.2.2.2.2.2.2.1
  have hωA_dim := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hωA_β := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hΦ_sa := h.1
  have hΓ_Φ := h.2.1
  have hQ00_Φ := h.2.2.1
  have hΦ_split := h.2.2.2.1
  have hQ11_Φ_ne := h.2.2.2.2.1
  have hQ1m1_Φ_ne := h.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2
  have hMtot_L := h.1
  have hMtot_R := h.2.1
  have hRtot_eq := h.2.2.1
  have hRtot_sa := h.2.2.2.1
  have hRtot_inj := h.2.2.2.2.1
  have hresD_r := h.2.2.2.2.2.1
  have hresD_l := h.2.2.2.2.2.2.1
  have hresA_r := h.2.2.2.2.2.2.2.1
  have hresA_l := h.2.2.2.2.2.2.2.2.1
  have hgaugeTot_eq := h.2.2.2.2.2.2.2.2.2.1
  have hgaugeTot_norm := h.2.2.2.2.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2.2.2.2.2
  have hQ11_tot_ne := h.1
  have hQ1m1_tot_ne := h.2.1
  have hRtot_ne_RA := h.2.2.1
  have hRtot_ne_RD := h.2.2.2.1
  have hRD_lt_Rtot := h.2.2.2.2.1
  have hψtot_eq := h.2.2.2.2.2.1
  have hψtot1 := h.2.2.2.2.2.2.1
  have hψtot_p1_gt := h.2.2.2.2.2.2.2.1
  have hvev_tot_pos := h.2.2.2.2.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2.2.2.2.2
  have hdimTot_lt := h.1
  have hβTot_pos := h.2.1
  have hβTot_lt := h.2.2.1
  have hnot_frozenTot := h.2.2.2.1
  have hωtot1 := h.2.2.2.2.1
  have hωtot_sc := h.2.2.2.2.2.1
  have hωtot_sh := h.2.2.2.2.2.2.1
  have hωtot_ne := h.2.2.2.2.2.2.2.1
  have hωtot_p1 := h.2.2.2.2.2.2.2.2.1
  have hωtot_dim := h.2.2.2.2.2.2.2.2.2.2.1
  have hωtot_β := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hheat := h.2.2.2.2.2.2.2.2.2.2.2.2
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  let P₁₁ : B.Alg := s₁ * P₁ * star s₁
  let P₁₂ : B.Alg := s₁ * P₂ * star s₁
  have hP₁ : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hkms : ∀ y : B.Alg, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁) :=
    (B.weighted_pair_kms h1 h2 hsum hωsc).2.2.2.2.1
  have hnot_cent : s₁ ∉ stateCentralizer ω := fun hc ↦ by
    have heq := hc (star s₁)
    rw [h1, hω1] at heq
    have hre := congrArg Complex.re heq
    rw [Complex.one_re] at hre
    linarith only [hre, hw1_lt_w2, hw2_lt1]
  have h12 : star s₁ * s₂ = 0 := by
    have hprod : P₁ * P₂ = 0 := by
      have h : P₁ * (P₁ + P₂) = P₁ := by dsimp only [P₁, P₂]; rw [hsum, mul_one]
      rw [mul_add, hP₁.1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * P₂) * s₂ := by dsimp only [P₁, P₂]; simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  have hym_all : ¬ Commute X Y ∧ fieldStrength X Y ≠ 0 ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, ymAction φ X Y = 4 * (φ P₁).re) := by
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
    let Z : B.Alg := A₁ - A₂
    have hZ_sa : IsSelfAdjoint Z := by
      change star (A₁ - A₂) = A₁ - A₂
      dsimp only [A₁, A₂]
      rw [star_sub, star_mul u₁ (star u₁), star_mul u₂ (star u₂), star_star, star_star]
    have hXY : X * Y = (-Complex.I) • Z := by
      rw [hX_eq, hY_eq, ← heR_eq, ← hseR_eq]; dsimp only [Z]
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
        calc u₁ * star u₁ * (u₁ * star u₁) = u₁ * (star u₁ * u₁) * star u₁ := by
              simp only [mul_assoc]
          _ = u₁ * star u₁ := by rw [hu1, mul_one]
      have hA2sq : A₂ * A₂ = A₂ := by
        dsimp only [A₂]
        calc u₂ * star u₂ * (u₂ * star u₂) = u₂ * (star u₂ * u₂) * star u₂ := by
              simp only [mul_assoc]
          _ = u₂ * star u₂ := by rw [hu2, mul_one]
      have hA12 : A₁ * A₂ = 0 := by
        dsimp only [A₁, A₂]
        calc u₁ * star u₁ * (u₂ * star u₂) = u₁ * (star u₁ * u₂) * star u₂ := by
              simp only [mul_assoc]
          _ = 0 := by rw [hu12, mul_zero, zero_mul]
      have hA21 : A₂ * A₁ = 0 := by
        dsimp only [A₁, A₂]
        calc u₂ * star u₂ * (u₁ * star u₁) = u₂ * (star u₂ * u₁) * star u₁ := by
              simp only [mul_assoc]
          _ = 0 := by rw [hu21, mul_zero, zero_mul]
      dsimp only [Z]
      rw [sub_mul, mul_sub, mul_sub, hA1sq, hA12, hA21, hA2sq, sub_zero, zero_sub, sub_neg_eq_add,
        hAsum]
    have hym : ∀ φ : B.Alg →ₚ[ℂ] ℂ, ymAction φ X Y = 4 * (φ P₁).re := fun φ ↦ by
      rw [ymAction, hF, gnsNormSq, star_smul, smul_mul_smul_comm, hZ_sa.star_eq, hZsq, map_smul,
        smul_eq_mul]
      have h4 : star (2 : ℂ) * (2 : ℂ) = ((4 : ℝ) : ℂ) := by simp; norm_num
      rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hF_ne : fieldStrength X Y ≠ 0 := fun h0 ↦ by
      have hact0 : ymAction ω X Y = 0 := by rw [ymAction, h0, gnsNormSq]; simp
      rw [hym ω] at hact0; linarith only [hact0, hw1_pos]
    exact ⟨fun hc ↦ hF_ne ((fieldStrength_eq_zero_iff X Y).mpr hc), hF_ne, hym⟩
  have hnc := hym_all.1
  have hF_ne := hym_all.2.1
  have hym := hym_all.2.2
  have hym_pos : 0 < ymAction ω X Y := by rw [hym ω]; linarith only [hw1_pos]
  have hym_ltA : ymAction ω X Y < ymAction ψ_A X Y := by
    rw [hym ω, hym ψ_A]; linarith only [hψA_p1_gt]
  have hym_eqA : ymAction ψ_A X Y = ymAction ω_A X Y := by
    rw [hym ψ_A, hym ω_A, show ω_A P₁ = ψ_A P₁ from hωA_p1]
  have hym_ltTot : ymAction ω X Y < ymAction ψ_tot X Y := by
    rw [hym ω, hym ψ_tot]; linarith only [hψtot_p1_gt]
  have hym_eqTot : ymAction ψ_tot X Y = ymAction ω_tot X Y := by
    rw [hym ψ_tot, hym ω_tot, show ω_tot P₁ = ψ_tot P₁ from hωtot_p1]
  have hP₁_nonneg : (0 : B.Alg) ≤ P₁ := by
    have hsq : star P₁ * P₁ = P₁ := by rw [hP₁.2.star_eq, hP₁.1]
    rw [← hsq]; exact star_mul_self_nonneg P₁
  have hsat : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), 0 < (φ P₁).re →
      let ρ : B.Alg := (φ P₁)⁻¹ • P₁
      φ ρ = 1 ∧ P₁ * ρ = ρ ∧ gnsNormSq φ ρ = (φ P₁).re⁻¹ ∧ (φ P₁).re * gnsNormSq φ ρ = 1 := by
    intro φ hpos
    have hφP_eq : φ P₁ = ((φ P₁).re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg φ hP₁_nonneg)).2.symm])
    have hφP_ne : φ P₁ ≠ 0 := by rw [hφP_eq]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hinv_eq : (φ P₁)⁻¹ = (((φ P₁).re⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [hφP_eq]
      push_cast; rfl
    have hinv_star : star (φ P₁)⁻¹ = (φ P₁)⁻¹ := by
      rw [hinv_eq, Complex.star_def, Complex.conj_ofReal]
    have hφρ : φ ((φ P₁)⁻¹ • P₁) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφP_ne]
    have hPρ : P₁ * ((φ P₁)⁻¹ • P₁) = (φ P₁)⁻¹ • P₁ := by rw [mul_smul_comm, hP₁.1]
    have hgns : gnsNormSq φ ((φ P₁)⁻¹ • P₁) = (φ P₁).re⁻¹ := by
      unfold gnsNormSq
      rw [star_smul, hinv_star, smul_mul_smul_comm, hP₁.2.star_eq, hP₁.1, map_smul, smul_eq_mul,
        hinv_eq, hφP_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.ofReal_re]
      field_simp [hpos.ne']
    exact ⟨hφρ, hPρ, hgns, by rw [hgns, mul_inv_cancel₀ hpos.ne']⟩
  have hψA_p1_pos : 0 < (ψ_A P₁).re := lt_trans hw1_pos hψA_p1_gt
  have hωA_p1_pos : 0 < (ω_A P₁).re := by rw [show ω_A P₁ = ψ_A P₁ from hωA_p1]; exact hψA_p1_pos
  have hsω := hsat ω hw1_pos
  have hsψ := hsat ψ_A hψA_p1_pos
  have hsωA := hsat ω_A hωA_p1_pos
  have hψA_p1_lt1 : (ψ_A P₁).re < 1 := by
    have hs : (ψ_A P₁).re + (ψ_A P₂).re = 1 := by
      have h := congrArg Complex.re (by rw [← map_add, hsum, hψA1] : ψ_A P₁ + ψ_A P₂ = 1)
      simpa only [Complex.add_re, Complex.one_re] using h
    linarith only [hs, hψA_p1_lt_p2]
  have hgt1 : 1 < gnsNormSq ψ_A ((ψ_A P₁)⁻¹ • P₁) := by
    rw [hsψ.2.2.1]; exact (one_lt_inv₀ hψA_p1_pos).mpr hψA_p1_lt1
  have heq_gns : gnsNormSq ψ_A ((ψ_A P₁)⁻¹ • P₁) = gnsNormSq ω_A ((ω_A P₁)⁻¹ • P₁) := by
    rw [hsψ.2.2.1, hsωA.2.2.1, show ω_A P₁ = ψ_A P₁ from hωA_p1]
  have hmono := B.horizon_capacity_spectralDim_anti_of_weight_lt h1 h2 hsum hω1 hψA1
    hw1_pos hψA_p1_gt hψA_p1_lt_p2 hsω.2.2.2 hsψ.2.2.2
  have ha_lt_p2 : (ψ_A (s₁ * (s₁ * star s₁) * star s₁)).re <
      (ψ_A (s₁ * star s₁)).re * (ψ_A (s₁ * star s₁)).re :=
    lt_trans hψA_P11_lt (mul_lt_mul_of_pos_right hψA_p1_gt hψA_p1_pos)
  have hgksl := B.backreacted_gksl_fractional_relaxation h1 h2 hsum hωA1 hωA_sc hψA1
    hωA_p1 hωA_p2 hψA_p1_pos hψA_p1_lt_p2 hψA_P11_pos ha_lt_p2
  refine ⟨s₁, s₂, P₁, P₂, P₁₁, P₁₂, (ω P₁)⁻¹ • P₁, (ψ_A P₁)⁻¹ • P₁, (ω_A P₁)⁻¹ • P₁,
    u, X, Y, ω, ψ_A, ω_A, ψ_tot, ω_tot,
    Q₀₀, Q₁₁, Q₁m₁, R_D, Γ, U, C_s₁, C_s₂, C_s₁Star, C_s₂Star, C_u, C_X, C_Y,
    A, M, R_A, Φ, M_tot, R_tot,
    ⟨h1, h2, hsum, hP₁, rfl, rfl, rfl, rfl,
      hω1, hψA1, hωA1, hψtot1, hωtot1,
      hωsc, hωsh, hωA_sc, hωA_sh, hωtot_sc, hωtot_sh, hkms, hnot_cent,
      hRD_sa, hRD_inj, hRD_not_surj, hRD_Ω, hRD_state, hRD_norm,
      hΓ_sa, hΓ_sq, hΓ_RD, hΓ_Ω, hΓ_Q11, hΓ_Q1m1,
      hCs₁_id, hCs₂_id, hCs₁Star_id, hCs₂Star_id,
      hu_star, hu_sq, hU_eq, hU1, hU2, hCu_id, hpg_eq, hpg_norm⟩,
    ⟨hX_sa, hY_sa, hnc, hF_ne, hCX_id, hCY_id,
      hA_sa, hΓ_A, hML, hMR, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hAvac, hRD_lt_RA,
      hgaugeA_eq, hgaugeA_norm, hΓ_RA, hQ11_vA, hQ1m1_vA, hω_odd0, hψA_odd0,
      hψA_eq, hnot_frozenA, hωA_ne,
      hym_pos, hym_ltA, hym_eqA,
      hsω.1, hsψ.1, hsωA.1, hsω.2.1, hsψ.2.1, hsωA.2.1,
      hsω.2.2.2, hsψ.2.2.2, hsωA.2.2.2, hgt1, heq_gns, hmono.1,
      hdim_ω_pos, hdimA_lt, hωA_dim, by rwa [hωA_β], hωA_β, hβA_lt⟩,
    ⟨hΦ_sa, hΓ_Φ, hQ00_Φ, hΦ_split, hQ11_Φ_ne, hQ1m1_Φ_ne,
      hMtot_L, hMtot_R, hRtot_eq, hRtot_sa, hRtot_inj, hresD_r, hresD_l, hresA_r, hresA_l,
      hgaugeTot_eq, hgaugeTot_norm, hQ11_tot_ne, hQ1m1_tot_ne, hRtot_ne_RA, hRtot_ne_RD,
      hRD_lt_Rtot,
      hψtot_eq, hvev_tot_pos, hym_ltTot, hym_eqTot,
      hdimTot_lt, hωtot_dim, by rwa [hωtot_β], hωtot_β, hβTot_lt,
      hnot_frozenTot, hωtot_ne⟩,
    hheat, hgksl⟩

end BoundedSystem
