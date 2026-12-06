module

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
- Spacelike gauge decoupling, Klein-4 symmetry, multi-scale holographic nets, `spin(3)` bivector and
  chiral grading witnesses, covariant current conservation, scale covariance, unit-covariant
  open-system GKSL/Lindblad unification (`exists_unit_covariant_open_unified_witness`), a
  single-state off-fixed-point unified RG witness (`exists_rg_unified_field_witness`), a diagonal
  spectral-geometry unified witness (`exists_spectral_rg_unified_field_witness`, scoped to
  `H_diag ⊂ ω.GNS`), and a full-GNS dynamical back-reaction UFT witness
  (`exists_full_gns_dynamical_uft_backreaction_witness`) combining the full-GNS `θ`-summable
  `(N, G)` spectral triple, non-Abelian Connes inner fluctuations, Powers modular KMS
  skew-commutation, holographic horizon-capacity back-reaction, Yang–Mills action back-reaction,
  spectral-dimension flow, and permanent self-consistent IR moduli shift on a single state.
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

/-- Every `BoundedSystem` simultaneously realizes all four physical pillars across every normalized
state `ω : B.Alg →ₚ[ℂ] ℂ`. -/
theorem exists_unified_nontriviality :
    (∃ x y : B.Alg, ¬ Commute x y) ∧
    (∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 → ¬ ∀ x y : B.Alg, ω (x * y) = ω (y * x)) ∧
    ∃ X Y P₁ P₂ ρ₁ ρ₂ : B.Alg,
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsProjection P₁ ∧ IsProjection P₂ ∧ P₁ + P₂ = 1 ∧
      P₁ * ρ₁ = ρ₁ ∧ P₂ * ρ₂ = ρ₂ ∧ ymCurrent X Y ≠ 0 ∧
      ∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 →
        0 < ymAction ω X Y ∧
        (1 : ENNReal) ≤ spectralDist ω X ρ₁ ρ₂ ∧
        spectralAction ω X = 0 := by
  rcases B.exists_pauli_triple with
    ⟨_, _, _, X, Y, Z, _, _, _, _, _, _, hX, hY, hZ, hXsq, hYsq, hZsq, hXY, hZX, hXYanti, _⟩
  let P₁ : B.Alg := ((2 : ℂ)⁻¹) • (1 + Z)
  let P₂ : B.Alg := ((2 : ℂ)⁻¹) • (1 - Z)
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2s : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
  have hP₁ : IsProjection P₁ :=
    ⟨by
      simp only [P₁, smul_mul_smul_comm]
      have h : ((1 : B.Alg) + Z) * ((1 : B.Alg) + Z) = (2 : ℂ) • ((1 : B.Alg) + Z) := by
        simp only [add_mul, mul_add, mul_one, one_mul, hZsq, two_smul]; abel
      rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one],
     by
      change star (((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z)) = ((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z)
      rw [star_smul, h2s, star_add, star_one, hZ.star_eq]⟩
  have hP₂ : IsProjection P₂ :=
    ⟨by
      simp only [P₂, smul_mul_smul_comm]
      have h : ((1 : B.Alg) - Z) * ((1 : B.Alg) - Z) = (2 : ℂ) • ((1 : B.Alg) - Z) := by
        simp only [sub_mul, mul_sub, mul_one, one_mul, hZsq, two_smul]; abel
      rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one],
     by
      change star (((2 : ℂ)⁻¹) • ((1 : B.Alg) - Z)) = ((2 : ℂ)⁻¹) • ((1 : B.Alg) - Z)
      rw [star_smul, h2s, star_sub, star_one, hZ.star_eq]⟩
  have hadd : P₁ + P₂ = 1 := by
    simp only [P₁, P₂, ← smul_add]
    have h : ((1 : B.Alg) + Z) + ((1 : B.Alg) - Z) = (2 : ℂ) • (1 : B.Alg) := by
      rw [two_smul]; abel
    rw [h, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hdiff : (2 : ℂ) • P₁ - (2 : ℂ) • P₂ = Z + Z := by
    simp only [P₁, P₂, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
    abel
  have hJ : ymCurrent X Y = (4 : ℂ) • Y := by
    have hYX : Y * X = -(X * Y) := eq_neg_of_add_eq_zero_right hXYanti
    have hF : fieldStrength X Y = (2 * Complex.I) • (X * Y) := by
      rw [fieldStrength, adOp_apply, hYX, sub_neg_eq_add, ← two_smul ℂ (X * Y), smul_smul,
        mul_comm Complex.I 2]
    rw [ymCurrent, hF, adOp_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul]
    have hcoeff : (-Complex.I) * (2 * Complex.I) = 2 := by
      calc (-Complex.I) * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; ring
    have hcomm : X * (X * Y) - (X * Y) * X = (2 : ℂ) • Y := by
      calc X * (X * Y) - (X * Y) * X = X * (X * Y) - X * (Y * X) := by rw [mul_assoc]
        _ = (X * X) * Y + (X * X) * Y := by rw [hYX, mul_neg, sub_neg_eq_add, mul_assoc]
        _ = (2 : ℂ) • Y := by rw [hXsq, one_mul, ← two_smul ℂ Y]
    rw [hcoeff, hcomm, smul_smul]; norm_num
  have hJ_ne : ymCurrent X Y ≠ 0 := by
    rw [hJ]
    intro h0
    have hY0 : Y = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have h1 : Y * Y = 0 := by rw [hY0, zero_mul]
    rw [hYsq] at h1; exact one_ne_zero h1
  refine ⟨B.exists_not_commute,
    fun ω h1 htr ↦ B.not_exists_tracial_linearMap ⟨posMapCLM ω, h1, htr⟩,
    X, Y, P₁, P₂, (2 : ℂ) • P₁, (2 : ℂ) • P₂, hX, hY, hP₁, hP₂, hadd,
    by simp only [mul_smul_comm, hP₁.1], by simp only [mul_smul_comm, hP₂.1],
    hJ_ne, fun ω h1 ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ymAction_pauli_pos h1 hX hY hZ hZsq hXY
  · have hlip : lipNorm X Z = 2 := by
      have hXZ : X * Z = Complex.I • Y := by
        have h := congrArg star hZX
        rw [star_mul, hZ.star_eq, hX.star_eq, star_smul, hY.star_eq, star_neg, Complex.star_def,
          Complex.conj_I, neg_neg] at h
        exact h
      have hcomm : adOp X Z = ((2 : ℂ) * Complex.I) • Y := by
        rw [adOp_apply, hXZ, hZX, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; ring
      have hnormY : ‖Y‖ = 1 := by
        have hsq : ‖Y‖ * ‖Y‖ = 1 := by
          rw [← CStarRing.norm_star_mul_self, hY.star_eq, hYsq, norm_one]
        nlinarith [norm_nonneg Y]
      rw [lipNorm, hcomm, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hnormY,
        mul_one]
    exact one_le_spectralDist_of_lipNorm_le ω (by rw [hlip]; norm_num)
      (by rw [hlip, hdiff, add_mul, hZsq, map_add, h1]; norm_num)
  · exact spectralAction_eq_zero_of_sq_eq_one ω hXsq

/-- Every `BoundedSystem` admits a normalized state `ω`, centralizer gauge fields `X, Y`, a neutral
self-adjoint source `J ≠ 0` solving `ymCurrent X Y + J = 0`, and a nontrivial density state `ρ`,
witnessing sourced Yang–Mills stationarity, closed-universe Gauss neutrality, the no-monopole
obstruction, the on-shell Ward identity, unitary and coupled Schrödinger–Heisenberg conservation of
`unifiedAction ω` and `spectralDist ω`, and a nonzero field-strength uncertainty lower bound. -/
theorem exists_coupled_matter_gauge_dynamics :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (X Y J ρ : B.Alg) (_hX_sa : IsSelfAdjoint X)
      (hρ_cent : ρ ∈ stateCentralizer ω) (hρ_nn : 0 ≤ ρ),
      ω 1 = 1 ∧
      X ∈ stateCentralizer ω ∧ Y ∈ stateCentralizer ω ∧ IsSelfAdjoint Y ∧
      IsSelfAdjoint J ∧ J ≠ 0 ∧ ω J = 0 ∧
      ymCurrent X Y + (1 : ℂ) • J = 0 ∧
      expectation ω J (fieldStrength X Y) = 0 ∧
      (∀ δa : B.Alg, IsSelfAdjoint δa → (ω ((ymCurrent X Y + J) * δa)).re = 0) ∧
      IsDensityState ω ρ ∧ ρ ≠ 1 ∧
      (∀ Y' : B.Alg, ymCurrent X Y' + (1 : ℂ) • ρ ≠ 0) ∧
      expectation ω ρ (fieldStrength X Y) ≠ 0 ∧
      0 < stateVariance (densityPosMap ω ρ hρ_cent hρ_nn) X *
        stateVariance (densityPosMap ω ρ hρ_cent hρ_nn) Y ∧
      innerDeriv X ρ ≠ 0 ∧
      unifiedAction ω (X * ρ * star X) (X * X * star X) (X * Y * star X) =
        unifiedAction ω ρ X Y := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, hX_cent, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, hXYanti, _, _, _, _, _, _, _, hωX, hωY, hωZ⟩
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2s : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
  let P : B.Alg := ((2 : ℂ)⁻¹) • (1 + Z)
  let ρ : B.Alg := (2 : ℂ) • P
  have hP : IsProjection P :=
    ⟨by
      simp only [P, smul_mul_smul_comm]
      have h : ((1 : B.Alg) + Z) * ((1 : B.Alg) + Z) = (2 : ℂ) • ((1 : B.Alg) + Z) := by
        simp only [add_mul, mul_add, mul_one, one_mul, hZsq, two_smul]; abel
      rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one],
     by
      change star (((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z)) = ((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z)
      rw [star_smul, h2s, star_add, star_one, hZ_sa.star_eq]⟩
  have hP_cent : P ∈ stateCentralizer ω :=
    SMulMemClass.smul_mem _ (add_mem (one_mem _) hZ_cent)
  have hωP : ω P = (2 : ℂ)⁻¹ := by
    simp only [P, map_smul, map_add, hω1, hωZ, add_zero, smul_eq_mul, mul_one]
  have hρ_eq : ρ = 1 + Z := by
    simp only [ρ, P, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hρ_ds : IsDensityState ω ρ := by
    refine ⟨SMulMemClass.smul_mem _ hP_cent, ?_, ?_⟩
    · have hnn : (0 : B.Alg) ≤ P := by
        have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
        rw [← hsq]; exact star_mul_self_nonneg P
      dsimp only [ρ]; rw [two_smul]; exact add_nonneg hnn hnn
    · simp only [ρ, map_smul, hωP, smul_eq_mul, mul_inv_cancel₀ h2ne]
  have hρ_ne1 : ρ ≠ 1 := by
    intro h1
    rw [hρ_eq] at h1
    have hZ0 : Z = 0 := add_eq_left.mp h1
    have h0 : Z * Z = 0 := by rw [hZ0, zero_mul]
    rw [hZsq] at h0
    exact one_ne_zero h0
  have hJ_cur : ymCurrent X Y = (4 : ℂ) • Y := by
    have hYX : Y * X = -(X * Y) := eq_neg_of_add_eq_zero_right hXYanti
    have hF : fieldStrength X Y = (2 * Complex.I) • (X * Y) := by
      rw [fieldStrength, adOp_apply, hYX, sub_neg_eq_add, ← two_smul ℂ (X * Y), smul_smul,
        mul_comm Complex.I 2]
    rw [ymCurrent, hF, adOp_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul]
    have hcoeff : (-Complex.I) * (2 * Complex.I) = 2 := by
      calc (-Complex.I) * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; ring
    have hcomm : X * (X * Y) - (X * Y) * X = (2 : ℂ) • Y := by
      calc X * (X * Y) - (X * Y) * X = X * (X * Y) - X * (Y * X) := by rw [mul_assoc]
        _ = (X * X) * Y + (X * X) * Y := by rw [hYX, mul_neg, sub_neg_eq_add, mul_assoc]
        _ = (2 : ℂ) • Y := by rw [hXsq, one_mul, ← two_smul ℂ Y]
    rw [hcoeff, hcomm, smul_smul]; norm_num
  let J : B.Alg := (-4 : ℂ) • Y
  have hJ_sa : IsSelfAdjoint J := by
    change star ((-4 : ℂ) • Y) = (-4 : ℂ) • Y
    rw [star_smul, hY_sa.star_eq, star_neg]
    have h4 : star (4 : ℂ) = (4 : ℂ) := by
      rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
    rw [h4]
  have hY_ne : Y ≠ 0 := by
    intro h0
    have h1 : Y * Y = 0 := by rw [h0, zero_mul]
    rw [hYsq] at h1
    exact one_ne_zero h1
  have hJ_ne : J ≠ 0 := fun h0 ↦
    hY_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hsol : ymCurrent X Y + J = 0 := by
    rw [hJ_cur]; dsimp only [J]; rw [← add_smul]; norm_num
  have hωJ : ω J = 0 := gauss_law_closed_universe hX_cent hsol
  have hward : expectation ω J (fieldStrength X Y) = 0 :=
    expectation_fieldStrength_eq_zero_of_sourced_ym hX_cent hY_cent hsol
  have hstat : ∀ δa : B.Alg, IsSelfAdjoint δa → (ω ((ymCurrent X Y + J) * δa)).re = 0 :=
    fun δa _ ↦ by rw [hsol, zero_mul, map_zero, Complex.zero_re]
  have hnomon : ∀ Y' : B.Alg, ymCurrent X Y' + (1 : ℂ) • ρ ≠ 0 := fun Y' ↦ by
    simpa using no_monopole_density_source hX_cent hρ_ds Y'
  have hF : fieldStrength X Y = (2 : ℂ) • Z := by
    rw [fieldStrength, adOp_apply, hXY, pauli_mul_rev hX_sa hY_sa hZ_sa hXY, ← sub_smul, smul_smul]
    congr 1
    calc Complex.I * (-Complex.I - Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  have hexpF : expectation ω ρ (fieldStrength X Y) = 2 := by
    change ω (ρ * fieldStrength X Y) = 2
    rw [hρ_eq, hF, mul_smul_comm, add_mul, one_mul, hZsq, map_smul, map_add, hωZ, hω1, zero_add,
      smul_eq_mul, mul_one]
  have hnormF : expectation ω ρ (fieldStrength X Y) ≠ 0 := by
    rw [hexpF]; norm_num
  have hunc : 0 < stateVariance (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1) X *
      stateVariance (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1) Y := by
    have h := uncertainty_lower_bound_by_fieldStrength hρ_ds.1 hρ_ds.2.1 hX_sa hY_sa
    have hZY : Z * Y = Complex.I • X := by
      calc Z * Y = (Complex.I • (X * Y)) * Y := by
            rw [hXY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        _ = Complex.I • (X * (Y * Y)) := by rw [smul_mul_assoc, mul_assoc]
        _ = Complex.I • X := by rw [hYsq, mul_one]
    have hexpX : expectation ω ρ X = 0 := by
      change ω (ρ * X) = 0
      rw [hρ_eq, add_mul, one_mul, map_add, hωX, hZX, map_smul, hωY, smul_zero, add_zero]
    have hexpY : expectation ω ρ Y = 0 := by
      change ω (ρ * Y) = 0
      rw [hρ_eq, add_mul, one_mul, map_add, hωY, hZY, map_smul, hωX, smul_zero, add_zero]
    have hexpXY : expectation ω ρ (X * Y) = -Complex.I := by
      change ω (ρ * (X * Y)) = -Complex.I
      rw [hXY, mul_smul_comm, map_smul, hρ_eq, add_mul, one_mul, hZsq, map_add, hωZ, hω1,
        zero_add, smul_eq_mul, mul_one]
    rw [hexpX, hexpY, zero_smul, sub_zero, sub_zero, hexpXY] at h
    norm_num at h
    linarith
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hcomm_XZ : X * Z - Z * X = ((2 : ℂ) * Complex.I) • Y := by
    rw [hXZ, hZX, neg_smul, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  have hd_ρ : innerDeriv X ρ ≠ 0 := by
    have heq : innerDeriv X ρ = innerDeriv X Z := by
      rw [hρ_eq, map_add, innerDeriv_one, zero_add]
    rw [heq]
    intro h0
    rw [innerDeriv_apply, hcomm_XZ, smul_smul] at h0
    have hc : Complex.I * ((2 : ℂ) * Complex.I) = -2 := by
      calc
        Complex.I * ((2 : ℂ) * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc] at h0
    exact hY_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hX_unit : star X * X = 1 := by rw [hX_sa.star_eq, hXsq]
  refine ⟨ω, X, Y, J, ρ, hX_sa, hρ_ds.1, hρ_ds.2.1, hω1, hX_cent, hY_cent, hY_sa, hJ_sa, hJ_ne,
    hωJ, ?_, hward, hstat, hρ_ds, hρ_ne1, hnomon, hnormF, hunc, hd_ρ,
    unifiedAction_unitary_conj hX_cent hX_unit ρ X Y⟩
  simpa using hsol

/-- Every `BoundedSystem` admits a normalized state `ω`, a `Ψ`-odd centralizer Higgs vacuum `D`
(`D * D = 1`) globally minimizing `spectralAction ω` at `0`, an anticommuting Goldstone mode `δG`, a
commuting radial Higgs mode `δH` with positive quadratic stiffness, and an excited `Ψ`-odd Dirac
operator `D'` with nonzero `Ψ`-odd zero-mean matter source `ρ_src` satisfying Euler–Lagrange
stationarity and lowering `spectralMatterAction ω ρ_src D'` below `spectralAction ω D'`. -/
theorem exists_spectral_action_higgs_and_goldstone_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (Ψ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (D D' δG δH ρ_src : B.Alg),
      ω 1 = 1 ∧ (∀ x : B.Alg, ω (Ψ x) = ω x) ∧
      D ∈ stateCentralizer ω ∧ IsSelfAdjoint D ∧ Ψ D = -D ∧ D * D = 1 ∧
      IsSelfAdjoint δG ∧ δG ≠ 0 ∧ D * δG + δG * D = 0 ∧
      IsSelfAdjoint δH ∧ δH ≠ 0 ∧ Commute D δH ∧
      spectralAction ω D = 0 ∧
      (∀ δ : B.Alg, spectralAction ω D ≤ spectralAction ω (D + δ)) ∧
      spectralAction ω (D + δG) = 1 ∧
      0 < gnsNormSq ω (D * δH + δH * D) ∧
      D' ∈ stateCentralizer ω ∧ IsSelfAdjoint D' ∧ Ψ D' = -D' ∧
      0 < spectralAction ω D' ∧
      IsSelfAdjoint ρ_src ∧ ρ_src ≠ 0 ∧ Ψ ρ_src = -ρ_src ∧ ω ρ_src = 0 ∧
      (∀ δ : B.Alg, IsSelfAdjoint δ →
        (ω (ρ_src * δ)).re +
          (ω ((D' * D' - 1) * (D' * δ + δ * D'))).re +
          (ω ((D' * δ + δ * D') * (D' * D' - 1))).re = 0) ∧
      spectralMatterAction ω ρ_src D' < spectralAction ω D' := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, α, P, Q, e, _, hω1, _, hinv, _, hα_cent, _, hP, hQ, hPQ, hsum, he_star, hstar_e, he_sq,
      hP_cent, hQ_cent, he_cent, hωeq, hωP_pos, _, _, _, hPα, hQα, heα, hωPα, hωQα, _⟩
  let X : B.Alg := e + star e
  let Z : B.Alg := P - Q
  have hX_sa : IsSelfAdjoint X := by
    change star (e + star e) = e + star e; rw [star_add, star_star, add_comm]
  have hZ_sa : IsSelfAdjoint Z := by
    change star (P - Q) = P - Q; rw [star_sub, hP.2.star_eq, hQ.2.star_eq]
  have hX_cent : X ∈ stateCentralizer ω := add_mem he_cent (star_mem he_cent)
  have hZ_cent : Z ∈ stateCentralizer ω := sub_mem hP_cent hQ_cent
  have hse_sq : star e * star e = 0 := by
    have h := congrArg star he_sq; simpa [star_mul] using h
  have hXsq : X * X = 1 := by
    dsimp only [X]
    rw [add_mul, mul_add, mul_add, he_sq, he_star, hstar_e, hse_sq, zero_add, add_zero, hsum]
  have hQP : Q * P = 0 := by
    have h := congrArg star hPQ; simpa [star_mul, hP.2.star_eq, hQ.2.star_eq] using h
  have hZsq : Z * Z = 1 := by
    dsimp only [Z]; rw [sub_mul, mul_sub, mul_sub, hP.1, hQ.1, hPQ, hQP, sub_zero, zero_sub,
      sub_neg_eq_add, hsum]
  have hPe : P * e = e := by
    have hQe : Q * e = 0 := by rw [← hstar_e, mul_assoc, he_sq, mul_zero]
    calc P * e = (P + Q) * e := by rw [add_mul, hQe, add_zero]
      _ = e := by rw [hsum, one_mul]
  have hPse : P * star e = 0 := by
    have heP : e * P = 0 := by rw [← he_star, ← mul_assoc, he_sq, zero_mul]
    have h := congrArg star heP; simpa [star_mul, hP.2.star_eq] using h
  have hPX : P * X = e := by dsimp only [X]; rw [mul_add, hPe, hPse, add_zero]
  have hXP : X * P = star e := by
    have h := congrArg star hPX; simpa [star_mul, hP.2.star_eq, hX_sa.star_eq] using h
  have hZXanti : Z * X + X * Z = 0 := by
    have hQX : Q * X = star e := by
      have h1 : P * X + Q * X = X := by rw [← add_mul, hsum, one_mul]
      rw [hPX] at h1; dsimp only [X] at h1; exact add_left_cancel h1
    have hXQ : X * Q = e := by
      have h := congrArg star hQX; simpa [star_mul, hQ.2.star_eq, hX_sa.star_eq] using h
    dsimp only [Z]; rw [sub_mul, mul_sub, hPX, hQX, hXP, hXQ]; abel
  -- Parity automorphism Ψ(a) = X * a * X
  let Ψ : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
    { toFun := fun a ↦ X * a * X
      invFun := fun a ↦ X * a * X
      left_inv := fun a ↦ by
        calc X * (X * a * X) * X = (X * X) * a * (X * X) := by simp only [mul_assoc]
          _ = a := by rw [hXsq, one_mul, mul_one]
      right_inv := fun a ↦ by
        calc X * (X * a * X) * X = (X * X) * a * (X * X) := by simp only [mul_assoc]
          _ = a := by rw [hXsq, one_mul, mul_one]
      map_mul' := fun a b ↦ by
        calc X * (a * b) * X = X * a * (X * X) * b * X := by
              rw [hXsq, mul_one]; simp only [mul_assoc]
          _ = (X * a * X) * (X * b * X) := by simp only [mul_assoc]
      map_add' := fun a b ↦ by simp only [mul_add, add_mul]
      map_smul' := fun r a ↦ by simp only [mul_smul_comm, smul_mul_assoc]
      map_star' := fun a ↦ by simp only [star_mul, hX_sa.star_eq, mul_assoc] }
  have hωΨ : ∀ a : B.Alg, ω (Ψ a) = ω a := fun a ↦ by
    change ω (X * a * X) = ω a
    rw [mul_assoc, hX_cent (a * X), mul_assoc, hXsq, mul_one]
  have hΨZ : Ψ Z = -Z := by
    change X * Z * X = -Z
    have hXZ : X * Z = -(Z * X) := eq_neg_of_add_eq_zero_right hZXanti
    rw [hXZ, neg_mul, mul_assoc, hXsq, mul_one]
  have hXα : ∀ a : B.Alg, X * α a = α a * X := fun a ↦ by
    have hseα : star e * α a = α a * star e := by
      have h := congrArg star (heα (star a))
      simpa [star_mul, ← map_star] using h.symm
    dsimp only [X]; rw [add_mul, mul_add, heα, hseα]
  have hΨα : ∀ a : B.Alg, Ψ (α a) = α a := fun a ↦ by
    change X * α a * X = α a
    rw [hXα, mul_assoc, hXsq, mul_one]
  have hX_ne : X ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hXsq; exact zero_ne_one hXsq
  have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hZsq; exact zero_ne_one hZsq
  have hmin : spectralAction ω Z = 0 := spectralAction_eq_zero_of_sq_eq_one ω hZsq
  have hgold : spectralAction ω (Z + X) = 1 := by
    have hsq : (Z + X) * (Z + X) - (1 : B.Alg) = 1 := by
      have hexp : (Z + X) * (Z + X) = Z * Z + (Z * X + X * Z) + X * X := by
        simp only [add_mul, mul_add]; abel
      rw [hexp, hZsq, hZXanti, add_zero, hXsq]; abel
    rw [spectralAction, hsDistSq, hsq]
    change (ω (star (1 : B.Alg) * (1 : B.Alg))).re = 1
    rw [star_one, mul_one, hω1, Complex.one_re]
  have hhiggs_mass : 0 < gnsNormSq ω (Z * Z + Z * Z) := by
    rw [hZsq]; unfold gnsNormSq
    rw [star_add, star_one, add_mul, mul_add, one_mul, map_add, map_add, hω1]
    norm_num
  -- Localized excitation D' = Z * (1 + α P)
  let E : B.Alg := α P
  have hE : IsProjection E := ⟨by dsimp only [E]; rw [← map_mul, hP.1], by
    change star (α P) = α P; rw [← map_star, hP.2.star_eq]⟩
  have hE_cent : E ∈ stateCentralizer ω := hα_cent P hP_cent
  have hZE : Z * E = E * Z := by
    dsimp only [Z, E]; rw [sub_mul, mul_sub, hPα, hQα]
  let D' : B.Alg := Z * (1 + E)
  have hD'_cent : D' ∈ stateCentralizer ω := mul_mem hZ_cent (add_mem (one_mem _) hE_cent)
  have hD'_sa : IsSelfAdjoint D' := by
    change star (Z * (1 + E)) = Z * (1 + E)
    rw [star_mul, star_add, star_one, hE.2.star_eq, hZ_sa.star_eq, add_mul, mul_add, one_mul,
      mul_one, hZE]
  have hΨD' : Ψ D' = -D' := by
    dsimp only [D']; rw [map_mul, map_add, map_one, hΨZ, hΨα, neg_mul]
  have hD'2_sub : D' * D' - (1 : B.Alg) = (3 : ℂ) • E := by
    have hD'2 : D' * D' = 1 + (3 : ℂ) • E := by
      dsimp only [D']
      have hcomm1E : (1 + E) * Z = Z * (1 + E) := by
        rw [add_mul, mul_add, one_mul, mul_one, hZE]
      calc Z * (1 + E) * (Z * (1 + E)) = Z * ((1 + E) * Z) * (1 + E) := by simp only [mul_assoc]
        _ = (Z * Z) * ((1 + E) * (1 + E)) := by rw [hcomm1E]; simp only [mul_assoc]
        _ = 1 + (3 : ℂ) • E := by
            rw [hZsq, one_mul, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hE.1]
            have h3 : E + E + E = (3 : ℂ) • E := by
              rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
            rw [← h3]; abel
    rw [hD'2, add_sub_cancel_left]
  have hωE_pos : 0 < (ω E).re := by dsimp only [E]; rw [hinv]; exact hωP_pos
  have hact_pos : 0 < spectralAction ω D' := by
    rw [spectralAction, hsDistSq, hD'2_sub]
    have h3s : star (3 : ℂ) = (3 : ℂ) := by
      rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
    rw [star_smul, h3s, hE.2.star_eq, smul_mul_smul_comm, hE.1, map_smul, smul_eq_mul,
      show (3 : ℂ) * 3 = ((9 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  have hglobal_min : ∀ δ : B.Alg, spectralAction ω Z ≤ spectralAction ω (Z + δ) := fun δ ↦ by
    rw [hmin]; exact gnsNormSq_nonneg ω _
  let ρ_src : B.Alg := (-24 : ℂ) • (Z * E)
  have h24s : star (-24 : ℂ) = (-24 : ℂ) := by
    rw [star_neg, Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
  have hZE_sa : IsSelfAdjoint (Z * E) := by
    change star (Z * E) = Z * E; rw [star_mul, hE.2.star_eq, hZ_sa.star_eq, hZE]
  have hρ_sa : IsSelfAdjoint ρ_src := by
    change star ((-24 : ℂ) • (Z * E)) = (-24 : ℂ) • (Z * E)
    rw [star_smul, h24s, hZE_sa.star_eq]
  have hZE_ne : Z * E ≠ 0 := by
    intro h0
    have hE0 : E = 0 := by
      calc E = (Z * Z) * E := by rw [hZsq, one_mul]
        _ = Z * (Z * E) := by rw [mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
    rw [hE0, map_zero, Complex.zero_re] at hωE_pos; exact lt_irrefl 0 hωE_pos
  have hρ_ne : ρ_src ≠ 0 := fun h0 ↦ hZE_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hpar1 : Ψ ρ_src = -ρ_src := by
    dsimp only [ρ_src]; rw [map_smul, map_mul, hΨZ, hΨα, neg_mul, smul_neg]
  have hpar2 : ω ρ_src = 0 := by
    dsimp only [ρ_src, Z, E]
    rw [map_smul, sub_mul, map_sub, hωPα, hωQα, hωeq, sub_self, smul_zero]
  have hED' : E * D' = (2 : ℂ) • (Z * E) := by
    dsimp only [D']
    calc E * (Z * (1 + E)) = (E * Z) * (1 + E) := by rw [← mul_assoc]
      _ = Z * (E * (1 + E)) := by rw [← hZE, mul_assoc]
      _ = Z * (E + E) := by rw [mul_add, mul_one, hE.1]
      _ = (2 : ℂ) • (Z * E) := by rw [mul_add, ← two_smul ℂ (Z * E)]
  have hD'E : D' * E = (2 : ℂ) • (Z * E) := by
    dsimp only [D']
    rw [mul_assoc, add_mul, one_mul, hE.1, ← two_smul ℂ E, mul_smul_comm]
  have hEL : ∀ δ : B.Alg, IsSelfAdjoint δ →
      (ω (ρ_src * δ)).re +
        (ω ((D' * D' - 1) * (D' * δ + δ * D'))).re +
        (ω ((D' * δ + δ * D') * (D' * D' - 1))).re = 0 := by
    intro δ _
    have hω1' : ω ((D' * D' - 1) * (D' * δ + δ * D')) = (12 : ℂ) * ω (Z * E * δ) := by
      rw [hD'2_sub, smul_mul_assoc, map_smul, mul_add, map_add, ← mul_assoc E D' δ, hED',
        smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul]
      have h2 : ω (E * (δ * D')) = (2 : ℂ) * ω (Z * E * δ) := by
        rw [← mul_assoc, ← hD'_cent (E * δ), ← mul_assoc, hD'E,
          smul_mul_assoc, map_smul, smul_eq_mul]
      rw [h2]; ring
    have hω2' : ω ((D' * δ + δ * D') * (D' * D' - 1)) = (12 : ℂ) * ω (Z * E * δ) := by
      rw [hD'2_sub, mul_smul_comm, map_smul, add_mul, map_add, smul_eq_mul]
      have h1 : ω (D' * δ * E) = (2 : ℂ) * ω (Z * E * δ) := by
        rw [← hE_cent (D' * δ), ← mul_assoc, hED', smul_mul_assoc, map_smul, smul_eq_mul]
      have h2 : ω (δ * D' * E) = (2 : ℂ) * ω (Z * E * δ) := by
        rw [mul_assoc, hD'E, mul_smul_comm, map_smul, smul_eq_mul,
          (mul_mem hZ_cent hE_cent) δ]
      rw [h1, h2]; ring
    have hω_src : ω (ρ_src * δ) = (-24 : ℂ) * ω (Z * E * δ) := by
      dsimp only [ρ_src]; rw [smul_mul_assoc, map_smul, smul_eq_mul]
    rw [hω_src, hω1', hω2', ← Complex.add_re, ← Complex.add_re]
    have h0 : (-24 : ℂ) * ω (Z * E * δ) + 12 * ω (Z * E * δ) + 12 * ω (Z * E * δ) = 0 := by ring
    rw [h0, Complex.zero_re]
  have hexp_neg : (expectation ω ρ_src D').re < 0 := by
    change (ω (((-24 : ℂ) • (Z * E)) * D')).re < 0
    rw [smul_mul_assoc, mul_assoc Z E D', hED', mul_smul_comm, ← mul_assoc, hZsq, one_mul,
      smul_smul, map_smul, smul_eq_mul, show (-24 : ℂ) * 2 = ((-48 : ℝ) : ℂ) by norm_num,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  have hlt : spectralMatterAction ω ρ_src D' < spectralAction ω D' := by
    unfold spectralMatterAction; linarith
  exact ⟨ω, Ψ, Z, D', X, Z, ρ_src, hω1, hωΨ, hZ_cent, hZ_sa, hΨZ, hZsq,
    hX_sa, hX_ne, hZXanti, hZ_sa, hZ_ne, Commute.refl Z, hmin, hglobal_min, hgold,
    hhiggs_mass, hD'_cent, hD'_sa, hΨD', hact_pos, hρ_sa, hρ_ne, hpar1, hpar2, hEL, hlt⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a centralizer Higgs vacuum `Φ`
(`Φ * Φ = 1`) with chiral projections `P₁, P₂` (`IsChiralSplit Φ P₁ P₂`), and non-commuting gauge
fields `X, Y` witnessing unbroken/broken splitting via `projPinch`, Proca mass generation
`0 < ymAction ω Φ (X + Φ)`, a stationary BPS vacuum `(P₁, P₂, Φ)` achieving
`ymHiggsAction ω P₁ P₂ Φ = 0`, and an excited broken configuration with `0 < ymHiggsAction ω X Y Φ`
invariant under centralizer unitary conjugation. -/
theorem exists_ym_higgs_bps_and_proca_mass_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Φ U P₁ P₂ : B.Alg),
      ω 1 = 1 ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Φ ∧ Φ ∈ stateCentralizer ω ∧
      Φ * Φ = 1 ∧
      U ∈ stateCentralizer ω ∧ star U * U = 1 ∧ U ≠ 1 ∧
      IsChiralSplit Φ P₁ P₂ ∧
      P₁ * P₂ = 0 ∧
      projPinch P₁ P₂ (X + Φ) = Φ ∧
      (X + Φ) - projPinch P₁ P₂ (X + Φ) = X ∧
      0 < ymAction ω Φ (X + Φ) ∧
      ymHiggsAction ω P₁ P₂ Φ = 0 ∧
      (∀ δa : B.Alg, IsSelfAdjoint δa →
        (ω ((ymCurrent P₁ P₂ + ymCurrent Φ P₂) * δa)).re = 0) ∧
      0 < ymHiggsAction ω X Y Φ ∧
      ymHiggsAction ω (U * X * star U) (U * Y * star U) (U * Φ * star U) =
        ymHiggsAction ω X Y Φ := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, _, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, _, hZXanti, _, _, _, _, _, _, _, hωY, _⟩
  have hU1 : star Y * Y = 1 := by rw [hY_sa.star_eq, hYsq]
  have hU_ne : Y ≠ 1 := by
    intro h1
    have h := congrArg ω h1
    rw [hωY, hω1] at h
    exact zero_ne_one h
  let P₁ : B.Alg := ((2 : ℂ)⁻¹) • (1 + Z)
  let P₂ : B.Alg := ((2 : ℂ)⁻¹) • (1 - Z)
  have h2s : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
  have hP₁ : IsProjection P₁ := by
    refine ⟨?_, ?_⟩
    · simp only [P₁, smul_mul_assoc, mul_smul_comm, smul_smul]
      have hmul : (1 + Z) * (1 + Z) = (2 : ℂ) • (1 + Z) := by
        calc (1 + Z) * (1 + Z) = 1 + Z + Z + Z * Z := by
              simp only [add_mul, mul_add, one_mul, mul_one]; abel
          _ = 1 + Z + Z + 1 := by rw [hZsq]
          _ = (2 : ℂ) • (1 + Z) := by rw [two_smul]; abel
      rw [hmul, smul_smul]; congr 1; norm_num
    · change star (((2 : ℂ)⁻¹) • (1 + Z)) = ((2 : ℂ)⁻¹) • (1 + Z)
      rw [star_smul, h2s, star_add, star_one, hZ_sa.star_eq]
  have hP₁_add_P₂ : P₁ + P₂ = 1 := by
    simp only [P₁, P₂, ← smul_add]
    have h : (1 : B.Alg) + Z + (1 - Z) = (2 : ℂ) • 1 := by rw [two_smul]; abel
    rw [h, smul_smul]; norm_num
  have hP₁_sub_P₂ : P₁ - P₂ = Z := by
    simp only [P₁, P₂, ← smul_sub]
    have h : (1 : B.Alg) + Z - (1 - Z) = (2 : ℂ) • Z := by rw [two_smul]; abel
    rw [h, smul_smul]; norm_num
  have hcompl : 1 - P₁ = P₂ := by rw [← hP₁_add_P₂, add_sub_cancel_left]
  have hP₂ : IsProjection P₂ := by rw [← hcompl]; exact hP₁.complement
  have hsplit : IsChiralSplit Z P₁ P₂ := ⟨hP₁, hP₂, hP₁_add_P₂, hP₁_sub_P₂⟩
  have hP₁_P₂ : P₁ * P₂ = 0 := by rw [← hcompl]; exact hP₁.mul_complement
  have hP₂_P₁ : P₂ * P₁ = 0 := by rw [← hcompl]; exact hP₁.complement_mul
  have hcomm_P : Commute P₁ P₂ := by change P₁ * P₂ = P₂ * P₁; rw [hP₁_P₂, hP₂_P₁]
  have hcomm_ZP₁ : Commute Z P₁ := by
    change Z * (((2 : ℂ)⁻¹) • (1 + Z)) = (((2 : ℂ)⁻¹) • (1 + Z)) * Z
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
  have hcomm_ZP₂ : Commute Z P₂ := by
    change Z * (((2 : ℂ)⁻¹) • (1 - Z)) = (((2 : ℂ)⁻¹) • (1 - Z)) * Z
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul]
  have hZXZ : Z * X * Z = -X := by
    have hXZ : X * Z = -(Z * X) := eq_neg_of_add_eq_zero_right hZXanti
    calc Z * X * Z = Z * (X * Z) := by rw [mul_assoc]
      _ = Z * (-(Z * X)) := by rw [hXZ]
      _ = -((Z * Z) * X) := by rw [mul_neg, mul_assoc]
      _ = -X := by rw [hZsq, one_mul]
  have hZZZ : Z * Z * Z = Z := by rw [hZsq, one_mul]
  have hpinch : projPinch P₁ P₂ (X + Z) = Z := by
    unfold projPinch
    simp only [P₁, P₂, smul_mul_assoc, mul_smul_comm, smul_smul]
    have h1 : (1 + Z) * (X + Z) * (1 + Z) + (1 - Z) * (X + Z) * (1 - Z) =
        (4 : ℂ) • Z := by
      have hA : (1 + Z) * (X + Z) * (1 + Z) =
          (X + Z) + (X + Z) * Z + Z * (X + Z) + Z * (X + Z) * Z := by
        simp only [add_mul, mul_add, one_mul, mul_one]; abel
      have hB : (1 - Z) * (X + Z) * (1 - Z) =
          (X + Z) - (X + Z) * Z - Z * (X + Z) + Z * (X + Z) * Z := by
        simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
      rw [hA, hB]; simp only [mul_add, add_mul, hZXZ, hZZZ]
      have h4 : (4 : ℂ) • Z = Z + Z + Z + Z := by
        rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul, two_smul]; abel
      rw [h4]; abel
    rw [← smul_add, h1, smul_smul]; norm_num
  have hodd : (X + Z) - projPinch P₁ P₂ (X + Z) = X := by rw [hpinch]; abel
  have hproca : 0 < ymAction ω Z (X + Z) := by
    have hF : fieldStrength Z (X + Z) = fieldStrength Z X := by
      simp only [fieldStrength, map_add, smul_add]
      have h0 : adOp Z Z = 0 := by rw [adOp_apply, sub_self]
      rw [h0, smul_zero, add_zero]
    have hFZX : fieldStrength Z X = (2 * Complex.I) • (Z * X) := by
      have hXZ : X * Z = -(Z * X) := eq_neg_of_add_eq_zero_right hZXanti
      rw [fieldStrength, adOp_apply, hXZ, sub_neg_eq_add, ← two_smul ℂ (Z * X), smul_smul,
        mul_comm Complex.I 2]
    rw [ymAction, hF, hFZX]
    have hstar : star (2 * Complex.I) = -(2 * Complex.I) := by
      rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
      ring
    have hcoeff : -(2 * Complex.I) * (2 * Complex.I) = (4 : ℂ) := by
      calc -(2 * Complex.I) * (2 * Complex.I) = -4 * (Complex.I * Complex.I) := by ring
        _ = 4 := by rw [Complex.I_mul_I]; ring
    unfold gnsNormSq
    rw [star_smul, hstar, smul_mul_assoc, mul_smul_comm, smul_smul, hcoeff, star_mul, hZ_sa.star_eq,
      hX_sa.star_eq, mul_assoc, ← mul_assoc Z Z, hZsq, one_mul, hXsq, map_smul, hω1, smul_eq_mul,
      mul_one]
    norm_num
  have hbps : ymHiggsAction ω P₁ P₂ Z = 0 :=
    ymHiggsAction_eq_zero_of_flat_unbroken ω hcomm_P hcomm_ZP₁ hcomm_ZP₂ hZsq
  have hbps_stat : ∀ δa : B.Alg, IsSelfAdjoint δa →
      (ω ((ymCurrent P₁ P₂ + ymCurrent Z P₂) * δa)).re = 0 := by
    have hJ1 : ymCurrent P₁ P₂ = 0 := by
      simp [ymCurrent, (fieldStrength_eq_zero_iff _ _).mpr hcomm_P]
    have hJ2 : ymCurrent Z P₂ = 0 := by
      simp [ymCurrent, (fieldStrength_eq_zero_iff _ _).mpr hcomm_ZP₂]
    intro δa _
    rw [hJ1, hJ2, add_zero, zero_mul, map_zero, Complex.zero_re]
  have hact_XY : 0 < ymAction ω X Y := ymAction_pauli_pos hω1 hX_sa hY_sa hZ_sa hZsq hXY
  have hspec_Z : spectralAction ω Z = 0 := spectralAction_eq_zero_of_sq_eq_one ω hZsq
  have hexc : 0 < ymHiggsAction ω X Y Z := by
    rw [ymHiggsAction, hspec_Z, add_zero]
    linarith [ymAction_nonneg ω Z X, ymAction_nonneg ω Z Y]
  exact ⟨ω, X, Y, Z, Y, P₁, P₂, hω1, hX_sa, hY_sa, hZ_sa, hZ_cent, hZsq, hY_cent, hU1, hU_ne,
    hsplit, hP₁_P₂, hpinch, hodd, hproca, hbps, hbps_stat, hexc,
    ymHiggsAction_unitary_conj hY_cent hU1 (by rw [hY_sa.star_eq, hYsq]) X Y Z⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, commuting Klein-4 automorphisms
`(flipAut, signAut)` preserving `ω`, a `flipAut`-odd centralizer Higgs vacuum `D`, and gauge fields
`X, Y` whose `fieldStrength` and `ymCurrent` reverse sign under `flipAut` and are fixed by
`signAut`, while `ymAction ω`, `unifiedAction ω`, `spectralAction ω`, `spectralMatterAction ω`, and
`ymHiggsAction ω` are all invariant under both symmetries. -/
theorem exists_klein4_cpt_unified_symmetry :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X Y D : B.Alg),
      ω 1 = 1 ∧
      (∀ x : B.Alg, ω (flipAut x) = ω x) ∧
      (∀ x : B.Alg, ω (signAut x) = ω x) ∧
      X ∈ stateCentralizer ω ∧ Y ∈ stateCentralizer ω ∧ D ∈ stateCentralizer ω ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint D ∧
      D * D = 1 ∧
      flipAut X = X ∧ flipAut Y = -Y ∧ flipAut D = -D ∧
      signAut X = X ∧ signAut Y = Y ∧ signAut D = D ∧
      flipAut (fieldStrength X Y) = -fieldStrength X Y ∧
      flipAut (ymCurrent X Y) = -ymCurrent X Y ∧
      signAut (fieldStrength X Y) = fieldStrength X Y ∧
      signAut (ymCurrent X Y) = ymCurrent X Y ∧
      ymAction ω (flipAut X) (flipAut Y) = ymAction ω X Y ∧
      unifiedAction ω (flipAut D) (flipAut X) (flipAut Y) = unifiedAction ω D X Y ∧
      spectralAction ω (flipAut D) = spectralAction ω D ∧
      spectralMatterAction ω (flipAut D) (flipAut D) =
        spectralMatterAction ω D D ∧
      ymHiggsAction ω (flipAut X) (flipAut Y) (flipAut D) = ymHiggsAction ω X Y D ∧
      ymAction ω (signAut X) (signAut Y) = ymAction ω X Y ∧
      unifiedAction ω (signAut D) (signAut X) (signAut Y) = unifiedAction ω D X Y ∧
      spectralAction ω (signAut D) = spectralAction ω D := by
  rcases B.exists_pauli_triple with
    ⟨ω, flipAut, signAut, X, Y, Z, hω1, hωflip, hωsign, hX_cent, hY_cent, hZ_cent,
      hX_sa, hY_sa, hZ_sa, _, _, hZsq, hXY, _, _, _, hflipX, hflipY, hflipZ,
      hsignX, hsignY, hsignZ, _⟩
  have hF : fieldStrength X Y = (2 : ℂ) • Z := by
    rw [fieldStrength, adOp_apply, hXY, pauli_mul_rev hX_sa hY_sa hZ_sa hXY, ← sub_smul, smul_smul]
    congr 1
    calc Complex.I * (-Complex.I - Complex.I) = (-2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  have hflipF : flipAut (fieldStrength X Y) = -fieldStrength X Y := by
    rw [hF, map_smul, hflipZ, smul_neg]
  have hflipJ : flipAut (ymCurrent X Y) = -ymCurrent X Y := by
    rw [aut_ymCurrent, hflipX, hflipY]
    have hFneg : fieldStrength X (-Y) = -fieldStrength X Y := by
      simp only [fieldStrength, adOp_apply, ← smul_neg]
      congr 1
      noncomm_ring
    change (-Complex.I) • adOp X (fieldStrength X (-Y)) =
      -((-Complex.I) • adOp X (fieldStrength X Y))
    rw [hFneg, map_neg, smul_neg]
  have hsignF : signAut (fieldStrength X Y) = fieldStrength X Y := by
    rw [aut_fieldStrength, hsignX, hsignY]
  have hsignJ : signAut (ymCurrent X Y) = ymCurrent X Y := by
    rw [aut_ymCurrent, hsignX, hsignY]
  exact ⟨ω, flipAut, signAut, X, Y, Z, hω1, hωflip, hωsign, hX_cent, hY_cent, hZ_cent,
    hX_sa, hY_sa, hZ_sa, hZsq, hflipX, hflipY, hflipZ, hsignX, hsignY, hsignZ,
    hflipF, hflipJ, hsignF, hsignJ,
    ymAction_aut_of_invariant hωflip X Y,
    unifiedAction_aut_of_invariant hωflip Z X Y,
    spectralAction_aut_of_invariant hωflip Z,
    spectralMatterAction_aut_of_invariant hωflip Z Z,
    ymHiggsAction_aut_of_invariant hωflip X Y Z,
    ymAction_aut_of_invariant hωsign X Y,
    unifiedAction_aut_of_invariant hωsign Z X Y,
    spectralAction_aut_of_invariant hωsign Z⟩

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
vanish identically. -/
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
  rcases B.exists_multiscale_holographic_gauge_net with
    ⟨_, P, Q, hP, hQ, _, _, H₁, X₁, H₂, X₂, _, _, _, hPQ, hsum, _, _, _, _, _, _, _, _, _, _,
      hH₁, hX₁, hF₁, hFloc₁, hJloc₁, hH₂, hX₂, hF₂, hFloc₂, hJloc₂, hF12, hJ12, _⟩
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

/-- Every `BoundedSystem` admits a state `ω`, a centralizer Clifford triple `E₀, E₁, E₂` generating
the unit `spin(3) ≅ su(2)` bivector algebra and chiral grading `chiralGrading E₀ E₁`, a positive
total Yang–Mills action, and a sourced unimodular gauge generator `J` with `ω J = 0`. -/
theorem exists_spin3_and_unimodular_ym_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (E₀ E₁ E₂ J : B.Alg),
      ω 1 = 1 ∧
      IsSelfAdjoint (spinBivector E₀ E₁) ∧
      spinBivector E₀ E₁ * spinBivector E₀ E₁ = 1 ∧
      spinBivector E₀ E₁ * spinBivector E₁ E₂ = Complex.I • spinBivector E₀ E₂ ∧
      spinBivector E₀ E₁ * spinBivector E₁ E₂ + spinBivector E₁ E₂ * spinBivector E₀ E₁ = 0 ∧
      IsSelfAdjoint (chiralGrading E₀ E₁) ∧
      chiralGrading E₀ E₁ * chiralGrading E₀ E₁ = 1 ∧
      chiralGrading E₀ E₁ * E₀ + E₀ * chiralGrading E₀ E₁ = 0 ∧
      chiralGrading E₀ E₁ * E₁ + E₁ * chiralGrading E₀ E₁ = 0 ∧
      Commute (chiralGrading E₀ E₁) (spinBivector E₀ E₁) ∧
      0 < ymAction ω E₀ E₁ + ymAction ω E₁ E₀ + ymAction ω E₀ E₂ + ymAction ω E₂ E₀ +
        ymAction ω E₁ E₂ + ymAction ω E₂ E₁ ∧
      ymCurrent E₀ E₁ + (1 : ℂ) • J = 0 ∧
      ω J = 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, hX_cent, _, _, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, hXYanti, hZXanti, _⟩
  have hZY : Z * Y = Complex.I • X := by
    calc Z * Y = (Complex.I • (X * Y)) * Y := by
          rw [hXY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      _ = Complex.I • (X * (Y * Y)) := by rw [smul_mul_assoc, mul_assoc]
      _ = Complex.I • X := by rw [hYsq, mul_one]
  have hYZ : Y * Z = (-Complex.I) • X := by
    have h := congrArg star hZY
    rw [star_mul, hY_sa.star_eq, hZ_sa.star_eq, star_smul, hX_sa.star_eq, Complex.star_def,
      Complex.conj_I] at h
    exact h
  have hYZanti : Y * Z + Z * Y = 0 := by rw [hYZ, hZY, neg_smul, neg_add_cancel]
  have hXZanti : X * Z + Z * X = 0 := by rw [add_comm]; exact hZXanti
  have hact_XY : 0 < ymAction ω X Y := ymAction_pauli_pos hω1 hX_sa hY_sa hZ_sa hZsq hXY
  have hmulti : 0 < ymAction ω X Y + ymAction ω Y X + ymAction ω X Z + ymAction ω Z X +
      ymAction ω Y Z + ymAction ω Z Y := by
    linarith [ymAction_nonneg ω Y X, ymAction_nonneg ω X Z, ymAction_nonneg ω Z X,
      ymAction_nonneg ω Y Z, ymAction_nonneg ω Z Y]
  have hJ_cur : ymCurrent X Y = (4 : ℂ) • Y := by
    have hYX : Y * X = -(X * Y) := eq_neg_of_add_eq_zero_right hXYanti
    have hF : fieldStrength X Y = (2 * Complex.I) • (X * Y) := by
      rw [fieldStrength, adOp_apply, hYX, sub_neg_eq_add, ← two_smul ℂ (X * Y), smul_smul,
        mul_comm Complex.I 2]
    rw [ymCurrent, hF, adOp_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul]
    have hcoeff : (-Complex.I) * (2 * Complex.I) = 2 := by
      calc (-Complex.I) * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; ring
    have hcomm : X * (X * Y) - (X * Y) * X = (2 : ℂ) • Y := by
      calc X * (X * Y) - (X * Y) * X = X * (X * Y) - X * (Y * X) := by rw [mul_assoc]
        _ = (X * X) * Y + (X * X) * Y := by rw [hYX, mul_neg, sub_neg_eq_add, mul_assoc]
        _ = (2 : ℂ) • Y := by rw [hXsq, one_mul, ← two_smul ℂ Y]
    rw [hcoeff, hcomm, smul_smul]; norm_num
  let J : B.Alg := -ymCurrent X Y
  have hsol : ymCurrent X Y + J = 0 := add_neg_cancel _
  have hωJ : ω J = 0 := gauss_law_closed_universe hX_cent hsol
  have hshared := spinBivector_mul_shared hYsq hXYanti hYZanti hXZanti
  refine ⟨ω, X, Y, Z, J, hω1,
    isSelfAdjoint_spinBivector hX_sa hY_sa hXYanti,
    spinBivector_sq hXsq hYsq hXYanti,
    hshared.1, hshared.2,
    isSelfAdjoint_chiralGrading hX_sa hY_sa hXYanti,
    chiralGrading_sq hXsq hYsq hXYanti,
    chiralGrading_anticommute_left hXYanti,
    chiralGrading_anticommute_right hXYanti,
    commute_chiralGrading_spinBivector X Y,
    hmulti, ?_, hωJ⟩
  simpa using hsol

/-- Every `BoundedSystem` admits a normalized state `ω`, a centralizer gauge-field triple
`(X, Y, Z)`, and nonzero neutral matter currents `(ρ₁, ρ₂, ρ₃)` with nontrivial individual covariant
divergences summing to zero (`adOp X ρ₁ + adOp Y ρ₂ + adOp Z ρ₃ = 0`). -/
theorem exists_multi_ym_covariant_conservation :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Z ρ₁ ρ₂ ρ₃ : B.Alg),
      ω 1 = 1 ∧
      X ∈ stateCentralizer ω ∧ Y ∈ stateCentralizer ω ∧ Z ∈ stateCentralizer ω ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Z ∧
      ρ₁ ≠ 0 ∧ ρ₂ ≠ 0 ∧ ρ₃ ≠ 0 ∧
      ω ρ₁ = 0 ∧ ω ρ₂ = 0 ∧ ω ρ₃ = 0 ∧
      adOp X ρ₁ ≠ 0 ∧ adOp Y ρ₂ ≠ 0 ∧ adOp Z ρ₃ ≠ 0 ∧
      adOp X ρ₁ + adOp Y ρ₂ + adOp Z ρ₃ = 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, hX_cent, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, _, _, _, _, _, _, _, _, hωX, hωY, hωZ⟩
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hY_sa.star_eq, hX_sa.star_eq, star_smul, hZ_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hZY : Z * Y = Complex.I • X := by
    calc Z * Y = (Complex.I • (X * Y)) * Y := by
          rw [hXY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      _ = Complex.I • (X * (Y * Y)) := by rw [smul_mul_assoc, mul_assoc]
      _ = Complex.I • X := by rw [hYsq, mul_one]
  have hYZ : Y * Z = (-Complex.I) • X := by
    have h := congrArg star hZY
    rw [star_mul, hY_sa.star_eq, hZ_sa.star_eq, star_smul, hX_sa.star_eq, Complex.star_def,
      Complex.conj_I] at h
    exact h
  let ρ₁ : B.Alg := Y + Z
  let ρ₂ : B.Alg := X + Z
  let ρ₃ : B.Alg := X + Y
  have hne_sum : ∀ {A C : B.Alg}, A * A = 1 → ω (A * C) = 0 → A + C ≠ 0 :=
    fun {A C} hAsq hAC h0 ↦ by
    have hm := congrArg (fun u : B.Alg ↦ ω (A * u)) h0
    rw [mul_zero, map_zero, mul_add, hAsq, map_add, hω1, hAC, add_zero] at hm
    exact one_ne_zero hm
  have hne_sub : ∀ {A C : B.Alg}, A * A = 1 → ω (A * C) = 0 → A - C ≠ 0 :=
    fun {A C} hAsq hAC h0 ↦ by
    have hm := congrArg (fun u : B.Alg ↦ ω (A * u)) h0
    rw [mul_zero, map_zero, mul_sub, hAsq, map_sub, hω1, hAC, sub_zero] at hm
    exact one_ne_zero hm
  have hωYZ : ω (Y * Z) = 0 := by rw [hYZ, map_smul, hωX, smul_zero]
  have hωXZ : ω (X * Z) = 0 := by rw [hXZ, map_smul, hωY, smul_zero]
  have hωXY : ω (X * Y) = 0 := by rw [hXY, map_smul, hωZ, smul_zero]
  have hωZY : ω (Z * Y) = 0 := by rw [hZY, map_smul, hωX, smul_zero]
  have hρ₁_ne : ρ₁ ≠ 0 := hne_sum hYsq hωYZ
  have hρ₂_ne : ρ₂ ≠ 0 := hne_sum hXsq hωXZ
  have hρ₃_ne : ρ₃ ≠ 0 := hne_sum hXsq hωXY
  have hωρ₁ : ω ρ₁ = 0 := by simp [ρ₁, hωY, hωZ]
  have hωρ₂ : ω ρ₂ = 0 := by simp [ρ₂, hωX, hωZ]
  have hωρ₃ : ω ρ₃ = 0 := by simp [ρ₃, hωX, hωY]
  have had1 : adOp X ρ₁ = ((2 : ℂ) * Complex.I) • (Y - Z) := by
    dsimp only [ρ₁]; rw [adOp_apply, mul_add, add_mul, hXY, hXZ, hYX, hZX]
    simp only [smul_sub, show ((2 : ℂ) * Complex.I) = Complex.I + Complex.I by ring, add_smul,
      neg_smul]; abel
  have had2 : adOp Y ρ₂ = ((2 : ℂ) * Complex.I) • (Z - X) := by
    dsimp only [ρ₂]; rw [adOp_apply, mul_add, add_mul, hYX, hYZ, hXY, hZY]
    simp only [smul_sub, show ((2 : ℂ) * Complex.I) = Complex.I + Complex.I by ring, add_smul,
      neg_smul]; abel
  have had3 : adOp Z ρ₃ = ((2 : ℂ) * Complex.I) • (X - Y) := by
    dsimp only [ρ₃]; rw [adOp_apply, mul_add, add_mul, hZX, hZY, hXZ, hYZ]
    simp only [smul_sub, show ((2 : ℂ) * Complex.I) = Complex.I + Complex.I by ring, add_smul,
      neg_smul]; abel
  have h2Ine : ((2 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have had1_ne : adOp X ρ₁ ≠ 0 := by
    rw [had1]; intro h0; exact hne_sub hYsq hωYZ ((smul_eq_zero.mp h0).resolve_left h2Ine)
  have had2_ne : adOp Y ρ₂ ≠ 0 := by
    rw [had2]; intro h0; exact hne_sub hZsq (by rw [hZX, map_smul, hωY, smul_zero])
      ((smul_eq_zero.mp h0).resolve_left h2Ine)
  have had3_ne : adOp Z ρ₃ ≠ 0 := by
    rw [had3]; intro h0; exact hne_sub hXsq hωXY ((smul_eq_zero.mp h0).resolve_left h2Ine)
  have hcons : adOp X ρ₁ + adOp Y ρ₂ + adOp Z ρ₃ = 0 := by
    rw [had1, had2, had3, ← smul_add, ← smul_add]
    have h0 : (Y - Z) + (Z - X) + (X - Y) = 0 := by abel
    rw [h0, smul_zero]
  exact ⟨ω, X, Y, Z, ρ₁, ρ₂, ρ₃, hω1, hX_cent, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
    hρ₁_ne, hρ₂_ne, hρ₃_ne, hωρ₁, hωρ₂, hωρ₃, had1_ne, had2_ne, had3_ne, hcons⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a non-surjective `ω`-preserving
`*-endomorphism` `α`, a projection `P`, and elements `(X, Y, Z)` witnessing `α`-invariance of
`projectionEntropy`, `ymAction`, `spectralAction`, `unifiedAction`, `spectralMatterAction`, and
`ymHiggsAction`, together with Connes spectral-distance monotonicity. -/
theorem exists_scale_covariant_unified_dynamics :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (P X Y Z : B.Alg),
      ω 1 = 1 ∧ IsProjection P ∧
      ¬ Function.Surjective α ∧
      (∀ x : B.Alg, ω (α x) = ω x) ∧
      projectionEntropy ω (α P) = projectionEntropy ω P ∧
      ymAction ω (α X) (α Y) = ymAction ω X Y ∧
      spectralAction ω (α Z) = spectralAction ω Z ∧
      unifiedAction ω (α Z) (α X) (α Y) = unifiedAction ω Z X Y ∧
      spectralMatterAction ω (α Z) (α Z) = spectralMatterAction ω Z Z ∧
      ymHiggsAction ω (α X) (α Y) (α Z) = ymHiggsAction ω X Y Z ∧
      spectralDist ω X (1 + Z) (1 - Z) ≤
        spectralDist ω (α X) (α (1 + Z)) (α (1 - Z)) := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, α, P, Q, e, _, hω1, _, hinv, hnsurj, _, _, hP, _⟩
  let X : B.Alg := e + star e
  let Y : B.Alg := (-Complex.I) • (e - star e)
  let Z : B.Alg := P - Q
  exact ⟨ω, α, P, X, Y, Z, hω1, hP, hnsurj, hinv,
    projectionEntropy_starAlgHom_of_invariant (Φ := α) hinv P,
    ymAction_starAlgHom_of_invariant (Φ := α) hinv X Y,
    spectralAction_starAlgHom_of_invariant (Φ := α) hinv Z,
    unifiedAction_starAlgHom_of_invariant (Φ := α) hinv Z X Y,
    spectralMatterAction_starAlgHom_of_invariant (Φ := α) hinv Z Z,
    ymHiggsAction_starAlgHom_of_invariant (Φ := α) hinv X Y Z,
    spectralDist_le_starAlgHom_of_invariant hinv X (1 + Z) (1 - Z)⟩

/-- Every `BoundedSystem` admits a faithful normalized state `ω`, a non-surjective `ω`-preserving
`*-endomorphism` `α`, a nontrivial causal reference unit `u`, a square-zero transition `c`,
elements `(X, Y, Z)`, and an idempotent channel `Φ` witnessing reference-scaled resolvent
propagation, unit dimensionless causal dispersion invariant under `α`, Connes spectral-distance
monotonicity, `α`-invariance of `relYmHiggsAction`, and open-quantum GKSL / Lindblad dissipation
(`carreDuChamp > 0` and GNS seminorm decay). -/
theorem exists_unit_covariant_open_unified_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (u c X Y Z : B.Alg) (Φ : B.Alg →ₚ[ℂ] B.Alg)
      (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      (∀ x : B.Alg, ω (α x) = ω x) ∧ ¬ Function.Surjective α ∧
      u ≠ 1 ∧ u * u = 1 ∧
      c ≠ 0 ∧ c * c = 0 ∧
      resolventPropagator u c = u + u * c * u ∧
      dimlessCausalDecay c c = 1 ∧
      dimlessCausalDecay (α c) (α c) = 1 ∧
      relSpectralDist ω X Z (1 + Z) (1 - Z) ≤
        relSpectralDist ω (α X) (α Z) (α (1 + Z)) (α (1 - Z)) ∧
      relSpectralAction ω Z Z = 0 ∧
      relYmHiggsAction ω (α X) (α Y) (α Z) (α Z) = relYmHiggsAction ω X Y Z Z ∧
      Φ 1 = 1 ∧ (∀ y : B.Alg, Φ (Φ y) = Φ y) ∧ (∀ y : B.Alg, ω (Φ y) = ω y) ∧
      0 < (ω (carreDuChamp Z Φ X X)).re ∧
      (ω (X * lindbladGen Z Φ X)).re = -gnsNormSq ω (X - Φ X) ∧
      (ω (X * lindbladGen Z Φ X)).re < 0 ∧
      carreDuChamp Z (starAlgHomPosMap α) X X = star (α X - X) * (α X - X) := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, α, P, Q, c, _, hω1, hfaith, hinv, hnsurj, _, _,
      hP, hQ, hPQ, hsum, hc_star, hstar_c, hc_sq, hP_cent, hQ_cent, _, hωeq, hωP_pos, _⟩
  let u : B.Alg := -1
  let X : B.Alg := c + star c
  let Y : B.Alg := (-Complex.I) • (c - star c)
  let Z : B.Alg := P - Q
  have hZ_cent : Z ∈ stateCentralizer ω := sub_mem hP_cent hQ_cent
  have hZ_sa : IsSelfAdjoint Z := by
    change star (P - Q) = P - Q; rw [star_sub, hP.2.star_eq, hQ.2.star_eq]
  have hX_sa : IsSelfAdjoint X := by
    change star (c + star c) = c + star c; rw [star_add, star_star, add_comm]
  have hu_ne : u ≠ 1 := by
    intro h
    have h20 : (2 : ℂ) • (1 : B.Alg) = 0 := by
      rw [two_smul]
      calc (1 : B.Alg) + 1 = 1 - (-1 : B.Alg) := by abel
        _ = 1 - 1 := by change (-1 : B.Alg) = 1 at h; rw [h]
        _ = 0 := sub_self 1
    exact one_ne_zero ((smul_eq_zero.mp h20).resolve_left (by norm_num))
  have hu_sq : u * u = 1 := by simp only [u, neg_mul, mul_neg, neg_neg, one_mul]
  have hu_comm : Commute u c := by
    change (-1 : B.Alg) * c = c * (-1 : B.Alg); simp only [neg_mul, mul_neg, one_mul, mul_one]
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have hs : ω P + ω Q = 1 := by rw [← map_add, hsum, hω1]
    rw [← hωeq, h0, map_zero, add_zero] at hs
    exact zero_ne_one hs
  have hc_ne : c ≠ 0 := fun h0 ↦ hP_ne0 (by rw [← hc_star, h0, zero_mul])
  have hPc : P * c = c := by
    have hQc : Q * c = 0 := by rw [← hstar_c, mul_assoc, hc_sq, mul_zero]
    calc P * c = (P + Q) * c := by rw [add_mul, hQc, add_zero]
      _ = c := by rw [hsum, one_mul]
  have hPsc : P * star c = 0 := by
    have hcP : c * P = 0 := by rw [← hc_star, ← mul_assoc, hc_sq, zero_mul]
    have h := congrArg star hcP; simpa [star_mul, hP.2.star_eq] using h
  have hPX : P * X = c := by dsimp only [X]; rw [mul_add, hPc, hPsc, add_zero]
  have hXP : X * P = star c := by
    have h := congrArg star hPX; simpa [star_mul, hP.2.star_eq, hX_sa.star_eq] using h
  have hcomm_ne : P * X - X * P ≠ 0 := by
    rw [hPX, hXP]; intro h0
    have heq : c = star c := sub_eq_zero.mp h0
    exact hP_ne0 (by rw [← hc_star, ← heq, hc_sq])
  let Φ : B.Alg →ₚ[ℂ] B.Alg := projPinchPosMap hP hQ
  have hΦ1 : Φ 1 = 1 := projPinch_one hP hQ hsum
  have hΦinv : ∀ y : B.Alg, ω (Φ y) = ω y := posMap_projPinch hP hQ hsum hP_cent
  have hΦstar : ∀ y : B.Alg, star (Φ y) = Φ (star y) := projPinch_star hP hQ
  have hΦidem : ∀ y : B.Alg, Φ (Φ y) = Φ y := projPinch_idem hP hQ hPQ
  have hΦsym : ∀ a b : B.Alg, ω (a * Φ b) = ω (Φ a * b) := fun a b ↦ by
    change ω (a * projPinch P Q b) = ω (projPinch P Q a * b)
    have h1' := posMap_star_mul_projPinch hP hQ hsum hPQ hP_cent (star a) b
    rw [projPinch_star hP hQ, star_star] at h1'
    have h2' := posMap_star_mul_projPinch hP hQ hsum hPQ hP_cent b (star a)
    have h2s := congrArg star h2'
    rw [← posMap_star ω, ← posMap_star ω, star_mul, star_mul, star_star, star_star,
      projPinch_star hP hQ, star_star] at h2s
    rw [h2s, ← h1']
  have hΦX_ne : Φ X ≠ X := fun hfix ↦
    hcomm_ne (sub_eq_zero.mpr ((projPinch_eq_self_iff_commute hP hQ hsum hPQ X).mp hfix).eq)
  have hΦKS : ∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a) :=
    projPinch_kadison_schwarz hP hQ hsum hPQ
  have hcdc_pos : 0 < (ω (carreDuChamp Z Φ X X)).re :=
    re_posMap_carreDuChamp_pos hfaith hZ_cent hZ_sa hX_sa hΦinv hΦstar hΦKS hΦX_ne
  have hdecay_eq : (ω (X * lindbladGen Z Φ X)).re = -gnsNormSq ω (X - Φ X) :=
    re_posMap_mul_lindbladGen hZ_cent hZ_sa hX_sa hΦstar hΦsym hΦidem
  have hdecay_neg : (ω (X * lindbladGen Z Φ X)).re < 0 := by
    have hle := re_posMap_mul_lindbladGen_nonpos hZ_cent hZ_sa hX_sa hΦinv hΦstar hΦKS
    have hne0 : (ω (X * lindbladGen Z Φ X)).re ≠ 0 := fun h0 ↦
      hΦX_ne ((re_posMap_mul_lindbladGen_eq_zero_iff hfaith hZ_cent hZ_sa hX_sa hΦinv hΦstar
        hΦKS).mp h0)
    exact lt_of_le_of_ne hle hne0
  have hdec1 : dimlessCausalDecay c c = 1 := dimlessCausalDecay_self_of_sq_eq_zero hc_ne hc_sq
  have hdec_sc : dimlessCausalDecay (α c) (α c) = 1 := by
    rw [dimlessCausalDecay_starAlgHom α, hdec1]
  exact ⟨ω, u, c, X, Y, Z, Φ, α, hω1, hfaith, hinv, hnsurj,
    hu_ne, hu_sq, hc_ne, hc_sq,
    resolventPropagator_eq_of_sq_eq_zero hu_sq hu_sq hu_comm hc_sq, hdec1, hdec_sc,
    relSpectralDist_le_starAlgHom_of_invariant hinv X Z (1 + Z) (1 - Z),
    relSpectralAction_eq_zero_of_sq_eq ω rfl,
    relYmHiggsAction_starAlgHom_of_invariant (Ψ := α) hinv X Y Z Z,
    hΦ1, hΦidem, hΦinv, hcdc_pos, hdecay_eq, hdecay_neg,
    carreDuChamp_eq_of_mul hZ_sa (fun y ↦ (map_star α y).symm) (map_mul α) X X⟩

/-- Every `BoundedSystem` admits a faithful normalized state `ω`, a non-surjective `ω`-preserving
`*-endomorphism` `α`, a projection `P` (`α P ≠ P`), elements `(X, Y, Z)`, and an idempotent channel
`Φ` witnessing continuous `heisenbergEvol` conservation of `relSpectralAction`,
`relSpectralMatterAction`, `relYmHiggsAction`, and `relFracSpectralAction`, steady-state vs decaying
GKSL modes, fractional degree-gauging, and `α`-invariance of `relFracSpectralAction`. -/
theorem exists_continuous_fractional_open_uft_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (P X Y Z : B.Alg) (hZ : IsSelfAdjoint Z)
      (Φ : B.Alg →ₚ[ℂ] B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      (∀ x : B.Alg, ω (α x) = ω x) ∧ ¬ Function.Surjective α ∧
      α P ≠ P ∧
      relSpectralAction ω (heisenbergEvol Z hZ X) (heisenbergEvol Z hZ Z) =
        relSpectralAction ω X Z ∧
      relSpectralMatterAction ω (heisenbergEvol Z hZ Y) (heisenbergEvol Z hZ X)
          (heisenbergEvol Z hZ Z) =
        relSpectralMatterAction ω Y X Z ∧
      relYmHiggsAction ω (heisenbergEvol Z hZ X) (heisenbergEvol Z hZ Y)
          (heisenbergEvol Z hZ Z) (heisenbergEvol Z hZ Z) =
        relYmHiggsAction ω X Y Z Z ∧
      relFracSpectralAction ω (heisenbergEvol Z hZ X) (heisenbergEvol Z hZ Z) =
        relFracSpectralAction ω X Z ∧
      Φ 1 = 1 ∧ (∀ y : B.Alg, Φ (Φ y) = Φ y) ∧ (∀ y : B.Alg, ω (Φ y) = ω y) ∧
      (ω (Z * lindbladGen Z Φ Z)).re = 0 ∧
      (ω (X * lindbladGen Z Φ X)).re < 0 ∧
      gnsNormSq ω (opSqrt (opAbs (X * X - Z * Z))) = relFracSpectralAction ω X Z ∧
      relFracSpectralAction ω (α X) (α Z) = relFracSpectralAction ω X Z := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, α, P, Q, c, _, hω1, hfaith, hinv, hnsurj, _, _,
      hP, hQ, hPQ, hsum, hc_star, hstar_c, hc_sq, hP_cent, hQ_cent, _,
      _, hωP_pos, hωP_lt1, _, _, _, _, _, hωPα, _, _⟩
  let X : B.Alg := c + star c
  let Y : B.Alg := (-Complex.I) • (c - star c)
  let Z : B.Alg := P - Q
  have hZ_cent : Z ∈ stateCentralizer ω := sub_mem hP_cent hQ_cent
  have hZ_sa : IsSelfAdjoint Z := by
    change star (P - Q) = P - Q; rw [star_sub, hP.2.star_eq, hQ.2.star_eq]
  have hX_sa : IsSelfAdjoint X := by
    change star (c + star c) = c + star c; rw [star_add, star_star, add_comm]
  have hQP : Q * P = 0 := by
    have h := congrArg star hPQ
    simpa [star_mul, hP.2.star_eq, hQ.2.star_eq] using h
  have hCommPZ : Commute P Z := by
    change P * (P - Q) = (P - Q) * P
    rw [mul_sub, sub_mul, hPQ, hQP]
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
  have hP_im : (ω P).im = 0 := by
    have hnn : (0 : B.Alg) ≤ P := by
      have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
      rw [← hsq]; exact star_mul_self_nonneg P
    exact (Complex.le_def.mp (posMap_nonneg ω hnn)).2.symm
  have hαP_ne : α P ≠ P := by
    intro hfix
    have h := congrArg Complex.re (hωPα P)
    rw [hfix, hP.1, Complex.mul_re, hP_im, mul_zero, sub_zero] at h
    nlinarith
  have hPc : P * c = c := by
    have hQc : Q * c = 0 := by rw [← hstar_c, mul_assoc, hc_sq, mul_zero]
    calc P * c = (P + Q) * c := by rw [add_mul, hQc, add_zero]
      _ = c := by rw [hsum, one_mul]
  have hPsc : P * star c = 0 := by
    have hcP : c * P = 0 := by rw [← hc_star, ← mul_assoc, hc_sq, zero_mul]
    have h := congrArg star hcP; simpa [star_mul, hP.2.star_eq] using h
  have hPX : P * X = c := by dsimp only [X]; rw [mul_add, hPc, hPsc, add_zero]
  have hXP : X * P = star c := by
    have h := congrArg star hPX; simpa [star_mul, hP.2.star_eq, hX_sa.star_eq] using h
  have hcomm_ne : P * X - X * P ≠ 0 := by
    rw [hPX, hXP]; intro h0
    have heq : c = star c := sub_eq_zero.mp h0
    exact hP_ne0 (by rw [← hc_star, ← heq, hc_sq])
  let Φ : B.Alg →ₚ[ℂ] B.Alg := projPinchPosMap hP hQ
  have hΦ1 : Φ 1 = 1 := projPinch_one hP hQ hsum
  have hΦinv : ∀ y : B.Alg, ω (Φ y) = ω y := posMap_projPinch hP hQ hsum hP_cent
  have hΦstar : ∀ y : B.Alg, star (Φ y) = Φ (star y) := projPinch_star hP hQ
  have hΦidem : ∀ y : B.Alg, Φ (Φ y) = Φ y := projPinch_idem hP hQ hPQ
  have hΦKS : ∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a) :=
    projPinch_kadison_schwarz hP hQ hsum hPQ
  have hΦX_ne : Φ X ≠ X := fun hfix ↦
    hcomm_ne (sub_eq_zero.mpr ((projPinch_eq_self_iff_commute hP hQ hsum hPQ X).mp hfix).eq)
  have hΦZ_eq : Φ Z = Z := (projPinch_eq_self_iff_commute hP hQ hsum hPQ Z).mpr hCommPZ
  have hdecay_neg : (ω (X * lindbladGen Z Φ X)).re < 0 := by
    have hle := re_posMap_mul_lindbladGen_nonpos hZ_cent hZ_sa hX_sa hΦinv hΦstar hΦKS
    have hne0 : (ω (X * lindbladGen Z Φ X)).re ≠ 0 := fun h0 ↦
      hΦX_ne ((re_posMap_mul_lindbladGen_eq_zero_iff hfaith hZ_cent hZ_sa hX_sa hΦinv hΦstar
        hΦKS).mp h0)
    exact lt_of_le_of_ne hle hne0
  have hsteady : (ω (Z * lindbladGen Z Φ Z)).re = 0 :=
    (re_posMap_mul_lindbladGen_eq_zero_iff hfaith hZ_cent hZ_sa hZ_sa hΦinv hΦstar hΦKS).mpr
      hΦZ_eq
  exact ⟨ω, α, P, X, Y, Z, hZ_sa, Φ, hω1, hfaith, hinv, hnsurj, hαP_ne,
    relSpectralAction_heisenbergEvol hZ_cent hZ_sa X Z,
    relSpectralMatterAction_heisenbergEvol hZ_cent hZ_sa Y X Z,
    relYmHiggsAction_heisenbergEvol hZ_cent hZ_sa X Y Z Z,
    relFracSpectralAction_heisenbergEvol hZ_cent hZ_sa X Z,
    hΦ1, hΦidem, hΦinv, hsteady, hdecay_neg,
    gnsNormSq_opSqrt_opAbs_eq_relFracSpectralAction ω X Z,
    relFracSpectralAction_starAlgHom_of_invariant (Φ := α) hinv X Z⟩

/-- Every `BoundedSystem` simultaneously realizes a faithful state `ω`, a non-surjective
`ω`-preserving `*-endomorphism` `α`, a non-centralizer element `v ∉ stateCentralizer ω`
(Connes–Rovelli KMS thermal time), all 8 centralizer `su(3)` Gell-Mann generators (`G₁..G₈`) with
`su(2)` and root-pair brackets, 3-way inductive projective pinching (`refinePinchPosMap`), and
operator Hellinger / fidelity geometry conserved by `heisenbergEvol` and invariant under `α`. -/
theorem exists_su3_thermal_hellinger_uft_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg)
      (v Q₁ Q₂ Q₃ ρ₁ ρ₂ G₁ G₂ G₃ G₄ G₅ G₆ G₇ G₈ : B.Alg)
      (hG₃ : IsSelfAdjoint G₃) (hQ₁ : IsProjection Q₁) (hQ₂ : IsProjection Q₂),
      ω 1 = 1 ∧ IsFaithful ω ∧
      (∀ x : B.Alg, ω (α x) = ω x) ∧ ¬ Function.Surjective α ∧
      v ∉ stateCentralizer ω ∧
      (∀ ω' : B.Alg →ₚ[ℂ] ℂ, ω' 1 = 1 → ∃ x : B.Alg, x ∉ stateCentralizer ω') ∧
      G₁ ∈ stateCentralizer ω ∧ G₂ ∈ stateCentralizer ω ∧ G₃ ∈ stateCentralizer ω ∧
      G₄ ∈ stateCentralizer ω ∧ G₅ ∈ stateCentralizer ω ∧ G₆ ∈ stateCentralizer ω ∧
      G₇ ∈ stateCentralizer ω ∧ G₈ ∈ stateCentralizer ω ∧
      IsSelfAdjoint G₁ ∧ IsSelfAdjoint G₂ ∧ IsSelfAdjoint G₄ ∧
      IsSelfAdjoint G₅ ∧ IsSelfAdjoint G₆ ∧ IsSelfAdjoint G₇ ∧ IsSelfAdjoint G₈ ∧
      ω G₁ = 0 ∧ ω G₂ = 0 ∧ ω G₃ = 0 ∧ ω G₄ = 0 ∧
      ω G₅ = 0 ∧ ω G₆ = 0 ∧ ω G₇ = 0 ∧ ω G₈ = 0 ∧
      G₅ ≠ 0 ∧ G₆ ≠ 0 ∧
      Commute G₃ G₈ ∧ G₃ ≠ G₈ ∧
      G₁ * G₂ = Complex.I • G₃ ∧ G₂ * G₁ = (-Complex.I) • G₃ ∧
      fieldStrength G₁ G₄ = -G₇ ∧
      fieldStrength G₄ G₅ ≠ 0 ∧
      fieldStrength G₆ G₇ ≠ 0 ∧
      0 < ymAction ω G₁ G₄ ∧
      IsProjection Q₃ ∧ Q₁ + Q₂ + Q₃ = 1 ∧
      gnsNormSq ω (Q₂ * G₁ * Q₂ + Q₃ * G₁ * Q₃) +
        hsDistSq ω ((Q₂ + Q₃) * G₁ * (Q₂ + Q₃)) (Q₂ * G₁ * Q₂ + Q₃ * G₁ * Q₃) =
        gnsNormSq ω ((Q₂ + Q₃) * G₁ * (Q₂ + Q₃)) ∧
      refinePinchPosMap hQ₁ (projPinchPosMap hQ₂ hQ₂.complement) G₁ =
        Q₁ * G₁ * Q₁ + Q₂ * G₁ * Q₂ + Q₃ * G₁ * Q₃ ∧
      0 < hellingerDistSq ω ρ₁ ρ₂ ∧
      hellingerDistSq ω (heisenbergEvol G₃ hG₃ ρ₁) (heisenbergEvol G₃ hG₃ ρ₂) =
        hellingerDistSq ω ρ₁ ρ₂ ∧
      opFidelity ω (α ρ₁) (α ρ₂) = opFidelity ω ρ₁ ρ₂ := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, α, P, Q, e, v, hω1, hfaith, hinv, hnsurj, hα_cent, hv_not_cent,
      hP, hQ, hPQ, hsum, he_star, hstar_e, he_sq, hP_cent, hQ_cent, he_cent,
      hωeq, hωP_pos, _, hωQ_pos, hωe, hPα, hQα, heα, hωPα, hωQα, hωeα⟩
  have hQP : Q * P = 0 := by
    have h := congrArg star hPQ; simpa [star_mul, hP.2.star_eq, hQ.2.star_eq] using h
  have hse_sq : star e * star e = 0 := by
    have h := congrArg star he_sq; simpa [star_mul] using h
  have heP : e * P = 0 := by rw [← he_star, ← mul_assoc, he_sq, zero_mul]
  have hQe : Q * e = 0 := by rw [← hstar_e, mul_assoc, he_sq, mul_zero]
  have hPe : P * e = e := by
    calc P * e = (P + Q) * e := by rw [add_mul, hQe, add_zero]
      _ = e := by rw [hsum, one_mul]
  have heQ : e * Q = e := by
    calc e * Q = e * (P + Q) := by rw [mul_add, heP, zero_add]
      _ = e := by rw [hsum, mul_one]
  have hPse : P * star e = 0 := by
    have h := congrArg star heP; simpa [star_mul, hP.2.star_eq] using h
  have hQse : Q * star e = star e := by
    have h := congrArg star heQ; simpa [star_mul, hQ.2.star_eq] using h
  have hseP : star e * P = star e := by
    have h := congrArg star hPe; simpa [star_mul, hP.2.star_eq] using h
  have hseQ : star e * Q = 0 := by
    have h := congrArg star hQe; simpa [star_mul, hQ.2.star_eq] using h
  have hseα : ∀ x : B.Alg, star e * α x = α x * star e := fun x ↦ by
    have h := congrArg star (heα (star x)); simpa [star_mul, ← map_star] using h.symm
  have hmul_ab : ∀ {a b c d : B.Alg}, (∀ x, c * α x = α x * c) →
      (a * α b) * (c * α d) = (a * c) * α (b * d) := fun {a b c d} hc ↦ by
    calc (a * α b) * (c * α d) = a * (α b * c) * α d := by simp only [mul_assoc]
      _ = (a * c) * (α b * α d) := by rw [← hc]; simp only [mul_assoc]
      _ = (a * c) * α (b * d) := by rw [← map_mul]
  have hstar_ab : ∀ {a b : B.Alg}, (∀ x, a * α x = α x * a) →
      star (a * α b) = star a * α (star b) := fun {a b} ha ↦ by
    have hst : star a * α (star b) = α (star b) * star a := by
      have h := congrArg star (ha b); simpa [star_mul, ← map_star] using h.symm
    rw [star_mul, ← map_star, ← hst]
  -- M₃(ℂ) ⊂ M₂(ℂ) ⊗ M₂(ℂ) centralizer matrix units from (P, Q, e) and α
  let P₁ : B.Alg := P * α P
  let P₂ : B.Alg := P * α Q
  let P₃ : B.Alg := Q * α P
  let P₄ : B.Alg := Q * α Q
  let e₁₂ : B.Alg := P * α e
  let e₁₃ : B.Alg := e * α P
  let e₂₃ : B.Alg := e * α (star e)
  have hP1c : P₁ ∈ stateCentralizer ω := mul_mem hP_cent (hα_cent P hP_cent)
  have hP2c : P₂ ∈ stateCentralizer ω := mul_mem hP_cent (hα_cent Q hQ_cent)
  have hP3c : P₃ ∈ stateCentralizer ω := mul_mem hQ_cent (hα_cent P hP_cent)
  have hP4c : P₄ ∈ stateCentralizer ω := mul_mem hQ_cent (hα_cent Q hQ_cent)
  have he12c : e₁₂ ∈ stateCentralizer ω := mul_mem hP_cent (hα_cent e he_cent)
  have he13c : e₁₃ ∈ stateCentralizer ω := mul_mem he_cent (hα_cent P hP_cent)
  have he23c : e₂₃ ∈ stateCentralizer ω := mul_mem he_cent (hα_cent (star e) (star_mem he_cent))
  let G₁ : B.Alg := e₁₂ + star e₁₂
  let G₂ : B.Alg := (-Complex.I) • (e₁₂ - star e₁₂)
  let G₃ : B.Alg := P₁ - P₂
  let G₄ : B.Alg := e₁₃ + star e₁₃
  let G₅ : B.Alg := (-Complex.I) • (e₁₃ - star e₁₃)
  let G₆ : B.Alg := e₂₃ + star e₂₃
  let G₇ : B.Alg := (-Complex.I) • (e₂₃ - star e₂₃)
  let G₈ : B.Alg := P₁ + P₂ - (2 : ℂ) • P₃
  have hG1c : G₁ ∈ stateCentralizer ω := add_mem he12c (star_mem he12c)
  have hG2c : G₂ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he12c (star_mem he12c))
  have hG3c : G₃ ∈ stateCentralizer ω := sub_mem hP1c hP2c
  have hG4c : G₄ ∈ stateCentralizer ω := add_mem he13c (star_mem he13c)
  have hG5c : G₅ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he13c (star_mem he13c))
  have hG6c : G₆ ∈ stateCentralizer ω := add_mem he23c (star_mem he23c)
  have hG7c : G₇ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he23c (star_mem he23c))
  have hG8c : G₈ ∈ stateCentralizer ω :=
    sub_mem (add_mem hP1c hP2c) (SMulMemClass.smul_mem _ hP3c)
  have hP1sa : IsSelfAdjoint P₁ := by
    change star (P * α P) = P * α P; rw [hstar_ab hPα, hP.2.star_eq]
  have hP2sa : IsSelfAdjoint P₂ := by
    change star (P * α Q) = P * α Q; rw [hstar_ab hPα, hP.2.star_eq, hQ.2.star_eq]
  have hP3sa : IsSelfAdjoint P₃ := by
    change star (Q * α P) = Q * α P; rw [hstar_ab hQα, hQ.2.star_eq, hP.2.star_eq]
  have hP4sa : IsSelfAdjoint P₄ := by
    change star (Q * α Q) = Q * α Q; rw [hstar_ab hQα, hQ.2.star_eq]
  have hG1sa : IsSelfAdjoint G₁ := by
    change star (e₁₂ + star e₁₂) = e₁₂ + star e₁₂; rw [star_add, star_star, add_comm]
  have hG2sa : IsSelfAdjoint G₂ := by
    change star ((-Complex.I) • (e₁₂ - star e₁₂)) = (-Complex.I) • (e₁₂ - star e₁₂)
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hG3sa : IsSelfAdjoint G₃ := by
    change star (P₁ - P₂) = P₁ - P₂; rw [star_sub, hP1sa.star_eq, hP2sa.star_eq]
  have hG4sa : IsSelfAdjoint G₄ := by
    change star (e₁₃ + star e₁₃) = e₁₃ + star e₁₃; rw [star_add, star_star, add_comm]
  have hG5sa : IsSelfAdjoint G₅ := by
    change star ((-Complex.I) • (e₁₃ - star e₁₃)) = (-Complex.I) • (e₁₃ - star e₁₃)
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hG6sa : IsSelfAdjoint G₆ := by
    change star (e₂₃ + star e₂₃) = e₂₃ + star e₂₃; rw [star_add, star_star, add_comm]
  have hG7sa : IsSelfAdjoint G₇ := by
    change star ((-Complex.I) • (e₂₃ - star e₂₃)) = (-Complex.I) • (e₂₃ - star e₂₃)
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hG8sa : IsSelfAdjoint G₈ := by
    change star (P₁ + P₂ - (2 : ℂ) • P₃) = P₁ + P₂ - (2 : ℂ) • P₃
    have h2s : star (2 : ℂ) = (2 : ℂ) := by
      rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
    rw [star_sub, star_add, star_smul, h2s, hP1sa.star_eq, hP2sa.star_eq, hP3sa.star_eq]
  have hωP1 : ω P₁ = ω P * ω P := hωPα P
  have hωP2 : ω P₂ = ω P * ω P := by dsimp only [P₂]; rw [hωPα, hωeq]
  have hωP3 : ω P₃ = ω P * ω P := by dsimp only [P₃]; rw [hωQα, hωeq]
  have hωe12 : ω e₁₂ = 0 := by dsimp only [e₁₂]; rw [hωPα, hωe, mul_zero]
  have hωe13 : ω e₁₃ = 0 := hωeα P
  have hωe23 : ω e₂₃ = 0 := hωeα (star e)
  have hωse12 : ω (star e₁₂) = 0 := by rw [posMap_star ω, hωe12, star_zero]
  have hωse13 : ω (star e₁₃) = 0 := by rw [posMap_star ω, hωe13, star_zero]
  have hωse23 : ω (star e₂₃) = 0 := by rw [posMap_star ω, hωe23, star_zero]
  have hωG1 : ω G₁ = 0 := by dsimp only [G₁]; rw [map_add, hωe12, hωse12, add_zero]
  have hωG2 : ω G₂ = 0 := by
    dsimp only [G₂]; rw [map_smul, map_sub, hωe12, hωse12, sub_self, smul_zero]
  have hωG3 : ω G₃ = 0 := by dsimp only [G₃]; rw [map_sub, hωP1, hωP2, sub_self]
  have hωG4 : ω G₄ = 0 := by dsimp only [G₄]; rw [map_add, hωe13, hωse13, add_zero]
  have hωG5 : ω G₅ = 0 := by
    dsimp only [G₅]; rw [map_smul, map_sub, hωe13, hωse13, sub_self, smul_zero]
  have hωG6 : ω G₆ = 0 := by dsimp only [G₆]; rw [map_add, hωe23, hωse23, add_zero]
  have hωG7 : ω G₇ = 0 := by
    dsimp only [G₇]; rw [map_smul, map_sub, hωe23, hωse23, sub_self, smul_zero]
  have hωG8 : ω G₈ = 0 := by
    dsimp only [G₈]; rw [map_sub, map_add, map_smul, hωP1, hωP2, hωP3, smul_eq_mul]; ring
  have hωP_ne : ω P ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
  have hωP_sq_ne : ω P * ω P ≠ 0 := mul_ne_zero hωP_ne hωP_ne
  have hP_im : (ω P).im = 0 := by
    have hnn : (0 : B.Alg) ≤ P := by
      have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
      rw [← hsq]; exact star_mul_self_nonneg P
    exact (Complex.le_def.mp (posMap_nonneg ω hnn)).2.symm
  have hωP_sq_pos : 0 < (ω P * ω P).re := by
    rw [Complex.mul_re, hP_im, mul_zero, sub_zero]; exact mul_pos hωP_pos hωP_pos
  have hP1sq : P₁ * P₁ = P₁ := by dsimp only [P₁]; rw [hmul_ab hPα, hP.1]
  have hP2sq : P₂ * P₂ = P₂ := by dsimp only [P₂]; rw [hmul_ab hPα, hP.1, hQ.1]
  have hP3sq : P₃ * P₃ = P₃ := by dsimp only [P₃]; rw [hmul_ab hQα, hQ.1, hP.1]
  have hP4sq : P₄ * P₄ = P₄ := by dsimp only [P₄]; rw [hmul_ab hQα, hQ.1]
  have hP12 : P₁ * P₂ = 0 := by dsimp only [P₁, P₂]; rw [hmul_ab hPα, hPQ, map_zero, mul_zero]
  have hP21 : P₂ * P₁ = 0 := by dsimp only [P₁, P₂]; rw [hmul_ab hPα, hQP, map_zero, mul_zero]
  have hP13 : P₁ * P₃ = 0 := by dsimp only [P₁, P₃]; rw [hmul_ab hQα, hPQ, zero_mul]
  have hP31 : P₃ * P₁ = 0 := by dsimp only [P₁, P₃]; rw [hmul_ab hPα, hQP, zero_mul]
  have hP23 : P₂ * P₃ = 0 := by dsimp only [P₂, P₃]; rw [hmul_ab hQα, hPQ, zero_mul]
  have hP32 : P₃ * P₂ = 0 := by dsimp only [P₂, P₃]; rw [hmul_ab hPα, hQP, zero_mul]
  have hcomm38 : Commute G₃ G₈ := by
    change (P₁ - P₂) * (P₁ + P₂ - (2 : ℂ) • P₃) = (P₁ + P₂ - (2 : ℂ) • P₃) * (P₁ - P₂)
    simp only [sub_mul, mul_sub, add_mul, mul_add, mul_smul_comm, smul_mul_assoc,
      hP12, hP21, hP13, hP31, hP23, hP32, smul_zero, sub_zero, add_zero]
    abel
  have hG3_ne_G8 : G₃ ≠ G₈ := by
    intro heq
    have h := congrArg (fun x : B.Alg ↦ ω (P₃ * x)) heq
    dsimp only [G₃, G₈] at h
    simp only [mul_sub, mul_add, mul_smul_comm, hP31, hP32, hP3sq, sub_zero, add_zero, zero_sub,
      map_zero, map_neg, map_smul, smul_eq_mul, hωP3] at h
    exact hωP_sq_ne ((mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left (by norm_num))
  have hse12_eq : star e₁₂ = P * α (star e) := by
    dsimp only [e₁₂]; rw [hstar_ab hPα, hP.2.star_eq]
  have hse13_eq : star e₁₃ = star e * α P := by
    dsimp only [e₁₃]; rw [hstar_ab heα, hP.2.star_eq]
  have hse23_eq : star e₂₃ = star e * α e := by
    dsimp only [e₂₃]; rw [hstar_ab heα, star_star]
  have he12_sq : e₁₂ * e₁₂ = 0 := by dsimp only [e₁₂]; rw [hmul_ab hPα, he_sq, map_zero, mul_zero]
  have hs12_sq : star e₁₂ * star e₁₂ = 0 := by
    have h := congrArg star he12_sq; simpa [star_mul] using h
  have he12_s : e₁₂ * star e₁₂ = P₁ := by
    rw [hse12_eq]; dsimp only [e₁₂, P₁]; rw [hmul_ab hPα, hP.1, he_star]
  have hs12_e : star e₁₂ * e₁₂ = P₂ := by
    rw [hse12_eq]; dsimp only [e₁₂, P₂]; rw [hmul_ab hPα, hP.1, hstar_e]
  have he13_sq : e₁₃ * e₁₃ = 0 := by dsimp only [e₁₃]; rw [hmul_ab heα, he_sq, zero_mul]
  have hs13_sq : star e₁₃ * star e₁₃ = 0 := by
    have h := congrArg star he13_sq; simpa [star_mul] using h
  have he13_s : e₁₃ * star e₁₃ = P₁ := by
    rw [hse13_eq]; dsimp only [e₁₃, P₁]; rw [hmul_ab hseα, he_star, hP.1]
  have hs13_e : star e₁₃ * e₁₃ = P₃ := by
    rw [hse13_eq]; dsimp only [e₁₃, P₃]; rw [hmul_ab heα, hstar_e, hP.1]
  have he23_sq : e₂₃ * e₂₃ = 0 := by dsimp only [e₂₃]; rw [hmul_ab heα, he_sq, zero_mul]
  have hs23_sq : star e₂₃ * star e₂₃ = 0 := by
    have h := congrArg star he23_sq; simpa [star_mul] using h
  have he23_s : e₂₃ * star e₂₃ = P₂ := by
    rw [hse23_eq]; dsimp only [e₂₃, P₂]; rw [hmul_ab hseα, he_star, hstar_e]
  have hs23_e : star e₂₃ * e₂₃ = P₃ := by
    rw [hse23_eq]; dsimp only [e₂₃, P₃]; rw [hmul_ab heα, hstar_e, he_star]
  have hG12_mul : G₁ * G₂ = Complex.I • G₃ := by
    dsimp only [G₁, G₂, G₃]; rw [mul_smul_comm]
    have hA : (e₁₂ + star e₁₂) * (e₁₂ - star e₁₂) = P₂ - P₁ := by
      simp only [add_mul, mul_sub, he12_sq, hs12_sq, he12_s, hs12_e]; abel
    rw [hA, neg_smul, ← smul_neg, neg_sub]
  have hG21_mul : G₂ * G₁ = (-Complex.I) • G₃ := by
    have h := congrArg star hG12_mul
    rw [star_mul, hG1sa.star_eq, hG2sa.star_eq, star_smul, Complex.star_def, Complex.conj_I,
      hG3sa.star_eq] at h
    exact h
  have hF14 : fieldStrength G₁ G₄ = -G₇ := by
    have ha : e₁₂ * e₁₃ = 0 := by
      dsimp only [e₁₂, e₁₃]; rw [hmul_ab heα, hPe, heP, map_zero, mul_zero]
    have hb : e₁₂ * star e₁₃ = 0 := by
      rw [hse13_eq]; dsimp only [e₁₂]; rw [hmul_ab hseα, hPse, zero_mul]
    have hc : star e₁₂ * e₁₃ = e₂₃ := by
      rw [hse12_eq]; dsimp only [e₂₃, e₁₃]; rw [hmul_ab heα, hPe, hseP]
    have hd : star e₁₂ * star e₁₃ = 0 := by
      rw [hse12_eq, hse13_eq]; rw [hmul_ab hseα, hPse, zero_mul]
    have he : e₁₃ * e₁₂ = 0 := by dsimp only [e₁₂, e₁₃]; rw [hmul_ab hPα, heP, zero_mul]
    have hf : e₁₃ * star e₁₂ = 0 := by
      rw [hse12_eq]; dsimp only [e₁₃]; rw [hmul_ab hPα, heP, zero_mul]
    have hg : star e₁₃ * e₁₂ = star e₂₃ := by
      rw [hse13_eq, hse23_eq]; dsimp only [e₁₂]; rw [hmul_ab hPα, hseP, hPe]
    have hh : star e₁₃ * star e₁₂ = 0 := by
      rw [hse13_eq, hse12_eq]; rw [hmul_ab hPα, hPse, map_zero, mul_zero]
    have h14 : G₁ * G₄ = e₂₃ := by
      dsimp only [G₁, G₄]; rw [add_mul, mul_add, mul_add, ha, hb, hc, hd]; abel
    have h41 : G₄ * G₁ = star e₂₃ := by
      dsimp only [G₁, G₄]; rw [add_mul, mul_add, mul_add, he, hf, hg, hh]; abel
    rw [fieldStrength, adOp_apply, h14, h41]; dsimp only [G₇]; rw [neg_smul, neg_neg]
  have hG7_sq : G₇ * G₇ = P₂ + P₃ := by
    dsimp only [G₇]
    rw [smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
    have hA : (e₂₃ - star e₂₃) * (e₂₃ - star e₂₃) = -(P₂ + P₃) := by
      simp only [sub_mul, mul_sub, he23_sq, hs23_sq, he23_s, hs23_e]; abel
    rw [hA, neg_neg]
  have hym14 : 0 < ymAction ω G₁ G₄ := by
    rw [ymAction, hF14]; unfold gnsNormSq
    rw [star_neg, neg_mul_neg, hG7sa.star_eq, hG7_sq, map_add, hωP2, hωP3, Complex.add_re]
    linarith
  have hG5_ne : G₅ ≠ 0 := by
    intro h0
    have hsq0 : G₅ * G₅ = 0 := by rw [h0, zero_mul]
    have hG5_sq : G₅ * G₅ = P₁ + P₃ := by
      dsimp only [G₅]
      rw [smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
      have hA : (e₁₃ - star e₁₃) * (e₁₃ - star e₁₃) = -(P₁ + P₃) := by
        simp only [sub_mul, mul_sub, he13_sq, hs13_sq, he13_s, hs13_e]; abel
      rw [hA, neg_neg]
    have hω0 : (ω (P₁ + P₃)).re = 0 := by rw [← hG5_sq, hsq0, map_zero, Complex.zero_re]
    rw [map_add, hωP1, hωP3, Complex.add_re] at hω0; linarith
  have hG6_ne : G₆ ≠ 0 := by
    intro h0
    have hsq0 : G₆ * G₆ = 0 := by rw [h0, zero_mul]
    have hG6_sq : G₆ * G₆ = P₂ + P₃ := by
      dsimp only [G₆]; simp only [add_mul, mul_add, he23_sq, hs23_sq, he23_s, hs23_e]; abel
    have hω0 : (ω (P₂ + P₃)).re = 0 := by rw [← hG6_sq, hsq0, map_zero, Complex.zero_re]
    rw [map_add, hωP2, hωP3, Complex.add_re] at hω0; linarith
  have hF45_ne : fieldStrength G₄ G₅ ≠ 0 := by
    have hF45 : fieldStrength G₄ G₅ = (-2 : ℂ) • (P₁ - P₃) := by
      rw [fieldStrength, adOp_apply]; dsimp only [G₄, G₅]
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
        one_smul]
      have hA : (e₁₃ + star e₁₃) * (e₁₃ - star e₁₃) = P₃ - P₁ := by
        simp only [add_mul, mul_sub, he13_sq, hs13_sq, he13_s, hs13_e]; abel
      have hB : (e₁₃ - star e₁₃) * (e₁₃ + star e₁₃) = P₁ - P₃ := by
        simp only [sub_mul, mul_add, he13_sq, hs13_sq, he13_s, hs13_e]; abel
      rw [hA, hB, neg_smul, two_smul]; abel
    rw [hF45]; intro h0
    have hsub0 : P₁ - P₃ = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have h := congrArg (fun x : B.Alg ↦ ω (P₁ * x)) hsub0
    rw [mul_sub, hP1sq, hP13, sub_zero, mul_zero, map_zero, hωP1] at h
    exact hωP_sq_ne h
  have hF67_ne : fieldStrength G₆ G₇ ≠ 0 := by
    have hF67 : fieldStrength G₆ G₇ = (-2 : ℂ) • (P₂ - P₃) := by
      rw [fieldStrength, adOp_apply]; dsimp only [G₆, G₇]
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
        one_smul]
      have hA : (e₂₃ + star e₂₃) * (e₂₃ - star e₂₃) = P₃ - P₂ := by
        simp only [add_mul, mul_sub, he23_sq, hs23_sq, he23_s, hs23_e]; abel
      have hB : (e₂₃ - star e₂₃) * (e₂₃ + star e₂₃) = P₂ - P₃ := by
        simp only [sub_mul, mul_add, he23_sq, hs23_sq, he23_s, hs23_e]; abel
      rw [hA, hB, neg_smul, two_smul]; abel
    rw [hF67]; intro h0
    have hsub0 : P₂ - P₃ = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have h := congrArg (fun x : B.Alg ↦ ω (P₂ * x)) hsub0
    rw [mul_sub, hP2sq, hP23, sub_zero, mul_zero, map_zero, hωP2] at h
    exact hωP_sq_ne h
  -- 3-way projection partition Q₁ = P, Q₂ = P₄ = Q * α Q, Q₃ = P₃ = Q * α P
  let Q₁ : B.Alg := P
  let Q₂ : B.Alg := P₄
  let Q₃ : B.Alg := P₃
  have hQ1 : IsProjection Q₁ := hP
  have hQ2 : IsProjection Q₂ := ⟨hP4sq, hP4sa⟩
  have hQ3 : IsProjection Q₃ := ⟨hP3sq, hP3sa⟩
  have hQ12 : Q₁ * Q₂ = 0 := by dsimp only [Q₁, Q₂, P₄]; rw [← mul_assoc, hPQ, zero_mul]
  have hQ13 : Q₁ * Q₃ = 0 := by dsimp only [Q₁, Q₃, P₃]; rw [← mul_assoc, hPQ, zero_mul]
  have hQ23 : Q₂ * Q₃ = 0 := by
    dsimp only [Q₂, Q₃, P₄, P₃]; rw [hmul_ab hQα, hQP, map_zero, mul_zero]
  have hqsum : Q₁ + Q₂ + Q₃ = 1 := by
    dsimp only [Q₁, Q₂, Q₃, P₄, P₃]
    rw [add_assoc, ← mul_add, ← map_add, add_comm Q P, hsum, map_one, mul_one, hsum]
  have hQ23_pyth : gnsNormSq ω (Q₂ * G₁ * Q₂ + Q₃ * G₁ * Q₃) +
      hsDistSq ω ((Q₂ + Q₃) * G₁ * (Q₂ + Q₃)) (Q₂ * G₁ * Q₂ + Q₃ * G₁ * Q₃) =
      gnsNormSq ω ((Q₂ + Q₃) * G₁ * (Q₂ + Q₃)) :=
    gnsNormSq_pinch_refine_add_hsDistSq hQ2 hQ3 hP4c hP3c hQ23 G₁
  have hrefine : refinePinchPosMap hQ1 (projPinchPosMap hQ2 hQ2.complement) G₁ =
      Q₁ * G₁ * Q₁ + Q₂ * G₁ * Q₂ + Q₃ * G₁ * Q₃ := by
    change Q₁ * G₁ * Q₁ + (1 - Q₁) * (Q₂ * G₁ * Q₂ + (1 - Q₂) * G₁ * (1 - Q₂)) * (1 - Q₁) =
      Q₁ * G₁ * Q₁ + Q₂ * G₁ * Q₂ + Q₃ * G₁ * Q₃
    have h1mQ1 : (1 : B.Alg) - Q₁ = Q₂ + Q₃ := by
      calc (1 : B.Alg) - Q₁ = (Q₁ + Q₂ + Q₃) - Q₁ := by rw [hqsum]
        _ = Q₂ + Q₃ := by abel
    have hQ21 : Q₂ * Q₁ = 0 := by
      have h := congrArg star hQ12; simpa [star_mul, hQ1.2.star_eq, hQ2.2.star_eq] using h
    have hQ31 : Q₃ * Q₁ = 0 := by
      have h := congrArg star hQ13; simpa [star_mul, hQ1.2.star_eq, hQ3.2.star_eq] using h
    have hQ32 : Q₃ * Q₂ = 0 := by
      have h := congrArg star hQ23; simpa [star_mul, hQ2.2.star_eq, hQ3.2.star_eq] using h
    have hL2 : (1 - Q₁) * Q₂ = Q₂ := by rw [sub_mul, one_mul, hQ12, sub_zero]
    have hR2 : Q₂ * (1 - Q₁) = Q₂ := by rw [mul_sub, mul_one, hQ21, sub_zero]
    have hL3 : (1 - Q₁) * (1 - Q₂) = Q₃ := by
      rw [h1mQ1, mul_sub, mul_one, add_mul, hQ2.1, hQ32, add_zero]; abel
    have hR3 : (1 - Q₂) * (1 - Q₁) = Q₃ := by
      rw [h1mQ1, sub_mul, one_mul, mul_add, hQ2.1, hQ23, add_zero]; abel
    have ht1 : (1 - Q₁) * (Q₂ * G₁ * Q₂) * (1 - Q₁) = Q₂ * G₁ * Q₂ := by
      calc (1 - Q₁) * (Q₂ * G₁ * Q₂) * (1 - Q₁)
          = ((1 - Q₁) * Q₂) * G₁ * (Q₂ * (1 - Q₁)) := by simp only [mul_assoc]
        _ = Q₂ * G₁ * Q₂ := by rw [hL2, hR2]
    have ht2 : (1 - Q₁) * ((1 - Q₂) * G₁ * (1 - Q₂)) * (1 - Q₁) = Q₃ * G₁ * Q₃ := by
      calc (1 - Q₁) * ((1 - Q₂) * G₁ * (1 - Q₂)) * (1 - Q₁)
          = ((1 - Q₁) * (1 - Q₂)) * G₁ * ((1 - Q₂) * (1 - Q₁)) := by simp only [mul_assoc]
        _ = Q₃ * G₁ * Q₃ := by rw [hL3, hR3]
    rw [mul_add (1 - Q₁), add_mul _ _ (1 - Q₁), ht1, ht2, add_assoc]
  -- Two distinct positive states ρ₁, ρ₂
  let ρ₁ : B.Alg := (((ω P).re⁻¹ : ℝ) : ℂ) • P
  let ρ₂ : B.Alg := (((ω Q).re⁻¹ : ℝ) : ℂ) • Q
  have hmk_nn : ∀ {E : B.Alg}, IsProjection E → 0 < (ω E).re →
      (0 : B.Alg) ≤ (((ω E).re⁻¹ : ℝ) : ℂ) • E := fun {E} hE hEpos ↦ by
    let r : ℂ := ((Real.sqrt (ω E).re⁻¹ : ℝ) : ℂ)
    have hrr : star r * r = (((ω E).re⁻¹ : ℝ) : ℂ) := by
      dsimp only [r]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (inv_nonneg.mpr hEpos.le)]
    have heq : (((ω E).re⁻¹ : ℝ) : ℂ) • E = star (r • E) * (r • E) := by
      rw [star_smul, smul_mul_smul_comm, hrr, hE.2.star_eq, hE.1]
    rw [heq]; exact star_mul_self_nonneg _
  have hρ1_nn : (0 : B.Alg) ≤ ρ₁ := hmk_nn hP hωP_pos
  have hρ2_nn : (0 : B.Alg) ≤ ρ₂ := hmk_nn hQ hωQ_pos
  have hhell : 0 < hellingerDistSq ω ρ₁ ρ₂ := by
    have hnn := hellingerDistSq_nonneg ω ρ₁ ρ₂
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hsq0 : gnsNormSq ω (opSqrt ρ₁ - opSqrt ρ₂) = 0 := h0.symm
    have him0 : (ω (star (opSqrt ρ₁ - opSqrt ρ₂) * (opSqrt ρ₁ - opSqrt ρ₂))).im = 0 :=
      (Complex.nonneg_iff.mp (ω.map_nonneg (star_mul_self_nonneg _))).2.symm
    have heq_sq : opSqrt ρ₁ = opSqrt ρ₂ := sub_eq_zero.mp (hfaith _ (Complex.ext hsq0 him0))
    have hρeq : ρ₁ = ρ₂ := by rw [← opSqrt_mul_self hρ1_nn, ← opSqrt_mul_self hρ2_nn, heq_sq]
    have hm := congrArg (fun x : B.Alg ↦ ω (P * x)) hρeq
    dsimp only [ρ₁, ρ₂] at hm
    rw [mul_smul_comm, mul_smul_comm, hP.1, hPQ, smul_zero, map_smul, map_zero, smul_eq_mul] at hm
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hωP_pos.ne')) hωP_ne hm
  exact ⟨ω, α, v, Q₁, Q₂, Q₃, ρ₁, ρ₂, G₁, G₂, G₃, G₄, G₅, G₆, G₇, G₈, hG3sa, hQ1, hQ2,
    hω1, hfaith, hinv, hnsurj, hv_not_cent,
    fun ω' hω'1 ↦ B.exists_not_mem_stateCentralizer ω' hω'1,
    hG1c, hG2c, hG3c, hG4c, hG5c, hG6c, hG7c, hG8c,
    hG1sa, hG2sa, hG4sa, hG5sa, hG6sa, hG7sa, hG8sa,
    hωG1, hωG2, hωG3, hωG4, hωG5, hωG6, hωG7, hωG8,
    hG5_ne, hG6_ne, hcomm38, hG3_ne_G8, hG12_mul, hG21_mul, hF14, hF45_ne, hF67_ne, hym14,
    hQ3, hqsum, hQ23_pyth, hrefine, hhell,
    hellingerDistSq_heisenbergEvol hG3c hG3sa hρ1_nn hρ2_nn,
    opFidelity_starAlgHom_of_invariant (Φ := α) hinv hρ1_nn hρ2_nn⟩

/-- Every `BoundedSystem` simultaneously realizes a faithful state `ω`, a non-surjective
`ω`-preserving `*-endomorphism` `α`, a non-centralizer element `v ∉ stateCentralizer ω`, a
unit-dispersion square-zero transition `c` invariant under `α`, a maximal 3D Pauli triple
`(W₁, W₂, W₃)` admitting no fourth mutually anticommuting element, commuting `su(3) ⊕ su(2) ⊕ u(1)`
subalgebras inside `stateCentralizer ω` with `su(2)`/`su(3)` product laws and `α`-invariant
`ymAction`, and a centralizer Euclidean `Cl₅` system `(Γ₁..Γ₅)` commuting with `su(2)` and
`su(3)`. -/
theorem exists_depth_gauged_sm_and_dirac_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg)
      (v c W₁ W₂ W₃ G₁' G₂' G₃' G₄' G₇' G₈' Y_BL' Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      (∀ x : B.Alg, ω (α x) = ω x) ∧
      ¬ Function.Surjective α ∧
      v ∉ stateCentralizer ω ∧
      c ≠ 0 ∧ c * c = 0 ∧
      dimlessCausalDecay c c = 1 ∧
      dimlessCausalDecay (α c) (α c) = 1 ∧
      (∀ W : B.Alg, W * W₁ + W₁ * W = 0 → W * W₂ + W₂ * W = 0 → W * W₃ + W₃ * W = 0 → W = 0) ∧
      W₁ ∈ stateCentralizer ω ∧ W₂ ∈ stateCentralizer ω ∧ W₃ ∈ stateCentralizer ω ∧
      G₁' ∈ stateCentralizer ω ∧ G₂' ∈ stateCentralizer ω ∧ G₃' ∈ stateCentralizer ω ∧
      G₄' ∈ stateCentralizer ω ∧ G₇' ∈ stateCentralizer ω ∧ G₈' ∈ stateCentralizer ω ∧
      Y_BL' ∈ stateCentralizer ω ∧
      Γ₁ ∈ stateCentralizer ω ∧ Γ₂ ∈ stateCentralizer ω ∧ Γ₃ ∈ stateCentralizer ω ∧
      Γ₄ ∈ stateCentralizer ω ∧ Γ₅ ∈ stateCentralizer ω ∧
      ω W₁ = 0 ∧ ω W₂ = 0 ∧ ω W₃ = 0 ∧
      ω G₁' = 0 ∧ ω G₃' = 0 ∧ ω G₈' = 0 ∧ ω Y_BL' = 0 ∧
      W₁ * W₂ = Complex.I • W₃ ∧ W₂ * W₁ = (-Complex.I) • W₃ ∧
      G₁' * G₂' = Complex.I • G₃' ∧ G₂' * G₁' = (-Complex.I) • G₃' ∧
      fieldStrength G₁' G₄' = -G₇' ∧
      Commute G₃' G₈' ∧ Commute G₁' Y_BL' ∧ Commute G₄' Y_BL' ∧
      0 < ymAction ω G₁' G₄' ∧
      fieldStrength W₁ G₁' = 0 ∧ ymAction ω W₁ G₁' = 0 ∧
      Commute W₃ G₈' ∧ Commute W₃ Y_BL' ∧
      Commute W₁ Γ₁ ∧ Commute W₂ Γ₂ ∧ Commute G₁' Γ₁ ∧
      ymAction ω (α W₁) (α W₂) = ymAction ω W₁ W₂ ∧
      ymAction ω (α G₁') (α G₄') = ymAction ω G₁' G₄' ∧
      Γ₁ * Γ₁ = 1 ∧ Γ₂ * Γ₂ = 1 ∧ Γ₃ * Γ₃ = 1 ∧ Γ₄ * Γ₄ = 1 ∧ Γ₅ * Γ₅ = 1 ∧
      Γ₁ * Γ₂ + Γ₂ * Γ₁ = 0 ∧ Γ₁ * Γ₃ + Γ₃ * Γ₁ = 0 ∧ Γ₁ * Γ₄ + Γ₄ * Γ₁ = 0 ∧
      Γ₂ * Γ₃ + Γ₃ * Γ₂ = 0 ∧ Γ₂ * Γ₄ + Γ₄ * Γ₂ = 0 ∧ Γ₃ * Γ₄ + Γ₄ * Γ₃ = 0 ∧
      Γ₅ * Γ₁ + Γ₁ * Γ₅ = 0 ∧ Γ₅ * Γ₂ + Γ₂ * Γ₅ = 0 ∧ Γ₅ * Γ₃ + Γ₃ * Γ₅ = 0 ∧
      Γ₅ * Γ₄ + Γ₄ * Γ₅ = 0 := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, α, P, Q, e, v, hω1, hfaith, hinv, hnsurj, hα_cent, hv_not_cent,
      hP, hQ, hPQ, hsum, he_star, hstar_e, he_sq, hP_cent, hQ_cent, he_cent,
      hωeq, hωP_pos, _, _, hωe, hPα, hQα, heα, hωPα, hωQα, hωeα⟩
  have hQP : Q * P = 0 := by
    have h := congrArg star hPQ; simpa [star_mul, hP.2.star_eq, hQ.2.star_eq] using h
  have hse_sq : star e * star e = 0 := by
    have h := congrArg star he_sq; simpa [star_mul] using h
  have heP : e * P = 0 := by rw [← he_star, ← mul_assoc, he_sq, zero_mul]
  have hQe : Q * e = 0 := by rw [← hstar_e, mul_assoc, he_sq, mul_zero]
  have hPe : P * e = e := by
    calc P * e = (P + Q) * e := by rw [add_mul, hQe, add_zero]
      _ = e := by rw [hsum, one_mul]
  have heQ : e * Q = e := by
    calc e * Q = e * (P + Q) := by rw [mul_add, heP, zero_add]
      _ = e := by rw [hsum, mul_one]
  have hPse : P * star e = 0 := by
    have h := congrArg star heP; simpa [star_mul, hP.2.star_eq] using h
  have hseP : star e * P = star e := by
    have h := congrArg star hPe; simpa [star_mul, hP.2.star_eq] using h
  have hseQ : star e * Q = 0 := by
    have h := congrArg star hQe; simpa [star_mul, hQ.2.star_eq] using h
  have hQse : Q * star e = star e := by
    have h := congrArg star heQ; simpa [star_mul, hQ.2.star_eq] using h
  have hseα : ∀ x : B.Alg, star e * α x = α x * star e := fun x ↦ by
    have h := congrArg star (heα (star x)); simpa [star_mul, ← map_star] using h.symm
  have hmul_ab : ∀ {a b c d : B.Alg}, (∀ x, c * α x = α x * c) →
      (a * α b) * (c * α d) = (a * c) * α (b * d) := fun {a b c d} hc ↦ by
    calc (a * α b) * (c * α d) = a * (α b * c) * α d := by simp only [mul_assoc]
      _ = (a * c) * (α b * α d) := by rw [← hc]; simp only [mul_assoc]
      _ = (a * c) * α (b * d) := by rw [← map_mul]
  have hstar_ab : ∀ {a b : B.Alg}, (∀ x, a * α x = α x * a) →
      star (a * α b) = star a * α (star b) := fun {a b} ha ↦ by
    have hst : star a * α (star b) = α (star b) * star a := by
      have h := congrArg star (ha b); simpa [star_mul, ← map_star] using h.symm
    rw [star_mul, ← map_star, ← hst]
  -- Weak su(2) Pauli triple (W₁, W₂, W₃)
  let W₁ : B.Alg := e + star e
  let W₂ : B.Alg := (-Complex.I) • (e - star e)
  let W₃ : B.Alg := P - Q
  have hW1c : W₁ ∈ stateCentralizer ω := add_mem he_cent (star_mem he_cent)
  have hW2c : W₂ ∈ stateCentralizer ω :=
    SMulMemClass.smul_mem _ (sub_mem he_cent (star_mem he_cent))
  have hW3c : W₃ ∈ stateCentralizer ω := sub_mem hP_cent hQ_cent
  have hW1sa : IsSelfAdjoint W₁ := by
    change star (e + star e) = e + star e; rw [star_add, star_star, add_comm]
  have hW2sa : IsSelfAdjoint W₂ := by
    change star ((-Complex.I) • (e - star e)) = (-Complex.I) • (e - star e)
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hW3sa : IsSelfAdjoint W₃ := by
    change star (P - Q) = P - Q; rw [star_sub, hP.2.star_eq, hQ.2.star_eq]
  have hW1sq : W₁ * W₁ = 1 := by
    dsimp only [W₁]
    rw [add_mul, mul_add, mul_add, he_sq, he_star, hstar_e, hse_sq, zero_add, add_zero, hsum]
  have hW2sq : W₂ * W₂ = 1 := by
    dsimp only [W₂]; rw [smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
    have hA : (e - star e) * (e - star e) = -(P + Q) := by
      simp only [sub_mul, mul_sub, he_sq, hse_sq, he_star, hstar_e]; abel
    rw [hA, hsum, neg_neg]
  have hW3sq : W₃ * W₃ = 1 := by
    dsimp only [W₃]; rw [sub_mul, mul_sub, mul_sub, hP.1, hQ.1, hPQ, hQP, sub_zero, zero_sub,
      sub_neg_eq_add, hsum]
  have hW12_mul : W₁ * W₂ = Complex.I • W₃ := by
    dsimp only [W₁, W₂, W₃]; rw [mul_smul_comm]
    have hA : (e + star e) * (e - star e) = Q - P := by
      simp only [add_mul, mul_sub, he_sq, hse_sq, he_star, hstar_e]; abel
    rw [hA, neg_smul, ← smul_neg, neg_sub]
  have hW21_mul : W₂ * W₁ = (-Complex.I) • W₃ := by
    have h := congrArg star hW12_mul
    rw [star_mul, hW1sa.star_eq, hW2sa.star_eq, star_smul, Complex.star_def, Complex.conj_I,
      hW3sa.star_eq] at h
    exact h
  have hW12 : W₁ * W₂ + W₂ * W₁ = 0 := by rw [hW12_mul, hW21_mul, neg_smul, add_neg_cancel]
  have hW13 : W₁ * W₃ + W₃ * W₁ = 0 := by
    dsimp only [W₁, W₃]; rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add,
      heP, heQ, hseP, hseQ, hPe, hPse, hQe, hQse]; abel
  have hW23 : W₂ * W₃ + W₃ * W₂ = 0 := by
    dsimp only [W₂, W₃]; rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
    have hA : (e - star e) * (P - Q) + (P - Q) * (e - star e) = 0 := by
      rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub,
        heP, heQ, hseP, hseQ, hPe, hPse, hQe, hQse]; abel
    rw [hA, smul_zero]
  have hmax3 : ∀ W : B.Alg, W * W₁ + W₁ * W = 0 → W * W₂ + W₂ * W = 0 → W * W₃ + W₃ * W = 0 →
      W = 0 := fun W h1' h2' h3' ↦ by
    have hcomm : W * (W₁ * W₂) = (W₁ * W₂) * W := by
      have ha : W * W₁ = -(W₁ * W) := eq_neg_of_add_eq_zero_left h1'
      have hb : W * W₂ = -(W₂ * W) := eq_neg_of_add_eq_zero_left h2'
      calc W * (W₁ * W₂) = (W * W₁) * W₂ := by rw [← mul_assoc]
        _ = -(W₁ * (W * W₂)) := by rw [ha, neg_mul, mul_assoc]
        _ = (W₁ * W₂) * W := by rw [hb, mul_neg, neg_neg, ← mul_assoc]
    rw [hW12_mul, mul_smul_comm, smul_mul_assoc] at hcomm
    have hW3c' : W * W₃ = W₃ * W :=
      smul_right_injective B.Alg Complex.I_ne_zero hcomm
    have h2W : (2 : ℂ) • (W * W₃) = 0 := by
      rw [two_smul]; calc W * W₃ + W * W₃ = W * W₃ + W₃ * W := by rw [hW3c']
        _ = 0 := h3'
    have hWW3 : W * W₃ = 0 := (smul_eq_zero.mp h2W).resolve_left (by norm_num)
    calc W = (W * W₃) * W₃ := by rw [mul_assoc, hW3sq, mul_one]
      _ = 0 := by rw [hWW3, zero_mul]
  have hωse : ω (star e) = 0 := by rw [posMap_star ω, hωe, star_zero]
  have hωW1 : ω W₁ = 0 := by dsimp only [W₁]; rw [map_add, hωe, hωse, add_zero]
  have hωW2 : ω W₂ = 0 := by
    dsimp only [W₂]; rw [map_smul, map_sub, hωe, hωse, sub_self, smul_zero]
  have hωW3 : ω W₃ = 0 := by dsimp only [W₃]; rw [map_sub, hωeq, sub_self]
  have hWα : ∀ x : B.Alg,
      Commute W₁ (α x) ∧ Commute W₂ (α x) ∧ Commute W₃ (α x) := fun x ↦ by
    refine ⟨?_, ?_, ?_⟩
    · change (e + star e) * α x = α x * (e + star e); rw [add_mul, mul_add, heα, hseα]
    · change ((-Complex.I) • (e - star e)) * α x = α x * ((-Complex.I) • (e - star e))
      rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, heα, hseα]
    · change (P - Q) * α x = α x * (P - Q); rw [sub_mul, mul_sub, hPα, hQα]
  -- M₄ matrix units for color su(3) ⊕ u(1)_{B-L}
  let P₁ : B.Alg := P * α P
  let P₂ : B.Alg := P * α Q
  let P₃ : B.Alg := Q * α P
  let P₄ : B.Alg := Q * α Q
  let e₁₂ : B.Alg := P * α e
  let e₁₃ : B.Alg := e * α P
  let e₂₃ : B.Alg := e * α (star e)
  have hP1c : P₁ ∈ stateCentralizer ω := mul_mem hP_cent (hα_cent P hP_cent)
  have hP2c : P₂ ∈ stateCentralizer ω := mul_mem hP_cent (hα_cent Q hQ_cent)
  have hP3c : P₃ ∈ stateCentralizer ω := mul_mem hQ_cent (hα_cent P hP_cent)
  have hP4c : P₄ ∈ stateCentralizer ω := mul_mem hQ_cent (hα_cent Q hQ_cent)
  have he12c : e₁₂ ∈ stateCentralizer ω := mul_mem hP_cent (hα_cent e he_cent)
  have he13c : e₁₃ ∈ stateCentralizer ω := mul_mem he_cent (hα_cent P hP_cent)
  have he23c : e₂₃ ∈ stateCentralizer ω := mul_mem he_cent (hα_cent (star e) (star_mem he_cent))
  let G₁ : B.Alg := e₁₂ + star e₁₂
  let G₂ : B.Alg := (-Complex.I) • (e₁₂ - star e₁₂)
  let G₃ : B.Alg := P₁ - P₂
  let G₄ : B.Alg := e₁₃ + star e₁₃
  let G₇ : B.Alg := (-Complex.I) • (e₂₃ - star e₂₃)
  let G₈ : B.Alg := P₁ + P₂ - (2 : ℂ) • P₃
  let Y_BL : B.Alg := P₁ + P₂ + P₃ - (3 : ℂ) • P₄
  have hG1c : G₁ ∈ stateCentralizer ω := add_mem he12c (star_mem he12c)
  have hG2c : G₂ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he12c (star_mem he12c))
  have hG3c : G₃ ∈ stateCentralizer ω := sub_mem hP1c hP2c
  have hG4c : G₄ ∈ stateCentralizer ω := add_mem he13c (star_mem he13c)
  have hG7c : G₇ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he23c (star_mem he23c))
  have hG8c : G₈ ∈ stateCentralizer ω :=
    sub_mem (add_mem hP1c hP2c) (SMulMemClass.smul_mem _ hP3c)
  have hYBLc : Y_BL ∈ stateCentralizer ω :=
    sub_mem (add_mem (add_mem hP1c hP2c) hP3c) (SMulMemClass.smul_mem _ hP4c)
  have hωP1 : ω P₁ = ω P * ω P := hωPα P
  have hωP2 : ω P₂ = ω P * ω P := by dsimp only [P₂]; rw [hωPα, hωeq]
  have hωP3 : ω P₃ = ω P * ω P := by dsimp only [P₃]; rw [hωQα, hωeq]
  have hωP4 : ω P₄ = ω P * ω P := by dsimp only [P₄]; rw [hωQα, hωeq]
  have hωe12 : ω e₁₂ = 0 := by dsimp only [e₁₂]; rw [hωPα, hωe, mul_zero]
  have hωG1 : ω G₁ = 0 := by
    dsimp only [G₁]; rw [map_add, hωe12, posMap_star ω, hωe12, star_zero, add_zero]
  have hωG3 : ω G₃ = 0 := by dsimp only [G₃]; rw [map_sub, hωP1, hωP2, sub_self]
  have hωG8 : ω G₈ = 0 := by
    dsimp only [G₈]; rw [map_sub, map_add, map_smul, hωP1, hωP2, hωP3, smul_eq_mul]; ring
  have hωYBL : ω Y_BL = 0 := by
    dsimp only [Y_BL]
    rw [map_sub, map_add, map_add, map_smul, hωP1, hωP2, hωP3, hωP4, smul_eq_mul]; ring
  have hse12_eq : star e₁₂ = P * α (star e) := by dsimp only [e₁₂]; rw [hstar_ab hPα, hP.2.star_eq]
  have hse13_eq : star e₁₃ = star e * α P := by dsimp only [e₁₃]; rw [hstar_ab heα, hP.2.star_eq]
  have hse23_eq : star e₂₃ = star e * α e := by dsimp only [e₂₃]; rw [hstar_ab heα, star_star]
  have he12_sq : e₁₂ * e₁₂ = 0 := by dsimp only [e₁₂]; rw [hmul_ab hPα, he_sq, map_zero, mul_zero]
  have hs12_sq : star e₁₂ * star e₁₂ = 0 := by
    have h := congrArg star he12_sq; simpa [star_mul] using h
  have he12_s : e₁₂ * star e₁₂ = P₁ := by
    rw [hse12_eq]; dsimp only [e₁₂, P₁]; rw [hmul_ab hPα, hP.1, he_star]
  have hs12_e : star e₁₂ * e₁₂ = P₂ := by
    rw [hse12_eq]; dsimp only [e₁₂, P₂]; rw [hmul_ab hPα, hP.1, hstar_e]
  have he23_sq : e₂₃ * e₂₃ = 0 := by dsimp only [e₂₃]; rw [hmul_ab heα, he_sq, zero_mul]
  have hs23_sq : star e₂₃ * star e₂₃ = 0 := by
    have h := congrArg star he23_sq; simpa [star_mul] using h
  have he23_s : e₂₃ * star e₂₃ = P₂ := by
    rw [hse23_eq]; dsimp only [e₂₃, P₂]; rw [hmul_ab hseα, he_star, hstar_e]
  have hs23_e : star e₂₃ * e₂₃ = P₃ := by
    rw [hse23_eq]; dsimp only [e₂₃, P₃]; rw [hmul_ab heα, hstar_e, he_star]
  have hG1sa : IsSelfAdjoint G₁ := by
    change star (e₁₂ + star e₁₂) = e₁₂ + star e₁₂; rw [star_add, star_star, add_comm]
  have hG2sa : IsSelfAdjoint G₂ := by
    change star ((-Complex.I) • (e₁₂ - star e₁₂)) = (-Complex.I) • (e₁₂ - star e₁₂)
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hG3sa : IsSelfAdjoint G₃ := by
    change star (P₁ - P₂) = P₁ - P₂
    rw [star_sub, hstar_ab hPα, hstar_ab hPα, hP.2.star_eq, hQ.2.star_eq]
  have hG7sa : IsSelfAdjoint G₇ := by
    change star ((-Complex.I) • (e₂₃ - star e₂₃)) = (-Complex.I) • (e₂₃ - star e₂₃)
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hG12_mul : G₁ * G₂ = Complex.I • G₃ := by
    dsimp only [G₁, G₂, G₃]; rw [mul_smul_comm]
    have hA : (e₁₂ + star e₁₂) * (e₁₂ - star e₁₂) = P₂ - P₁ := by
      simp only [add_mul, mul_sub, he12_sq, hs12_sq, he12_s, hs12_e]; abel
    rw [hA, neg_smul, ← smul_neg, neg_sub]
  have hG21_mul : G₂ * G₁ = (-Complex.I) • G₃ := by
    have h := congrArg star hG12_mul
    rw [star_mul, hG1sa.star_eq, hG2sa.star_eq, star_smul, Complex.star_def, Complex.conj_I,
      hG3sa.star_eq] at h
    exact h
  have hF14 : fieldStrength G₁ G₄ = -G₇ := by
    have ha : e₁₂ * e₁₃ = 0 := by
      dsimp only [e₁₂, e₁₃]; rw [hmul_ab heα, hPe, heP, map_zero, mul_zero]
    have hb : e₁₂ * star e₁₃ = 0 := by
      rw [hse13_eq]; dsimp only [e₁₂]; rw [hmul_ab hseα, hPse, zero_mul]
    have hc : star e₁₂ * e₁₃ = e₂₃ := by
      rw [hse12_eq]; dsimp only [e₂₃, e₁₃]; rw [hmul_ab heα, hPe, hseP]
    have hd : star e₁₂ * star e₁₃ = 0 := by
      rw [hse12_eq, hse13_eq]; rw [hmul_ab hseα, hPse, zero_mul]
    have he : e₁₃ * e₁₂ = 0 := by dsimp only [e₁₂, e₁₃]; rw [hmul_ab hPα, heP, zero_mul]
    have hf : e₁₃ * star e₁₂ = 0 := by
      rw [hse12_eq]; dsimp only [e₁₃]; rw [hmul_ab hPα, heP, zero_mul]
    have hg : star e₁₃ * e₁₂ = star e₂₃ := by
      rw [hse13_eq, hse23_eq]; dsimp only [e₁₂]; rw [hmul_ab hPα, hseP, hPe]
    have hh : star e₁₃ * star e₁₂ = 0 := by
      rw [hse13_eq, hse12_eq]; rw [hmul_ab hPα, hPse, map_zero, mul_zero]
    have h14 : G₁ * G₄ = e₂₃ := by
      dsimp only [G₁, G₄]; rw [add_mul, mul_add, mul_add, ha, hb, hc, hd]; abel
    have h41 : G₄ * G₁ = star e₂₃ := by
      dsimp only [G₁, G₄]; rw [add_mul, mul_add, mul_add, he, hf, hg, hh]; abel
    rw [fieldStrength, adOp_apply, h14, h41]; dsimp only [G₇]; rw [neg_smul, neg_neg]
  have hP12 : P₁ * P₂ = 0 := by dsimp only [P₁, P₂]; rw [hmul_ab hPα, hPQ, map_zero, mul_zero]
  have hP21 : P₂ * P₁ = 0 := by dsimp only [P₁, P₂]; rw [hmul_ab hPα, hQP, map_zero, mul_zero]
  have hP13 : P₁ * P₃ = 0 := by dsimp only [P₁, P₃]; rw [hmul_ab hQα, hPQ, zero_mul]
  have hP31 : P₃ * P₁ = 0 := by dsimp only [P₁, P₃]; rw [hmul_ab hPα, hQP, zero_mul]
  have hP23 : P₂ * P₃ = 0 := by dsimp only [P₂, P₃]; rw [hmul_ab hQα, hPQ, zero_mul]
  have hP32 : P₃ * P₂ = 0 := by dsimp only [P₂, P₃]; rw [hmul_ab hPα, hQP, zero_mul]
  have hcomm38 : Commute G₃ G₈ := by
    change (P₁ - P₂) * (P₁ + P₂ - (2 : ℂ) • P₃) = (P₁ + P₂ - (2 : ℂ) • P₃) * (P₁ - P₂)
    simp only [sub_mul, mul_sub, add_mul, mul_add, mul_smul_comm, smul_mul_assoc,
      hP12, hP21, hP13, hP31, hP23, hP32, smul_zero, sub_zero, add_zero]
    abel
  have hPsum4 : P₁ + P₂ + P₃ + P₄ = 1 := by
    dsimp only [P₁, P₂, P₃, P₄]
    have h12' : P * α P + P * α Q = P := by rw [← mul_add, ← map_add, hsum, map_one, mul_one]
    have h34' : Q * α P + Q * α Q = Q := by rw [← mul_add, ← map_add, hsum, map_one, mul_one]
    rw [add_assoc (P * α P + P * α Q), h12', h34', hsum]
  have hYBL_eq : Y_BL = 1 - (4 : ℂ) • P₄ := by
    dsimp only [Y_BL]
    have h3' : P₁ + P₂ + P₃ = 1 - P₄ := eq_sub_of_add_eq hPsum4
    rw [h3', show (4 : ℂ) = 1 + 3 by norm_num, add_smul, one_smul]; abel
  have hP4_e12 : P₄ * e₁₂ = 0 := by dsimp only [P₄, e₁₂]; rw [hmul_ab hPα, hQP, zero_mul]
  have he12_P4 : e₁₂ * P₄ = 0 := by dsimp only [P₄, e₁₂]; rw [hmul_ab hQα, hPQ, zero_mul]
  have hP4_e13 : P₄ * e₁₃ = 0 := by dsimp only [P₄, e₁₃]; rw [hmul_ab heα, hQe, zero_mul]
  have he13_P4 : e₁₃ * P₄ = 0 := by
    dsimp only [P₄, e₁₃]; rw [hmul_ab hQα, hPQ, map_zero, mul_zero]
  have hP4sa : IsSelfAdjoint P₄ := by
    change star (Q * α Q) = Q * α Q; rw [hstar_ab hQα, hQ.2.star_eq]
  have hcomm1Y : Commute G₁ Y_BL := by
    rw [hYBL_eq]
    have hP4G1 : P₄ * G₁ = 0 := by
      dsimp only [G₁]; rw [mul_add, hP4_e12]
      have h2' : P₄ * star e₁₂ = 0 := by
        have h := congrArg star he12_P4; simpa [star_mul, hP4sa.star_eq] using h
      rw [h2', add_zero]
    have hG1P4 : G₁ * P₄ = 0 := by
      have h := congrArg star hP4G1
      simpa [star_mul, hP4sa.star_eq, hG1sa.star_eq] using h
    change G₁ * (1 - (4 : ℂ) • P₄) = (1 - (4 : ℂ) • P₄) * G₁
    rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hG1P4, hP4G1]
  have hcomm4Y : Commute G₄ Y_BL := by
    rw [hYBL_eq]
    have hP4G4 : P₄ * G₄ = 0 := by
      dsimp only [G₄]; rw [mul_add, hP4_e13]
      have h2' : P₄ * star e₁₃ = 0 := by
        have h := congrArg star he13_P4; simpa [star_mul, hP4sa.star_eq] using h
      rw [h2', add_zero]
    have hG4sa : IsSelfAdjoint G₄ := by
      change star (e₁₃ + star e₁₃) = e₁₃ + star e₁₃; rw [star_add, star_star, add_comm]
    have hG4P4 : G₄ * P₄ = 0 := by
      have h := congrArg star hP4G4
      simpa [star_mul, hP4sa.star_eq, hG4sa.star_eq] using h
    change G₄ * (1 - (4 : ℂ) • P₄) = (1 - (4 : ℂ) • P₄) * G₄
    rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hG4P4, hP4G4]
  have hP_im : (ω P).im = 0 := by
    have hnn : (0 : B.Alg) ≤ P := by
      have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
      rw [← hsq]; exact star_mul_self_nonneg P
    exact (Complex.le_def.mp (posMap_nonneg ω hnn)).2.symm
  have hωP_sq_pos : 0 < (ω P * ω P).re := by
    rw [Complex.mul_re, hP_im, mul_zero, sub_zero]; exact mul_pos hωP_pos hωP_pos
  have hym14 : 0 < ymAction ω G₁ G₄ := by
    have hG7_sq : G₇ * G₇ = P₂ + P₃ := by
      dsimp only [G₇]; rw [smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
      have hA : (e₂₃ - star e₂₃) * (e₂₃ - star e₂₃) = -(P₂ + P₃) := by
        simp only [sub_mul, mul_sub, he23_sq, hs23_sq, he23_s, hs23_e]; abel
      rw [hA, neg_neg]
    rw [ymAction, hF14]; unfold gnsNormSq
    rw [star_neg, neg_mul_neg, hG7sa.star_eq, hG7_sq, map_add, hωP2, hωP3, Complex.add_re]
    linarith
  -- Shift color su(3) ⊕ u(1) via α so it commutes with (W₁, W₂, W₃)
  let G₁' : B.Alg := α G₁
  let G₂' : B.Alg := α G₂
  let G₃' : B.Alg := α G₃
  let G₄' : B.Alg := α G₄
  let G₇' : B.Alg := α G₇
  let G₈' : B.Alg := α G₈
  let Y_BL' : B.Alg := α Y_BL
  -- Euclidean Cl₅ shifted via α³ to commute with su(2) and su(3)
  let α2 : B.Alg →⋆ₐ[ℂ] B.Alg := α.comp α
  let α3 : B.Alg →⋆ₐ[ℂ] B.Alg := α.comp α2
  let Γ₁ : B.Alg := α3 W₁
  let Γ₂ : B.Alg := α3 W₂
  let Γ₃ : B.Alg := α3 (W₃ * α W₁)
  let Γ₄ : B.Alg := α3 (W₃ * α W₂)
  let Γ₅ : B.Alg := α3 (W₃ * α W₃)
  have hα3_cent : ∀ x ∈ stateCentralizer ω, α3 x ∈ stateCentralizer ω := fun x hx ↦
    hα_cent _ (hα_cent _ (hα_cent x hx))
  have hΓ1c : Γ₁ ∈ stateCentralizer ω := hα3_cent W₁ hW1c
  have hΓ2c : Γ₂ ∈ stateCentralizer ω := hα3_cent W₂ hW2c
  have hΓ3c : Γ₃ ∈ stateCentralizer ω := hα3_cent _ (mul_mem hW3c (hα_cent W₁ hW1c))
  have hΓ4c : Γ₄ ∈ stateCentralizer ω := hα3_cent _ (mul_mem hW3c (hα_cent W₂ hW2c))
  have hΓ5c : Γ₅ ∈ stateCentralizer ω := hα3_cent _ (mul_mem hW3c (hα_cent W₃ hW3c))
  -- Cl₅ relations pushed forward by α3
  let C₃ : B.Alg := W₃ * α W₁
  let C₄ : B.Alg := W₃ * α W₂
  let C₅ : B.Alg := W₃ * α W₃
  have hC3sq : C₃ * C₃ = 1 := by
    dsimp only [C₃]
    calc W₃ * α W₁ * (W₃ * α W₁) = W₃ * (α W₁ * W₃) * α W₁ := by simp only [mul_assoc]
      _ = (W₃ * W₃) * (α W₁ * α W₁) := by rw [← (hWα W₁).2.2.eq]; simp only [mul_assoc]
      _ = 1 := by rw [hW3sq, one_mul, ← map_mul, hW1sq, map_one]
  have hC4sq : C₄ * C₄ = 1 := by
    dsimp only [C₄]
    calc W₃ * α W₂ * (W₃ * α W₂) = W₃ * (α W₂ * W₃) * α W₂ := by simp only [mul_assoc]
      _ = (W₃ * W₃) * (α W₂ * α W₂) := by rw [← (hWα W₂).2.2.eq]; simp only [mul_assoc]
      _ = 1 := by rw [hW3sq, one_mul, ← map_mul, hW2sq, map_one]
  have hC5sq : C₅ * C₅ = 1 := by
    dsimp only [C₅]
    calc W₃ * α W₃ * (W₃ * α W₃) = W₃ * (α W₃ * W₃) * α W₃ := by simp only [mul_assoc]
      _ = (W₃ * W₃) * (α W₃ * α W₃) := by rw [← (hWα W₃).2.2.eq]; simp only [mul_assoc]
      _ = 1 := by rw [hW3sq, one_mul, ← map_mul, hW3sq, map_one]
  have hanti_Wi_Cj : ∀ {A B' : B.Alg}, A * W₃ + W₃ * A = 0 → Commute A (α B') →
      A * (W₃ * α B') + (W₃ * α B') * A = 0 := fun {A B'} hAW hcomm ↦ by
    calc A * (W₃ * α B') + (W₃ * α B') * A
        = (A * W₃) * α B' + W₃ * (α B' * A) := by simp only [mul_assoc]
      _ = (A * W₃ + W₃ * A) * α B' := by rw [← hcomm.eq, ← mul_assoc, ← add_mul]
      _ = 0 := by rw [hAW, zero_mul]
  have hanti_Ci_Cj : ∀ {A B' : B.Alg}, A * B' + B' * A = 0 →
      (W₃ * α A) * (W₃ * α B') + (W₃ * α B') * (W₃ * α A) = 0 := fun {A B'} hAB ↦ by
    have h1' : (W₃ * α A) * (W₃ * α B') = α (A * B') := by
      calc (W₃ * α A) * (W₃ * α B') = W₃ * (α A * W₃) * α B' := by simp only [mul_assoc]
        _ = (W₃ * W₃) * (α A * α B') := by rw [← (hWα A).2.2.eq]; simp only [mul_assoc]
        _ = α (A * B') := by rw [hW3sq, one_mul, ← map_mul]
    have h2' : (W₃ * α B') * (W₃ * α A) = α (B' * A) := by
      calc (W₃ * α B') * (W₃ * α A) = W₃ * (α B' * W₃) * α A := by simp only [mul_assoc]
        _ = (W₃ * W₃) * (α B' * α A) := by rw [← (hWα B').2.2.eq]; simp only [mul_assoc]
        _ = α (B' * A) := by rw [hW3sq, one_mul, ← map_mul]
    rw [h1', h2', ← map_add, hAB, map_zero]
  have hcomm_G1'_Γ1 : Commute G₁' Γ₁ := by
    have hG1_comm : Commute G₁ (α2 W₁) := by
      have hP_α2 : Commute P (α2 W₁) := hPα (α W₁)
      have hαe_α2 : Commute (α e) (α2 W₁) := by
        change α e * α (α W₁) = α (α W₁) * α e
        rw [← map_mul, ← map_mul, heα W₁]
      have hαse_α2 : Commute (α (star e)) (α2 W₁) := by
        change α (star e) * α (α W₁) = α (α W₁) * α (star e)
        rw [← map_mul, ← map_mul, hseα W₁]
      have he12_c : Commute e₁₂ (α2 W₁) := hP_α2.mul_left hαe_α2
      have hse12_c : Commute (star e₁₂) (α2 W₁) := by
        rw [hse12_eq]; exact hP_α2.mul_left hαse_α2
      exact he12_c.add_left hse12_c
    change α G₁ * α (α2 W₁) = α (α2 W₁) * α G₁
    rw [← map_mul, ← map_mul, hG1_comm.eq]
  have hc_ne : e ≠ 0 := fun h0 ↦ by
    have hP0 : P = 0 := by rw [← he_star, h0, zero_mul]
    rw [hP0, map_zero, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
  have hdec1 : dimlessCausalDecay e e = 1 := dimlessCausalDecay_self_of_sq_eq_zero hc_ne he_sq
  have hdec_α : dimlessCausalDecay (α e) (α e) = 1 := by
    rw [dimlessCausalDecay_starAlgHom α, hdec1]
  have hF_W1_G1' : fieldStrength W₁ G₁' = 0 :=
    (fieldStrength_eq_zero_iff W₁ G₁').mpr (hWα G₁).1
  have hym_W1_G1' : ymAction ω W₁ G₁' = 0 := by
    rw [ymAction, hF_W1_G1']; simp [gnsNormSq]
  have hpush_sq : ∀ {A : B.Alg}, A * A = 1 → α3 A * α3 A = 1 := fun h ↦ by
    rw [← map_mul, h, map_one]
  have hpush_anti : ∀ {A B' : B.Alg}, A * B' + B' * A = 0 →
      α3 A * α3 B' + α3 B' * α3 A = 0 := fun h ↦ by
    rw [← map_mul, ← map_mul, ← map_add, h, map_zero]
  exact ⟨ω, α, v, e, W₁, W₂, W₃, G₁', G₂', G₃', G₄', G₇', G₈', Y_BL', Γ₁, Γ₂, Γ₃, Γ₄, Γ₅,
    hω1, hfaith, hinv, hnsurj, hv_not_cent, hc_ne, he_sq, hdec1, hdec_α, hmax3,
    hW1c, hW2c, hW3c,
    hα_cent G₁ hG1c, hα_cent G₂ hG2c, hα_cent G₃ hG3c, hα_cent G₄ hG4c,
    hα_cent G₇ hG7c, hα_cent G₈ hG8c, hα_cent Y_BL hYBLc,
    hΓ1c, hΓ2c, hΓ3c, hΓ4c, hΓ5c,
    hωW1, hωW2, hωW3,
    by dsimp only [G₁']; rw [hinv, hωG1],
    by dsimp only [G₃']; rw [hinv, hωG3],
    by dsimp only [G₈']; rw [hinv, hωG8],
    by dsimp only [Y_BL']; rw [hinv, hωYBL],
    hW12_mul, hW21_mul,
    by dsimp only [G₁', G₂', G₃']; rw [← map_mul, hG12_mul, map_smul],
    by dsimp only [G₁', G₂', G₃']; rw [← map_mul, hG21_mul, map_smul],
    by dsimp only [G₁', G₄', G₇']; rw [fieldStrength, adOp_apply, ← map_mul, ← map_mul, ← map_sub,
      ← map_smul, ← adOp_apply, ← fieldStrength, hF14, map_neg],
    by change α G₃ * α G₈ = α G₈ * α G₃; rw [← map_mul, ← map_mul, hcomm38.eq],
    by change α G₁ * α Y_BL = α Y_BL * α G₁; rw [← map_mul, ← map_mul, hcomm1Y.eq],
    by change α G₄ * α Y_BL = α Y_BL * α G₄; rw [← map_mul, ← map_mul, hcomm4Y.eq],
    by dsimp only [G₁', G₄']; rwa [ymAction_starAlgHom_of_invariant (Φ := α) hinv],
    hF_W1_G1', hym_W1_G1', (hWα G₈).2.2, (hWα Y_BL).2.2,
    (hWα (α2 W₁)).1, (hWα (α2 W₂)).2.1, hcomm_G1'_Γ1,
    ymAction_starAlgHom_of_invariant (Φ := α) hinv W₁ W₂,
    ymAction_starAlgHom_of_invariant (Φ := α) hinv G₁' G₄',
    hpush_sq hW1sq, hpush_sq hW2sq, hpush_sq hC3sq, hpush_sq hC4sq, hpush_sq hC5sq,
    hpush_anti hW12,
    hpush_anti (hanti_Wi_Cj hW13 (hWα W₁).1),
    hpush_anti (hanti_Wi_Cj hW13 (hWα W₂).1),
    hpush_anti (hanti_Wi_Cj hW23 (hWα W₁).2.1),
    hpush_anti (hanti_Wi_Cj hW23 (hWα W₂).2.1),
    hpush_anti (hanti_Ci_Cj hW12),
    by rw [add_comm]; exact hpush_anti (hanti_Wi_Cj hW13 (hWα W₃).1),
    by rw [add_comm]; exact hpush_anti (hanti_Wi_Cj hW23 (hWα W₃).2.1),
    by rw [add_comm]; exact hpush_anti (hanti_Ci_Cj hW13),
    by rw [add_comm]; exact hpush_anti (hanti_Ci_Cj hW23)⟩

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
  -- Finite RG scale-metric separation on `ρ₁ = w₁⁻¹ • P₁`, `ρ₂ = w₂⁻¹ • P₂`.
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
  -- Running QFT two-point correlator on `c = s₁ * (s₁ * star s₂) * star s₁`.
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
  -- Coupled non-commuting localized gauge–Dirac pair `(X, Y)` inside `R`.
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


/-- Every `BoundedSystem` admits a single asymmetric Powers-type RG-fixed state `ω` simultaneously
carrying a diagonal Christensen–Ivan spectral triple `(Q₀, Q₁, Q₂, R_D)` scoped to the commutative
Cantor subspace `H_diag ⊂ ω.GNS` (where `R_D` vanishes on `H_diag⊥`) with positive spectral
dimension `B.spectralDim s₁ s₂ ω`, critical `p`-summability balance, nontrivial spectral commutator
`B.gnsComm ω R_D P₁ ≠ 0`, powers modular KMS skew-commutation (`ω (s₁ * y) = ω P₁ * ω (y * s₁)`) and
non-centrality (`s₁ ∉ stateCentralizer ω`), saturated horizon capacity (`ω ρ_ω = 1`,
`P₁ * ρ_ω = ρ_ω`, `(ω P₁).re * gnsNormSq ω ρ_ω = 1`), and coupled non-Abelian Yang–Mills curvature
(`¬ Commute X Y`, `fieldStrength X Y ≠ 0`, `0 < ymAction ω X Y`). -/
theorem exists_spectral_rg_unified_field_witness :
    ∃ (s₁ s₂ P₁ ρ_ω X Y : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
      (Q₀ Q₁ Q₂ R_D : ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧
      ω 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      (∀ y : B.Alg, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁)) ∧
      s₁ ∉ stateCentralizer ω ∧
      IsSelfAdjoint R_D ∧
      ¬ Function.Surjective R_D ∧
      0 < ‖R_D.comp Q₂‖ ∧
      ‖R_D.comp Q₂‖ < ‖R_D.comp Q₁‖ ∧
      ‖R_D.comp Q₁‖ < ‖R_D.comp Q₀‖ ∧
      ‖R_D.comp Q₀‖ = 1 ∧
      B.gnsComm ω Q₂ P₁ = 0 ∧
      B.gnsComm ω (R_D.comp Q₂) P₁ = 0 ∧
      B.gnsComm ω R_D P₁ ≠ 0 ∧
      0 < B.spectralDim s₁ s₂ ω ∧
      Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) +
        B.spectralDim s₁ s₂ ω * Real.log ‖R_D.comp Q₁‖ = 0 ∧
      ω ρ_ω = 1 ∧
      P₁ * ρ_ω = ρ_ω ∧
      (ω P₁).re * gnsNormSq ω ρ_ω = 1 ∧
      1 < gnsNormSq ω ρ_ω ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      ¬ Commute X Y ∧
      fieldStrength X Y ≠ 0 ∧
      0 < ymAction ω X Y := by
  rcases B.exists_spectral_geometry_rg_horizon_witness with
    ⟨s₁, s₂, P₁, ρ_ω, ω, Q₀, Q₁, Q₂, R_D, h1, h2, hsum, hP₁, hP₁_eq, hω1, hωfix,
      hRDs, hnsurj, hn2p, hn21, hn10, hn0, hcq2, hcrdq2, hcrdne, hd_pos, hcrit,
      hωρ, hPρ, hsat, hgt1⟩
  have hωP₁_pos : 0 < (ω P₁).re := by
    by_contra hle
    have hle' : (ω P₁).re ≤ 0 := not_lt.mp hle
    have hnn : 0 ≤ gnsNormSq ω ρ_ω := by linarith
    have : (ω P₁).re * gnsNormSq ω ρ_ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hnn
    linarith
  have hωP₁_lt1 : (ω P₁).re < 1 := by
    have : 1 < (ω P₁).re⁻¹ := by
      have hg : gnsNormSq ω ρ_ω = (ω P₁).re⁻¹ := by
        have h := congrArg (fun x ↦ (ω P₁).re⁻¹ * x) hsat
        rw [← mul_assoc, inv_mul_cancel₀ hωP₁_pos.ne', one_mul, mul_one] at h
        exact h
      linarith
    exact (one_lt_inv₀ hωP₁_pos).mp this
  have hkms : ∀ y : B.Alg, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁) :=
    (B.weighted_pair_kms h1 h2 hsum hωfix).2.2.2.2.1
  have hnot_cent : s₁ ∉ stateCentralizer ω := by
    intro hc
    have heq := hc (star s₁)
    rw [h1, hω1, ← hP₁_eq] at heq
    have hre := congrArg Complex.re heq
    rw [Complex.one_re] at hre
    linarith
  have h12 : star s₁ * s₂ = 0 := by
    have hmul : P₁ * (s₂ * star s₂) = 0 := by
      have h : P₁ * (P₁ + s₂ * star s₂) = P₁ := by rw [hP₁_eq, hsum, mul_one]
      rw [mul_add, hP₁.1] at h
      exact add_left_cancel (by rw [add_zero]; exact h)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * (s₂ * star s₂)) * s₂ := by rw [hP₁_eq]; simp only [mul_assoc]
      _ = 0 := by rw [hmul, mul_zero, zero_mul]
  let u₁ : B.Alg := s₁ * s₁
  let u₂ : B.Alg := s₁ * s₂
  have hu1 : star u₁ * u₁ = 1 := by
    dsimp only [u₁]; rw [star_mul, mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul, h1]
  have hu2 : star u₂ * u₂ = 1 := by
    dsimp only [u₂]; rw [star_mul, mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul, h2]
  have hu12 : star u₁ * u₂ = 0 := by
    dsimp only [u₁, u₂]
    rw [star_mul, mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul, h12]
  have hu21 : star u₂ * u₁ = 0 := by
    have h := congrArg star hu12; simpa [star_mul, star_star] using h
  let A₁ : B.Alg := u₁ * star u₁
  let A₂ : B.Alg := u₂ * star u₂
  let eR : B.Alg := u₁ * star u₂
  have hAsum : A₁ + A₂ = P₁ := by
    rw [hP₁_eq]; dsimp only [A₁, A₂, u₁, u₂]; rw [star_mul s₁ s₁, star_mul s₁ s₂]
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
  let X : B.Alg := eR + star eR
  let Y : B.Alg := Complex.I • (eR - star eR)
  let Z : B.Alg := A₁ - A₂
  have hX_sa : IsSelfAdjoint X := by
    change star (eR + star eR) = eR + star eR; rw [star_add, star_star, add_comm]
  have hY_sa : IsSelfAdjoint Y := by
    change star (Complex.I • (eR - star eR)) = Complex.I • (eR - star eR)
    rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      neg_sub]
  have hZ_sa : IsSelfAdjoint Z := by
    change star (A₁ - A₂) = A₁ - A₂
    dsimp only [A₁, A₂]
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
  have hym : ymAction ω X Y = 4 * (ω P₁).re := by
    rw [ymAction, hF, gnsNormSq, star_smul, smul_mul_smul_comm, hZ_sa.star_eq, hZsq, map_smul,
      smul_eq_mul]
    have h4 : star (2 : ℂ) * (2 : ℂ) = ((4 : ℝ) : ℂ) := by simp; norm_num
    rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hym_pos : 0 < ymAction ω X Y := by rw [hym]; linarith
  have hF_ne : fieldStrength X Y ≠ 0 := by
    intro h0
    have hact0 : ymAction ω X Y = 0 := by rw [ymAction, h0, gnsNormSq]; simp
    linarith
  have hnc : ¬ Commute X Y := fun hc ↦ hF_ne ((fieldStrength_eq_zero_iff X Y).mpr hc)
  exact ⟨s₁, s₂, P₁, ρ_ω, X, Y, ω, Q₀, Q₁, Q₂, R_D, h1, h2, hsum, hP₁, hP₁_eq, hω1, hωfix,
    hkms, hnot_cent, hRDs, hnsurj, hn2p, hn21, hn10, hn0, hcq2, hcrdq2, hcrdne, hd_pos, hcrit,
    hωρ, hPρ, hsat, hgt1, hX_sa, hY_sa, hnc, hF_ne, hym_pos⟩

/-- Unification of the full-GNS `θ`-summable `(N, G)` spectral triple (trivial kernel
`Function.Injective R_D`, unbounded inverse `¬ Function.Surjective R_D`, globally bounded
directional commutators `C_s₁, C_s₂, C_s₁Star, C_s₂Star`, trace-class heat kernel `H_t, τ_t`),
Powers modular KMS skew-commutation and non-centrality, pure-gauge vs curved non-Abelian Connes
inner fluctuations (`‖R_{D + U C_u}‖ = ‖R_D‖ = 1 < ‖R_A‖`, unitary gauge covariance
`R_{D + A^u} = U R_A U*`), coupled non-Abelian Yang–Mills curvature and action shift
(`0 < ymAction ω X Y < ymAction ψ_A X Y`), coupled holographic horizon-capacity back-reaction
(`1 < gnsNormSq ψ_A ρ_ψA < gnsNormSq ω ρ_ω`), spectral-dimension increase, modular-temperature
decrease, departure from the frozen-background RG fixed point, and selection of a distinct
self-consistent IR fixed point `ω_A ≠ ω`. -/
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
    ⟨s₁, s₂, u, X, Y, ω, ψ_A, ω_A, Q₀₀, Q₁₀, Q₁₁, Q₁m₁, Q₂₀, R_D, R_A, U,
      C_s₁, C_s₂, C_s₁Star, C_s₂Star, C_u, C_X, C_Y, A, M,
      h1, h2, hsum, _, hω1, hωsc, hωsh, hw1_pos, hw1_lt_w2, hw2_lt1,
      hRD_sa, hRD_inj, hRD_not_surj, hRD_Ω, hRD_state, hRD_norm,
      hCs₁_id, hCs₂_id, hCs₁Star_id, hCs₂Star_id, _, _, _, _, _, _, htheta,
      _, hu_star, hu_sq, hU_eq, hU1, hU2, hCu_id, hpg_eq, hpg_norm,
      hX_eq, hY_eq, hX_sa, hY_sa, hCX_id, hCY_id,
      hA_sa, hML, hMR, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hAvac, hRD_lt_RA,
      hgauge_eq, hgauge_norm,
      hψA_eq, hψA1, hψA_p1_gt, hψA_p1_lt_p2, _,
      hdim_ω_pos, hdim_lt, hβ_ψA_pos, hβ_lt, hnot_frozen,
      hωA1, hωA_sc, hωA_sh, hωA_ne, hωA_p1, _, hωA_dim, hωA_β, _, _⟩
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
  -- Yang–Mills curvature and action shift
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
  -- Saturated horizon densities and capacity back-reaction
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

end BoundedSystem
