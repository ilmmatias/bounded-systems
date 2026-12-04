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
  chiral grading witnesses, covariant current conservation, scale-shift covariance, and
  unit-covariant open-system GKSL/Lindblad unification
  (`exists_unit_covariant_open_unified_witness`).
-/

@[expose] public section

open scoped ComplexOrder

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

/-- Any gauge mode `Y` anticommuting with a Higgs field `Φ` (`Φ * Y + Y * Φ = 0`) has field strength
`(2 * Complex.I) • (Φ * Y)`. -/
private theorem higgs_broken_mode_fieldStrength {Φ Y : B.Alg} (hanti : Φ * Y + Y * Φ = 0) :
    fieldStrength Φ Y = (2 * Complex.I) • (Φ * Y) := by
  have hYF : Y * Φ = -(Φ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [fieldStrength, adOp_apply, hYF, sub_neg_eq_add, ← two_smul ℂ (Φ * Y), smul_smul,
    mul_comm Complex.I 2]

/-- Any gauge mode `Y` anticommuting with a unit Higgs involution `Φ * Φ = 1` produces a Proca mass
current `ymCurrent Φ Y = (4 : ℂ) • Y`. -/
private theorem higgs_broken_mode_ymCurrent {Φ Y : B.Alg}
    (hvac : Φ * Φ = 1) (hanti : Φ * Y + Y * Φ = 0) :
    ymCurrent Φ Y = (4 : ℂ) • Y := by
  have hYF : Y * Φ = -(Φ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [ymCurrent, higgs_broken_mode_fieldStrength hanti, adOp_apply, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, smul_smul]
  have hcoeff : (-Complex.I) * (2 * Complex.I) = 2 := by
    calc (-Complex.I) * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
      _ = -2 * (-1) := by rw [Complex.I_mul_I]
      _ = 2 := by ring
  have hcomm : Φ * (Φ * Y) - (Φ * Y) * Φ = (2 : ℂ) • Y := by
    calc Φ * (Φ * Y) - (Φ * Y) * Φ = Φ * (Φ * Y) - Φ * (Y * Φ) := by rw [mul_assoc]
      _ = Φ * (Φ * Y) + Φ * (Φ * Y) := by rw [hYF, mul_neg, sub_neg_eq_add]
      _ = (Φ * Φ) * Y + (Φ * Φ) * Y := by rw [mul_assoc]
      _ = Y + Y := by rw [hvac, one_mul]
      _ = (2 : ℂ) • Y := (two_smul ℂ Y).symm
  rw [hcoeff, hcomm, smul_smul]
  norm_num

/-- Unbroken (commuting) gauge component of `Y` relative to a unit Higgs involution `Φ`. -/
noncomputable def higgsEvenPart (Φ Y : B.Alg) : B.Alg :=
  ((1 + 1 : ℂ)⁻¹) • (Y + Φ * Y * Φ)

/-- Broken (anticommuting) gauge component of `Y` relative to a unit Higgs involution `Φ`. -/
noncomputable def higgsOddPart (Φ Y : B.Alg) : B.Alg :=
  ((1 + 1 : ℂ)⁻¹) • (Y - Φ * Y * Φ)

private theorem higgsEvenPart_add_oddPart (Φ Y : B.Alg) :
    higgsEvenPart Φ Y + higgsOddPart Φ Y = Y := by
  simp only [higgsEvenPart, higgsOddPart, ← smul_add]
  have h : Y + Φ * Y * Φ + (Y - Φ * Y * Φ) = (2 : ℂ) • Y := by rw [two_smul]; abel
  rw [h, smul_smul]; norm_num

private theorem commute_higgsEvenPart {Φ : B.Alg} (hvac : Φ * Φ = 1) (Y : B.Alg) :
    Commute Φ (higgsEvenPart Φ Y) := by
  change Φ * higgsEvenPart Φ Y = higgsEvenPart Φ Y * Φ
  have hL : Φ * (Φ * Y * Φ) = Y * Φ := by
    rw [← mul_assoc Φ (Φ * Y) Φ, ← mul_assoc Φ Φ Y, hvac, one_mul]
  have hR : (Φ * Y * Φ) * Φ = Φ * Y := by rw [mul_assoc (Φ * Y), hvac, mul_one]
  simp only [higgsEvenPart, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hL, hR, add_comm]

private theorem anticommute_higgsOddPart {Φ : B.Alg} (hvac : Φ * Φ = 1) (Y : B.Alg) :
    Φ * higgsOddPart Φ Y + higgsOddPart Φ Y * Φ = 0 := by
  have hL : Φ * (Φ * Y * Φ) = Y * Φ := by
    rw [← mul_assoc Φ (Φ * Y) Φ, ← mul_assoc Φ Φ Y, hvac, one_mul]
  have hR : (Φ * Y * Φ) * Φ = Φ * Y := by rw [mul_assoc (Φ * Y), hvac, mul_one]
  simp only [higgsOddPart, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hL, hR, ← smul_add]
  have h0 : Φ * Y - Y * Φ + (Y * Φ - Φ * Y) = 0 := by abel
  rw [h0, smul_zero]

/-- Positive-chirality spectral projection `(1 + Φ) / 2` of a unit Higgs involution `Φ`. -/
noncomputable def higgsPosProj (Φ : B.Alg) : B.Alg := ((1 + 1 : ℂ)⁻¹) • (1 + Φ)

/-- Negative-chirality spectral projection `(1 - Φ) / 2` of a unit Higgs involution `Φ`. -/
noncomputable def higgsNegProj (Φ : B.Alg) : B.Alg := ((1 + 1 : ℂ)⁻¹) • (1 - Φ)

private theorem higgsPosProj_add_negProj (Φ : B.Alg) :
    higgsPosProj Φ + higgsNegProj Φ = 1 := by
  simp only [higgsPosProj, higgsNegProj, ← smul_add]
  have h : (1 : B.Alg) + Φ + (1 - Φ) = (2 : ℂ) • 1 := by rw [two_smul]; abel
  rw [h, smul_smul]; norm_num

private theorem isProjection_higgsPosProj {Φ : B.Alg} (hΦ : IsSelfAdjoint Φ)
    (hvac : Φ * Φ = 1) : IsProjection (higgsPosProj Φ) := by
  refine ⟨?_, ?_⟩
  · simp only [higgsPosProj, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 + Φ) * (1 + Φ) = (2 : ℂ) • (1 + Φ) := by
      calc (1 + Φ) * (1 + Φ) = 1 + Φ + Φ + Φ * Φ := by
            simp only [add_mul, mul_add, one_mul, mul_one]; abel
        _ = 1 + Φ + Φ + 1 := by rw [hvac]
        _ = (2 : ℂ) • (1 + Φ) := by rw [two_smul]; abel
    rw [hmul, smul_smul]; congr 1; norm_num
  · change star (((1 + 1 : ℂ)⁻¹) • (1 + Φ)) = ((1 + 1 : ℂ)⁻¹) • (1 + Φ)
    have h2 : star ((1 + 1 : ℂ)⁻¹) = (1 + 1 : ℂ)⁻¹ := by
      rw [star_inv₀, star_add, star_one]
    rw [star_smul, h2, star_add, star_one, hΦ.star_eq]

private theorem higgsPosProj_mul_negProj {Φ : B.Alg} (hvac : Φ * Φ = 1) :
    higgsPosProj Φ * higgsNegProj Φ = 0 := by
  simp only [higgsPosProj, higgsNegProj, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hmul : (1 + Φ) * (1 - Φ) = 0 := by
    calc (1 + Φ) * (1 - Φ) = 1 - Φ * Φ := by
          simp only [add_mul, mul_sub, one_mul, mul_one]; abel
      _ = 0 := by rw [hvac, sub_self]
  rw [hmul, smul_zero]

/-- The unbroken gauge component `higgsEvenPart Φ Y` coincides with the binary projective pinch
`binaryPinch (higgsPosProj Φ) Y`. -/
private theorem higgsEvenPart_eq_binaryPinch (Φ Y : B.Alg) :
    higgsEvenPart Φ Y = binaryPinch (higgsPosProj Φ) Y := by
  have hcomp : 1 - higgsPosProj Φ = higgsNegProj Φ := by
    rw [← higgsPosProj_add_negProj Φ, add_sub_cancel_left]
  rw [binaryPinch, hcomp]
  simp only [higgsPosProj, higgsNegProj, higgsEvenPart, smul_mul_assoc, mul_smul_comm, smul_smul]
  have h1 : (1 + Φ) * Y * (1 + Φ) + (1 - Φ) * Y * (1 - Φ) = (2 : ℂ) • (Y + Φ * Y * Φ) := by
    have hA : (1 + Φ) * Y * (1 + Φ) = Y + Y * Φ + Φ * Y + Φ * Y * Φ := by
      simp only [add_mul, mul_add, one_mul, mul_one]; abel
    have hB : (1 - Φ) * Y * (1 - Φ) = Y - Y * Φ - Φ * Y + Φ * Y * Φ := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [hA, hB, two_smul]; abel
  rw [← smul_add, h1, smul_smul]; congr 1; norm_num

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

/-- Clifford/Spin bivector generator `(i / 2) • (E₁ * E₂)` for anticommuting involutions. -/
noncomputable def spinBivector (E₁ E₂ : B.Alg) : B.Alg :=
  ((1 + 1 : ℂ)⁻¹ * Complex.I) • (E₁ * E₂)

/-- Even-Clifford chirality grading `(-i) • (E₁ * E₂)` for a pair of anticommuting involutions. -/
noncomputable def chiralGrading (E₁ E₂ : B.Alg) : B.Alg :=
  (-Complex.I) • (E₁ * E₂)

private theorem isSelfAdjoint_spinBivector {E₁ E₂ : B.Alg} (hE₁ : IsSelfAdjoint E₁)
    (hE₂ : IsSelfAdjoint E₂)
    (hanti : E₁ * E₂ + E₂ * E₁ = 0) : IsSelfAdjoint (spinBivector E₁ E₂) := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  have h2s : star ((1 + 1 : ℂ)⁻¹) = (1 + 1 : ℂ)⁻¹ := by
    rw [star_inv₀, star_add, star_one]
  change star (((1 + 1 : ℂ)⁻¹ * Complex.I) • (E₁ * E₂)) =
    ((1 + 1 : ℂ)⁻¹ * Complex.I) • (E₁ * E₂)
  rw [star_smul, star_mul, h2s, Complex.star_def, Complex.conj_I, star_mul, hE₁.star_eq,
    hE₂.star_eq, h21, smul_neg, ← neg_smul]
  congr 1
  ring

private theorem spinBivector_sq {E₁ E₂ : B.Alg} (h1 : E₁ * E₁ = 1) (h2 : E₂ * E₂ = 1)
    (hanti : E₁ * E₂ + E₂ * E₁ = 0) :
    spinBivector E₁ E₂ * spinBivector E₁ E₂ = ((4 : ℂ)⁻¹) • (1 : B.Alg) := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  have hprod : (E₁ * E₂) * (E₁ * E₂) = -(1 : B.Alg) := by
    calc
      (E₁ * E₂) * (E₁ * E₂) = E₁ * (E₂ * E₁) * E₂ := by simp only [mul_assoc]
      _ = E₁ * (-(E₁ * E₂)) * E₂ := by rw [h21]
      _ = -((E₁ * E₁) * (E₂ * E₂)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(1 : B.Alg) := by rw [h1, h2, mul_one]
  simp only [spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul, hprod, smul_neg]
  rw [← neg_smul]
  congr 1
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc -(((1 + 1 : ℂ)⁻¹ * Complex.I) * ((1 + 1 : ℂ)⁻¹ * Complex.I))
      = -((1 + 1 : ℂ)⁻¹ * (1 + 1 : ℂ)⁻¹ * (Complex.I * Complex.I)) := by ring
    _ = (4 : ℂ)⁻¹ := by rw [hi]; norm_num

/-- Shared-index `so(d)` / `spin(d)` Lie bracket `[S₁₂, S₂₃] = i • S₁₃` for three pairwise
anticommuting involutions. -/
private theorem spinBivector_comm_shared {E₁ E₂ E₃ : B.Alg} (h2 : E₂ * E₂ = 1)
    (h12 : E₁ * E₂ + E₂ * E₁ = 0) (h23 : E₂ * E₃ + E₃ * E₂ = 0) (h13 : E₁ * E₃ + E₃ * E₁ = 0) :
    adOp (spinBivector E₁ E₂) (spinBivector E₂ E₃) = Complex.I • spinBivector E₁ E₃ := by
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
  rw [adOp_apply]
  simp only [spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul, hL, hR, smul_neg,
    sub_neg_eq_add, ← add_smul]
  congr 1
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc ((1 + 1 : ℂ)⁻¹ * Complex.I) * ((1 + 1 : ℂ)⁻¹ * Complex.I) +
        ((1 + 1 : ℂ)⁻¹ * Complex.I) * ((1 + 1 : ℂ)⁻¹ * Complex.I)
      = (2 : ℂ) * ((1 + 1 : ℂ)⁻¹ * (1 + 1 : ℂ)⁻¹) * (Complex.I * Complex.I) := by ring
    _ = Complex.I * ((1 + 1 : ℂ)⁻¹ * Complex.I) := by
      have h1 : Complex.I * ((1 + 1 : ℂ)⁻¹ * Complex.I) =
          (1 + 1 : ℂ)⁻¹ * (Complex.I * Complex.I) := by ring
      rw [h1, hi]
      norm_num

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

/-- Non-abelian Yang–Mills field strength directly lower-bounds Robertson–Heisenberg quantum
uncertainty in every positive centralizer density state `ρ ∈ stateCentralizer ω`. -/
private theorem uncertainty_lower_bound_by_fieldStrength {ω : B.Alg →ₚ[ℂ] ℂ} {ρ X Y : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    ‖expectation ω ρ (fieldStrength X Y)‖ ^ 2 ≤
      4 * stateVariance (densityPosMap ω ρ hρ_cent hρ) X *
        stateVariance (densityPosMap ω ρ hρ_cent hρ) Y := by
  have hnorm : ‖expectation ω ρ (fieldStrength X Y)‖ = ‖expectation ω ρ (X * Y - Y * X)‖ := by
    change ‖ω (ρ * (Complex.I • (X * Y - Y * X)))‖ = ‖ω (ρ * (X * Y - Y * X))‖
    rw [mul_smul_comm, map_smul, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
  rw [hnorm]
  exact density_robertson_heisenberg_uncertainty hρ_cent hρ hX hY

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

/-- Yang–Mills action expressed as the difference between product squared GNS seminorm and quartic
overlap for self-adjoint centralizer operators `X, Y ∈ stateCentralizer ω`. -/
private theorem ymAction_eq_gnsNormSq_sub_quartic {ω : B.Alg →ₚ[ℂ] ℂ} {X Y : B.Alg}
    (hX_cent : X ∈ stateCentralizer ω) (hY_cent : Y ∈ stateCentralizer ω)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    ymAction ω X Y = gnsNormSq ω (X * Y) - (ω (X * Y * X * Y)).re := by
  have hF : gnsNormSq ω (fieldStrength X Y) =
      2 * (gnsNormSq ω (X * Y) - (ω (X * Y * X * Y)).re) := by
    have hsq : star (fieldStrength X Y) * fieldStrength X Y =
        -(X * Y - Y * X) * (X * Y - Y * X) := by
      rw [(isSelfAdjoint_fieldStrength hX hY).star_eq, fieldStrength, adOp_apply, smul_mul_assoc,
        mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, neg_mul]
    have hexp : -(X * Y - Y * X) * (X * Y - Y * X) =
        X * (Y * Y) * X + Y * (X * X) * Y - X * Y * X * Y - Y * X * Y * X := by
      noncomm_ring
    have hω1 : ω (X * (Y * Y) * X) = ω (star (X * Y) * (X * Y)) := by
      rw [star_mul, hX.star_eq, hY.star_eq, ← mul_assoc X Y Y, mul_assoc (X * Y) Y X,
        (mul_mem hX_cent hY_cent) (Y * X)]
    have hω2 : ω (Y * (X * X) * Y) = ω (star (X * Y) * (X * Y)) := by
      rw [star_mul, hX.star_eq, hY.star_eq, ← mul_assoc Y X X, mul_assoc (Y * X) X Y]
    have hω3 : ω (Y * X * Y * X) = ω (X * Y * X * Y) := by
      rw [← hX_cent (Y * X * Y), ← mul_assoc, ← mul_assoc]
    have hω_eq : ω (star (fieldStrength X Y) * fieldStrength X Y) =
        2 * ω (star (X * Y) * (X * Y)) - 2 * ω (X * Y * X * Y) := by
      rw [hsq, hexp, map_sub, map_sub, map_add, hω1, hω2, hω3]
      ring
    change (ω (star (fieldStrength X Y) * fieldStrength X Y)).re = _
    rw [hω_eq, Complex.sub_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    change 2 * gnsNormSq ω (X * Y) - 2 * (ω (X * Y * X * Y)).re = _
    ring
  rw [ymAction, hF]
  ring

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

private theorem spectralAction_eq_gnsNormSq_sub {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {D : B.Alg}
    (hD : IsSelfAdjoint D) :
    spectralAction ω D = gnsNormSq ω (D ^ 2) - 2 * gnsNormSq ω D + 1 := by
  have hD2 : IsSelfAdjoint (D ^ 2) := hD.pow 2
  have hsub_sa : IsSelfAdjoint (D ^ 2 - (1 : B.Alg)) := by
    change star (D ^ 2 - (1 : B.Alg)) = D ^ 2 - (1 : B.Alg)
    rw [star_sub, hD2.star_eq, star_one]
  have hsq : star (D ^ 2 - (1 : B.Alg)) * (D ^ 2 - (1 : B.Alg)) =
      star (D ^ 2) * (D ^ 2) - star D * D - star D * D + (1 : B.Alg) := by
    rw [hsub_sa.star_eq, hD2.star_eq, hD.star_eq]
    have hmul : (D ^ 2 - (1 : B.Alg)) * (D ^ 2 - (1 : B.Alg)) =
        D ^ 2 * D ^ 2 - D ^ 2 - D ^ 2 + (1 : B.Alg) := by
      simp only [sub_mul, mul_sub, mul_one, one_mul]; abel
    rw [hmul, sq]
  change (ω (star (D * D - (1 : B.Alg)) * (D * D - (1 : B.Alg)))).re = _
  rw [← sq D]
  rw [hsq, map_add, map_sub, map_sub, h1, Complex.add_re, Complex.sub_re, Complex.sub_re,
    Complex.one_re]
  change gnsNormSq ω (D ^ 2) - gnsNormSq ω D - gnsNormSq ω D + 1 = _; ring

/-- Coupled spectral and matter action `spectralAction ω D + (expectation ω ρ D).re`. -/
noncomputable def spectralMatterAction (ω : B.Alg →ₚ[ℂ] ℂ) (ρ D : B.Alg) : ℝ :=
  spectralAction ω D + (expectation ω ρ D).re

/-- Around any unit Higgs involution `Φ * Φ = 1`, the covariant Higgs kinetic action
`ymAction ω Φ Y` kills the unbroken component `higgsEvenPart Φ Y` and assigns mass `2` to the broken
component `higgsOddPart Φ Y`. -/
private theorem ymAction_eq_broken_mass (ω : B.Alg →ₚ[ℂ] ℂ) {Φ : B.Alg}
    (hΦ : IsSelfAdjoint Φ) (hvac : Φ * Φ = 1) (Y : B.Alg) :
    ymAction ω Φ Y = 2 * gnsNormSq ω (higgsOddPart Φ Y) := by
  have hF : fieldStrength Φ Y = fieldStrength Φ (higgsOddPart Φ Y) := by
    have hsplit : fieldStrength Φ Y =
        fieldStrength Φ (higgsEvenPart Φ Y) + fieldStrength Φ (higgsOddPart Φ Y) := by
      conv_lhs => rw [← higgsEvenPart_add_oddPart Φ Y]
      simp only [fieldStrength, map_add, smul_add]
    have h0 : fieldStrength Φ (higgsEvenPart Φ Y) = 0 :=
      (fieldStrength_eq_zero_iff _ _).mpr (commute_higgsEvenPart hvac Y)
    rw [hsplit, h0, zero_add]
  have hodd := anticommute_higgsOddPart hvac Y
  rw [ymAction, hF, higgs_broken_mode_fieldStrength hodd]
  have hstar : star (2 * Complex.I) = -(2 * Complex.I) := by
    rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
    ring
  have hcoeff : -(2 * Complex.I) * (2 * Complex.I) = (4 : ℂ) := by
    calc -(2 * Complex.I) * (2 * Complex.I) = -4 * (Complex.I * Complex.I) := by ring
      _ = -4 * (-1) := by rw [Complex.I_mul_I]
      _ = 4 := by ring
  have hmul : star ((2 * Complex.I) • (Φ * higgsOddPart Φ Y)) *
      ((2 * Complex.I) • (Φ * higgsOddPart Φ Y)) =
      (4 : ℂ) • (star (higgsOddPart Φ Y) * higgsOddPart Φ Y) := by
    rw [star_smul, hstar, smul_mul_assoc, mul_smul_comm, smul_smul, hcoeff, star_mul, hΦ.star_eq,
      mul_assoc, ← mul_assoc Φ Φ, hvac, one_mul]
  change (1 / (1 + 1) : ℝ) *
      (ω (star ((2 * Complex.I) • (Φ * higgsOddPart Φ Y)) *
        ((2 * Complex.I) • (Φ * higgsOddPart Φ Y)))).re = _
  rw [hmul, map_smul, smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  change (1 / (1 + 1) : ℝ) * (4 * gnsNormSq ω (higgsOddPart Φ Y)) = _
  ring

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
        gnsNormSq ω (Φ ^ 2 - (1 : B.Alg)) = 0 := by
  constructor
  · intro heq
    have h1' := ymAction_nonneg ω X Y
    have h2 := ymAction_nonneg ω Φ X
    have h3 := ymAction_nonneg ω Φ Y
    have h4 := spectralAction_nonneg ω Φ
    rw [ymHiggsAction] at heq
    exact ⟨by linarith, by linarith, by linarith,
      by rw [sq]; change spectralAction ω Φ = 0; linarith⟩
  · rintro ⟨hz1, hz2, hz3, hpur⟩
    rw [ymHiggsAction, hz1, hz2, hz3]
    change 0 + 0 + 0 + gnsNormSq ω (Φ * Φ - 1) = 0; rw [← sq Φ, hpur]; ring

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

/-- Any `ω`-preserving unital `*-endomorphism` `Φ` (including the non-surjective scale shift
`scaleShift`) preserves `unifiedAction ω`, `spectralAction ω`, `spectralMatterAction ω`, and
`ymHiggsAction ω`. -/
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
      gnsNormSq ω (D * D) - 2 * (ω (D * D * (D₀ * D₀))).re + gnsNormSq ω (D₀ * D₀) := by
  have hD2 : IsSelfAdjoint (D * D) := by
    change star (D * D) = D * D; rw [star_mul, hD.star_eq]
  have h02 : IsSelfAdjoint (D₀ * D₀) := by
    change star (D₀ * D₀) = D₀ * D₀; rw [star_mul, hD₀.star_eq]
  have hsub_sa : IsSelfAdjoint (D * D - D₀ * D₀) := by
    change star (D * D - D₀ * D₀) = D * D - D₀ * D₀
    rw [star_sub, hD2.star_eq, h02.star_eq]
  have hcross : (ω (D₀ * D₀ * (D * D))).re = (ω (D * D * (D₀ * D₀))).re := by
    have hst : star (D * D * (D₀ * D₀)) = D₀ * D₀ * (D * D) := by
      rw [star_mul, hD2.star_eq, h02.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  have hsq : star (D * D - D₀ * D₀) * (D * D - D₀ * D₀) =
      star (D * D) * (D * D) - D * D * (D₀ * D₀) - D₀ * D₀ * (D * D) +
        star (D₀ * D₀) * (D₀ * D₀) := by
    rw [hsub_sa.star_eq, hD2.star_eq, h02.star_eq]
    simp only [sub_mul, mul_sub]
    abel
  change (ω (star (D * D - D₀ * D₀) * (D * D - D₀ * D₀))).re = _
  rw [hsq, map_add, map_sub, map_sub, Complex.add_re, Complex.sub_re, Complex.sub_re, hcross]
  change gnsNormSq ω (D * D) - (ω (D * D * (D₀ * D₀))).re - (ω (D * D * (D₀ * D₀))).re +
    gnsNormSq ω (D₀ * D₀) = _
  ring

/-- Every solution of the relative spectral–matter equation
`(-(1 + 1 + 1 + 1 : ℂ)) • (D₀ * D₀ * D) + (1 + 1 + 1 + 1 : ℂ) • (D * D * D) + J = 0` obeys the
virial identity and on-shell action reduction. -/
theorem relSpectralMatter_virial_and_onShell (ω : B.Alg →ₚ[ℂ] ℂ) {J D D₀ : B.Alg}
    (hD : IsSelfAdjoint D) (hD₀ : IsSelfAdjoint D₀)
    (hsol : (-(1 + 1 + 1 + 1 : ℂ)) • (D₀ * D₀ * D) +
      (1 + 1 + 1 + 1 : ℂ) • (D * D * D) + J = 0) :
    (-4) * (ω (D * D * (D₀ * D₀))).re + 4 * gnsNormSq ω (D * D) + (expectation ω J D).re = 0 ∧
    relSpectralMatterAction ω J D D₀ =
      gnsNormSq ω (D₀ * D₀) + 2 * (ω (D * D * (D₀ * D₀))).re - 3 * gnsNormSq ω (D * D) := by
  have h4 : (1 + 1 + 1 + 1 : ℂ) = 4 := by norm_num
  rw [h4] at hsol
  have hD2 : IsSelfAdjoint (D * D) := by
    change star (D * D) = D * D; rw [star_mul, hD.star_eq]
  have h02 : IsSelfAdjoint (D₀ * D₀) := by
    change star (D₀ * D₀) = D₀ * D₀; rw [star_mul, hD₀.star_eq]
  have hcross : (ω (D₀ * D₀ * (D * D))).re = (ω (D * D * (D₀ * D₀))).re := by
    have hst : star (D * D * (D₀ * D₀)) = D₀ * D₀ * (D * D) := by
      rw [star_mul, hD2.star_eq, h02.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  have hmul : ((-4 : ℂ) • (D₀ * D₀ * D) + (4 : ℂ) • (D * D * D) + J) * D = 0 := by
    rw [hsol, zero_mul]
  have hω0 := congrArg (fun x : B.Alg ↦ (ω x).re) hmul
  rw [map_zero, Complex.zero_re, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
    map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    Complex.add_re, Complex.add_re] at hω0
  have h1 : ((-4 : ℂ) * ω (D₀ * D₀ * D * D)).re = (-4) * (ω (D * D * (D₀ * D₀))).re := by
    rw [mul_assoc (D₀ * D₀) D D, show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcross]
  have h2 : ((4 : ℂ) * ω (D * D * D * D)).re = 4 * gnsNormSq ω (D * D) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hp : (ω (D * D * D * D)).re = gnsNormSq ω (D * D) := by
      unfold gnsNormSq; rw [hD2.star_eq, mul_assoc (D * D) D D]
    rw [hp]
  rw [h1, h2] at hω0
  refine ⟨hω0, ?_⟩
  rw [relSpectralMatterAction, relSpectralAction_eq_gnsNormSq_sub ω hD hD₀]
  change _ + (ω (J * D)).re = _
  linarith

/-- Under any `ω`-preserving `*-automorphism` `Ψ` with `Ψ D = -D` and `Ψ (D₀ * D₀) = D₀ * D₀`, any
solution `J` of `(-(1 + 1 + 1 + 1 : ℂ)) • (D₀ * D₀ * D) + (1 + 1 + 1 + 1 : ℂ) • (D * D * D) + J = 0`
is forced to be `Ψ`-odd (`Ψ J = -J`) and neutral (`ω J = 0`). -/
theorem relSpectralMatter_parity_selection {ω : B.Alg →ₚ[ℂ] ℂ} {Ψ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    {J D D₀ : B.Alg} (hinv : ∀ x : B.Alg, ω (Ψ x) = ω x)
    (hD : Ψ D = -D) (hD₀ : Ψ (D₀ * D₀) = D₀ * D₀)
    (hsol : (-(1 + 1 + 1 + 1 : ℂ)) • (D₀ * D₀ * D) +
      (1 + 1 + 1 + 1 : ℂ) • (D * D * D) + J = 0) :
    Ψ J = -J ∧ ω J = 0 := by
  have h4 : (1 + 1 + 1 + 1 : ℂ) = 4 := by norm_num
  rw [h4] at hsol
  have hJ : J = (4 : ℂ) • (D₀ * D₀ * D) - (4 : ℂ) • (D * D * D) := by
    have h := eq_neg_of_add_eq_zero_right hsol
    rw [h, neg_add, neg_smul, neg_neg, sub_eq_add_neg]
  have hodd : Ψ J = -J := by
    rw [hJ, map_sub, map_smul, map_smul, map_mul, hD₀, map_mul, map_mul, hD]
    simp only [mul_neg, neg_mul, neg_neg, smul_neg, neg_sub]
    abel
  refine ⟨hodd, ?_⟩
  have h1 := hinv J
  rw [hodd, map_neg] at h1
  have h2 : (2 : ℂ) * ω J = 0 := by
    calc (2 : ℂ) * ω J = -ω J + ω J := by rw [h1]; ring
      _ = 0 := neg_add_cancel (ω J)
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- For any self-adjoint `X, Y, Z, D₀` with `D₀` commuting with `Z` and `X * Y = (-i) • (D₀ * Z)`
with `Z * Z = D₀ * D₀`, the ratio `ymAction ω X Y = 2 * gnsNormSq ω (D₀ * D₀)` is forced regardless
of the scale `D₀`. -/
theorem ymAction_eq_two_mul_gnsNormSq_of_scaled_pauli (ω : B.Alg →ₚ[ℂ] ℂ) {X Y Z D₀ : B.Alg}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z) (hD₀ : IsSelfAdjoint D₀)
    (hcomm : Commute D₀ Z) (hZsq : Z * Z = D₀ * D₀)
    (hXY : X * Y = (-Complex.I) • (D₀ * Z)) :
    fieldStrength X Y = (2 : ℂ) • (D₀ * Z) ∧ ymAction ω X Y = 2 * gnsNormSq ω (D₀ * D₀) := by
  have hDZ_sa : IsSelfAdjoint (D₀ * Z) := by
    change star (D₀ * Z) = D₀ * Z; rw [star_mul, hD₀.star_eq, hZ.star_eq, hcomm.eq]
  have hF : fieldStrength X Y = (2 : ℂ) • (D₀ * Z) := fieldStrength_pauli hX hY hDZ_sa hXY
  refine ⟨hF, ?_⟩
  rw [ymAction, hF]
  have h2s : star (2 : ℂ) = (2 : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
  have hDZsq : (D₀ * Z) * (D₀ * Z) = star (D₀ * D₀) * (D₀ * D₀) := by
    have h02 : star (D₀ * D₀) = D₀ * D₀ := by rw [star_mul, hD₀.star_eq]
    rw [h02]
    calc (D₀ * Z) * (D₀ * Z) = D₀ * (Z * D₀) * Z := by simp only [mul_assoc]
      _ = D₀ * (D₀ * Z) * Z := by rw [hcomm.eq]
      _ = (D₀ * D₀) * (Z * Z) := by simp only [mul_assoc]
      _ = (D₀ * D₀) * (D₀ * D₀) := by rw [hZsq]
  unfold gnsNormSq
  rw [star_smul, h2s, hDZ_sa.star_eq, smul_mul_smul_comm, hDZsq, map_smul, smul_eq_mul,
    show (2 : ℂ) * 2 = ((4 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- For faithful `ω`, normal centralizer `L`, and centralizer self-adjoint `H`, the dissipative GNS
seminorm decay rate `(ω (X * lindbladGen H L X)).re` vanishes if and only if `L` commutes with
`X`. -/
theorem re_posMap_mul_lindbladGen_eq_zero_iff_commute {ω : B.Alg →ₚ[ℂ] ℂ} {H L X : B.Alg}
    (hfaith : IsFaithful ω) (hH_cent : H ∈ stateCentralizer ω) (hL_cent : L ∈ stateCentralizer ω)
    (hLn : L * star L = star L * L) (hH : IsSelfAdjoint H) (hX : IsSelfAdjoint X) :
    (ω (X * lindbladGen H L X)).re = 0 ↔ Commute L X := by
  have hdecay := two_mul_re_posMap_mul_lindbladGen hH_cent hL_cent hLn hH hX
  constructor
  · intro h0
    have hpur0 : gnsNormSq ω (L * X - X * L) = 0 := by linarith
    have hpos : (0 : B.Alg) ≤ star (L * X - X * L) * (L * X - X * L) :=
      star_mul_self_nonneg (L * X - X * L)
    have him0 : (ω (star (L * X - X * L) * (L * X - X * L))).im = 0 :=
      (Complex.nonneg_iff.mp (ω.map_nonneg hpos)).2.symm
    exact sub_eq_zero.mp (hfaith (L * X - X * L) (Complex.ext hpur0 him0))
  · intro hcomm
    have hpur0 : gnsNormSq ω (L * X - X * L) = 0 := by
      rw [sub_eq_zero.mpr hcomm.eq]; simp [gnsNormSq]
    linarith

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

/-- Non-Hermitian GKSL evolution `dissipativeEvol` is covariant under the binary scale shift
`scaleShift s₁ s₂`. -/
theorem dissipativeEvol_scaleShift {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (H L : B.Alg) :
    scaleShift s₁ s₂ (dissipativeEvol H L) =
      dissipativeEvol (scaleShift s₁ s₂ H) (scaleShift s₁ s₂ L) := by
  let α : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := scaleShift s₁ s₂
      map_one' := scaleShift_one hsum
      map_mul' := scaleShift_mul h1 h2 hsum
      map_zero' := scaleShift_zero s₁ s₂
      map_add' := scaleShift_add s₁ s₂
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, scaleShift, mul_smul_comm, smul_mul_assoc,
          mul_one, ← smul_add, hsum]
      map_star' := scaleShift_star s₁ s₂ }
  exact dissipativeEvol_starAlgHom α H L

/-- Completeness `C * (1 + Φ) + C * (1 - Φ) = 1` of the chiral Higgs projectors uniquely forces
`C = ((1 + 1 : ℂ)⁻¹) • 1`. -/
theorem higgsPosProj_coeff_unique {C Φ : B.Alg}
    (hsum : C * (1 + Φ) + C * (1 - Φ) = 1) :
    C = ((1 + 1 : ℂ)⁻¹) • (1 : B.Alg) := by
  have h2 : (2 : ℂ) • C = 1 := by
    rw [two_smul]
    calc C + C = C * (1 + Φ) + C * (1 - Φ) := by simp only [mul_add, mul_sub, mul_one]; abel
      _ = 1 := hsum
  calc C = ((1 + 1 : ℂ)⁻¹) • ((2 : ℂ) • C) := by rw [smul_smul]; norm_num
    _ = ((1 + 1 : ℂ)⁻¹) • (1 : B.Alg) := by rw [h2]

/-- The Clifford rotation law `adOp (C * (E₁ * E₂)) E₁ = (-Complex.I) • E₂` for anticommuting
involutions `E₁, E₂` and `Commute C E₁` uniquely forces `C = ((1 + 1 : ℂ)⁻¹ * Complex.I) • 1`. -/
theorem spinBivector_coeff_unique {C E₁ E₂ : B.Alg}
    (hE₁ : E₁ * E₁ = 1) (hE₂ : E₂ * E₂ = 1) (hanti : E₁ * E₂ + E₂ * E₁ = 0)
    (hcomm : Commute C E₁) (hrot : adOp (C * (E₁ * E₂)) E₁ = (-Complex.I) • E₂) :
    C = ((1 + 1 : ℂ)⁻¹ * Complex.I) • (1 : B.Alg) := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  have had : adOp (C * (E₁ * E₂)) E₁ = (-2 : ℂ) • (C * E₂) := by
    rw [adOp_apply]
    have ht1 : C * (E₁ * E₂) * E₁ = -(C * E₂) := by
      calc C * (E₁ * E₂) * E₁ = C * (E₁ * (E₂ * E₁)) := by simp only [mul_assoc]
        _ = C * (E₁ * (-(E₁ * E₂))) := by rw [h21]
        _ = -(C * ((E₁ * E₁) * E₂)) := by simp only [mul_neg, mul_assoc]
        _ = -(C * E₂) := by rw [hE₁, one_mul]
    have ht2 : E₁ * (C * (E₁ * E₂)) = C * E₂ := by
      calc E₁ * (C * (E₁ * E₂)) = (E₁ * C) * (E₁ * E₂) := by simp only [mul_assoc]
        _ = (C * E₁) * (E₁ * E₂) := by rw [hcomm.eq]
        _ = C * ((E₁ * E₁) * E₂) := by simp only [mul_assoc]
        _ = C * E₂ := by rw [hE₁, one_mul]
    rw [ht1, ht2, neg_smul, two_smul]; abel
  rw [had] at hrot
  have hm := congrArg (· * E₂) hrot
  rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, hE₂, mul_one] at hm
  have h2 : (-2 : ℂ) • C = (-Complex.I) • (1 : B.Alg) := hm
  calc C = ((-2 : ℂ)⁻¹) • ((-2 : ℂ) • C) := by rw [smul_smul]; norm_num
    _ = ((-2 : ℂ)⁻¹) • ((-Complex.I) • (1 : B.Alg)) := by rw [h2]
    _ = ((1 + 1 : ℂ)⁻¹ * Complex.I) • (1 : B.Alg) := by
        rw [smul_smul]; congr 1; ring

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
    (D D₀ : B.Alg) :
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
    (D D₀ : B.Alg) :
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
state `ω : B.Alg →ₚ[ℂ] ℂ`, without selecting a preferred splitting or state. -/
theorem exists_unified_nontriviality :
    (∃ x y : B.Alg, ¬ Commute x y) ∧
    (∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 → ¬ ∀ x y : B.Alg, ω (x * y) = ω (y * x)) ∧
    ∃ X Y P₁ P₂ : B.Alg,
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsProjection P₁ ∧ IsProjection P₂ ∧ P₁ + P₂ = 1 ∧
      ymCurrent X Y = (4 : ℂ) • Y ∧
      ∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 →
        ymAction ω X Y = 2 ∧
        (1 : ENNReal) ≤ spectralDist ω X ((2 : ℂ) • P₁) ((2 : ℂ) • P₂) ∧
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
  have hJ : ymCurrent X Y = (4 : ℂ) • Y := higgs_broken_mode_ymCurrent hXsq hXYanti
  refine ⟨B.exists_not_commute,
    fun ω h1 htr ↦ B.not_exists_tracial_linearMap ⟨posMapCLM ω, h1, htr⟩,
    X, Y, P₁, P₂, hX, hY, hP₁, hP₂, hadd, hJ, fun ω h1 ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ymAction_eq_two_of_fieldStrength_eq_two_smul h1 hZ hZsq
      (by rw [fieldStrength_pauli hX hY hZ hXY, two_smul])
  · exact one_le_spectralDist_of_involution_diff h1 hZsq hdiff
      (by rw [lipNorm_pauli_eq_two hX hY hZ hYsq hZX]; norm_num)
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
      ‖expectation ω ρ (fieldStrength X Y)‖ ^ 2 = 4 ∧
      4 ≤ 4 * stateVariance (densityPosMap ω ρ hρ_cent hρ_nn) X *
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
  have hJ_cur : ymCurrent X Y = (4 : ℂ) • Y := higgs_broken_mode_ymCurrent hXsq hXYanti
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
  have hJ_ne : J ≠ 0 := by
    intro h0
    exact hY_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hsol : ymCurrent X Y + J = 0 := by
    rw [hJ_cur]; dsimp only [J]; rw [← add_smul]; norm_num
  have hωJ : ω J = 0 := gauss_law_closed_universe hX_cent hsol
  have hward : expectation ω J (fieldStrength X Y) = 0 :=
    expectation_fieldStrength_eq_zero_of_sourced_ym hX_cent hY_cent hsol
  have hstat : ∀ δa : B.Alg, IsSelfAdjoint δa → (ω ((ymCurrent X Y + J) * δa)).re = 0 :=
    fun δa _ ↦ by rw [hsol, zero_mul, map_zero, Complex.zero_re]
  have hnomon : ∀ Y' : B.Alg, ymCurrent X Y' + (1 : ℂ) • ρ ≠ 0 := fun Y' ↦ by
    simpa using no_monopole_density_source hX_cent hρ_ds Y'
  have hF : fieldStrength X Y = (2 : ℂ) • Z := fieldStrength_pauli hX_sa hY_sa hZ_sa hXY
  have hexpF : expectation ω ρ (fieldStrength X Y) = 2 := by
    change ω (ρ * fieldStrength X Y) = 2
    rw [hρ_eq, hF, mul_smul_comm, add_mul, one_mul, hZsq, map_smul, map_add, hωZ, hω1, zero_add,
      smul_eq_mul, mul_one]
  have hnormF : ‖expectation ω ρ (fieldStrength X Y)‖ ^ 2 = 4 := by
    rw [hexpF, Complex.norm_ofNat]
    norm_num
  have hunc : 4 ≤ 4 * stateVariance (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1) X *
      stateVariance (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1) Y := by
    have h := uncertainty_lower_bound_by_fieldStrength hρ_ds.1 hρ_ds.2.1 hX_sa hY_sa
    rwa [hnormF] at h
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
(`D ^ 2 = 1`) minimizing `spectralAction ω D = 0`, an anticommuting Goldstone mode `δG` with purely
quartic fluctuation `t ^ 4`, a commuting radial Higgs mode `δH` with quadratic mass `4`, and an
excited `Ψ`-odd Dirac operator `D'` with nonzero `Ψ`-odd zero-mean matter source `ρ_src` solving
the coupled spectral–matter equation with `spectralMatterAction ω ρ_src D' = -39`. -/
theorem exists_spectral_action_higgs_and_goldstone_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (Ψ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (D D' δG δH ρ_src : B.Alg),
      ω 1 = 1 ∧ (∀ x : B.Alg, ω (Ψ x) = ω x) ∧
      D ∈ stateCentralizer ω ∧ IsSelfAdjoint D ∧ Ψ D = -D ∧ D ^ 2 = (1 : B.Alg) ∧
      IsSelfAdjoint δG ∧ δG ≠ 0 ∧ D * δG + δG * D = 0 ∧
      IsSelfAdjoint δH ∧ δH ≠ 0 ∧ Commute D δH ∧
      spectralAction ω D = 0 ∧
      spectralAction ω (D + δG) = 1 ∧
      gnsNormSq ω (D * δH + δH * D) = 4 ∧
      D' ∈ stateCentralizer ω ∧ IsSelfAdjoint D' ∧ Ψ D' = -D' ∧
      IsSelfAdjoint ρ_src ∧ ρ_src ≠ 0 ∧ Ψ ρ_src = -ρ_src ∧ ω ρ_src = 0 ∧
      (-4 : ℂ) • D' + (4 : ℂ) • D' ^ 3 + ρ_src = 0 ∧
      (-4) * gnsNormSq ω D' + 4 * gnsNormSq ω (D' ^ 2) + (expectation ω ρ_src D').re = 0 ∧
      spectralMatterAction ω ρ_src D' = -39 ∧
      (∀ δD : B.Alg, IsSelfAdjoint δD →
        (ω (((-4 : ℂ) • D' + (4 : ℂ) • D' ^ 3 + ρ_src) * δD)).re = 0) := by
  rcases B.exists_pauli_triple with
    ⟨ω, flipAut, _, X, _, Z, hω1, hωflip, _, _, _, hZ_cent, hX_sa, _, hZ_sa,
      hXsq, _, hZsq, _, _, _, hZXanti, _, _, hflipZ, _, _, _, _, _, hωZ⟩
  have hZsq_pow : Z ^ 2 = (1 : B.Alg) := by rw [sq, hZsq]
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
  have hhiggs_mass : gnsNormSq ω (Z * Z + Z * Z) = 4 := by
    rw [hZsq]; unfold gnsNormSq
    rw [star_add, star_one, add_mul, mul_add, one_mul, map_add, map_add, hω1]
    norm_num
  let D' : B.Alg := (2 : ℂ) • Z
  have hD'_cent : D' ∈ stateCentralizer ω := SMulMemClass.smul_mem _ hZ_cent
  have h2s : star (2 : ℂ) = (2 : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
  have hD'_sa : IsSelfAdjoint D' := by
    change star ((2 : ℂ) • Z) = (2 : ℂ) • Z; rw [star_smul, h2s, hZ_sa.star_eq]
  have hflipD' : flipAut D' = -D' := by dsimp only [D']; rw [map_smul, hflipZ, smul_neg]
  have hD'2 : D' ^ 2 = (4 : ℂ) • (1 : B.Alg) := by
    dsimp only [D']
    rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, hZsq, show (2 : ℂ) * 2 = 4 by norm_num]
  have hD'3 : D' ^ 3 = (8 : ℂ) • Z := by
    rw [pow_succ, hD'2]; dsimp only [D']
    rw [smul_mul_assoc, one_mul, smul_smul, show (4 : ℂ) * 2 = 8 by norm_num]
  have hpur_D' : gnsNormSq ω D' = 4 := by
    unfold gnsNormSq
    rw [hD'_sa.star_eq, ← sq, hD'2, map_smul, hω1, smul_eq_mul, mul_one, Complex.re_ofNat]
  have hpur_D'2 : gnsNormSq ω (D' ^ 2) = 16 := by
    unfold gnsNormSq
    have h4s : star (4 : ℂ) = (4 : ℂ) := by
      rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
    rw [hD'2, star_smul, h4s, star_one, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one,
      map_smul, hω1, smul_eq_mul, mul_one, show (4 : ℂ) * 4 = 16 by norm_num, Complex.re_ofNat]
  let ρ_src : B.Alg := (-24 : ℂ) • Z
  have h24s : star (24 : ℂ) = (24 : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
  have hρ_sa : IsSelfAdjoint ρ_src := by
    change star ((-24 : ℂ) • Z) = (-24 : ℂ) • Z; rw [star_smul, star_neg, h24s, hZ_sa.star_eq]
  have hρ_ne : ρ_src ≠ 0 := fun h0 ↦ hZ_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hsol : (-4 : ℂ) • D' + (4 : ℂ) • D' ^ 3 + ρ_src = 0 := by
    rw [hD'3]; dsimp only [D', ρ_src]
    rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
    have hc : (-4 : ℂ) * 2 + 4 * 8 + (-24 : ℂ) = 0 := by norm_num
    rw [hc, zero_smul]
  have hpar1 : flipAut ρ_src = -ρ_src := by dsimp only [ρ_src]; rw [map_smul, hflipZ, smul_neg]
  have hpar2 : ω ρ_src = 0 := by dsimp only [ρ_src]; rw [map_smul, hωZ, smul_zero]
  have hexp_src : (expectation ω ρ_src D').re = -48 := by
    change (ω (ρ_src * D')).re = -48
    dsimp only [ρ_src, D']
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hZsq, map_smul, hω1, smul_eq_mul, mul_one]
    norm_num
  have hvir : (-4) * gnsNormSq ω D' + 4 * gnsNormSq ω (D' ^ 2) +
      (expectation ω ρ_src D').re = 0 := by
    rw [hpur_D', hpur_D'2, hexp_src]; norm_num
  have honshell : spectralMatterAction ω ρ_src D' = -39 := by
    rw [spectralMatterAction, spectralAction_eq_gnsNormSq_sub hω1 hD'_sa,
      hpur_D', hpur_D'2, hexp_src]
    norm_num
  have hstat : ∀ δD : B.Alg, IsSelfAdjoint δD →
      (ω (((-4 : ℂ) • D' + (4 : ℂ) • D' ^ 3 + ρ_src) * δD)).re = 0 :=
    fun δD _ ↦ by rw [hsol, zero_mul, map_zero, Complex.zero_re]
  exact ⟨ω, flipAut, Z, D', X, Z, ρ_src, hω1, hωflip, hZ_cent, hZ_sa, hflipZ, hZsq_pow,
    hX_sa, hX_ne, hZXanti, hZ_sa, hZ_ne, Commute.refl Z, hmin, hgold, hhiggs_mass,
    hD'_cent, hD'_sa, hflipD', hρ_sa, hρ_ne, hpar1, hpar2, hsol, hvir, honshell, hstat⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a centralizer Higgs vacuum `Φ`
(`Φ ^ 2 = 1`) with chiral projections `P₁ = higgsPosProj Φ` and `P₂ = higgsNegProj Φ`, and
non-commuting gauge fields `X, Y` witnessing unbroken/broken splitting via `binaryPinch`, Proca mass
generation `ymAction ω Φ (X + Φ) = 2`, a stationary BPS vacuum `(P₁, P₂, Φ)` achieving
`ymHiggsAction ω P₁ P₂ Φ = 0`, and a excited broken configuration with `ymHiggsAction ω X Y Φ = 6`
invariant under centralizer unitary conjugation. -/
theorem exists_ym_higgs_bps_and_proca_mass_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Φ U : B.Alg),
      ω 1 = 1 ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Φ ∧ Φ ∈ stateCentralizer ω ∧
      Φ ^ 2 = (1 : B.Alg) ∧
      U ∈ stateCentralizer ω ∧ star U * U = 1 ∧ U ≠ 1 ∧
      IsProjection (higgsPosProj Φ) ∧
      higgsPosProj Φ + higgsNegProj Φ = 1 ∧
      higgsPosProj Φ * higgsNegProj Φ = 0 ∧
      higgsEvenPart Φ (X + Φ) = binaryPinch (higgsPosProj Φ) (X + Φ) ∧
      higgsEvenPart Φ (X + Φ) = Φ ∧
      higgsOddPart Φ (X + Φ) = X ∧
      ymAction ω Φ (X + Φ) = 2 ∧
      ymHiggsAction ω (higgsPosProj Φ) (higgsNegProj Φ) Φ = 0 ∧
      (∀ δa : B.Alg, IsSelfAdjoint δa →
        (ω ((ymCurrent (higgsPosProj Φ) (higgsNegProj Φ) +
          ymCurrent Φ (higgsNegProj Φ)) * δa)).re = 0) ∧
      ymHiggsAction ω X Y Φ = 6 ∧
      ymHiggsAction ω (U * X * star U) (U * Y * star U) (U * Φ * star U) =
        ymHiggsAction ω X Y Φ := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, _, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, _, hZXanti, _, _, _, _, _, _, _, hωY, _⟩
  have hZsq_pow : Z ^ 2 = (1 : B.Alg) := by rw [sq, hZsq]
  have hU1 : star Y * Y = 1 := by rw [hY_sa.star_eq, hYsq]
  have hU_ne : Y ≠ 1 := by
    intro h1
    have h := congrArg ω h1
    rw [hωY, hω1] at h
    exact zero_ne_one h
  have hP₁ : IsProjection (higgsPosProj Z) :=
    isProjection_higgsPosProj hZ_sa hZsq
  have hP₂_sa : IsSelfAdjoint (higgsNegProj Z) := by
    change star (((1 + 1 : ℂ)⁻¹) • (1 - Z)) = ((1 + 1 : ℂ)⁻¹) • (1 - Z)
    have h2s : star ((1 + 1 : ℂ)⁻¹) = (1 + 1 : ℂ)⁻¹ := by rw [star_inv₀, star_add, star_one]
    rw [star_smul, h2s, star_sub, star_one, hZ_sa.star_eq]
  have hP₁_P₂ : higgsPosProj Z * higgsNegProj Z = 0 :=
    higgsPosProj_mul_negProj hZsq
  have hP₂_P₁ : higgsNegProj Z * higgsPosProj Z = 0 := by
    have h := congrArg star hP₁_P₂
    simpa [star_mul, hP₁.2.star_eq, hP₂_sa.star_eq] using h
  have hcomm_P : Commute (higgsPosProj Z) (higgsNegProj Z) := by
    change higgsPosProj Z * higgsNegProj Z = higgsNegProj Z * higgsPosProj Z
    rw [hP₁_P₂, hP₂_P₁]
  have hcomm_ZP₁ : Commute Z (higgsPosProj Z) := by
    change Z * (((1 + 1 : ℂ)⁻¹) • (1 + Z)) = (((1 + 1 : ℂ)⁻¹) • (1 + Z)) * Z
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
  have hcomm_ZP₂ : Commute Z (higgsNegProj Z) := by
    change Z * (((1 + 1 : ℂ)⁻¹) • (1 - Z)) = (((1 + 1 : ℂ)⁻¹) • (1 - Z)) * Z
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul]
  have hZXZ : Z * X * Z = -X := by
    have hXZ : X * Z = -(Z * X) := by
      calc
        X * Z = (Z * X + X * Z) - Z * X := by abel
        _ = -(Z * X) := by rw [hZXanti, zero_sub]
    calc
      Z * X * Z = Z * (X * Z) := by rw [mul_assoc]
      _ = Z * (-(Z * X)) := by rw [hXZ]
      _ = -((Z * Z) * X) := by rw [mul_neg, mul_assoc]
      _ = -X := by rw [hZsq, one_mul]
  have hZZZ : Z * Z * Z = Z := by rw [hZsq, one_mul]
  have heven : higgsEvenPart Z (X + Z) = Z := by
    simp only [higgsEvenPart, mul_add, add_mul, hZXZ, hZZZ]
    have hsum : X + Z + (-X + Z) = (2 : ℂ) • Z := by rw [two_smul]; abel
    rw [hsum, smul_smul]; norm_num
  have hodd : higgsOddPart Z (X + Z) = X := by
    simp only [higgsOddPart, mul_add, add_mul, hZXZ, hZZZ]
    have hsub : X + Z - (-X + Z) = (2 : ℂ) • X := by rw [two_smul]; abel
    rw [hsub, smul_smul]; norm_num
  have hpur_X : gnsNormSq ω X = 1 := by
    unfold gnsNormSq
    rw [hX_sa.star_eq, hXsq, hω1, Complex.one_re]
  have hproca : ymAction ω Z (X + Z) = 2 := by
    rw [ymAction_eq_broken_mass ω hZ_sa hZsq (X + Z), hodd, hpur_X]
    norm_num
  have hbps : ymHiggsAction ω (higgsPosProj Z) (higgsNegProj Z) Z = 0 :=
    ymHiggsAction_eq_zero_of_flat_unbroken ω hcomm_P hcomm_ZP₁ hcomm_ZP₂ hZsq
  have hbps_stat : ∀ δa : B.Alg, IsSelfAdjoint δa →
      (ω ((ymCurrent (higgsPosProj Z) (higgsNegProj Z) +
        ymCurrent Z (higgsNegProj Z)) * δa)).re = 0 := by
    have hJ1 : ymCurrent (higgsPosProj Z) (higgsNegProj Z) = 0 := by
      simp [ymCurrent, (fieldStrength_eq_zero_iff _ _).mpr hcomm_P]
    have hJ2 : ymCurrent Z (higgsNegProj Z) = 0 := by
      simp [ymCurrent, (fieldStrength_eq_zero_iff _ _).mpr hcomm_ZP₂]
    intro δa _
    rw [hJ1, hJ2, add_zero, zero_mul, map_zero, Complex.zero_re]
  have hact_XY : ymAction ω X Y = 2 :=
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hZ_sa hZsq
      (by rw [fieldStrength_pauli hX_sa hY_sa hZ_sa hXY, two_smul])
  have hact_ZX : ymAction ω Z X = 2 :=
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hY_sa hYsq
      (by rw [fieldStrength_pauli hZ_sa hX_sa hY_sa hZX, two_smul])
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
  have hact_ZY : ymAction ω Z Y = 2 := by
    rw [ymAction_symm]
    exact ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hX_sa hXsq
      (by rw [fieldStrength_pauli hY_sa hZ_sa hX_sa hYZ, two_smul])
  have hspec_Z : spectralAction ω Z = 0 := spectralAction_eq_zero_of_sq_eq_one ω hZsq
  have hexc : ymHiggsAction ω X Y Z = 6 := by
    rw [ymHiggsAction, hact_XY, hact_ZX, hact_ZY, hspec_Z]; norm_num
  exact ⟨ω, X, Y, Z, Y, hω1, hX_sa, hY_sa, hZ_sa, hZ_cent, hZsq_pow, hY_cent, hU1, hU_ne,
    hP₁, higgsPosProj_add_negProj Z, hP₁_P₂,
    higgsEvenPart_eq_binaryPinch Z (X + Z), heven, hodd, hproca, hbps, hbps_stat, hexc,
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
      D ^ 2 = (1 : B.Alg) ∧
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
  have hZsq_pow : Z ^ 2 = (1 : B.Alg) := by rw [sq, hZsq]
  have hF : fieldStrength X Y = (2 : ℂ) • Z := fieldStrength_pauli hX_sa hY_sa hZ_sa hXY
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
    hX_sa, hY_sa, hZ_sa, hZsq_pow, hflipX, hflipY, hflipZ, hsignX, hsignY, hsignZ,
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
`P₁, P₂` (`P₁ * P₂ = 0`, `P₁ + P₂ = 1`) with equal holographic weight `(ω P₁).re = 1 / 2` and
uniform horizon states `ρ₁, ρ₂` saturating `(ω P).re * gnsNormSq ω ρ = 1`, together with localized
non-abelian gauge fields `(H₁, X₁)` in `P₁` and `(H₂, X₂)` in `P₂` that decouple across `P₁, P₂`. -/
theorem exists_multiscale_holographic_gauge_net :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P₁ P₂ : B.Alg) (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂)
      (ρ₁ ρ₂ H₁ X₁ H₂ X₂ : B.Alg),
      ω 1 = 1 ∧
      P₁ ∈ stateCentralizer ω ∧ P₂ ∈ stateCentralizer ω ∧
      P₁ * P₂ = 0 ∧ P₁ + P₂ = 1 ∧
      (ω P₁).re = (2 : ℝ)⁻¹ ∧ (ω P₂).re = (2 : ℝ)⁻¹ ∧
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
  rcases B.exists_symmetric_splitting_witness with
    ⟨_, s₁, s₂, _, _, _, _, _, _, _, _, _, _, _, _, hs1, hs2, hs12, hs21, hsum, _⟩
  rcases exists_pair_state hs1 hs2 with ⟨ω, hω1, hω2⟩
  rcases pair_kms hs1 hs2 hsum hω2 with ⟨hc11, hc22, _, _, hL1, hL2, hR1, hR2⟩
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  have hP₁ : IsProjection P₁ :=
    ⟨by dsimp only [P₁]; rw [mul_assoc, ← mul_assoc (star s₁) s₁, hs1, one_mul],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hP₂ : IsProjection P₂ :=
    ⟨by dsimp only [P₂]; rw [mul_assoc, ← mul_assoc (star s₂) s₂, hs2, one_mul],
     by change star (s₂ * star s₂) = s₂ * star s₂; rw [star_mul, star_star]⟩
  have hP₁_cent : P₁ ∈ stateCentralizer ω := fun x ↦ by
    dsimp only [P₁]; symm
    calc ω (x * (s₁ * star s₁))
        = ω ((x * s₁) * star s₁) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω (star s₁ * (x * s₁)) := by rw [hR1 (x * s₁)]; ring
      _ = (2 : ℂ)⁻¹ * ω ((star s₁ * x) * s₁) := by rw [mul_assoc]
      _ = ω (s₁ * (star s₁ * x)) := (hL1 (star s₁ * x)).symm
      _ = ω (s₁ * star s₁ * x) := by rw [mul_assoc]
  have hP₂_cent : P₂ ∈ stateCentralizer ω := fun x ↦ by
    dsimp only [P₂]; symm
    calc ω (x * (s₂ * star s₂))
        = ω ((x * s₂) * star s₂) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω (star s₂ * (x * s₂)) := by rw [hR2 (x * s₂)]; ring
      _ = (2 : ℂ)⁻¹ * ω ((star s₂ * x) * s₂) := by rw [mul_assoc]
      _ = ω (s₂ * (star s₂ * x)) := (hL2 (star s₂ * x)).symm
      _ = ω (s₂ * star s₂ * x) := by rw [mul_assoc]
  have hP₁₂ : P₁ * P₂ = 0 := by
    dsimp only [P₁, P₂]
    calc (s₁ * star s₁) * (s₂ * star s₂)
        = s₁ * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hs12, mul_zero, zero_mul]
  have hPsum : P₁ + P₂ = 1 := hsum
  have hωP₁ : ω P₁ = (2 : ℂ)⁻¹ := by simpa [P₁, hω1] using hc11 1
  have hωP₂ : ω P₂ = (2 : ℂ)⁻¹ := by simpa [P₂, hω1] using hc22 1
  have hωP₁_re : (ω P₁).re = (2 : ℝ)⁻¹ := by rw [hωP₁]; norm_num
  have hωP₂_re : (ω P₂).re = (2 : ℝ)⁻¹ := by rw [hωP₂]; norm_num
  let ρ₁ : B.Alg := (2 : ℂ) • P₁
  let ρ₂ : B.Alg := (2 : ℂ) • P₂
  have hds₁ : IsDensityState ω ρ₁ := by
    refine ⟨SMulMemClass.smul_mem _ hP₁_cent, ?_, ?_⟩
    · have hnn : (0 : B.Alg) ≤ P₁ := by
        have hsq : star P₁ * P₁ = P₁ := by rw [hP₁.2.star_eq, hP₁.1]
        rw [← hsq]; exact star_mul_self_nonneg P₁
      dsimp only [ρ₁]; rw [two_smul]; exact add_nonneg hnn hnn
    · simp only [ρ₁, map_smul, hωP₁, smul_eq_mul, mul_inv_cancel₀ h2ne]
  have hds₂ : IsDensityState ω ρ₂ := by
    refine ⟨SMulMemClass.smul_mem _ hP₂_cent, ?_, ?_⟩
    · have hnn : (0 : B.Alg) ≤ P₂ := by
        have hsq : star P₂ * P₂ = P₂ := by rw [hP₂.2.star_eq, hP₂.1]
        rw [← hsq]; exact star_mul_self_nonneg P₂
      dsimp only [ρ₂]; rw [two_smul]; exact add_nonneg hnn hnn
    · simp only [ρ₂, map_smul, hωP₂, smul_eq_mul, mul_inv_cancel₀ h2ne]
  have hsupp₁ : P₁ * ρ₁ = ρ₁ := by simp only [ρ₁, mul_smul_comm, hP₁.1]
  have hsupp₂ : P₂ * ρ₂ = ρ₂ := by simp only [ρ₂, mul_smul_comm, hP₂.1]
  have hreq₁ : ((((ω P₁).re⁻¹ : ℝ) : ℂ) • P₁) = ρ₁ := by
    simp only [hωP₁_re, inv_inv, Complex.ofReal_ofNat, ρ₁]
  have hreq₂ : ((((ω P₂).re⁻¹ : ℝ) : ℂ) • P₂) = ρ₂ := by
    simp only [hωP₂_re, inv_inv, Complex.ofReal_ofNat, ρ₂]
  have hhs₁ : hsDistSq ω ρ₁ ((((ω P₁).re⁻¹ : ℝ) : ℂ) • P₁) = 0 := by rw [hreq₁]; simp [hsDistSq]
  have hhs₂ : hsDistSq ω ρ₂ ((((ω P₂).re⁻¹ : ℝ) : ℂ) • P₂) = 0 := by rw [hreq₂]; simp [hsDistSq]
  have hsat₁ : (ω P₁).re * gnsNormSq ω ρ₁ = 1 :=
    (posMap_mul_gnsNormSq_eq_one_iff_hsDistSq_zero hP₁ (by rw [hωP₁_re]; norm_num)
      hds₁.isSelfAdjoint hds₁.2.2 hsupp₁).mpr hhs₁
  have hsat₂ : (ω P₂).re * gnsNormSq ω ρ₂ = 1 :=
    (posMap_mul_gnsNormSq_eq_one_iff_hsDistSq_zero hP₂ (by rw [hωP₂_re]; norm_num)
      hds₂.isSelfAdjoint hds₂.2.2 hsupp₂).mpr hhs₂
  have mkCell : ∀ (v : B.Alg) (hv : star v * v = 1),
      let P : B.Alg := v * star v
      ∀ hP : IsProjection P,
      ∃ H X : B.Alg,
        H ∈ localizedSubalgebra P hP ∧ X ∈ localizedSubalgebra P hP ∧
        fieldStrength H X ≠ 0 ∧
        fieldStrength H X ∈ localizedSubalgebra P hP ∧
        ymCurrent H X ∈ localizedSubalgebra P hP := by
    intro v hv P hP
    let w₁ : B.Alg := v * s₁
    let w₂ : B.Alg := v * s₂
    let e : B.Alg := w₁ * star w₂
    let H : B.Alg := symGenOf e
    let X : B.Alg := fluxGenOf e
    have hw1 : star w₁ * w₁ = 1 := by
      calc
        star (v * s₁) * (v * s₁) = star s₁ * (star v * v) * s₁ := by simp only [star_mul, mul_assoc]
        _ = 1 := by rw [hv, mul_one, hs1]
    have hw2 : star w₂ * w₂ = 1 := by
      calc
        star (v * s₂) * (v * s₂) = star s₂ * (star v * v) * s₂ := by simp only [star_mul, mul_assoc]
        _ = 1 := by rw [hv, mul_one, hs2]
    have hw12 : star w₁ * w₂ = 0 := by
      calc
        star (v * s₁) * (v * s₂) = star s₁ * (star v * v) * s₂ := by simp only [star_mul, mul_assoc]
        _ = 0 := by rw [hv, mul_one, hs12]
    have hw21 : star w₂ * w₁ = 0 := by
      calc
        star (v * s₂) * (v * s₁) = star s₂ * (star v * v) * s₁ := by simp only [star_mul, mul_assoc]
        _ = 0 := by rw [hv, mul_one, hs21]
    have hPe : P * e * P = e := by
      have hL : P * w₁ = w₁ := by
        calc
          (v * star v) * (v * s₁) = v * (star v * v) * s₁ := by simp only [mul_assoc]
          _ = v * s₁ := by rw [hv, mul_one]
      have hR : star w₂ * P = star w₂ := by
        calc
          star (v * s₂) * (v * star v) = star s₂ * (star v * v) * star v := by
            simp only [star_mul, mul_assoc]
          _ = star s₂ * star v := by rw [hv, mul_one]
          _ = star (v * s₂) := by rw [star_mul]
      calc
        P * e * P = (P * w₁) * (star w₂ * P) := by simp only [e, mul_assoc]
        _ = e := by rw [hL, hR]
    have hPse : P * star e * P = star e := by
      have hs := congrArg star hPe
      simpa [star_mul, hP.2.star_eq, mul_assoc] using hs
    have hH_loc : H ∈ localizedSubalgebra P hP := by
      have h := corner_mem_localizedSubalgebra hP H
      have hPH : P * H * P = H := by
        change P * (e + star e) * P = e + star e
        rw [mul_add, add_mul, hPe, hPse]
      rwa [hPH] at h
    have hX_loc : X ∈ localizedSubalgebra P hP := by
      have h := corner_mem_localizedSubalgebra hP X
      have hPX : P * X * P = X := by
        change P * (Complex.I • (e - star e)) * P = Complex.I • (e - star e)
        rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hPe, hPse]
      rwa [hPX] at h
    have hF_ne : fieldStrength H X ≠ 0 := by
      intro h0
      have hcomm : H * X = X * H := ((fieldStrength_eq_zero_iff H X).mp h0).eq
      have he1 : e * star e = w₁ * star w₁ := by
        calc
          e * star e = w₁ * (star w₂ * w₂) * star w₁ := by
            simp only [e, star_mul, star_star, mul_assoc]
          _ = w₁ * star w₁ := by rw [hw2, mul_one]
      have he2 : star e * e = w₂ * star w₂ := by
        calc
          star e * e = w₂ * (star w₁ * w₁) * star w₂ := by
            simp only [e, star_mul, star_star, mul_assoc]
          _ = w₂ * star w₂ := by rw [hw1, mul_one]
      have he_sq : e * e = 0 := by
        calc
          e * e = w₁ * (star w₂ * w₁) * star w₂ := by simp only [e, mul_assoc]
          _ = 0 := by rw [hw21, mul_zero, zero_mul]
      have hes_sq : star e * star e = 0 := by
        have hs := congrArg star he_sq
        simpa [star_mul] using hs
      have hsub : H * X - X * H = ((-2 : ℂ) * Complex.I) • (e * star e - star e * e) := by
        change (e + star e) * (Complex.I • (e - star e)) -
          (Complex.I • (e - star e)) * (e + star e) = _
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
        have h1 : (e + star e) * (e - star e) = -(e * star e) + star e * e := by
          simp only [add_mul, mul_sub, he_sq, hes_sq]; abel
        have h2 : (e - star e) * (e + star e) = e * star e - star e * e := by
          simp only [sub_mul, mul_add, he_sq, hes_sq]; abel
        rw [h1, h2]
        have halg : -(e * star e) + star e * e - (e * star e - star e * e) =
            (-2 : ℂ) • (e * star e - star e * e) := by
          rw [neg_smul, two_smul]; abel
        rw [halg, smul_smul, mul_comm Complex.I (-2 : ℂ)]
      rw [hcomm, sub_self] at hsub
      have hzero : e * star e - star e * e = 0 :=
        (smul_eq_zero.mp hsub.symm).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      have hmul := congrArg (fun u : B.Alg ↦ star w₁ * u * w₁) hzero
      rw [he1, he2, mul_sub, sub_mul, mul_zero, zero_mul] at hmul
      have ha : star w₁ * (w₁ * star w₁) * w₁ = 1 := by
        calc
          star w₁ * (w₁ * star w₁) * w₁ = (star w₁ * w₁) * (star w₁ * w₁) := by
            simp only [mul_assoc]
          _ = 1 := by rw [hw1, mul_one]
      have hb : star w₁ * (w₂ * star w₂) * w₁ = 0 := by
        calc
          star w₁ * (w₂ * star w₂) * w₁ = (star w₁ * w₂) * (star w₂ * w₁) := by
            simp only [mul_assoc]
          _ = 0 := by rw [hw12, zero_mul]
      rw [ha, hb, sub_zero] at hmul
      exact one_ne_zero hmul
    exact ⟨H, X, hH_loc, hX_loc, hF_ne,
      fieldStrength_mem_localizedSubalgebra hP hH_loc hX_loc,
      ymCurrent_mem_localizedSubalgebra hP hH_loc hX_loc⟩
  rcases mkCell s₁ hs1 hP₁ with ⟨H₁, X₁, hH₁, hX₁, hF₁, hFloc₁, hJloc₁⟩
  rcases mkCell s₂ hs2 hP₂ with ⟨H₂, X₂, hH₂, hX₂, hF₂, hFloc₂, hJloc₂⟩
  exact ⟨ω, P₁, P₂, hP₁, hP₂, ρ₁, ρ₂, H₁, X₁, H₂, X₂, hω1, hP₁_cent, hP₂_cent, hP₁₂, hPsum,
    hωP₁_re, hωP₂_re, hds₁, hsupp₁, hsat₁, hhs₁, hds₂, hsupp₂, hsat₂, hhs₂,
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
the `spin(3) ≅ su(2)` bivector algebra and chiral grading `chiralGrading E₀ E₁`, a nonzero total
Yang–Mills action of value `12`, and a sourced unimodular gauge generator `J` with `ω J = 0` and
zero linear phase drift `(d/dt)|_{t=0} ω (unitaryEvol J t) = 0`. -/
theorem exists_spin3_and_unimodular_ym_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (E₀ E₁ E₂ J : B.Alg),
      ω 1 = 1 ∧
      IsSelfAdjoint (spinBivector E₀ E₁) ∧
      spinBivector E₀ E₁ * spinBivector E₀ E₁ = ((4 : ℂ)⁻¹) • (1 : B.Alg) ∧
      adOp (spinBivector E₀ E₁) (spinBivector E₁ E₂) =
        Complex.I • spinBivector E₀ E₂ ∧
      IsSelfAdjoint (chiralGrading E₀ E₁) ∧
      chiralGrading E₀ E₁ * chiralGrading E₀ E₁ = 1 ∧
      chiralGrading E₀ E₁ * E₀ + E₀ * chiralGrading E₀ E₁ = 0 ∧
      chiralGrading E₀ E₁ * E₁ + E₁ * chiralGrading E₀ E₁ = 0 ∧
      Commute (chiralGrading E₀ E₁) (spinBivector E₀ E₁) ∧
      ymAction ω E₀ E₁ + ymAction ω E₁ E₀ + ymAction ω E₀ E₂ + ymAction ω E₂ E₀ +
        ymAction ω E₁ E₂ + ymAction ω E₂ E₁ = 12 ∧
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
  have hact_XY : ymAction ω X Y = 2 :=
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hZ_sa hZsq
      (by rw [fieldStrength_pauli hX_sa hY_sa hZ_sa hXY, two_smul])
  have hact_ZX : ymAction ω Z X = 2 :=
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hY_sa hYsq
      (by rw [fieldStrength_pauli hZ_sa hX_sa hY_sa hZX, two_smul])
  have hact_YZ : ymAction ω Y Z = 2 :=
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hX_sa hXsq
      (by rw [fieldStrength_pauli hY_sa hZ_sa hX_sa hYZ, two_smul])
  have hmulti : ymAction ω X Y + ymAction ω Y X + ymAction ω X Z + ymAction ω Z X +
      ymAction ω Y Z + ymAction ω Z Y = 12 := by
    rw [ymAction_symm ω X Y, ymAction_symm ω Z X, ymAction_symm ω Y Z, hact_XY, hact_ZX, hact_YZ]
    norm_num
  have hJ_cur : ymCurrent X Y = (4 : ℂ) • Y := higgs_broken_mode_ymCurrent hXsq hXYanti
  let J : B.Alg := (-4 : ℂ) • Y
  have hsol : ymCurrent X Y + J = 0 := by
    rw [hJ_cur]; dsimp only [J]; rw [← add_smul]; norm_num
  have hωJ : ω J = 0 := gauss_law_closed_universe hX_cent hsol
  refine ⟨ω, X, Y, Z, J, hω1,
    isSelfAdjoint_spinBivector hX_sa hY_sa hXYanti,
    spinBivector_sq hXsq hYsq hXYanti,
    spinBivector_comm_shared hYsq hXYanti hYZanti hXZanti,
    isSelfAdjoint_chiralGrading hX_sa hY_sa hXYanti,
    chiralGrading_sq hXsq hYsq hXYanti,
    chiralGrading_anticommute_left hXYanti,
    chiralGrading_anticommute_right hXYanti,
    commute_chiralGrading_spinBivector X Y,
    hmulti, ?_, hωJ⟩
  simpa using hsol

/-- Every `BoundedSystem` admits a normalized state `ω`, a centralizer gauge-field triple
`(X, Y, Z)`, and nonzero neutral matter currents `(ρ₁, ρ₂, ρ₃)` solving the multi-direction sourced
Yang–Mills equations with component-wise Gauss neutrality and non-abelian covariant current
conservation `adOp X ρ₁ + adOp Y ρ₂ + adOp Z ρ₃ = 0`. -/
theorem exists_multi_ym_covariant_conservation :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Z ρ₁ ρ₂ ρ₃ : B.Alg),
      ω 1 = 1 ∧
      X ∈ stateCentralizer ω ∧ Y ∈ stateCentralizer ω ∧ Z ∈ stateCentralizer ω ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Z ∧
      ρ₁ ≠ 0 ∧ ρ₂ ≠ 0 ∧ ρ₃ ≠ 0 ∧
      ω ρ₁ = 0 ∧ ω ρ₂ = 0 ∧ ω ρ₃ = 0 ∧
      (2 : ℂ) • (ymCurrent Y X + ymCurrent Z X) + (1 : ℂ) • ρ₁ = 0 ∧
      (2 : ℂ) • (ymCurrent X Y + ymCurrent Z Y) + (1 : ℂ) • ρ₂ = 0 ∧
      (2 : ℂ) • (ymCurrent X Z + ymCurrent Y Z) + (1 : ℂ) • ρ₃ = 0 ∧
      adOp X ρ₁ + adOp Y ρ₂ + adOp Z ρ₃ = 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, hX_cent, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, hXYanti, hZXanti, _, _, _, _, _, _, hωX, hωY, hωZ⟩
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
  have hYXanti : Y * X + X * Y = 0 := by rw [add_comm]; exact hXYanti
  have hXZanti : X * Z + Z * X = 0 := by rw [add_comm]; exact hZXanti
  have hZYanti : Z * Y + Y * Z = 0 := by rw [add_comm]; exact hYZanti
  have hXne : X ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hXsq; exact zero_ne_one hXsq
  have hYne : Y ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hYsq; exact zero_ne_one hYsq
  have hZne : Z ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hZsq; exact zero_ne_one hZsq
  let ρ₁ : B.Alg := (-16 : ℂ) • X
  let ρ₂ : B.Alg := (-16 : ℂ) • Y
  let ρ₃ : B.Alg := (-16 : ℂ) • Z
  have hρ₁_ne : ρ₁ ≠ 0 := fun h0 ↦ hXne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hρ₂_ne : ρ₂ ≠ 0 := fun h0 ↦ hYne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hρ₃_ne : ρ₃ ≠ 0 := fun h0 ↦ hZne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hωρ₁ : ω ρ₁ = 0 := by dsimp only [ρ₁]; rw [map_smul, hωX, smul_zero]
  have hωρ₂ : ω ρ₂ = 0 := by dsimp only [ρ₂]; rw [map_smul, hωY, smul_zero]
  have hωρ₃ : ω ρ₃ = 0 := by dsimp only [ρ₃]; rw [map_smul, hωZ, smul_zero]
  have hsol₁ : (2 : ℂ) • (ymCurrent Y X + ymCurrent Z X) + (1 : ℂ) • ρ₁ = 0 := by
    rw [higgs_broken_mode_ymCurrent hYsq hYXanti, higgs_broken_mode_ymCurrent hZsq hZXanti]
    dsimp only [ρ₁]; rw [← add_smul, smul_smul, one_smul, ← add_smul]; norm_num
  have hsol₂ : (2 : ℂ) • (ymCurrent X Y + ymCurrent Z Y) + (1 : ℂ) • ρ₂ = 0 := by
    rw [higgs_broken_mode_ymCurrent hXsq hXYanti, higgs_broken_mode_ymCurrent hZsq hZYanti]
    dsimp only [ρ₂]; rw [← add_smul, smul_smul, one_smul, ← add_smul]; norm_num
  have hsol₃ : (2 : ℂ) • (ymCurrent X Z + ymCurrent Y Z) + (1 : ℂ) • ρ₃ = 0 := by
    rw [higgs_broken_mode_ymCurrent hXsq hXZanti, higgs_broken_mode_ymCurrent hYsq hYZanti]
    dsimp only [ρ₃]; rw [← add_smul, smul_smul, one_smul, ← add_smul]; norm_num
  have hcons : adOp X ρ₁ + adOp Y ρ₂ + adOp Z ρ₃ = 0 := by
    dsimp only [ρ₁, ρ₂, ρ₃]
    simp only [map_smul, adOp_apply, sub_self, smul_zero, add_zero]
  exact ⟨ω, X, Y, Z, ρ₁, ρ₂, ρ₃, hω1, hX_cent, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
    hρ₁_ne, hρ₂_ne, hρ₃_ne, hωρ₁, hωρ₂, hωρ₃, hsol₁, hsol₂, hsol₃, hcons⟩

/-- Every `BoundedSystem` admits a normalized scale-invariant state `ω`, a binary Cuntz splitting
`(s₁, s₂)` with non-surjective isometric scale refinement `scaleShift s₁ s₂`, a Clifford triple
`(X, Y, Z)` and horizon projection `P = s₁ * star s₁`, witnessing scale intertwining
`s₁ * X = scaleShift s₁ s₂ X * s₁`, 1-bit branch entropy growth
`projectionEntropy ω (s₁ * P * star s₁) = projectionEntropy ω P + Real.log 2`, single-branch
Yang–Mills action halving, RG invariance of `ymAction`, `spectralAction`, `unifiedAction`,
`spectralMatterAction`, and `ymHiggsAction` under `scaleShift s₁ s₂`, and Connes spectral-distance
monotonicity along the scale direction. -/
theorem exists_scale_covariant_unified_dynamics :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ X Y Z _P : B.Alg),
      ω 1 = 1 ∧
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      ¬ Function.Surjective (scaleShift s₁ s₂) ∧
      (∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x) ∧
      s₁ * X = scaleShift s₁ s₂ X * s₁ ∧
      projectionEntropy ω (s₁ * star s₁) = Real.log 2 ∧
      ymAction ω (s₁ * X * star s₁) (s₁ * Y * star s₁) = (2 : ℝ)⁻¹ * ymAction ω X Y ∧
      ymAction ω (scaleShift s₁ s₂ X) (scaleShift s₁ s₂ Y) = ymAction ω X Y ∧
      spectralAction ω (scaleShift s₁ s₂ Z) = spectralAction ω Z ∧
      unifiedAction ω (scaleShift s₁ s₂ Z) (scaleShift s₁ s₂ X) (scaleShift s₁ s₂ Y) =
        unifiedAction ω Z X Y ∧
      spectralMatterAction ω (scaleShift s₁ s₂ Z) (scaleShift s₁ s₂ Z) =
        spectralMatterAction ω Z Z ∧
      ymHiggsAction ω (scaleShift s₁ s₂ X) (scaleShift s₁ s₂ Y) (scaleShift s₁ s₂ Z) =
        ymHiggsAction ω X Y Z ∧
      spectralDist ω X (1 + Z) (1 - Z) ≤
        spectralDist ω (scaleShift s₁ s₂ X) (scaleShift s₁ s₂ (1 + Z))
          (scaleShift s₁ s₂ (1 - Z)) := by
  rcases B.exists_klein4_dir_splitting with ⟨s₁, s₂, _, _, h1, h2, hsum, _⟩
  rcases exists_pair_state h1 h2 with ⟨ω, hω1, hω2⟩
  rcases pair_kms h1 h2 hsum hω2 with ⟨hc11, hc22, _, _, _, _, _, _⟩
  have hinv : ∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x := fun x ↦ by
    simp only [scaleShift, map_add, hc11, hc22]
    ring
  let α : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := scaleShift s₁ s₂
      map_one' := scaleShift_one hsum
      map_mul' := scaleShift_mul h1 h2 hsum
      map_zero' := scaleShift_zero s₁ s₂
      map_add' := scaleShift_add s₁ s₂
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, scaleShift, mul_smul_comm, smul_mul_assoc,
          mul_one, ← smul_add, hsum]
      map_star' := scaleShift_star s₁ s₂ }
  let P : B.Alg := s₁ * star s₁
  let X : B.Alg := s₁ * star s₂ + s₂ * star s₁
  let Y : B.Alg := (-Complex.I) • (s₁ * star s₂ - s₂ * star s₁)
  let Z : B.Alg := s₁ * star s₁ - s₂ * star s₂
  have hbranch : ∀ x : B.Alg, ω (s₁ * x * star s₁) = (1 + 1 : ℂ)⁻¹ * ω x := fun x ↦ by
    rw [hc11 x]; congr 1; norm_num
  have hωP : ω (s₁ * star s₁) = (1 + 1 : ℂ)⁻¹ := by
    have h := hc11 1; simp only [mul_one, hω1] at h; rw [h]; norm_num
  exact ⟨ω, s₁, s₂, X, Y, Z, P, hω1, h1, h2, hsum,
    not_surjective_scaleShift h1 h2 hsum, hinv,
    scaleShift_intertwine_left h1 h2 hsum X,
    projectionEntropy_branch_one hωP,
    ymAction_branch_shift h1 hbranch X Y,
    ymAction_starAlgHom_of_invariant (Φ := α) hinv X Y,
    spectralAction_starAlgHom_of_invariant (Φ := α) hinv Z,
    unifiedAction_starAlgHom_of_invariant (Φ := α) hinv Z X Y,
    spectralMatterAction_starAlgHom_of_invariant (Φ := α) hinv Z Z,
    ymHiggsAction_starAlgHom_of_invariant (Φ := α) hinv X Y Z,
    spectralDist_le_scaleShift_of_invariant h1 h2 hsum hinv X (1 + Z) (1 - Z)⟩

/-- Every `BoundedSystem` admits a faithful scale-invariant state `ω`, a binary Cuntz splitting
`(s₁, s₂)`, a nontrivial causal reference unit `u = -1`, a square-zero directed transition
`c = s₁ * star s₂`, a centralizer Clifford triple `(X, Y, Z)` with reference vacuum scale `Z`, and a
horizon projection `P = s₁ * star s₁` witnessing reference-scaled resolvent propagation
`resolventPropagator u c = u + u * c * u`, unit dimensionless causal dispersion
`dimlessCausalDecay c c = 1` invariant under `scaleShift`, Connes spectral-distance monotonicity for
`relSpectralDist ω X Z`, RG invariance of `relSpectralAction` and `relYmHiggsAction` under
`scaleShift`, and open-quantum GKSL / Lindblad dissipation (`carreDuChamp > 0`, GNS seminorm decay,
and the two-channel scale-growth and dephasing GKSL identities). -/
theorem exists_unit_covariant_open_unified_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ u c P X Y Z : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      (∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x) ∧
      u ≠ 1 ∧ u * u = 1 ∧
      c ∈ B.dirOf s₁ s₂ ∧ c ≠ 0 ∧ c * c = 0 ∧
      resolventPropagator u c = u + u * c * u ∧
      dimlessCausalDecay c c = 1 ∧
      dimlessCausalDecay (scaleShift s₁ s₂ c) (scaleShift s₁ s₂ c) = 1 ∧
      relSpectralDist ω X Z (1 + Z) (1 - Z) ≤
        relSpectralDist ω (scaleShift s₁ s₂ X) (scaleShift s₁ s₂ Z)
          (scaleShift s₁ s₂ (1 + Z)) (scaleShift s₁ s₂ (1 - Z)) ∧
      relSpectralAction ω Z Z = 0 ∧
      relYmHiggsAction ω (scaleShift s₁ s₂ X) (scaleShift s₁ s₂ Y)
          (scaleShift s₁ s₂ Z) (scaleShift s₁ s₂ Z) =
        relYmHiggsAction ω X Y Z Z ∧
      0 < (ω (carreDuChamp Z P X X)).re ∧
      2 * (ω (X * lindbladGen Z P X)).re = -gnsNormSq ω (P * X - X * P) ∧
      (ω (X * lindbladGen Z P X)).re < 0 ∧
      dissipator (star s₁) X + dissipator (star s₂) X = scaleDissipator s₁ s₂ X ∧
      dissipator P X + dissipator (1 - P) X = dephasingDissipator P X := by
  rcases B.exists_klein4_dir_splitting with
    ⟨s₁, s₂, _, _, h1, h2, hsum, _, _, _, _, _, _, _, _, _, _, hgen'⟩
  rcases exists_pair_state h1 h2 with ⟨ω, hω1, hω2⟩
  rcases pair_kms h1 h2 hsum hω2 with ⟨hc11, hc22, _, _, hL1, hL2, hR1, hR2⟩
  have hinv : ∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x := fun x ↦ by
    simp only [scaleShift, map_add, hc11, hc22]; ring
  have hω2_mul : ∀ x : B.Alg, ω (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * ω x :=
    fun x ↦ by rw [hω2 x]; ring
  have hfaith : IsFaithful ω := by
    intro x hx
    have h0 := isFaithful_of_two_fold_kms h1 h2 hsum hgen' ω hω1 hω2_mul (star x * x)
      (star_mul_self_nonneg x) hx
    have hsq : ‖x‖ * ‖x‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
  have hcent : ∀ a b : B.Alg, (∀ y, ω (a * y) = (2 : ℂ)⁻¹ * ω (y * a)) →
      (∀ y, ω (star b * y) = (2 : ℂ) * ω (y * star b)) →
      a * star b ∈ stateCentralizer ω := fun a b hLa hRb y ↦ by
    calc ω ((a * star b) * y) = ω (a * (star b * y)) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω (star b * (y * a)) := by rw [hLa, mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ) * ω (y * (a * star b))) := by rw [hRb, mul_assoc]
      _ = ω (y * (a * star b)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun a : B.Alg ↦ star s₁ * a * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h; exact add_eq_left.mp h
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul] using h
  let u : B.Alg := -1
  let c : B.Alg := s₁ * star s₂
  let P : B.Alg := s₁ * star s₁
  let Q : B.Alg := s₂ * star s₂
  let X : B.Alg := c + star c
  let Y : B.Alg := (-Complex.I) • (c - star c)
  let Z : B.Alg := P - Q
  have hP : IsProjection P :=
    ⟨by dsimp only [P]; rw [mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hP_cent : P ∈ stateCentralizer ω := hcent s₁ s₁ hL1 hR1
  have hQ_cent : Q ∈ stateCentralizer ω := hcent s₂ s₂ hL2 hR2
  have hZ_cent : Z ∈ stateCentralizer ω := sub_mem hP_cent hQ_cent
  have hZ_sa : IsSelfAdjoint Z := by
    change star (P - Q) = P - Q; rw [star_sub, hP.2.star_eq]; dsimp only [Q]
    rw [star_mul, star_star]
  have hX_sa : IsSelfAdjoint X := by
    change star (c + star c) = c + star c; rw [star_add, star_star, add_comm]
  have hPn : P * star P = star P * P := by rw [hP.2.star_eq]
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
  have hc_dir : c ∈ B.dirOf s₁ s₂ := by simpa [c] using B.dirOf_cross_mem s₁ s₂ 1
  have hc_ne : c ≠ 0 := by
    intro h0
    have h := congrArg (fun a : B.Alg ↦ star s₁ * a * s₂) h0
    simp only [c, mul_zero, zero_mul] at h
    have heq : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    rw [heq] at h; exact one_ne_zero h
  have hc_sq : c * c = 0 := by
    calc (s₁ * star s₂) * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hPX : P * X = c := by
    dsimp only [P, X, c]; rw [mul_add, star_mul, star_star]
    have ha : s₁ * star s₁ * (s₁ * star s₂) = s₁ * star s₂ := by
      calc s₁ * star s₁ * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
        _ = s₁ * star s₂ := by rw [h1, mul_one]
    have hb : s₁ * star s₁ * (s₂ * star s₁) = 0 := by
      calc s₁ * star s₁ * (s₂ * star s₁) = s₁ * (star s₁ * s₂) * star s₁ := by simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul]
    rw [ha, hb, add_zero]
  have hXP : X * P = star c := by
    have h := congrArg star hPX; simpa [star_mul, hP.2.star_eq, hX_sa.star_eq] using h
  have hcomm_ne : P * X - X * P ≠ 0 := by
    rw [hPX, hXP]; intro h0
    have heq : c = star c := sub_eq_zero.mp h0
    have hmul := congrArg (fun a : B.Alg ↦ star s₁ * a * s₂) heq
    have hl : star s₁ * c * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    have hr : star s₁ * star c * s₂ = 0 := by
      calc star s₁ * star (s₁ * star s₂) * s₂ = (star s₁ * s₂) * (star s₁ * s₂) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 0 := by rw [h12, zero_mul]
    rw [hl, hr] at hmul; exact one_ne_zero hmul
  have hpur_pos : 0 < gnsNormSq ω (P * X - X * P) := by
    have hnn : 0 ≤ gnsNormSq ω (P * X - X * P) := gnsNormSq_nonneg ω (P * X - X * P)
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hre0 : (ω (star (P * X - X * P) * (P * X - X * P))).re = 0 := h0.symm
    have hpos : (0 : B.Alg) ≤ star (P * X - X * P) * (P * X - X * P) :=
      star_mul_self_nonneg (P * X - X * P)
    have him0 : (ω (star (P * X - X * P) * (P * X - X * P))).im = 0 :=
      (Complex.nonneg_iff.mp (ω.map_nonneg hpos)).2.symm
    exact hcomm_ne (hfaith (P * X - X * P) (Complex.ext hre0 him0))
  have hcdc_pos : 0 < (ω (carreDuChamp Z P X X)).re := by
    rw [carreDuChamp_eq_comm_mul hZ_sa]; exact hpur_pos
  have hdecay_eq := two_mul_re_posMap_mul_lindbladGen hZ_cent hP_cent hPn hZ_sa hX_sa
  have hdecay_neg : (ω (X * lindbladGen Z P X)).re < 0 := by linarith
  let α : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := scaleShift s₁ s₂
      map_one' := scaleShift_one hsum
      map_mul' := scaleShift_mul h1 h2 hsum
      map_zero' := scaleShift_zero s₁ s₂
      map_add' := scaleShift_add s₁ s₂
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, scaleShift, mul_smul_comm, smul_mul_assoc,
          mul_one, ← smul_add, hsum]
      map_star' := scaleShift_star s₁ s₂ }
  have hdec1 : dimlessCausalDecay c c = 1 := dimlessCausalDecay_self_of_sq_eq_zero hc_ne hc_sq
  have hdec_sc : dimlessCausalDecay (scaleShift s₁ s₂ c) (scaleShift s₁ s₂ c) = 1 := by
    rw [dimlessCausalDecay_scaleShift h1 h2 hsum, hdec1]
  exact ⟨ω, s₁, s₂, u, c, P, X, Y, Z, hω1, hfaith, h1, h2, hsum, hinv, hu_ne, hu_sq, hc_dir,
    hc_ne, hc_sq, resolventPropagator_eq_of_sq_eq_zero hu_sq hu_sq hu_comm hc_sq, hdec1, hdec_sc,
    relSpectralDist_le_scaleShift_of_invariant h1 h2 hsum hinv X Z (1 + Z) (1 - Z),
    relSpectralAction_eq_zero_of_sq_eq ω rfl,
    relYmHiggsAction_starAlgHom_of_invariant (Ψ := α) hinv X Y Z Z,
    hcdc_pos, hdecay_eq, hdecay_neg,
    dissipator_star_add_eq_scaleDissipator hsum X,
    dissipator_proj_add_complement hP X⟩

/-- Every `BoundedSystem` admits a faithful scale-invariant state `ω`, a binary Cuntz splitting
`(s₁, s₂)`, a horizon projection `P = s₁ * star s₁`, and a centralizer Clifford triple `(X, Y, Z)`
simultaneously witnessing continuous `heisenbergEvol` conservation of `relSpectralAction`,
`relSpectralMatterAction`, `relYmHiggsAction`, and `relFracSpectralAction`, factorization and
`scaleShift` covariance of `dissipativeEvol Z P`, steady-state vs. decaying GKSL modes
(`(ω (Z * lindbladGen Z P Z)).re = 0` vs. `(ω (X * lindbladGen Z P X)).re < 0`), dyadic fractional
degree-gauging (`gnsNormSq ω (opSqrt (opAbs (X * X - Z * Z))) = relFracSpectralAction ω X Z`),
and algebraic non-fixation `scaleShift s₁ s₂ P ≠ P`. -/
theorem exists_continuous_fractional_open_uft_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ P X Y Z : B.Alg) (hZ : IsSelfAdjoint Z),
      ω 1 = 1 ∧ IsFaithful ω ∧
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      (∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x) ∧
      scaleShift s₁ s₂ P ≠ P ∧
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
      dissipativeEvol Z P = unitaryEvol Z * dissipativeEvol 0 P ∧
      scaleShift s₁ s₂ (dissipativeEvol Z P) =
        dissipativeEvol (scaleShift s₁ s₂ Z) (scaleShift s₁ s₂ P) ∧
      (ω (Z * lindbladGen Z P Z)).re = 0 ∧
      (ω (X * lindbladGen Z P X)).re < 0 ∧
      gnsNormSq ω (opSqrt (opAbs (X * X - Z * Z))) = relFracSpectralAction ω X Z ∧
      relFracSpectralAction ω (scaleShift s₁ s₂ X) (scaleShift s₁ s₂ Z) =
        relFracSpectralAction ω X Z := by
  rcases B.exists_klein4_dir_splitting with
    ⟨s₁, s₂, _, _, h1, h2, hsum, _, _, _, _, _, _, _, _, _, _, hgen'⟩
  rcases exists_pair_state h1 h2 with ⟨ω, hω1, hω2⟩
  rcases pair_kms h1 h2 hsum hω2 with ⟨hc11, hc22, _, _, hL1, hL2, hR1, hR2⟩
  have hinv : ∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x := fun x ↦ by
    simp only [scaleShift, map_add, hc11, hc22]; ring
  have hω2_mul : ∀ x : B.Alg, ω (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * ω x :=
    fun x ↦ by rw [hω2 x]; ring
  have hfaith : IsFaithful ω := by
    intro x hx
    have h0 := isFaithful_of_two_fold_kms h1 h2 hsum hgen' ω hω1 hω2_mul (star x * x)
      (star_mul_self_nonneg x) hx
    have hsq : ‖x‖ * ‖x‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
  have hcent : ∀ a b : B.Alg, (∀ y, ω (a * y) = (2 : ℂ)⁻¹ * ω (y * a)) →
      (∀ y, ω (star b * y) = (2 : ℂ) * ω (y * star b)) →
      a * star b ∈ stateCentralizer ω := fun a b hLa hRb y ↦ by
    calc ω ((a * star b) * y) = ω (a * (star b * y)) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω (star b * (y * a)) := by rw [hLa, mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ) * ω (y * (a * star b))) := by rw [hRb, mul_assoc]
      _ = ω (y * (a * star b)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun a : B.Alg ↦ star s₁ * a * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h; exact add_eq_left.mp h
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul] using h
  let c : B.Alg := s₁ * star s₂
  let P : B.Alg := s₁ * star s₁
  let Q : B.Alg := s₂ * star s₂
  let X : B.Alg := c + star c
  let Y : B.Alg := (-Complex.I) • (c - star c)
  let Z : B.Alg := P - Q
  have hP : IsProjection P :=
    ⟨by dsimp only [P]; rw [mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hP_cent : P ∈ stateCentralizer ω := hcent s₁ s₁ hL1 hR1
  have hQ_cent : Q ∈ stateCentralizer ω := hcent s₂ s₂ hL2 hR2
  have hZ_cent : Z ∈ stateCentralizer ω := sub_mem hP_cent hQ_cent
  have hZ_sa : IsSelfAdjoint Z := by
    change star (P - Q) = P - Q; rw [star_sub, hP.2.star_eq]; dsimp only [Q]
    rw [star_mul, star_star]
  have hX_sa : IsSelfAdjoint X := by
    change star (c + star c) = c + star c; rw [star_add, star_star, add_comm]
  have hPn : P * star P = star P * P := by rw [hP.2.star_eq]
  have hPQ : P * Q = 0 := by
    calc (s₁ * star s₁) * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hQP : Q * P = 0 := by
    calc (s₂ * star s₂) * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hCommPZ : Commute P Z := by
    change P * (P - Q) = (P - Q) * P
    rw [mul_sub, sub_mul, hPQ, hQP]
  have hCommZP : Commute Z (star P * P) := by
    rw [hP.2.star_eq, hP.1]
    exact hCommPZ.symm
  have hPX : P * X = c := by
    dsimp only [P, X, c]; rw [mul_add, star_mul, star_star]
    have ha : s₁ * star s₁ * (s₁ * star s₂) = s₁ * star s₂ := by
      calc s₁ * star s₁ * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
        _ = s₁ * star s₂ := by rw [h1, mul_one]
    have hb : s₁ * star s₁ * (s₂ * star s₁) = 0 := by
      calc s₁ * star s₁ * (s₂ * star s₁) = s₁ * (star s₁ * s₂) * star s₁ := by simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul]
    rw [ha, hb, add_zero]
  have hXP : X * P = star c := by
    have h := congrArg star hPX; simpa [star_mul, hP.2.star_eq, hX_sa.star_eq] using h
  have hcomm_ne : P * X - X * P ≠ 0 := by
    rw [hPX, hXP]; intro h0
    have heq : c = star c := sub_eq_zero.mp h0
    have hmul := congrArg (fun a : B.Alg ↦ star s₁ * a * s₂) heq
    have hl : star s₁ * c * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    have hr : star s₁ * star c * s₂ = 0 := by
      calc star s₁ * star (s₁ * star s₂) * s₂ = (star s₁ * s₂) * (star s₁ * s₂) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 0 := by rw [h12, zero_mul]
    rw [hl, hr] at hmul; exact one_ne_zero hmul
  have hpur_pos : 0 < gnsNormSq ω (P * X - X * P) := by
    have hnn : 0 ≤ gnsNormSq ω (P * X - X * P) := gnsNormSq_nonneg ω (P * X - X * P)
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hre0 : (ω (star (P * X - X * P) * (P * X - X * P))).re = 0 := h0.symm
    have hpos : (0 : B.Alg) ≤ star (P * X - X * P) * (P * X - X * P) :=
      star_mul_self_nonneg (P * X - X * P)
    have him0 : (ω (star (P * X - X * P) * (P * X - X * P))).im = 0 :=
      (Complex.nonneg_iff.mp (ω.map_nonneg hpos)).2.symm
    exact hcomm_ne (hfaith (P * X - X * P) (Complex.ext hre0 him0))
  have hdecay_eq := two_mul_re_posMap_mul_lindbladGen hZ_cent hP_cent hPn hZ_sa hX_sa
  have hdecay_neg : (ω (X * lindbladGen Z P X)).re < 0 := by linarith
  have hsteady : (ω (Z * lindbladGen Z P Z)).re = 0 :=
    (re_posMap_mul_lindbladGen_eq_zero_iff_commute hfaith hZ_cent hP_cent hPn hZ_sa hZ_sa).mpr
      hCommPZ
  let α : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := scaleShift s₁ s₂
      map_one' := scaleShift_one hsum
      map_mul' := scaleShift_mul h1 h2 hsum
      map_zero' := scaleShift_zero s₁ s₂
      map_add' := scaleShift_add s₁ s₂
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, scaleShift, mul_smul_comm, smul_mul_assoc,
          mul_one, ← smul_add, hsum]
      map_star' := scaleShift_star s₁ s₂ }
  exact ⟨ω, s₁, s₂, P, X, Y, Z, hZ_sa, hω1, hfaith, h1, h2, hsum, hinv,
    scaleShift_proj_ne h1 h2 hsum,
    relSpectralAction_heisenbergEvol hZ_cent hZ_sa X Z,
    relSpectralMatterAction_heisenbergEvol hZ_cent hZ_sa Y X Z,
    relYmHiggsAction_heisenbergEvol hZ_cent hZ_sa X Y Z Z,
    relFracSpectralAction_heisenbergEvol hZ_cent hZ_sa X Z,
    dissipativeEvol_eq_mul_of_commute hCommZP,
    dissipativeEvol_scaleShift h1 h2 hsum Z P,
    hsteady, hdecay_neg,
    gnsNormSq_opSqrt_opAbs_eq_relFracSpectralAction ω X Z,
    relFracSpectralAction_starAlgHom_of_invariant (Φ := α) hinv X Z⟩

/-- Every `BoundedSystem` simultaneously realizes a rank-2 centralizer `su(3)` Gell-Mann color
sector (`λ₁, λ₂, λ₃, λ₄, λ₇, λ₈`, self-adjoint, traceless, `Commute λ₃ λ₈`, `λ₃ ≠ λ₈`,
`fieldStrength λ₁ λ₂ = 2 • λ₃`, `fieldStrength λ₁ λ₄ = -λ₇`, `0 < ymAction ω λ₁ λ₄`), 3-way ternary
pinching and 3-channel GKSL dephasing, Connes–Rovelli KMS thermal time (`s₁ ∉ stateCentralizer ω`
and `∀ ω', ω' 1 = 1 → ∃ x, x ∉ stateCentralizer ω'`), operator Hellinger / fidelity geometry
conserved by `heisenbergEvol` and covariant under `scaleShift`, and dimensionless rescaling
invariance of `relSpectralDist` and `relSpectralAction`. -/
theorem exists_su3_thermal_hellinger_uft_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ Q₁ Q₂ Q₃ ρ₁ ρ₂ G₁ G₂ G₃ G₄ G₇ G₈ : B.Alg)
      (hG₃ : IsSelfAdjoint G₃),
      ω 1 = 1 ∧ IsFaithful ω ∧
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      s₁ ∉ stateCentralizer ω ∧
      (∀ ω' : B.Alg →ₚ[ℂ] ℂ, ω' 1 = 1 → ∃ x : B.Alg, x ∉ stateCentralizer ω') ∧
      G₁ ∈ stateCentralizer ω ∧ G₂ ∈ stateCentralizer ω ∧ G₃ ∈ stateCentralizer ω ∧
      G₄ ∈ stateCentralizer ω ∧ G₇ ∈ stateCentralizer ω ∧ G₈ ∈ stateCentralizer ω ∧
      IsSelfAdjoint G₁ ∧ IsSelfAdjoint G₂ ∧ IsSelfAdjoint G₄ ∧
      IsSelfAdjoint G₇ ∧ IsSelfAdjoint G₈ ∧
      ω G₁ = 0 ∧ ω G₂ = 0 ∧ ω G₃ = 0 ∧ ω G₄ = 0 ∧ ω G₇ = 0 ∧ ω G₈ = 0 ∧
      Commute G₃ G₈ ∧ G₃ ≠ G₈ ∧
      fieldStrength G₁ G₂ = (-2 : ℂ) • G₃ ∧
      fieldStrength G₁ G₄ = -G₇ ∧
      0 < ymAction ω G₁ G₄ ∧
      IsProjection Q₁ ∧ IsProjection Q₂ ∧ IsProjection Q₃ ∧ Q₁ + Q₂ + Q₃ = 1 ∧
      gnsNormSq ω (ternaryPinch Q₁ Q₂ Q₃ G₁) + hsDistSq ω G₁ (ternaryPinch Q₁ Q₂ Q₃ G₁) =
        gnsNormSq ω G₁ ∧
      dissipator Q₁ G₁ + dissipator Q₂ G₁ + dissipator Q₃ G₁ = ternaryPinch Q₁ Q₂ Q₃ G₁ - G₁ ∧
      hellingerDistSq ω ρ₁ ρ₂ = 2 - 2 * opFidelity ω ρ₁ ρ₂ ∧
      hellingerDistSq ω (heisenbergEvol G₃ hG₃ ρ₁) (heisenbergEvol G₃ hG₃ ρ₂) =
        hellingerDistSq ω ρ₁ ρ₂ ∧
      opFidelity ω (scaleShift s₁ s₂ ρ₁) (scaleShift s₁ s₂ ρ₂) = opFidelity ω ρ₁ ρ₂ := by
  rcases B.exists_klein4_dir_splitting with
    ⟨s₁, s₂, _, _, h1, h2, hsum, _, _, _, _, _, _, _, _, _, _, hgen'⟩
  rcases exists_pair_state h1 h2 with ⟨ω, hω1, hω2⟩
  rcases pair_kms h1 h2 hsum hω2 with ⟨hc11, hc22, _, _, hL1, hL2, hR1, hR2⟩
  have hinv : ∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x := fun x ↦ by
    simp only [scaleShift, map_add, hc11, hc22]; ring
  have hω2_mul : ∀ x : B.Alg, ω (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * ω x :=
    fun x ↦ by rw [hω2 x]; ring
  have hfaith : IsFaithful ω := by
    intro x hx
    have h0 := isFaithful_of_two_fold_kms h1 h2 hsum hgen' ω hω1 hω2_mul (star x * x)
      (star_mul_self_nonneg x) hx
    have hsq : ‖x‖ * ‖x‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun a : B.Alg ↦ star s₁ * a * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h; exact add_eq_left.mp h
  have h21 : star s₂ * s₁ = 0 := by have h := congrArg star h12; simpa [star_mul] using h
  have hs1_not_cent : s₁ ∉ stateCentralizer ω :=
    not_mem_stateCentralizer_of_kms_shift hω1 h1 (fun y ↦ by rw [hL1 y]; ring)
  -- Relative 2-step refinement color isometries t₁ = s₁s₁, t₂ = s₁s₂, t₃ = s₂s₁
  let t₁ : B.Alg := s₁ * s₁
  let t₂ : B.Alg := s₁ * s₂
  let t₃ : B.Alg := s₂ * s₁
  have ht1 : star t₁ * t₁ = 1 := by
    calc star (s₁ * s₁) * (s₁ * s₁) = star s₁ * (star s₁ * s₁) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h1, mul_one, h1]
  have ht2 : star t₂ * t₂ = 1 := by
    calc star (s₁ * s₂) * (s₁ * s₂) = star s₂ * (star s₁ * s₁) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h1, mul_one, h2]
  have ht3 : star t₃ * t₃ = 1 := by
    calc star (s₂ * s₁) * (s₂ * s₁) = star s₁ * (star s₂ * s₂) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h2, mul_one, h1]
  have ht12 : star t₁ * t₂ = 0 := by
    calc star (s₁ * s₁) * (s₁ * s₂) = star s₁ * (star s₁ * s₁) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h1, mul_one, h12]
  have ht13 : star t₁ * t₃ = 0 := by
    calc star (s₁ * s₁) * (s₂ * s₁) = star s₁ * (star s₁ * s₂) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have ht23 : star t₂ * t₃ = 0 := by
    calc star (s₁ * s₂) * (s₂ * s₁) = star s₂ * (star s₁ * s₂) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have ht21 : star t₂ * t₁ = 0 := by have h := congrArg star ht12; simpa [star_mul] using h
  have ht31 : star t₃ * t₁ = 0 := by have h := congrArg star ht13; simpa [star_mul] using h
  have ht32 : star t₃ * t₂ = 0 := by have h := congrArg star ht23; simpa [star_mul] using h
  have hL_d2 : ∀ a b : B.Alg, (∀ y, ω (a * y) = (2 : ℂ)⁻¹ * ω (y * a)) →
      (∀ y, ω (b * y) = (2 : ℂ)⁻¹ * ω (y * b)) →
      ∀ y, ω ((a * b) * y) = (4 : ℂ)⁻¹ * ω (y * (a * b)) := fun a b hLa hLb y ↦ by
    calc ω ((a * b) * y) = ω (a * (b * y)) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω ((b * y) * a) := hLa _
      _ = (2 : ℂ)⁻¹ * ω (b * (y * a)) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ω ((y * a) * b)) := by rw [hLb]
      _ = (4 : ℂ)⁻¹ * ω (y * (a * b)) := by rw [mul_assoc]; ring
  have hR_d2 : ∀ a b : B.Alg, (∀ y, ω (star a * y) = (2 : ℂ) * ω (y * star a)) →
      (∀ y, ω (star b * y) = (2 : ℂ) * ω (y * star b)) →
      ∀ y, ω (star (a * b) * y) = (4 : ℂ) * ω (y * star (a * b)) := fun a b hRa hRb y ↦ by
    rw [star_mul]
    calc ω ((star b * star a) * y) = ω (star b * (star a * y)) := by rw [mul_assoc]
      _ = (2 : ℂ) * ω ((star a * y) * star b) := hRb _
      _ = (2 : ℂ) * ω (star a * (y * star b)) := by rw [mul_assoc]
      _ = (2 : ℂ) * ((2 : ℂ) * ω ((y * star b) * star a)) := by rw [hRa]
      _ = (4 : ℂ) * ω (y * (star b * star a)) := by rw [mul_assoc]; ring
  have hLt1 := hL_d2 s₁ s₁ hL1 hL1
  have hLt2 := hL_d2 s₁ s₂ hL1 hL2
  have hLt3 := hL_d2 s₂ s₁ hL2 hL1
  have hRt1 := hR_d2 s₁ s₁ hR1 hR1
  have hRt2 := hR_d2 s₁ s₂ hR1 hR2
  have hRt3 := hR_d2 s₂ s₁ hR2 hR1
  have hcent_d2 : ∀ u v : B.Alg, (∀ y, ω (u * y) = (4 : ℂ)⁻¹ * ω (y * u)) →
      (∀ y, ω (star v * y) = (4 : ℂ) * ω (y * star v)) →
      u * star v ∈ stateCentralizer ω := fun u v hLu hRv y ↦ by
    calc ω ((u * star v) * y) = ω (u * (star v * y)) := by rw [mul_assoc]
      _ = (4 : ℂ)⁻¹ * ω (star v * (y * u)) := by rw [hLu, mul_assoc]
      _ = (4 : ℂ)⁻¹ * ((4 : ℂ) * ω (y * (u * star v))) := by rw [hRv, mul_assoc]
      _ = ω (y * (u * star v)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), one_mul]
  let P₁ : B.Alg := t₁ * star t₁
  let P₂ : B.Alg := t₂ * star t₂
  let P₃ : B.Alg := t₃ * star t₃
  let e₁₂ : B.Alg := t₁ * star t₂
  let e₁₃ : B.Alg := t₁ * star t₃
  let e₂₃ : B.Alg := t₂ * star t₃
  let G₁ : B.Alg := e₁₂ + star e₁₂
  let G₂ : B.Alg := (-Complex.I) • (e₁₂ - star e₁₂)
  let G₃ : B.Alg := P₁ - P₂
  let G₄ : B.Alg := e₁₃ + star e₁₃
  let G₇ : B.Alg := (-Complex.I) • (e₂₃ - star e₂₃)
  let G₈ : B.Alg := P₁ + P₂ - (2 : ℂ) • P₃
  have hP1c : P₁ ∈ stateCentralizer ω := hcent_d2 t₁ t₁ hLt1 hRt1
  have hP2c : P₂ ∈ stateCentralizer ω := hcent_d2 t₂ t₂ hLt2 hRt2
  have hP3c : P₃ ∈ stateCentralizer ω := hcent_d2 t₃ t₃ hLt3 hRt3
  have he12c : e₁₂ ∈ stateCentralizer ω := hcent_d2 t₁ t₂ hLt1 hRt2
  have he13c : e₁₃ ∈ stateCentralizer ω := hcent_d2 t₁ t₃ hLt1 hRt3
  have he23c : e₂₃ ∈ stateCentralizer ω := hcent_d2 t₂ t₃ hLt2 hRt3
  have hG1c : G₁ ∈ stateCentralizer ω := add_mem he12c (star_mem he12c)
  have hG2c : G₂ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he12c (star_mem he12c))
  have hG3c : G₃ ∈ stateCentralizer ω := sub_mem hP1c hP2c
  have hG4c : G₄ ∈ stateCentralizer ω := add_mem he13c (star_mem he13c)
  have hG7c : G₇ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he23c (star_mem he23c))
  have hG8c : G₈ ∈ stateCentralizer ω :=
    sub_mem (add_mem hP1c hP2c) (SMulMemClass.smul_mem _ hP3c)
  have hPsa : ∀ t : B.Alg, IsSelfAdjoint (t * star t) := fun t ↦ by
    change star (t * star t) = t * star t; rw [star_mul, star_star]
  have hG1sa : IsSelfAdjoint G₁ := by
    change star (e₁₂ + star e₁₂) = e₁₂ + star e₁₂; rw [star_add, star_star, add_comm]
  have hG2sa : IsSelfAdjoint G₂ := by
    change star ((-Complex.I) • (e₁₂ - star e₁₂)) = (-Complex.I) • (e₁₂ - star e₁₂)
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hG3sa : IsSelfAdjoint G₃ := by
    change star (P₁ - P₂) = P₁ - P₂; rw [star_sub, (hPsa t₁).star_eq, (hPsa t₂).star_eq]
  have hG4sa : IsSelfAdjoint G₄ := by
    change star (e₁₃ + star e₁₃) = e₁₃ + star e₁₃; rw [star_add, star_star, add_comm]
  have hG7sa : IsSelfAdjoint G₇ := by
    change star ((-Complex.I) • (e₂₃ - star e₂₃)) = (-Complex.I) • (e₂₃ - star e₂₃)
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hG8sa : IsSelfAdjoint G₈ := by
    change star (P₁ + P₂ - (2 : ℂ) • P₃) = P₁ + P₂ - (2 : ℂ) • P₃
    have h2s : star (2 : ℂ) = (2 : ℂ) := by
      rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
    rw [star_sub, star_add, star_smul, h2s, (hPsa t₁).star_eq, (hPsa t₂).star_eq,
      (hPsa t₃).star_eq]
  have hωP1 : ω P₁ = (4 : ℂ)⁻¹ := by rw [hLt1 (star t₁), ht1, hω1, mul_one]
  have hωP2 : ω P₂ = (4 : ℂ)⁻¹ := by rw [hLt2 (star t₂), ht2, hω1, mul_one]
  have hωP3 : ω P₃ = (4 : ℂ)⁻¹ := by rw [hLt3 (star t₃), ht3, hω1, mul_one]
  have hωe12 : ω e₁₂ = 0 := by rw [hLt1 (star t₂), ht21, map_zero, mul_zero]
  have hωe13 : ω e₁₃ = 0 := by rw [hLt1 (star t₃), ht31, map_zero, mul_zero]
  have hωe23 : ω e₂₃ = 0 := by rw [hLt2 (star t₃), ht32, map_zero, mul_zero]
  have hωs12 : ω (star e₁₂) = 0 := by rw [posMap_star ω, hωe12, star_zero]
  have hωs13 : ω (star e₁₃) = 0 := by rw [posMap_star ω, hωe13, star_zero]
  have hωs23 : ω (star e₂₃) = 0 := by rw [posMap_star ω, hωe23, star_zero]
  have hωG1 : ω G₁ = 0 := by simp [G₁, hωe12, hωs12]
  have hωG2 : ω G₂ = 0 := by simp [G₂, hωe12, hωs12]
  have hωG3 : ω G₃ = 0 := by simp [G₃, hωP1, hωP2]
  have hωG4 : ω G₄ = 0 := by simp [G₄, hωe13, hωs13]
  have hωG7 : ω G₇ = 0 := by simp [G₇, hωe23, hωs23]
  have hωG8 : ω G₈ = 0 := by
    simp only [G₈, map_sub, map_add, map_smul, smul_eq_mul, hωP1, hωP2, hωP3]; ring
  -- Orthogonal projection products for P₁, P₂, P₃
  have hP12 : P₁ * P₂ = 0 := by
    calc (t₁ * star t₁) * (t₂ * star t₂) = t₁ * (star t₁ * t₂) * star t₂ := by simp only [mul_assoc]
      _ = 0 := by rw [ht12, mul_zero, zero_mul]
  have hP21 : P₂ * P₁ = 0 := by
    calc (t₂ * star t₂) * (t₁ * star t₁) = t₂ * (star t₂ * t₁) * star t₁ := by simp only [mul_assoc]
      _ = 0 := by rw [ht21, mul_zero, zero_mul]
  have hP13 : P₁ * P₃ = 0 := by
    calc (t₁ * star t₁) * (t₃ * star t₃) = t₁ * (star t₁ * t₃) * star t₃ := by simp only [mul_assoc]
      _ = 0 := by rw [ht13, mul_zero, zero_mul]
  have hP31 : P₃ * P₁ = 0 := by
    calc (t₃ * star t₃) * (t₁ * star t₁) = t₃ * (star t₃ * t₁) * star t₁ := by simp only [mul_assoc]
      _ = 0 := by rw [ht31, mul_zero, zero_mul]
  have hP23 : P₂ * P₃ = 0 := by
    calc (t₂ * star t₂) * (t₃ * star t₃) = t₂ * (star t₂ * t₃) * star t₃ := by simp only [mul_assoc]
      _ = 0 := by rw [ht23, mul_zero, zero_mul]
  have hP32 : P₃ * P₂ = 0 := by
    calc (t₃ * star t₃) * (t₂ * star t₂) = t₃ * (star t₃ * t₂) * star t₂ := by simp only [mul_assoc]
      _ = 0 := by rw [ht32, mul_zero, zero_mul]
  have hP3sq : P₃ * P₃ = P₃ := by
    calc (t₃ * star t₃) * (t₃ * star t₃) = t₃ * (star t₃ * t₃) * star t₃ := by simp only [mul_assoc]
      _ = P₃ := by rw [ht3, mul_one]
  have hComm38 : Commute G₃ G₈ := by
    change (P₁ - P₂) * (P₁ + P₂ - (2 : ℂ) • P₃) = (P₁ + P₂ - (2 : ℂ) • P₃) * (P₁ - P₂)
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      hP12, hP21, hP13, hP31, hP23, hP32, sub_self, smul_zero]
    abel
  have h3ne8 : G₃ ≠ G₈ := by
    intro h
    have hm := congrArg (fun x : B.Alg ↦ ω (P₃ * x)) h
    have hL : ω (P₃ * G₃) = 0 := by simp [G₃, mul_sub, hP31, hP32]
    have hR : ω (P₃ * G₈) = -(2 : ℂ)⁻¹ := by
      simp only [G₈, mul_sub, mul_add, mul_smul_comm, hP31, hP32, hP3sq, add_zero, zero_sub,
        map_neg, map_smul, smul_eq_mul, hωP3]
      ring
    rw [hL, hR] at hm
    norm_num at hm
  -- su(3) commutators: fieldStrength G₁ G₂ = 2 • G₃ and fieldStrength G₁ G₄ = -G₇
  have hF12 : fieldStrength G₁ G₂ = (-2 : ℂ) • G₃ := by
    have he12_sq : e₁₂ * e₁₂ = 0 := by
      calc (t₁ * star t₂) * (t₁ * star t₂) = t₁ * (star t₂ * t₁) * star t₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [ht21, mul_zero, zero_mul]
    have hs12_sq : star e₁₂ * star e₁₂ = 0 := by
      have h := congrArg star he12_sq; simpa [star_mul] using h
    have he12_s : e₁₂ * star e₁₂ = P₁ := by
      calc (t₁ * star t₂) * star (t₁ * star t₂) = t₁ * (star t₂ * t₂) * star t₁ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = P₁ := by rw [ht2, mul_one]
    have hs12_e : star e₁₂ * e₁₂ = P₂ := by
      calc star (t₁ * star t₂) * (t₁ * star t₂) = t₂ * (star t₁ * t₁) * star t₂ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = P₂ := by rw [ht1, mul_one]
    rw [fieldStrength, adOp_apply]
    dsimp only [G₁, G₂]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul]
    have hA : (e₁₂ + star e₁₂) * (e₁₂ - star e₁₂) = P₂ - P₁ := by
      simp only [add_mul, mul_sub, he12_sq, hs12_sq, he12_s, hs12_e]; abel
    have hB : (e₁₂ - star e₁₂) * (e₁₂ + star e₁₂) = P₁ - P₂ := by
      simp only [sub_mul, mul_add, he12_sq, hs12_sq, he12_s, hs12_e]; abel
    rw [hA, hB, neg_smul, two_smul]; dsimp only [G₃]; abel
  have hF14 : fieldStrength G₁ G₄ = -G₇ := by
    have ha : e₁₂ * e₁₃ = 0 := by
      calc (t₁ * star t₂) * (t₁ * star t₃) = t₁ * (star t₂ * t₁) * star t₃ := by
            simp only [mul_assoc]
        _ = 0 := by rw [ht21, mul_zero, zero_mul]
    have hb : e₁₂ * star e₁₃ = 0 := by
      calc (t₁ * star t₂) * star (t₁ * star t₃) = t₁ * (star t₂ * t₃) * star t₁ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 0 := by rw [ht23, mul_zero, zero_mul]
    have hc : star e₁₂ * e₁₃ = e₂₃ := by
      calc star (t₁ * star t₂) * (t₁ * star t₃) = t₂ * (star t₁ * t₁) * star t₃ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = e₂₃ := by rw [ht1, mul_one]
    have hd : star e₁₂ * star e₁₃ = 0 := by
      calc star (t₁ * star t₂) * star (t₁ * star t₃) = t₂ * (star t₁ * t₃) * star t₁ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 0 := by rw [ht13, mul_zero, zero_mul]
    have h14 : G₁ * G₄ = e₂₃ := by
      dsimp only [G₁, G₄]; simp only [add_mul, mul_add, ha, hb, hc, hd, add_zero, zero_add]
    have h41 : G₄ * G₁ = star e₂₃ := by
      have h := congrArg star h14; simpa [star_mul, hG1sa.star_eq, hG4sa.star_eq] using h
    rw [fieldStrength, adOp_apply, h14, h41]
    dsimp only [G₇]
    rw [neg_smul, neg_neg]
  have hG7_ne : G₇ ≠ 0 := by
    intro h0
    have h := congrArg (fun x : B.Alg ↦ star t₂ * x * t₃) h0
    simp only [mul_zero, zero_mul, G₇, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul] at h
    have hl : star t₂ * e₂₃ * t₃ = 1 := by
      calc star t₂ * (t₂ * star t₃) * t₃ = (star t₂ * t₂) * (star t₃ * t₃) := by
            simp only [mul_assoc]
        _ = 1 := by rw [ht2, ht3, mul_one]
    have hr : star t₂ * star e₂₃ * t₃ = 0 := by
      calc star t₂ * star (t₂ * star t₃) * t₃ = (star t₂ * t₃) * (star t₂ * t₃) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 0 := by rw [ht23, zero_mul]
    rw [hl, hr, sub_zero] at h
    exact one_ne_zero ((smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  have hym14_pos : 0 < ymAction ω G₁ G₄ := by
    rw [ymAction, hF14]
    have hnn := gnsNormSq_nonneg ω (-G₇)
    have hpos : 0 < gnsNormSq ω (-G₇) := by
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have hre0 : (ω (star (-G₇) * (-G₇))).re = 0 := h0.symm
      have him0 : (ω (star (-G₇) * (-G₇))).im = 0 :=
        (Complex.nonneg_iff.mp (ω.map_nonneg (star_mul_self_nonneg (-G₇)))).2.symm
      exact neg_ne_zero.mpr hG7_ne (hfaith (-G₇) (Complex.ext hre0 him0))
    linarith
  -- Ternary partition (Q₁, Q₂, Q₃) from cuntz_branch_split
  rcases cuntz_branch_split h1 h2 hsum with ⟨hq1, hq2, hq3, hq12, hq13, hq23, hqsum⟩
  let Q₁ : B.Alg := s₁ * star s₁
  let Q₂ : B.Alg := (s₂ * s₁) * star (s₂ * s₁)
  let Q₃ : B.Alg := (s₂ * s₂) * star (s₂ * s₂)
  have hQ1 : IsProjection Q₁ :=
    ⟨by dsimp only [Q₁]; rw [mul_assoc, ← mul_assoc (star s₁) s₁, hq1, one_mul], hPsa s₁⟩
  have hQ2 : IsProjection Q₂ :=
    ⟨by dsimp only [Q₂]; rw [mul_assoc, ← mul_assoc (star (s₂ * s₁)), hq2, one_mul], hPsa (s₂ * s₁)⟩
  have hQ3 : IsProjection Q₃ :=
    ⟨by dsimp only [Q₃]; rw [mul_assoc, ← mul_assoc (star (s₂ * s₂)), hq3, one_mul], hPsa (s₂ * s₂)⟩
  have hQ12 : Q₁ * Q₂ = 0 := by
    calc (s₁ * star s₁) * ((s₂ * s₁) * star (s₂ * s₁))
        = s₁ * (star s₁ * (s₂ * s₁)) * star (s₂ * s₁) := by simp only [mul_assoc]
      _ = 0 := by rw [hq12, mul_zero, zero_mul]
  have hQ13 : Q₁ * Q₃ = 0 := by
    calc (s₁ * star s₁) * ((s₂ * s₂) * star (s₂ * s₂))
        = s₁ * (star s₁ * (s₂ * s₂)) * star (s₂ * s₂) := by simp only [mul_assoc]
      _ = 0 := by rw [hq13, mul_zero, zero_mul]
  have hQ23 : Q₂ * Q₃ = 0 := by
    calc ((s₂ * s₁) * star (s₂ * s₁)) * ((s₂ * s₂) * star (s₂ * s₂))
        = (s₂ * s₁) * (star (s₂ * s₁) * (s₂ * s₂)) * star (s₂ * s₂) := by simp only [mul_assoc]
      _ = 0 := by rw [hq23, mul_zero, zero_mul]
  have hQ1c : Q₁ ∈ stateCentralizer ω := fun y ↦ by
    calc ω (Q₁ * y) = ω (s₁ * (star s₁ * y)) := by simp only [Q₁, mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω (star s₁ * (y * s₁)) := by rw [hL1, mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ) * ω (y * Q₁)) := by rw [hR1, mul_assoc]
      _ = ω (y * Q₁) := by rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  have hQ2c : Q₂ ∈ stateCentralizer ω := hcent_d2 (s₂ * s₁) (s₂ * s₁) hLt3 hRt3
  have hQ3c : Q₃ ∈ stateCentralizer ω :=
    hcent_d2 (s₂ * s₂) (s₂ * s₂) (hL_d2 s₂ s₂ hL2 hL2) (hR_d2 s₂ s₂ hR2 hR2)
  -- Normalized densities ρ₁ = 2 • (s₁ s₁*), ρ₂ = 2 • (s₂ s₂*) for Hellinger / fidelity
  let ρ₁ : B.Alg := (2 : ℂ) • Q₁
  let ρ₂ : B.Alg := (2 : ℂ) • (s₂ * star s₂)
  have hρ1_nn : (0 : B.Alg) ≤ ρ₁ := by
    have hnn : (0 : B.Alg) ≤ Q₁ := by
      have hsq : star Q₁ * Q₁ = Q₁ := by rw [hQ1.2.star_eq, hQ1.1]
      rw [← hsq]; exact star_mul_self_nonneg Q₁
    dsimp only [ρ₁]; rw [two_smul]; exact add_nonneg hnn hnn
  have hρ2_nn : (0 : B.Alg) ≤ ρ₂ := by
    have hP : IsProjection (s₂ * star s₂) :=
      ⟨by rw [mul_assoc, ← mul_assoc (star s₂) s₂, h2, one_mul], hPsa s₂⟩
    have hnn : (0 : B.Alg) ≤ s₂ * star s₂ := by
      have hsq : star (s₂ * star s₂) * (s₂ * star s₂) = s₂ * star s₂ := by rw [hP.2.star_eq, hP.1]
      rw [← hsq]; exact star_mul_self_nonneg _
    dsimp only [ρ₂]; rw [two_smul]; exact add_nonneg hnn hnn
  have hωρ1 : ω ρ₁ = 1 := by
    have hωQ1 : ω Q₁ = (2 : ℂ)⁻¹ := by simpa [Q₁, hω1] using hc11 1
    simp only [ρ₁, map_smul, hωQ1, smul_eq_mul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have hωρ2 : ω ρ₂ = 1 := by
    have hωQ2 : ω (s₂ * star s₂) = (2 : ℂ)⁻¹ := by simpa [hω1] using hc22 1
    simp only [ρ₂, map_smul, hωQ2, smul_eq_mul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have hhell : hellingerDistSq ω ρ₁ ρ₂ = 2 - 2 * opFidelity ω ρ₁ ρ₂ := by
    have h := hellingerDistSq_eq_sub_two_opFidelity ω hρ1_nn hρ2_nn
    rw [hωρ1, hωρ2, Complex.one_re] at h; linarith
  let α : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := scaleShift s₁ s₂
      map_one' := scaleShift_one hsum
      map_mul' := scaleShift_mul h1 h2 hsum
      map_zero' := scaleShift_zero s₁ s₂
      map_add' := scaleShift_add s₁ s₂
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, scaleShift, mul_smul_comm, smul_mul_assoc,
          mul_one, ← smul_add, hsum]
      map_star' := scaleShift_star s₁ s₂ }
  exact ⟨ω, s₁, s₂, Q₁, Q₂, Q₃, ρ₁, ρ₂, G₁, G₂, G₃, G₄, G₇, G₈, hG3sa, hω1, hfaith, h1, h2, hsum,
    hs1_not_cent, B.exists_not_mem_stateCentralizer,
    hG1c, hG2c, hG3c, hG4c, hG7c, hG8c, hG1sa, hG2sa, hG4sa, hG7sa, hG8sa,
    hωG1, hωG2, hωG3, hωG4, hωG7, hωG8, hComm38, h3ne8, hF12, hF14, hym14_pos,
    hQ1, hQ2, hQ3, hqsum,
    gnsNormSq_ternaryPinch_add_hsDistSq hQ1 hQ2 hQ3 hQ1c hQ2c hQ3c hQ12 hQ13 hQ23 G₁,
    dissipator_ternary_proj_add hQ1 hQ2 hQ3 hqsum G₁,
    hhell,
    hellingerDistSq_heisenbergEvol hG3c hG3sa hρ1_nn hρ2_nn,
    opFidelity_starAlgHom_of_invariant (Φ := α) hinv hρ1_nn hρ2_nn⟩

/-- Every `BoundedSystem` simultaneously realizes global spatial-3 closure
(`pauli_no_fourth_anticommuting` over all of `B.Alg`), the irreversible causal-growth / RG scale
direction (`¬ Function.Surjective (scaleShift s₁ s₂)`, `s₁ ∉ stateCentralizer ω`, and directed
`c ∈ B.dirOf s₁ s₂` with `dimlessCausalDecay c c = 1` invariant under `scaleShift`), a 4D
Dirac–Lorentz Clifford algebra (`Γ₁, Γ₂, Γ₃, Γ₄, Γ₅`) from pairing a Pauli triple with its
`scaleShift` image, and the full commuting Standard Model Lie algebra
`su(3)_color ⊕ su(2)_L ⊕ u(1)_{B-L}` inside `stateCentralizer ω` with cross-sector decoupling forced
by `scaleShift_commute_matrixUnits` and `ymAction` invariance under `scaleShift`. -/
theorem exists_depth_gauged_sm_and_dirac_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ c W₁ W₂ W₃ G₁' G₂' G₃' G₄' G₇' G₈' Y_BL' : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      (∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x) ∧
      ¬ Function.Surjective (scaleShift s₁ s₂) ∧
      s₁ ∉ stateCentralizer ω ∧
      c ∈ B.dirOf s₁ s₂ ∧ c ≠ 0 ∧ c * c = 0 ∧
      dimlessCausalDecay c c = 1 ∧
      dimlessCausalDecay (scaleShift s₁ s₂ c) (scaleShift s₁ s₂ c) = 1 ∧
      (∀ W : B.Alg, W * W₁ + W₁ * W = 0 → W * W₂ + W₂ * W = 0 → W * W₃ + W₃ * W = 0 → W = 0) ∧
      W₁ ∈ stateCentralizer ω ∧ W₂ ∈ stateCentralizer ω ∧ W₃ ∈ stateCentralizer ω ∧
      G₁' ∈ stateCentralizer ω ∧ G₂' ∈ stateCentralizer ω ∧ G₃' ∈ stateCentralizer ω ∧
      G₄' ∈ stateCentralizer ω ∧ G₇' ∈ stateCentralizer ω ∧ G₈' ∈ stateCentralizer ω ∧
      Y_BL' ∈ stateCentralizer ω ∧
      ω W₁ = 0 ∧ ω W₂ = 0 ∧ ω W₃ = 0 ∧
      ω G₁' = 0 ∧ ω G₃' = 0 ∧ ω G₈' = 0 ∧ ω Y_BL' = 0 ∧
      fieldStrength W₁ W₂ = (-2 : ℂ) • W₃ ∧
      fieldStrength G₁' G₂' = (-2 : ℂ) • G₃' ∧
      fieldStrength G₁' G₄' = -G₇' ∧
      Commute G₃' G₈' ∧ Commute G₁' Y_BL' ∧ Commute G₄' Y_BL' ∧
      0 < ymAction ω G₁' G₄' ∧
      fieldStrength W₁ G₁' = 0 ∧ ymAction ω W₁ G₁' = 0 ∧
      Commute W₃ G₈' ∧ Commute W₃ Y_BL' ∧
      ymAction ω (scaleShift s₁ s₂ W₁) (scaleShift s₁ s₂ W₂) = ymAction ω W₁ W₂ ∧
      ymAction ω (scaleShift s₁ s₂ G₁') (scaleShift s₁ s₂ G₄') = ymAction ω G₁' G₄' ∧
      (let Γ₁ := W₁; let Γ₂ := W₂; let Γ₃ := W₃ * scaleShift s₁ s₂ W₁
       let Γ₄ := W₃ * scaleShift s₁ s₂ W₂; let Γ₅ := W₃ * scaleShift s₁ s₂ W₃
       Γ₁ * Γ₁ = 1 ∧ Γ₂ * Γ₂ = 1 ∧ Γ₃ * Γ₃ = 1 ∧ Γ₄ * Γ₄ = 1 ∧ Γ₅ * Γ₅ = 1 ∧
       Γ₁ * Γ₂ + Γ₂ * Γ₁ = 0 ∧ Γ₁ * Γ₃ + Γ₃ * Γ₁ = 0 ∧ Γ₁ * Γ₄ + Γ₄ * Γ₁ = 0 ∧
       Γ₂ * Γ₃ + Γ₃ * Γ₂ = 0 ∧ Γ₂ * Γ₄ + Γ₄ * Γ₂ = 0 ∧ Γ₃ * Γ₄ + Γ₄ * Γ₃ = 0 ∧
       Γ₅ * Γ₁ + Γ₁ * Γ₅ = 0 ∧ Γ₅ * Γ₂ + Γ₂ * Γ₅ = 0 ∧ Γ₅ * Γ₃ + Γ₃ * Γ₅ = 0 ∧
       Γ₅ * Γ₄ + Γ₄ * Γ₅ = 0) := by
  rcases B.exists_klein4_dir_splitting with
    ⟨s₁, s₂, _, _, h1, h2, hsum, _, _, _, _, _, _, _, _, _, _, hgen'⟩
  rcases exists_pair_state h1 h2 with ⟨ω, hω1, hω2⟩
  rcases pair_kms h1 h2 hsum hω2 with ⟨hc11, hc22, hc12, _, hL1, hL2, hR1, hR2⟩
  have hinv : ∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x := fun x ↦ by
    simp only [scaleShift, map_add, hc11, hc22]; ring
  have hω2_mul : ∀ x : B.Alg, ω (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * ω x :=
    fun x ↦ by rw [hω2 x]; ring
  have hfaith : IsFaithful ω := by
    intro x hx
    have h0 := isFaithful_of_two_fold_kms h1 h2 hsum hgen' ω hω1 hω2_mul (star x * x)
      (star_mul_self_nonneg x) hx
    have hsq : ‖x‖ * ‖x‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun a : B.Alg ↦ star s₁ * a * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h; exact add_eq_left.mp h
  have h21 : star s₂ * s₁ = 0 := by have h := congrArg star h12; simpa [star_mul] using h
  let α : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := scaleShift s₁ s₂
      map_one' := scaleShift_one hsum
      map_mul' := scaleShift_mul h1 h2 hsum
      map_zero' := scaleShift_zero s₁ s₂
      map_add' := scaleShift_add s₁ s₂
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, scaleShift, mul_smul_comm, smul_mul_assoc,
          mul_one, ← smul_add, hsum]
      map_star' := scaleShift_star s₁ s₂ }
  have hbranch_cent : ∀ a : B.Alg,
      (∀ y, ω (a * y) = (2 : ℂ)⁻¹ * ω (y * a)) →
      (∀ y, ω (star a * y) = (2 : ℂ) * ω (y * star a)) →
      ∀ x ∈ stateCentralizer ω, a * x * star a ∈ stateCentralizer ω := fun a hLa hRa x hx y ↦ by
    calc ω ((a * x * star a) * y)
        = ω (a * (x * star a * y)) := by simp only [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω ((x * star a * y) * a) := hLa _
      _ = (2 : ℂ)⁻¹ * ω (x * (star a * y * a)) := by simp only [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω ((star a * y * a) * x) := by rw [hx]
      _ = (2 : ℂ)⁻¹ * ω (star a * (y * a * x)) := by simp only [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ) * ω ((y * a * x) * star a)) := by rw [hRa]
      _ = ω (y * (a * x * star a)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
            simp only [mul_assoc]
  have hα_cent : ∀ x ∈ stateCentralizer ω, scaleShift s₁ s₂ x ∈ stateCentralizer ω := fun x hx ↦
    add_mem (hbranch_cent s₁ hL1 hR1 x hx) (hbranch_cent s₂ hL2 hR2 x hx)
  let e : B.Alg := s₁ * star s₂
  let Q₁ : B.Alg := s₁ * star s₁
  let Q₂ : B.Alg := s₂ * star s₂
  let W₁ : B.Alg := e + star e
  let W₂ : B.Alg := (-Complex.I) • (e - star e)
  let W₃ : B.Alg := Q₁ - Q₂
  have hcent1 : ∀ a b : B.Alg, (∀ y, ω (a * y) = (2 : ℂ)⁻¹ * ω (y * a)) →
      (∀ y, ω (star b * y) = (2 : ℂ) * ω (y * star b)) →
      a * star b ∈ stateCentralizer ω := fun a b hLa hRb y ↦ by
    calc ω ((a * star b) * y) = ω (a * (star b * y)) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω (star b * (y * a)) := by rw [hLa, mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ) * ω (y * (a * star b))) := by rw [hRb, mul_assoc]
      _ = ω (y * (a * star b)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  have hQ1c : Q₁ ∈ stateCentralizer ω := hcent1 s₁ s₁ hL1 hR1
  have hQ2c : Q₂ ∈ stateCentralizer ω := hcent1 s₂ s₂ hL2 hR2
  have hec : e ∈ stateCentralizer ω := hcent1 s₁ s₂ hL1 hR2
  have hW1c : W₁ ∈ stateCentralizer ω := add_mem hec (star_mem hec)
  have hW2c : W₂ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem hec (star_mem hec))
  have hW3c : W₃ ∈ stateCentralizer ω := sub_mem hQ1c hQ2c
  have hPsa : ∀ t : B.Alg, IsSelfAdjoint (t * star t) := fun t ↦ by
    change star (t * star t) = t * star t; rw [star_mul, star_star]
  have hW1sa : IsSelfAdjoint W₁ := by
    change star (e + star e) = e + star e; rw [star_add, star_star, add_comm]
  have hW2sa : IsSelfAdjoint W₂ := by
    change star ((-Complex.I) • (e - star e)) = (-Complex.I) • (e - star e)
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hW3sa : IsSelfAdjoint W₃ := by
    change star (Q₁ - Q₂) = Q₁ - Q₂; rw [star_sub, (hPsa s₁).star_eq, (hPsa s₂).star_eq]
  have he_sq : e * e = 0 := by
    calc (s₁ * star s₂) * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hse_sq : star e * star e = 0 := by have h := congrArg star he_sq; simpa [star_mul] using h
  have he_s : e * star e = Q₁ := by
    calc (s₁ * star s₂) * star (s₁ * star s₂) = s₁ * (star s₂ * s₂) * star s₁ := by
          simp only [star_mul, star_star, mul_assoc]
      _ = Q₁ := by rw [h2, mul_one]
  have hs_e : star e * e = Q₂ := by
    calc star (s₁ * star s₂) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by
          simp only [star_mul, star_star, mul_assoc]
      _ = Q₂ := by rw [h1, mul_one]
  have hQ1sq : Q₁ * Q₁ = Q₁ := by
    calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = Q₁ := by rw [h1, mul_one]
  have hQ2sq : Q₂ * Q₂ = Q₂ := by
    calc (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = Q₂ := by rw [h2, mul_one]
  have hQ12 : Q₁ * Q₂ = 0 := by
    calc (s₁ * star s₁) * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hQ21 : Q₂ * Q₁ = 0 := by
    calc (s₂ * star s₂) * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hW1sq : W₁ * W₁ = 1 := by
    dsimp only [W₁]; simp only [add_mul, mul_add, he_sq, hse_sq, he_s, hs_e, add_zero, zero_add]
    rw [add_comm]; exact hsum
  have hW2sq : W₂ * W₂ = 1 := by
    dsimp only [W₂]
    rw [smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, neg_smul, one_smul]
    simp only [sub_mul, mul_sub, he_sq, hse_sq, he_s, hs_e]
    calc -(0 - Q₂ - (Q₁ - 0)) = Q₁ + Q₂ := by abel
      _ = 1 := hsum
  have hW3sq : W₃ * W₃ = 1 := by
    dsimp only [W₃]; simp only [sub_mul, mul_sub, hQ1sq, hQ2sq, hQ12, hQ21]
    calc Q₁ - 0 - (0 - Q₂) = Q₁ + Q₂ := by abel
      _ = 1 := hsum
  have hW12_mul : W₁ * W₂ = Complex.I • W₃ := by
    dsimp only [W₁, W₂, W₃]
    rw [mul_smul_comm]
    have h : (e + star e) * (e - star e) = -(Q₁ - Q₂) := by
      simp only [add_mul, mul_sub, he_sq, hse_sq, he_s, hs_e]; abel
    rw [h, smul_neg, neg_smul, neg_neg]
  have hW21_mul : W₂ * W₁ = (-Complex.I) • W₃ := by
    have h := congrArg star hW12_mul
    simpa [star_mul, hW1sa.star_eq, hW2sa.star_eq, hW3sa.star_eq, Complex.star_def] using h
  have hW12_anti : W₁ * W₂ + W₂ * W₁ = 0 := by rw [hW12_mul, hW21_mul, neg_smul, add_neg_cancel]
  have hQ1e : Q₁ * e = e := by
    calc (s₁ * star s₁) * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = e := by rw [h1, mul_one]
  have hQ2e : Q₂ * e = 0 := by
    calc (s₂ * star s₂) * (s₁ * star s₂) = s₂ * (star s₂ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have heQ1 : e * Q₁ = 0 := by
    calc (s₁ * star s₂) * (s₁ * star s₁) = s₁ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have heQ2 : e * Q₂ = e := by
    calc (s₁ * star s₂) * (s₂ * star s₂) = s₁ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = e := by rw [h2, mul_one]
  have hQ1se : Q₁ * star e = 0 := by
    have h := congrArg star heQ1; dsimp only [Q₁] at h ⊢
    simpa [star_mul, (hPsa s₁).star_eq] using h
  have hQ2se : Q₂ * star e = star e := by
    have h := congrArg star heQ2; dsimp only [Q₂] at h ⊢
    simpa [star_mul, (hPsa s₂).star_eq] using h
  have hseQ1 : star e * Q₁ = star e := by
    have h := congrArg star hQ1e; dsimp only [Q₁] at h ⊢
    simpa [star_mul, (hPsa s₁).star_eq] using h
  have hseQ2 : star e * Q₂ = 0 := by
    have h := congrArg star hQ2e; dsimp only [Q₂] at h ⊢
    simpa [star_mul, (hPsa s₂).star_eq] using h
  have hW13_anti : W₁ * W₃ + W₃ * W₁ = 0 := by
    dsimp only [W₁, W₃]
    simp only [add_mul, mul_add, sub_mul, mul_sub, hQ1e, hQ2e, heQ1, heQ2, hQ1se, hQ2se, hseQ1,
      hseQ2]; abel
  have hW23_anti : W₂ * W₃ + W₃ * W₂ = 0 := by
    dsimp only [W₂, W₃]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
    have h : (e - star e) * (Q₁ - Q₂) + (Q₁ - Q₂) * (e - star e) = 0 := by
      simp only [sub_mul, mul_sub, hQ1e, hQ2e, heQ1, heQ2, hQ1se, hQ2se, hseQ1, hseQ2]; abel
    rw [h, smul_zero]
  have hF_W12 : fieldStrength W₁ W₂ = (-2 : ℂ) • W₃ := by
    rw [fieldStrength, adOp_apply, hW12_mul, hW21_mul, neg_smul, sub_neg_eq_add, ← add_smul,
      smul_smul]
    congr 1; calc Complex.I * (Complex.I + Complex.I) = 2 * (Complex.I * Complex.I) := by ring
      _ = -2 := by rw [Complex.I_mul_I]; ring
  have hωe : ω e = 0 := by simpa [e] using hc12 1
  have hωse : ω (star e) = 0 := by rw [posMap_star ω, hωe, star_zero]
  have hωW1 : ω W₁ = 0 := by simp [W₁, hωe, hωse]
  have hωW2 : ω W₂ = 0 := by simp [W₂, hωe, hωse]
  have hωW3 : ω W₃ = 0 := by
    have h1' : ω Q₁ = (2 : ℂ)⁻¹ := by simpa [Q₁, hω1] using hc11 1
    have h2' : ω Q₂ = (2 : ℂ)⁻¹ := by simpa [Q₂, hω1] using hc22 1
    simp [W₃, h1', h2']
  have hno4 : ∀ W : B.Alg, W * W₁ + W₁ * W = 0 → W * W₂ + W₂ * W = 0 →
      W * W₃ + W₃ * W = 0 → W = 0 := fun W h1' h2' h3' ↦
    pauli_no_fourth_anticommuting hW3sq hW21_mul h2' h1' h3'
  have hW_comm_α : ∀ x : B.Alg,
      Commute W₁ (scaleShift s₁ s₂ x) ∧ Commute W₂ (scaleShift s₁ s₂ x) ∧
      Commute W₃ (scaleShift s₁ s₂ x) := fun x ↦ by
    rcases scaleShift_commute_matrixUnits h1 h2 hsum x with ⟨hcQ1, hce, hcse, hcQ2⟩
    have hcse' : Commute (star e) (scaleShift s₁ s₂ x) := by
      simpa [e, star_mul, star_star] using hcse
    exact ⟨hcse'.add_left hce |> fun h ↦ by simpa [W₁, add_comm] using h,
      (hce.sub_left hcse').smul_left (-Complex.I),
      hcQ1.sub_left hcQ2⟩
  let t₁ : B.Alg := s₁ * s₁
  let t₂ : B.Alg := s₁ * s₂
  let t₃ : B.Alg := s₂ * s₁
  let t₄ : B.Alg := s₂ * s₂
  have ht1 : star t₁ * t₁ = 1 := by
    calc star (s₁ * s₁) * (s₁ * s₁) = star s₁ * (star s₁ * s₁) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h1, mul_one, h1]
  have ht2 : star t₂ * t₂ = 1 := by
    calc star (s₁ * s₂) * (s₁ * s₂) = star s₂ * (star s₁ * s₁) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h1, mul_one, h2]
  have ht3 : star t₃ * t₃ = 1 := by
    calc star (s₂ * s₁) * (s₂ * s₁) = star s₁ * (star s₂ * s₂) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h2, mul_one, h1]
  have ht4 : star t₄ * t₄ = 1 := by
    calc star (s₂ * s₂) * (s₂ * s₂) = star s₂ * (star s₂ * s₂) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h2, mul_one, h2]
  have ht12 : star t₁ * t₂ = 0 := by
    calc star (s₁ * s₁) * (s₁ * s₂) = star s₁ * (star s₁ * s₁) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h1, mul_one, h12]
  have ht13 : star t₁ * t₃ = 0 := by
    calc star (s₁ * s₁) * (s₂ * s₁) = star s₁ * (star s₁ * s₂) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have ht14 : star t₁ * t₄ = 0 := by
    calc star (s₁ * s₁) * (s₂ * s₂) = star s₁ * (star s₁ * s₂) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have ht23 : star t₂ * t₃ = 0 := by
    calc star (s₁ * s₂) * (s₂ * s₁) = star s₂ * (star s₁ * s₂) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have ht24 : star t₂ * t₄ = 0 := by
    calc star (s₁ * s₂) * (s₂ * s₂) = star s₂ * (star s₁ * s₂) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have ht34 : star t₃ * t₄ = 0 := by
    calc star (s₂ * s₁) * (s₂ * s₂) = star s₁ * (star s₂ * s₂) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h2, mul_one, h12]
  have ht21 : star t₂ * t₁ = 0 := by have h := congrArg star ht12; simpa [star_mul] using h
  have ht31 : star t₃ * t₁ = 0 := by have h := congrArg star ht13; simpa [star_mul] using h
  have ht41 : star t₄ * t₁ = 0 := by have h := congrArg star ht14; simpa [star_mul] using h
  have ht32 : star t₃ * t₂ = 0 := by have h := congrArg star ht23; simpa [star_mul] using h
  have ht42 : star t₄ * t₂ = 0 := by have h := congrArg star ht24; simpa [star_mul] using h
  have ht43 : star t₄ * t₃ = 0 := by have h := congrArg star ht34; simpa [star_mul] using h
  have hL_d2 : ∀ a b : B.Alg, (∀ y, ω (a * y) = (2 : ℂ)⁻¹ * ω (y * a)) →
      (∀ y, ω (b * y) = (2 : ℂ)⁻¹ * ω (y * b)) →
      ∀ y, ω ((a * b) * y) = (4 : ℂ)⁻¹ * ω (y * (a * b)) := fun a b hLa hLb y ↦ by
    calc ω ((a * b) * y) = ω (a * (b * y)) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω ((b * y) * a) := hLa _
      _ = (2 : ℂ)⁻¹ * ω (b * (y * a)) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ω ((y * a) * b)) := by rw [hLb]
      _ = (4 : ℂ)⁻¹ * ω (y * (a * b)) := by rw [mul_assoc]; ring
  have hR_d2 : ∀ a b : B.Alg, (∀ y, ω (star a * y) = (2 : ℂ) * ω (y * star a)) →
      (∀ y, ω (star b * y) = (2 : ℂ) * ω (y * star b)) →
      ∀ y, ω (star (a * b) * y) = (4 : ℂ) * ω (y * star (a * b)) := fun a b hRa hRb y ↦ by
    rw [star_mul]
    calc ω ((star b * star a) * y) = ω (star b * (star a * y)) := by rw [mul_assoc]
      _ = (2 : ℂ) * ω ((star a * y) * star b) := hRb _
      _ = (2 : ℂ) * ω (star a * (y * star b)) := by rw [mul_assoc]
      _ = (2 : ℂ) * ((2 : ℂ) * ω ((y * star b) * star a)) := by rw [hRa]
      _ = (4 : ℂ) * ω (y * (star b * star a)) := by rw [mul_assoc]; ring
  have hLt1 := hL_d2 s₁ s₁ hL1 hL1; have hLt2 := hL_d2 s₁ s₂ hL1 hL2
  have hLt3 := hL_d2 s₂ s₁ hL2 hL1; have hLt4 := hL_d2 s₂ s₂ hL2 hL2
  have hRt1 := hR_d2 s₁ s₁ hR1 hR1; have hRt2 := hR_d2 s₁ s₂ hR1 hR2
  have hRt3 := hR_d2 s₂ s₁ hR2 hR1; have hRt4 := hR_d2 s₂ s₂ hR2 hR2
  have hcent_d2 : ∀ u v : B.Alg, (∀ y, ω (u * y) = (4 : ℂ)⁻¹ * ω (y * u)) →
      (∀ y, ω (star v * y) = (4 : ℂ) * ω (y * star v)) →
      u * star v ∈ stateCentralizer ω := fun u v hLu hRv y ↦ by
    calc ω ((u * star v) * y) = ω (u * (star v * y)) := by rw [mul_assoc]
      _ = (4 : ℂ)⁻¹ * ω (star v * (y * u)) := by rw [hLu, mul_assoc]
      _ = (4 : ℂ)⁻¹ * ((4 : ℂ) * ω (y * (u * star v))) := by rw [hRv, mul_assoc]
      _ = ω (y * (u * star v)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), one_mul]
  let P₁ : B.Alg := t₁ * star t₁; let P₂ : B.Alg := t₂ * star t₂
  let P₃ : B.Alg := t₃ * star t₃; let P₄ : B.Alg := t₄ * star t₄
  let e₁₂ : B.Alg := t₁ * star t₂; let e₁₃ : B.Alg := t₁ * star t₃; let e₂₃ : B.Alg := t₂ * star t₃
  let G₁ : B.Alg := e₁₂ + star e₁₂
  let G₂ : B.Alg := (-Complex.I) • (e₁₂ - star e₁₂)
  let G₃ : B.Alg := P₁ - P₂
  let G₄ : B.Alg := e₁₃ + star e₁₃
  let G₇ : B.Alg := (-Complex.I) • (e₂₃ - star e₂₃)
  let G₈ : B.Alg := P₁ + P₂ - (2 : ℂ) • P₃
  let Y_BL : B.Alg := P₁ + P₂ + P₃ - (3 : ℂ) • P₄
  have hP1c := hcent_d2 t₁ t₁ hLt1 hRt1; have hP2c := hcent_d2 t₂ t₂ hLt2 hRt2
  have hP3c := hcent_d2 t₃ t₃ hLt3 hRt3; have hP4c := hcent_d2 t₄ t₄ hLt4 hRt4
  have he12c := hcent_d2 t₁ t₂ hLt1 hRt2; have he13c := hcent_d2 t₁ t₃ hLt1 hRt3
  have he23c := hcent_d2 t₂ t₃ hLt2 hRt3
  have hG1c : G₁ ∈ stateCentralizer ω := add_mem he12c (star_mem he12c)
  have hG2c : G₂ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he12c (star_mem he12c))
  have hG3c : G₃ ∈ stateCentralizer ω := sub_mem hP1c hP2c
  have hG4c : G₄ ∈ stateCentralizer ω := add_mem he13c (star_mem he13c)
  have hG7c : G₇ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he23c (star_mem he23c))
  have hG8c : G₈ ∈ stateCentralizer ω := sub_mem (add_mem hP1c hP2c) (SMulMemClass.smul_mem _ hP3c)
  have hYc : Y_BL ∈ stateCentralizer ω :=
    sub_mem (add_mem (add_mem hP1c hP2c) hP3c) (SMulMemClass.smul_mem _ hP4c)
  have hωP1 : ω P₁ = (4 : ℂ)⁻¹ := by rw [hLt1 (star t₁), ht1, hω1, mul_one]
  have hωP2 : ω P₂ = (4 : ℂ)⁻¹ := by rw [hLt2 (star t₂), ht2, hω1, mul_one]
  have hωP3 : ω P₃ = (4 : ℂ)⁻¹ := by rw [hLt3 (star t₃), ht3, hω1, mul_one]
  have hωP4 : ω P₄ = (4 : ℂ)⁻¹ := by rw [hLt4 (star t₄), ht4, hω1, mul_one]
  have hωe12 : ω e₁₂ = 0 := by rw [hLt1 (star t₂), ht21, map_zero, mul_zero]
  have hωs12 : ω (star e₁₂) = 0 := by rw [posMap_star ω, hωe12, star_zero]
  have hωG1 : ω G₁ = 0 := by simp [G₁, hωe12, hωs12]
  have hωG3 : ω G₃ = 0 := by simp [G₃, hωP1, hωP2]
  have hωG8 : ω G₈ = 0 := by
    simp only [G₈, map_sub, map_add, map_smul, smul_eq_mul, hωP1, hωP2, hωP3]; ring
  have hωY : ω Y_BL = 0 := by
    simp only [Y_BL, map_sub, map_add, map_smul, smul_eq_mul, hωP1, hωP2, hωP3, hωP4]; ring
  have hPorth : ∀ {a b : B.Alg}, star a * b = 0 → (a * star a) * (b * star b) = 0 :=
    fun {a b} hab ↦ by
      calc (a * star a) * (b * star b) = a * (star a * b) * star b := by simp only [mul_assoc]
        _ = 0 := by rw [hab, mul_zero, zero_mul]
  have hP12 : P₁ * P₂ = 0 := hPorth ht12
  have hP21 : P₂ * P₁ = 0 := hPorth ht21
  have hP13 : P₁ * P₃ = 0 := hPorth ht13
  have hP31 : P₃ * P₁ = 0 := hPorth ht31
  have hP23 : P₂ * P₃ = 0 := hPorth ht23
  have hP32 : P₃ * P₂ = 0 := hPorth ht32
  have hComm38 : Commute G₃ G₈ := by
    change (P₁ - P₂) * (P₁ + P₂ - (2 : ℂ) • P₃) = (P₁ + P₂ - (2 : ℂ) • P₃) * (P₁ - P₂)
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      hP12, hP21, hP13, hP31, hP23, hP32, sub_self, smul_zero]; abel
  have hPsum_comm : ∀ {a b : B.Alg}, star a * a = 1 → star b * b = 1 →
      star a * b = 0 → star b * a = 0 →
      star a * t₄ = 0 → star t₄ * a = 0 → star b * t₄ = 0 → star t₄ * b = 0 →
      ∀ c : B.Alg, star a * c = 0 → star c * a = 0 → star b * c = 0 → star c * b = 0 →
      Commute (a * star b + star (a * star b))
        (a * star a + b * star b + c * star c - (3 : ℂ) • P₄) :=
    fun {a b} ha hb hab hba ha4 h4a hb4 h4b c hac hca hbc hcb ↦ by
      have hL : (a * star b) * (a * star a + b * star b + c * star c - (3 : ℂ) • P₄) =
          a * star b := by
        simp only [mul_sub, mul_add, mul_smul_comm]
        have t_a : (a * star b) * (a * star a) = 0 := by
          calc (a * star b) * (a * star a) = a * (star b * a) * star a := by simp only [mul_assoc]
            _ = 0 := by rw [hba, mul_zero, zero_mul]
        have t_b : (a * star b) * (b * star b) = a * star b := by
          calc (a * star b) * (b * star b) = a * (star b * b) * star b := by simp only [mul_assoc]
            _ = a * star b := by rw [hb, mul_one]
        have t_c : (a * star b) * (c * star c) = 0 := by
          calc (a * star b) * (c * star c) = a * (star b * c) * star c := by simp only [mul_assoc]
            _ = 0 := by rw [hbc, mul_zero, zero_mul]
        have t_4 : (a * star b) * P₄ = 0 := by
          calc (a * star b) * (t₄ * star t₄) = a * (star b * t₄) * star t₄ := by
                simp only [mul_assoc]
            _ = 0 := by rw [hb4, mul_zero, zero_mul]
        rw [t_a, t_b, t_c, t_4, smul_zero]; abel
      have hR : (a * star a + b * star b + c * star c - (3 : ℂ) • P₄) * (a * star b) =
          a * star b := by
        simp only [sub_mul, add_mul, smul_mul_assoc]
        have t_a : (a * star a) * (a * star b) = a * star b := by
          calc (a * star a) * (a * star b) = a * (star a * a) * star b := by simp only [mul_assoc]
            _ = a * star b := by rw [ha, mul_one]
        have t_b : (b * star b) * (a * star b) = 0 := by
          calc (b * star b) * (a * star b) = b * (star b * a) * star b := by simp only [mul_assoc]
            _ = 0 := by rw [hba, mul_zero, zero_mul]
        have t_c : (c * star c) * (a * star b) = 0 := by
          calc (c * star c) * (a * star b) = c * (star c * a) * star b := by simp only [mul_assoc]
            _ = 0 := by rw [hca, mul_zero, zero_mul]
        have t_4 : P₄ * (a * star b) = 0 := by
          calc (t₄ * star t₄) * (a * star b) = t₄ * (star t₄ * a) * star b := by
                simp only [mul_assoc]
            _ = 0 := by rw [h4a, mul_zero, zero_mul]
        rw [t_a, t_b, t_c, t_4, smul_zero]; abel
      have hYsa : IsSelfAdjoint (a * star a + b * star b + c * star c - (3 : ℂ) • P₄) := by
        change star _ = _
        have h3s : star (3 : ℂ) = (3 : ℂ) := by
          rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
        rw [star_sub, star_add, star_add, star_smul, h3s, (hPsa a).star_eq, (hPsa b).star_eq,
          (hPsa c).star_eq, (hPsa t₄).star_eq]
      have hc1 : Commute (a * star b) (a * star a + b * star b + c * star c - (3 : ℂ) • P₄) := by
        change _ = _; rw [hL, hR]
      have hc2 : Commute (star (a * star b))
          (a * star a + b * star b + c * star c - (3 : ℂ) • P₄) := by
        have h := congrArg star hc1.eq
        simpa [Commute, SemiconjBy, star_mul, hYsa.star_eq] using h.symm
      exact hc1.add_left hc2
  have hComm1Y : Commute G₁ Y_BL :=
    hPsum_comm ht1 ht2 ht12 ht21 ht14 ht41 ht24 ht42 t₃ ht13 ht31 ht23 ht32
  have hComm4Y : Commute G₄ Y_BL := by
    have h := hPsum_comm ht1 ht3 ht13 ht31 ht14 ht41 ht34 ht43 t₂ ht12 ht21 ht32 ht23
    have hYeq : t₁ * star t₁ + t₃ * star t₃ + t₂ * star t₂ - (3 : ℂ) • P₄ = Y_BL := by
      dsimp only [Y_BL, P₁, P₂, P₃]; abel
    rwa [hYeq] at h
  have hF_G12 : fieldStrength G₁ G₂ = (-2 : ℂ) • G₃ := by
    have he12_sq : e₁₂ * e₁₂ = 0 := by
      calc (t₁ * star t₂) * (t₁ * star t₂) = t₁ * (star t₂ * t₁) * star t₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [ht21, mul_zero, zero_mul]
    have hs12_sq : star e₁₂ * star e₁₂ = 0 := by
      have h := congrArg star he12_sq; simpa [star_mul] using h
    have he12_s : e₁₂ * star e₁₂ = P₁ := by
      calc (t₁ * star t₂) * star (t₁ * star t₂) = t₁ * (star t₂ * t₂) * star t₁ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = P₁ := by rw [ht2, mul_one]
    have hs12_e : star e₁₂ * e₁₂ = P₂ := by
      calc star (t₁ * star t₂) * (t₁ * star t₂) = t₂ * (star t₁ * t₁) * star t₂ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = P₂ := by rw [ht1, mul_one]
    rw [fieldStrength, adOp_apply]; dsimp only [G₁, G₂]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul]
    have hA : (e₁₂ + star e₁₂) * (e₁₂ - star e₁₂) = P₂ - P₁ := by
      simp only [add_mul, mul_sub, he12_sq, hs12_sq, he12_s, hs12_e]; abel
    have hB : (e₁₂ - star e₁₂) * (e₁₂ + star e₁₂) = P₁ - P₂ := by
      simp only [sub_mul, mul_add, he12_sq, hs12_sq, he12_s, hs12_e]; abel
    rw [hA, hB, neg_smul, two_smul]; dsimp only [G₃]; abel
  have hG1sa : IsSelfAdjoint G₁ := by
    change star (e₁₂ + star e₁₂) = e₁₂ + star e₁₂; rw [star_add, star_star, add_comm]
  have hG4sa : IsSelfAdjoint G₄ := by
    change star (e₁₃ + star e₁₃) = e₁₃ + star e₁₃; rw [star_add, star_star, add_comm]
  have hF_G14 : fieldStrength G₁ G₄ = -G₇ := by
    have ha : e₁₂ * e₁₃ = 0 := by
      calc (t₁ * star t₂) * (t₁ * star t₃) = t₁ * (star t₂ * t₁) * star t₃ := by
            simp only [mul_assoc]
        _ = 0 := by rw [ht21, mul_zero, zero_mul]
    have hb : e₁₂ * star e₁₃ = 0 := by
      calc (t₁ * star t₂) * star (t₁ * star t₃) = t₁ * (star t₂ * t₃) * star t₁ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 0 := by rw [ht23, mul_zero, zero_mul]
    have hc : star e₁₂ * e₁₃ = e₂₃ := by
      calc star (t₁ * star t₂) * (t₁ * star t₃) = t₂ * (star t₁ * t₁) * star t₃ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = e₂₃ := by rw [ht1, mul_one]
    have hd : star e₁₂ * star e₁₃ = 0 := by
      calc star (t₁ * star t₂) * star (t₁ * star t₃) = t₂ * (star t₁ * t₃) * star t₁ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 0 := by rw [ht13, mul_zero, zero_mul]
    have h14 : G₁ * G₄ = e₂₃ := by
      dsimp only [G₁, G₄]; simp only [add_mul, mul_add, ha, hb, hc, hd, add_zero, zero_add]
    have h41 : G₄ * G₁ = star e₂₃ := by
      have h := congrArg star h14; simpa [star_mul, hG1sa.star_eq, hG4sa.star_eq] using h
    rw [fieldStrength, adOp_apply, h14, h41]; dsimp only [G₇]; rw [neg_smul, neg_neg]
  have hG7_ne : G₇ ≠ 0 := by
    intro h0
    have h := congrArg (fun x : B.Alg ↦ star t₂ * x * t₃) h0
    simp only [mul_zero, zero_mul, G₇, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul] at h
    have hl : star t₂ * e₂₃ * t₃ = 1 := by
      calc star t₂ * (t₂ * star t₃) * t₃ = (star t₂ * t₂) * (star t₃ * t₃) := by
            simp only [mul_assoc]
        _ = 1 := by rw [ht2, ht3, mul_one]
    have hr : star t₂ * star e₂₃ * t₃ = 0 := by
      calc star t₂ * star (t₂ * star t₃) * t₃ = (star t₂ * t₃) * (star t₂ * t₃) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 0 := by rw [ht23, zero_mul]
    rw [hl, hr, sub_zero] at h
    exact one_ne_zero ((smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  have hymG14_pos : 0 < ymAction ω G₁ G₄ := by
    rw [ymAction, hF_G14]
    have hnn := gnsNormSq_nonneg ω (-G₇)
    have hpos : 0 < gnsNormSq ω (-G₇) := by
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have hre0 : (ω (star (-G₇) * (-G₇))).re = 0 := h0.symm
      have him0 : (ω (star (-G₇) * (-G₇))).im = 0 :=
        (Complex.nonneg_iff.mp (ω.map_nonneg (star_mul_self_nonneg (-G₇)))).2.symm
      exact neg_ne_zero.mpr hG7_ne (hfaith (-G₇) (Complex.ext hre0 him0))
    linarith
  have hF_α : ∀ a b : B.Alg, fieldStrength (α a) (α b) = α (fieldStrength a b) := fun a b ↦ by
    simp only [fieldStrength, adOp_apply, map_smul, map_sub, map_mul]
  have hF_G12' : fieldStrength (α G₁) (α G₂) = (-2 : ℂ) • α G₃ := by
    rw [hF_α, hF_G12, map_smul]
  have hF_G14' : fieldStrength (α G₁) (α G₄) = -(α G₇) := by
    rw [hF_α, hF_G14, map_neg]
  have hymG14'_pos : 0 < ymAction ω (α G₁) (α G₄) := by
    rwa [ymAction_starAlgHom_of_invariant (Φ := α) hinv G₁ G₄]
  have hF_W1G1' : fieldStrength W₁ (α G₁) = 0 :=
    (fieldStrength_eq_zero_iff W₁ (α G₁)).mpr (hW_comm_α G₁).1
  have hym_W1G1' : ymAction ω W₁ (α G₁) = 0 :=
    ymAction_eq_zero_of_commute ω (hW_comm_α G₁).1
  have hαsa : ∀ {x : B.Alg}, IsSelfAdjoint x → IsSelfAdjoint (α x) := fun {x} hx ↦ by
    change star (α x) = α x; rw [← map_star, hx.star_eq]
  have hαsq : ∀ {x : B.Alg}, x * x = 1 → α x * α x = 1 := fun {x} hx ↦ by
    rw [← map_mul, hx, map_one]
  have hαanti : ∀ {x y : B.Alg}, x * y + y * x = 0 → α x * α y + α y * α x = 0 :=
    fun {x y} hxy ↦ by
    rw [← map_mul, ← map_mul, ← map_add, hxy, map_zero]
  have hcliff := clifford4_of_commuting_pauli hW1sa hW2sa hW3sa
    (hαsa hW1sa) (hαsa hW2sa) (hαsa hW3sa)
    hW1sq hW2sq hW3sq (hαsq hW1sq) (hαsq hW2sq) (hαsq hW3sq)
    hW12_anti hW13_anti hW23_anti (hαanti hW12_anti) (hαanti hW13_anti) (hαanti hW23_anti)
    (hW_comm_α W₁).1 (hW_comm_α W₂).1 (hW_comm_α W₃).1
    (hW_comm_α W₁).2.1 (hW_comm_α W₂).2.1 (hW_comm_α W₃).2.1
    (hW_comm_α W₁).2.2 (hW_comm_α W₂).2.2 (hW_comm_α W₃).2.2
  rcases hcliff with ⟨_, _, _, _, _, hc1, hc2, hc3, hc4, hc5,
    ha12, ha13, ha14, ha23, ha24, ha34, ha51, ha52, ha53, ha54, _⟩
  have hs1_not_cent : s₁ ∉ stateCentralizer ω :=
    not_mem_stateCentralizer_of_kms_shift hω1 h1 (fun y ↦ by rw [hL1 y]; ring)
  have he_dir : e ∈ B.dirOf s₁ s₂ := by simpa [e] using B.dirOf_cross_mem s₁ s₂ 1
  have he_ne : e ≠ 0 := by
    intro h0
    have h := congrArg (fun a : B.Alg ↦ star s₁ * a * s₂) h0
    simp only [e, mul_zero, zero_mul] at h
    have heq : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    rw [heq] at h; exact one_ne_zero h
  have hdec1 : dimlessCausalDecay e e = 1 := dimlessCausalDecay_self_of_sq_eq_zero he_ne he_sq
  have hdec_sc : dimlessCausalDecay (scaleShift s₁ s₂ e) (scaleShift s₁ s₂ e) = 1 := by
    rw [dimlessCausalDecay_scaleShift h1 h2 hsum, hdec1]
  refine ⟨ω, s₁, s₂, e, W₁, W₂, W₃, α G₁, α G₂, α G₃, α G₄, α G₇, α G₈, α Y_BL,
    hω1, hfaith, h1, h2, hsum, hinv, not_surjective_scaleShift h1 h2 hsum, hs1_not_cent,
    he_dir, he_ne, he_sq, hdec1, hdec_sc, hno4,
    hW1c, hW2c, hW3c, hα_cent G₁ hG1c, hα_cent G₂ hG2c, hα_cent G₃ hG3c,
    hα_cent G₄ hG4c, hα_cent G₇ hG7c, hα_cent G₈ hG8c, hα_cent Y_BL hYc,
    hωW1, hωW2, hωW3,
    by rw [show ω (α G₁) = ω G₁ from hinv G₁, hωG1],
    by rw [show ω (α G₃) = ω G₃ from hinv G₃, hωG3],
    by rw [show ω (α G₈) = ω G₈ from hinv G₈, hωG8],
    by rw [show ω (α Y_BL) = ω Y_BL from hinv Y_BL, hωY],
    hF_W12, hF_G12', hF_G14',
    hComm38.map α, hComm1Y.map α, hComm4Y.map α, hymG14'_pos,
    hF_W1G1', hym_W1G1', (hW_comm_α G₈).2.2, (hW_comm_α Y_BL).2.2,
    ymAction_starAlgHom_of_invariant (Φ := α) hinv W₁ W₂,
    ymAction_starAlgHom_of_invariant (Φ := α) hinv (α G₁) (α G₄),
    ⟨hc1, hc2, hc3, hc4, hc5, ha12, ha13, ha14, ha23, ha24, ha34, ha51, ha52, ha53, ha54⟩⟩

end BoundedSystem
