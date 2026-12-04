module

public import BoundedSystem.UnifiedFieldTheory

/-!
This module derives Georgi–Glashow `su(5)` grand unification and its dimensionless coupling
constants from `gnsNormSq ω` and `ymAction ω` for any `BoundedSystem`:

- `su(5)` Cartan operators `su5WeakT3`, `su5Hypercharge`, and `su5ElectricCharge` (`Q = T₃ + Y`) on
  any five orthogonal projections `(P₁, P₂, P₃, P₄, P₅)` of equal positive `ω`-weight.
- Charge quantization (`ω Y_q / ω (P₁ + P₂ + P₃) = -1/3`) forced by total hypercharge tracelessness.
- Dimensionless GUT constants independent of the projection weight `ω P₁` and invariant under
  `scaleShift`, `heisenbergEvol`, and positive rescaling
  (`k₁ = gnsNormSq ω Y / gnsNormSq ω T₃ = 5 / 3`,
  `sin² θ_W = gnsNormSq ω T₃ / gnsNormSq ω Q = 3 / 8`, and gauge coupling unification
  `ymAction ω G₁ G₂ / ymAction ω W₁ W₂ = 1`).
- Existence witness `exists_su5_gut_constants_witness` realizing the full `su(5)` algebra (including
  off-diagonal leptoquark generators bridging color and weak sectors) inside `stateCentralizer ω`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralSU5

variable {B : BoundedSystem.{u}}

/-- Weak isospin Cartan generator `T₃ = (1/2) • (P₄ - P₅)` on the doublet block `(P₄, P₅)`. -/
noncomputable def su5WeakT3 (P₄ P₅ : B.Alg) : B.Alg :=
  ((1 + 1 : ℂ)⁻¹) • (P₄ - P₅)

/-- Standard Model hypercharge `Y = (-1/3) • (P₁ + P₂ + P₃) + (1/2) • (P₄ + P₅)` on the `5`-block
`(P₁, P₂, P₃, P₄, P₅)`. -/
noncomputable def su5Hypercharge (P₁ P₂ P₃ P₄ P₅ : B.Alg) : B.Alg :=
  (-((1 + 1 + 1 : ℂ)⁻¹)) • (P₁ + P₂ + P₃) + ((1 + 1 : ℂ)⁻¹) • (P₄ + P₅)

/-- Electric charge `Q = T₃ + Y` via the Gell-Mann–Nishijima relation. -/
noncomputable def su5ElectricCharge (P₁ P₂ P₃ P₄ P₅ : B.Alg) : B.Alg :=
  su5WeakT3 P₄ P₅ + su5Hypercharge P₁ P₂ P₃ P₄ P₅

theorem su5ElectricCharge_eq (P₁ P₂ P₃ P₄ P₅ : B.Alg) :
    su5ElectricCharge P₁ P₂ P₃ P₄ P₅ =
      (-((1 + 1 + 1 : ℂ)⁻¹)) • (P₁ + P₂ + P₃) + P₄ := by
  unfold su5ElectricCharge su5WeakT3 su5Hypercharge
  have h4 : ((1 + 1 : ℂ)⁻¹) • (P₄ - P₅) + ((1 + 1 : ℂ)⁻¹) • (P₄ + P₅) = P₄ := by
    rw [← smul_add]
    have hsum : (P₄ - P₅) + (P₄ + P₅) = (2 : ℂ) • P₄ := by rw [two_smul]; abel
    rw [hsum, smul_smul]; norm_num
  calc ((1 + 1 : ℂ)⁻¹) • (P₄ - P₅) +
        ((-((1 + 1 + 1 : ℂ)⁻¹)) • (P₁ + P₂ + P₃) + ((1 + 1 : ℂ)⁻¹) • (P₄ + P₅))
      = (-((1 + 1 + 1 : ℂ)⁻¹)) • (P₁ + P₂ + P₃) +
          (((1 + 1 : ℂ)⁻¹) • (P₄ - P₅) + ((1 + 1 : ℂ)⁻¹) • (P₄ + P₅)) := by abel
    _ = (-((1 + 1 + 1 : ℂ)⁻¹)) • (P₁ + P₂ + P₃) + P₄ := by rw [h4]

theorem isSelfAdjoint_su5WeakT3 {P₄ P₅ : B.Alg} (hP₄ : IsProjection P₄) (hP₅ : IsProjection P₅) :
    IsSelfAdjoint (su5WeakT3 P₄ P₅) := by
  have h2s : star ((1 + 1 : ℂ)⁻¹) = (1 + 1 : ℂ)⁻¹ := by rw [star_inv₀, star_add, star_one]
  change star (((1 + 1 : ℂ)⁻¹) • (P₄ - P₅)) = ((1 + 1 : ℂ)⁻¹) • (P₄ - P₅)
  rw [star_smul, h2s, star_sub, hP₄.2.star_eq, hP₅.2.star_eq]

theorem isSelfAdjoint_su5Hypercharge {P₁ P₂ P₃ P₄ P₅ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂) (hP₃ : IsProjection P₃)
    (hP₄ : IsProjection P₄) (hP₅ : IsProjection P₅) :
    IsSelfAdjoint (su5Hypercharge P₁ P₂ P₃ P₄ P₅) := by
  have h2s : star ((1 + 1 : ℂ)⁻¹) = (1 + 1 : ℂ)⁻¹ := by rw [star_inv₀, star_add, star_one]
  have h3s : star ((1 + 1 + 1 : ℂ)⁻¹) = (1 + 1 + 1 : ℂ)⁻¹ := by
    rw [star_inv₀, star_add, star_add, star_one]
  unfold su5Hypercharge
  change star _ = _
  rw [star_add, star_smul, star_smul, star_neg, h2s, h3s, star_add, star_add, star_add,
    hP₁.2.star_eq, hP₂.2.star_eq, hP₃.2.star_eq, hP₄.2.star_eq, hP₅.2.star_eq]

theorem isSelfAdjoint_su5ElectricCharge {P₁ P₂ P₃ P₄ P₅ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂) (hP₃ : IsProjection P₃)
    (hP₄ : IsProjection P₄) (hP₅ : IsProjection P₅) :
    IsSelfAdjoint (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) := by
  change star (su5WeakT3 P₄ P₅ + su5Hypercharge P₁ P₂ P₃ P₄ P₅) = _
  rw [star_add, (isSelfAdjoint_su5WeakT3 hP₄ hP₅).star_eq,
    (isSelfAdjoint_su5Hypercharge hP₁ hP₂ hP₃ hP₄ hP₅).star_eq]; rfl

theorem posMap_su5WeakT3_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {P₄ P₅ : B.Alg} (hw45 : ω P₄ = ω P₅) :
    ω (su5WeakT3 P₄ P₅) = 0 := by
  simp [su5WeakT3, hw45]

theorem posMap_su5Hypercharge_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ P₃ P₄ P₅ : B.Alg}
    (hw12 : ω P₂ = ω P₁) (hw13 : ω P₃ = ω P₁) (hw14 : ω P₄ = ω P₁) (hw15 : ω P₅ = ω P₁) :
    ω (su5Hypercharge P₁ P₂ P₃ P₄ P₅) = 0 := by
  simp only [su5Hypercharge, map_add, map_smul, smul_eq_mul, hw12, hw13, hw14, hw15]
  ring

theorem posMap_su5ElectricCharge_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ P₃ P₄ P₅ : B.Alg}
    (hw12 : ω P₂ = ω P₁) (hw13 : ω P₃ = ω P₁) (hw14 : ω P₄ = ω P₁) (hw15 : ω P₅ = ω P₁) :
    ω (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) = 0 := by
  rw [su5ElectricCharge, map_add, posMap_su5WeakT3_eq_zero (hw14.trans hw15.symm),
    posMap_su5Hypercharge_eq_zero hw12 hw13 hw14 hw15, add_zero]

/-- Tracelessness `ω (Y_q + (1/2) • (P₄ + P₅)) = 0` on equal-weight color and doublet projections
forces the color-sector hypercharge ratio `ω Y_q / ω (P₁ + P₂ + P₃) = -1/3`. -/
theorem su5_charge_quantization {ω : B.Alg →ₚ[ℂ] ℂ} {Y_q P₁ P₂ P₃ P₄ P₅ : B.Alg}
    (hw1 : ω P₁ ≠ 0) (hw12 : ω P₂ = ω P₁) (hw13 : ω P₃ = ω P₁)
    (hw14 : ω P₄ = ω P₁) (hw15 : ω P₅ = ω P₁)
    (htr : ω (Y_q + ((1 + 1 : ℂ)⁻¹) • (P₄ + P₅)) = 0) :
    ω Y_q / ω (P₁ + P₂ + P₃) = -(1 : ℂ) / 3 := by
  have hY : ω Y_q = -ω P₁ := by
    rw [map_add, map_smul, map_add, hw14, hw15, smul_eq_mul] at htr
    have h1 : ((1 + 1 : ℂ)⁻¹) * (ω P₁ + ω P₁) = ω P₁ := by ring
    rw [h1] at htr
    exact eq_neg_of_add_eq_zero_left htr
  have hcol : ω (P₁ + P₂ + P₃) = (3 : ℂ) * ω P₁ := by
    rw [map_add, map_add, hw12, hw13]; ring
  rw [hY, hcol]
  field_simp [hw1]

theorem gnsNormSq_su5WeakT3 {ω : B.Alg →ₚ[ℂ] ℂ} {P₄ P₅ : B.Alg}
    (hP₄ : IsProjection P₄) (hP₅ : IsProjection P₅) (h45 : P₄ * P₅ = 0)
    (hw45 : ω P₅ = ω P₄) :
    gnsNormSq ω (su5WeakT3 P₄ P₅) = (1 / 2 : ℝ) * (ω P₄).re := by
  have h54 : P₅ * P₄ = 0 := by
    have h := congrArg star h45; simpa [star_mul, hP₄.2.star_eq, hP₅.2.star_eq] using h
  have hsq : star (su5WeakT3 P₄ P₅) * su5WeakT3 P₄ P₅ = ((1 / 4 : ℝ) : ℂ) • (P₄ + P₅) := by
    rw [(isSelfAdjoint_su5WeakT3 hP₄ hP₅).star_eq]
    unfold su5WeakT3
    rw [smul_mul_smul_comm]
    have hc : ((1 + 1 : ℂ)⁻¹) * ((1 + 1 : ℂ)⁻¹) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    congr 1
    simp only [sub_mul, mul_sub, hP₄.1, hP₅.1, h45, h54]
    abel
  unfold gnsNormSq
  rw [hsq, map_smul, map_add, hw45, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  ring

theorem gnsNormSq_su5Hypercharge {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ P₃ P₄ P₅ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂) (hP₃ : IsProjection P₃)
    (hP₄ : IsProjection P₄) (hP₅ : IsProjection P₅)
    (h12 : P₁ * P₂ = 0) (h13 : P₁ * P₃ = 0) (h14 : P₁ * P₄ = 0) (h15 : P₁ * P₅ = 0)
    (h23 : P₂ * P₃ = 0) (h24 : P₂ * P₄ = 0) (h25 : P₂ * P₅ = 0)
    (h34 : P₃ * P₄ = 0) (h35 : P₃ * P₅ = 0) (h45 : P₄ * P₅ = 0)
    (hw12 : ω P₂ = ω P₁) (hw13 : ω P₃ = ω P₁) (hw14 : ω P₄ = ω P₁) (hw15 : ω P₅ = ω P₁) :
    gnsNormSq ω (su5Hypercharge P₁ P₂ P₃ P₄ P₅) = (5 / 6 : ℝ) * (ω P₁).re := by
  have horth : ∀ {A B' : B.Alg}, IsProjection A → IsProjection B' → A * B' = 0 → B' * A = 0 :=
    fun hA hB hAB ↦ by
      have h := congrArg star hAB; simpa [star_mul, hA.2.star_eq, hB.2.star_eq] using h
  have h21 := horth hP₁ hP₂ h12; have h31 := horth hP₁ hP₃ h13; have h41 := horth hP₁ hP₄ h14
  have h51 := horth hP₁ hP₅ h15; have h32 := horth hP₂ hP₃ h23; have h42 := horth hP₂ hP₄ h24
  have h52 := horth hP₂ hP₅ h25; have h43 := horth hP₃ hP₄ h34; have h53 := horth hP₃ hP₅ h35
  have h54 := horth hP₄ hP₅ h45
  have hCsq : (P₁ + P₂ + P₃) * (P₁ + P₂ + P₃) = P₁ + P₂ + P₃ := by
    simp only [add_mul, mul_add, hP₁.1, hP₂.1, hP₃.1, h12, h21, h13, h31, h23, h32]; abel
  have hWsq : (P₄ + P₅) * (P₄ + P₅) = P₄ + P₅ := by
    simp only [add_mul, mul_add, hP₄.1, hP₅.1, h45, h54]; abel
  have hCW : (P₁ + P₂ + P₃) * (P₄ + P₅) = 0 := by
    simp only [add_mul, mul_add, h14, h15, h24, h25, h34, h35, add_zero]
  have hWC : (P₄ + P₅) * (P₁ + P₂ + P₃) = 0 := by
    simp only [add_mul, mul_add, h41, h42, h43, h51, h52, h53, add_zero]
  have hsq : star (su5Hypercharge P₁ P₂ P₃ P₄ P₅) * su5Hypercharge P₁ P₂ P₃ P₄ P₅ =
      ((1 / 9 : ℝ) : ℂ) • (P₁ + P₂ + P₃) + ((1 / 4 : ℝ) : ℂ) • (P₄ + P₅) := by
    rw [(isSelfAdjoint_su5Hypercharge hP₁ hP₂ hP₃ hP₄ hP₅).star_eq]
    unfold su5Hypercharge
    simp only [add_mul, mul_add, smul_mul_smul_comm, hCsq, hWsq, hCW, hWC, smul_zero, add_zero,
      zero_add]
    have hc1 : (-((1 + 1 + 1 : ℂ)⁻¹)) * (-((1 + 1 + 1 : ℂ)⁻¹)) = ((1 / 9 : ℝ) : ℂ) := by
      push_cast; ring
    have hc2 : ((1 + 1 : ℂ)⁻¹) * ((1 + 1 : ℂ)⁻¹) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hc1, hc2]
  unfold gnsNormSq
  rw [hsq, map_add, map_smul, map_smul, map_add, map_add, map_add, hw12, hw13, hw14, hw15,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, zero_mul, sub_zero, Complex.add_re, Complex.add_re]
  ring

theorem gnsNormSq_su5ElectricCharge {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ P₃ P₄ P₅ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂) (hP₃ : IsProjection P₃)
    (hP₄ : IsProjection P₄) (hP₅ : IsProjection P₅)
    (h12 : P₁ * P₂ = 0) (h13 : P₁ * P₃ = 0) (h14 : P₁ * P₄ = 0)
    (h23 : P₂ * P₃ = 0) (h24 : P₂ * P₄ = 0) (h34 : P₃ * P₄ = 0)
    (hw12 : ω P₂ = ω P₁) (hw13 : ω P₃ = ω P₁) (hw14 : ω P₄ = ω P₁) :
    gnsNormSq ω (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) = (4 / 3 : ℝ) * (ω P₁).re := by
  have horth : ∀ {A B' : B.Alg}, IsProjection A → IsProjection B' → A * B' = 0 → B' * A = 0 :=
    fun hA hB hAB ↦ by
      have h := congrArg star hAB; simpa [star_mul, hA.2.star_eq, hB.2.star_eq] using h
  have h21 := horth hP₁ hP₂ h12; have h31 := horth hP₁ hP₃ h13; have h41 := horth hP₁ hP₄ h14
  have h32 := horth hP₂ hP₃ h23; have h42 := horth hP₂ hP₄ h24; have h43 := horth hP₃ hP₄ h34
  have hCsq : (P₁ + P₂ + P₃) * (P₁ + P₂ + P₃) = P₁ + P₂ + P₃ := by
    simp only [add_mul, mul_add, hP₁.1, hP₂.1, hP₃.1, h12, h21, h13, h31, h23, h32]; abel
  have hC4 : (P₁ + P₂ + P₃) * P₄ = 0 := by simp only [add_mul, h14, h24, h34, add_zero]
  have h4C : P₄ * (P₁ + P₂ + P₃) = 0 := by simp only [mul_add, h41, h42, h43, add_zero]
  have hsq : star (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) * su5ElectricCharge P₁ P₂ P₃ P₄ P₅ =
      ((1 / 9 : ℝ) : ℂ) • (P₁ + P₂ + P₃) + P₄ := by
    rw [(isSelfAdjoint_su5ElectricCharge hP₁ hP₂ hP₃ hP₄ hP₅).star_eq, su5ElectricCharge_eq]
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      hCsq, hP₄.1, hC4, h4C, smul_zero, add_zero, zero_add]
    have hc1 : (-((1 + 1 + 1 : ℂ)⁻¹)) * (-((1 + 1 + 1 : ℂ)⁻¹)) = ((1 / 9 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc1]
  unfold gnsNormSq
  rw [hsq, map_add, map_smul, map_add, map_add, hw12, hw13, hw14, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.add_re]
  ring

/-- GUT hypercharge normalization constant `k₁ = gnsNormSq ω Y / gnsNormSq ω T₃ = 5 / 3`,
independent of the projection weight `ω P₁`. -/
theorem su5_gut_hypercharge_norm {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ P₃ P₄ P₅ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂) (hP₃ : IsProjection P₃)
    (hP₄ : IsProjection P₄) (hP₅ : IsProjection P₅)
    (h12 : P₁ * P₂ = 0) (h13 : P₁ * P₃ = 0) (h14 : P₁ * P₄ = 0) (h15 : P₁ * P₅ = 0)
    (h23 : P₂ * P₃ = 0) (h24 : P₂ * P₄ = 0) (h25 : P₂ * P₅ = 0)
    (h34 : P₃ * P₄ = 0) (h35 : P₃ * P₅ = 0) (h45 : P₄ * P₅ = 0)
    (hw1 : (ω P₁).re ≠ 0) (hw12 : ω P₂ = ω P₁) (hw13 : ω P₃ = ω P₁)
    (hw14 : ω P₄ = ω P₁) (hw15 : ω P₅ = ω P₁) :
    gnsNormSq ω (su5Hypercharge P₁ P₂ P₃ P₄ P₅) / gnsNormSq ω (su5WeakT3 P₄ P₅) = 5 / 3 := by
  rw [gnsNormSq_su5Hypercharge hP₁ hP₂ hP₃ hP₄ hP₅ h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      hw12 hw13 hw14 hw15,
    gnsNormSq_su5WeakT3 hP₄ hP₅ h45 (hw15.trans hw14.symm), hw14]
  field_simp [hw1]; norm_num

/-- Tree-level Weinberg angle `sin² θ_W = gnsNormSq ω T₃ / gnsNormSq ω Q = 3 / 8` and
Pythagorean orthogonality `gnsNormSq ω Q = gnsNormSq ω T₃ + gnsNormSq ω Y`, independent of the
projection weight `ω P₁`. -/
theorem su5_weinberg_angle {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ P₃ P₄ P₅ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂) (hP₃ : IsProjection P₃)
    (hP₄ : IsProjection P₄) (hP₅ : IsProjection P₅)
    (h12 : P₁ * P₂ = 0) (h13 : P₁ * P₃ = 0) (h14 : P₁ * P₄ = 0) (h15 : P₁ * P₅ = 0)
    (h23 : P₂ * P₃ = 0) (h24 : P₂ * P₄ = 0) (h25 : P₂ * P₅ = 0)
    (h34 : P₃ * P₄ = 0) (h35 : P₃ * P₅ = 0) (h45 : P₄ * P₅ = 0)
    (hw1 : (ω P₁).re ≠ 0) (hw12 : ω P₂ = ω P₁) (hw13 : ω P₃ = ω P₁)
    (hw14 : ω P₄ = ω P₁) (hw15 : ω P₅ = ω P₁) :
    gnsNormSq ω (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) =
      gnsNormSq ω (su5WeakT3 P₄ P₅) + gnsNormSq ω (su5Hypercharge P₁ P₂ P₃ P₄ P₅) ∧
    gnsNormSq ω (su5WeakT3 P₄ P₅) / gnsNormSq ω (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) = 3 / 8 := by
  have hT3 := gnsNormSq_su5WeakT3 hP₄ hP₅ h45 (hw15.trans hw14.symm)
  have hY := gnsNormSq_su5Hypercharge hP₁ hP₂ hP₃ hP₄ hP₅ h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    hw12 hw13 hw14 hw15
  have hQ := gnsNormSq_su5ElectricCharge hP₁ hP₂ hP₃ hP₄ hP₅ h12 h13 h14 h23 h24 h34
    hw12 hw13 hw14
  rw [hw14] at hT3
  refine ⟨by rw [hQ, hT3, hY]; ring, ?_⟩
  rw [hT3, hQ]
  field_simp [hw1]; norm_num

/-- Both `sin² θ_W` and `k₁` ratios are invariant under positive rescaling `((‖s‖ : ℝ) : ℂ) • ·`
for any nonzero `s : B.Alg`. -/
theorem su5_ratios_rescale (ω : B.Alg →ₚ[ℂ] ℂ) {s : B.Alg} (hs : s ≠ 0) (P₁ P₂ P₃ P₄ P₅ : B.Alg) :
    gnsNormSq ω (((‖s‖ : ℝ) : ℂ) • su5WeakT3 P₄ P₅) /
        gnsNormSq ω (((‖s‖ : ℝ) : ℂ) • su5ElectricCharge P₁ P₂ P₃ P₄ P₅) =
      gnsNormSq ω (su5WeakT3 P₄ P₅) / gnsNormSq ω (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) ∧
    gnsNormSq ω (((‖s‖ : ℝ) : ℂ) • su5Hypercharge P₁ P₂ P₃ P₄ P₅) /
        gnsNormSq ω (((‖s‖ : ℝ) : ℂ) • su5WeakT3 P₄ P₅) =
      gnsNormSq ω (su5Hypercharge P₁ P₂ P₃ P₄ P₅) / gnsNormSq ω (su5WeakT3 P₄ P₅) := by
  have hne : ‖s‖ * ‖s‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hs) (norm_ne_zero_iff.mpr hs)
  rw [gnsNormSq_rescale, gnsNormSq_rescale, gnsNormSq_rescale]
  exact ⟨mul_div_mul_left _ _ hne, mul_div_mul_left _ _ hne⟩

/-- Both `sin² θ_W` and `k₁` ratios are invariant under any `ω`-preserving `*-endomorphism` `Φ`
(including `scaleShift s₁ s₂` and `heisenbergEvol H hH`). -/
theorem su5_ratios_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (P₁ P₂ P₃ P₄ P₅ : B.Alg) :
    gnsNormSq ω (su5WeakT3 (Φ P₄) (Φ P₅)) /
        gnsNormSq ω (su5ElectricCharge (Φ P₁) (Φ P₂) (Φ P₃) (Φ P₄) (Φ P₅)) =
      gnsNormSq ω (su5WeakT3 P₄ P₅) / gnsNormSq ω (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) ∧
    gnsNormSq ω (su5Hypercharge (Φ P₁) (Φ P₂) (Φ P₃) (Φ P₄) (Φ P₅)) /
        gnsNormSq ω (su5WeakT3 (Φ P₄) (Φ P₅)) =
      gnsNormSq ω (su5Hypercharge P₁ P₂ P₃ P₄ P₅) / gnsNormSq ω (su5WeakT3 P₄ P₅) := by
  have hT3 : su5WeakT3 (Φ P₄) (Φ P₅) = Φ (su5WeakT3 P₄ P₅) := by
    simp only [su5WeakT3, map_smul, map_sub]
  have hY : su5Hypercharge (Φ P₁) (Φ P₂) (Φ P₃) (Φ P₄) (Φ P₅) =
      Φ (su5Hypercharge P₁ P₂ P₃ P₄ P₅) := by
    simp only [su5Hypercharge, map_add, map_smul]
  have hQ : su5ElectricCharge (Φ P₁) (Φ P₂) (Φ P₃) (Φ P₄) (Φ P₅) =
      Φ (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) := by
    rw [su5ElectricCharge, hT3, hY, ← map_add]; rfl
  rw [hT3, hY, hQ, gnsNormSq_starAlgHom_of_invariant hinv, gnsNormSq_starAlgHom_of_invariant hinv,
    gnsNormSq_starAlgHom_of_invariant hinv]
  exact ⟨rfl, rfl⟩

/-- Projection-weight-normalized traceless hypercharge
`(-(ω P_A)⁻¹ * ω P₄) • P_A + (1/2) • (P₄ + P₅)` for any orthogonal block `P_A` and doublet
`(P₄, P₅)`. -/
noncomputable def gutHypercharge (ω : B.Alg →ₚ[ℂ] ℂ) (P_A P₄ P₅ : B.Alg) : B.Alg :=
  (-(ω P₄ / ω P_A)) • P_A + ((1 + 1 : ℂ)⁻¹) • (P₄ + P₅)

/-- Electric charge `T₃ + gutHypercharge ω P_A P₄ P₅`. -/
noncomputable def gutElectricCharge (ω : B.Alg →ₚ[ℂ] ℂ) (P_A P₄ P₅ : B.Alg) : B.Alg :=
  su5WeakT3 P₄ P₅ + gutHypercharge ω P_A P₄ P₅

private theorem posMap_proj_eq_ofReal (ω : B.Alg →ₚ[ℂ] ℂ) {P : B.Alg} (hP : IsProjection P) :
    ω P = ((ω P).re : ℂ) := by
  have hnn : (0 : B.Alg) ≤ P := by
    have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
    rw [← hsq]; exact star_mul_self_nonneg P
  have him : (ω P).im = 0 := (Complex.nonneg_iff.mp (ω.map_nonneg hnn)).2.symm
  exact Complex.ext rfl him

theorem gutElectricCharge_eq (ω : B.Alg →ₚ[ℂ] ℂ) (P_A P₄ P₅ : B.Alg) :
    gutElectricCharge ω P_A P₄ P₅ = (-(ω P₄ / ω P_A)) • P_A + P₄ := by
  unfold gutElectricCharge su5WeakT3 gutHypercharge
  have h4 : ((1 + 1 : ℂ)⁻¹) • (P₄ - P₅) + ((1 + 1 : ℂ)⁻¹) • (P₄ + P₅) = P₄ := by
    rw [← smul_add]
    have hsum : (P₄ - P₅) + (P₄ + P₅) = (2 : ℂ) • P₄ := by rw [two_smul]; abel
    rw [hsum, smul_smul]; norm_num
  calc ((1 + 1 : ℂ)⁻¹) • (P₄ - P₅) + ((-(ω P₄ / ω P_A)) • P_A + ((1 + 1 : ℂ)⁻¹) • (P₄ + P₅))
      = (-(ω P₄ / ω P_A)) • P_A + (((1 + 1 : ℂ)⁻¹) • (P₄ - P₅) + ((1 + 1 : ℂ)⁻¹) • (P₄ + P₅)) := by
        abel
    _ = (-(ω P₄ / ω P_A)) • P_A + P₄ := by rw [h4]

theorem posMap_gutHypercharge_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {P_A P₄ P₅ : B.Alg}
    (hA : ω P_A ≠ 0) (hw45 : ω P₅ = ω P₄) :
    ω (gutHypercharge ω P_A P₄ P₅) = 0 := by
  unfold gutHypercharge
  rw [map_add, map_smul, map_smul, map_add, hw45, smul_eq_mul, smul_eq_mul]
  field_simp [hA]
  ring

/-- For any orthogonal projections `(P_A, P₄, P₅)` with `0 < (ω P_A).re`, `0 < (ω P₄).re`, and
`ω P₅ = ω P₄`, the ratios `k₁` and `sin² θ_W` depend only on the continuous weight ratio
`(ω P_A).re / (ω P₄).re`, satisfy universal bounds `1 < k₁` and `0 < sin² θ_W < 1/2`, and satisfy
`sin² θ_W = 3/8 ↔ (ω P_A).re = 3 * (ω P₄).re`. -/
theorem gut_weight_ratio_laws {ω : B.Alg →ₚ[ℂ] ℂ} {P_A P₄ P₅ : B.Alg}
    (hPA : IsProjection P_A) (hP₄ : IsProjection P₄) (hP₅ : IsProjection P₅)
    (hA4 : P_A * P₄ = 0) (hA5 : P_A * P₅ = 0) (h45 : P₄ * P₅ = 0)
    (hApos : 0 < (ω P_A).re) (h4pos : 0 < (ω P₄).re) (hw45 : ω P₅ = ω P₄) :
    let pA : ℝ := (ω P_A).re
    let pw : ℝ := (ω P₄).re
    gnsNormSq ω (gutElectricCharge ω P_A P₄ P₅) =
      gnsNormSq ω (su5WeakT3 P₄ P₅) + gnsNormSq ω (gutHypercharge ω P_A P₄ P₅) ∧
    gnsNormSq ω (gutHypercharge ω P_A P₄ P₅) / gnsNormSq ω (su5WeakT3 P₄ P₅) = 1 + 2 * pw / pA ∧
    gnsNormSq ω (su5WeakT3 P₄ P₅) / gnsNormSq ω (gutElectricCharge ω P_A P₄ P₅) =
      pA / (2 * (pA + pw)) ∧
    1 < gnsNormSq ω (gutHypercharge ω P_A P₄ P₅) / gnsNormSq ω (su5WeakT3 P₄ P₅) ∧
    0 < gnsNormSq ω (su5WeakT3 P₄ P₅) / gnsNormSq ω (gutElectricCharge ω P_A P₄ P₅) ∧
    gnsNormSq ω (su5WeakT3 P₄ P₅) / gnsNormSq ω (gutElectricCharge ω P_A P₄ P₅) < 1 / 2 ∧
    (gnsNormSq ω (su5WeakT3 P₄ P₅) / gnsNormSq ω (gutElectricCharge ω P_A P₄ P₅) = 3 / 8 ↔
      pA = 3 * pw) := by
  have h4A : P₄ * P_A = 0 := by
    have h := congrArg star hA4; simpa [star_mul, hPA.2.star_eq, hP₄.2.star_eq] using h
  have h5A : P₅ * P_A = 0 := by
    have h := congrArg star hA5; simpa [star_mul, hPA.2.star_eq, hP₅.2.star_eq] using h
  have h54 : P₅ * P₄ = 0 := by
    have h := congrArg star h45; simpa [star_mul, hP₄.2.star_eq, hP₅.2.star_eq] using h
  have hωA : ω P_A = ((ω P_A).re : ℂ) := posMap_proj_eq_ofReal ω hPA
  have hω4 : ω P₄ = ((ω P₄).re : ℂ) := posMap_proj_eq_ofReal ω hP₄
  have hrat : -(ω P₄ / ω P_A) = ((-(ω P₄).re / (ω P_A).re : ℝ) : ℂ) := by
    conv_lhs => rw [hω4, hωA]
    push_cast; ring
  have hrat_s : star (-(ω P₄ / ω P_A)) = -(ω P₄ / ω P_A) := by
    rw [hrat, Complex.star_def, Complex.conj_ofReal]
  have h2s : star ((1 + 1 : ℂ)⁻¹) = (1 + 1 : ℂ)⁻¹ := by rw [star_inv₀, star_add, star_one]
  have hYsa : IsSelfAdjoint (gutHypercharge ω P_A P₄ P₅) := by
    unfold gutHypercharge; change star _ = _
    rw [star_add, star_smul, star_smul, hrat_s, h2s, star_add,
      hPA.2.star_eq, hP₄.2.star_eq, hP₅.2.star_eq]
  have hQsa : IsSelfAdjoint (gutElectricCharge ω P_A P₄ P₅) := by
    change star _ = _
    rw [gutElectricCharge_eq, star_add, star_smul, hrat_s, hPA.2.star_eq, hP₄.2.star_eq]
  have hWsq : (P₄ + P₅) * (P₄ + P₅) = P₄ + P₅ := by
    simp only [add_mul, mul_add, hP₄.1, hP₅.1, h45, h54]; abel
  have hAW : P_A * (P₄ + P₅) = 0 := by rw [mul_add, hA4, hA5, add_zero]
  have hWA : (P₄ + P₅) * P_A = 0 := by rw [add_mul, h4A, h5A, add_zero]
  have hAne : (ω P_A).re ≠ 0 := ne_of_gt hApos
  have h4ne : (ω P₄).re ≠ 0 := ne_of_gt h4pos
  have hT3 : gnsNormSq ω (su5WeakT3 P₄ P₅) = (1 / 2 : ℝ) * (ω P₄).re :=
    gnsNormSq_su5WeakT3 hP₄ hP₅ h45 hw45
  have hY : gnsNormSq ω (gutHypercharge ω P_A P₄ P₅) =
      (ω P₄).re * (ω P₄).re / (ω P_A).re + (1 / 2 : ℝ) * (ω P₄).re := by
    have hsq : star (gutHypercharge ω P_A P₄ P₅) * gutHypercharge ω P_A P₄ P₅ =
        (((-(ω P₄).re / (ω P_A).re) * (-(ω P₄).re / (ω P_A).re) : ℝ) : ℂ) • P_A +
          ((1 / 4 : ℝ) : ℂ) • (P₄ + P₅) := by
      rw [hYsa.star_eq]; unfold gutHypercharge
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm, hPA.1, hWsq, hAW, hWA, smul_zero, smul_zero, add_zero, zero_add, hrat]
      have hc2 : ((1 + 1 : ℂ)⁻¹) * ((1 + 1 : ℂ)⁻¹) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [← Complex.ofReal_mul, hc2]
    unfold gnsNormSq
    rw [hsq, map_add, map_smul, map_smul, map_add, hw45, smul_eq_mul, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_mul, sub_zero, Complex.add_re]
    field_simp [hAne]
    ring
  have hQ : gnsNormSq ω (gutElectricCharge ω P_A P₄ P₅) =
      (ω P₄).re * (ω P₄).re / (ω P_A).re + (ω P₄).re := by
    have hsq : star (gutElectricCharge ω P_A P₄ P₅) * gutElectricCharge ω P_A P₄ P₅ =
        (((-(ω P₄).re / (ω P_A).re) * (-(ω P₄).re / (ω P_A).re) : ℝ) : ℂ) • P_A + P₄ := by
      rw [hQsa.star_eq, gutElectricCharge_eq]
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        hPA.1, hP₄.1, hA4, h4A, smul_zero, add_zero, zero_add, hrat,
        ← Complex.ofReal_mul]
    unfold gnsNormSq
    rw [hsq, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hAne]
  have hk1 : gnsNormSq ω (gutHypercharge ω P_A P₄ P₅) / gnsNormSq ω (su5WeakT3 P₄ P₅) =
      1 + 2 * (ω P₄).re / (ω P_A).re := by
    rw [hY, hT3]; field_simp [hAne, h4ne]; ring
  have hsw : gnsNormSq ω (su5WeakT3 P₄ P₅) / gnsNormSq ω (gutElectricCharge ω P_A P₄ P₅) =
      (ω P_A).re / (2 * ((ω P_A).re + (ω P₄).re)) := by
    have hsum_ne : (ω P_A).re + (ω P₄).re ≠ 0 := ne_of_gt (add_pos hApos h4pos)
    rw [hT3, hQ]; field_simp [hAne, h4ne, hsum_ne]; ring
  refine ⟨by rw [hQ, hT3, hY]; ring, hk1, hsw, ?_, ?_, ?_, ?_⟩
  · rw [hk1]
    have hpos : 0 < 2 * (ω P₄).re / (ω P_A).re := div_pos (by linarith) hApos
    linarith
  · rw [hsw]
    exact div_pos hApos (by linarith)
  · rw [hsw, div_lt_div_iff₀ (by linarith : 0 < 2 * ((ω P_A).re + (ω P₄).re)) (by norm_num)]
    linarith
  · rw [hsw]
    have hden : 0 < 2 * ((ω P_A).re + (ω P₄).re) := by linarith
    rw [div_eq_div_iff (ne_of_gt hden) (by norm_num : (8 : ℝ) ≠ 0)]
    constructor <;> intro h <;> linarith

/-- Hypercharge, electric charge, and all coupling ratios are invariant under any `ω`-preserving
`*-endomorphism` `Φ` (including `scaleShift s₁ s₂` and `heisenbergEvol H hH`). -/
theorem gut_ratios_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (P_A P₄ P₅ : B.Alg) :
    gutHypercharge ω (Φ P_A) (Φ P₄) (Φ P₅) = Φ (gutHypercharge ω P_A P₄ P₅) ∧
    gutElectricCharge ω (Φ P_A) (Φ P₄) (Φ P₅) = Φ (gutElectricCharge ω P_A P₄ P₅) ∧
    gnsNormSq ω (su5WeakT3 (Φ P₄) (Φ P₅)) /
        gnsNormSq ω (gutElectricCharge ω (Φ P_A) (Φ P₄) (Φ P₅)) =
      gnsNormSq ω (su5WeakT3 P₄ P₅) / gnsNormSq ω (gutElectricCharge ω P_A P₄ P₅) := by
  have hT3 : su5WeakT3 (Φ P₄) (Φ P₅) = Φ (su5WeakT3 P₄ P₅) := by
    simp only [su5WeakT3, map_smul, map_sub]
  have hY : gutHypercharge ω (Φ P_A) (Φ P₄) (Φ P₅) = Φ (gutHypercharge ω P_A P₄ P₅) := by
    simp only [gutHypercharge, hinv, map_add, map_smul]
  have hQ : gutElectricCharge ω (Φ P_A) (Φ P₄) (Φ P₅) = Φ (gutElectricCharge ω P_A P₄ P₅) := by
    rw [gutElectricCharge, hT3, hY, ← map_add]; rfl
  refine ⟨hY, hQ, ?_⟩
  rw [hT3, hQ, gnsNormSq_starAlgHom_of_invariant hinv, gnsNormSq_starAlgHom_of_invariant hinv]

/-- Traceless hypercharge `P_B - (ω P_B / ω P_A) • P_A` for any two orthogonal projections
`(P_A, P_B)`. -/
noncomputable def blockHypercharge (ω : B.Alg →ₚ[ℂ] ℂ) (P_A P_B : B.Alg) : B.Alg :=
  P_B - (ω P_B / ω P_A) • P_A

/-- Mixing angle `gnsNormSq ω T / gnsNormSq ω (T + Y)` for any generators `T, Y`. -/
noncomputable def mixingAngle (ω : B.Alg →ₚ[ℂ] ℂ) (T Y : B.Alg) : ℝ :=
  gnsNormSq ω T / gnsNormSq ω (T + Y)

/-- Normalization ratio `gnsNormSq ω Y / gnsNormSq ω T` for any generators `T, Y`. -/
noncomputable def normRatio (ω : B.Alg →ₚ[ℂ] ℂ) (T Y : B.Alg) : ℝ :=
  gnsNormSq ω Y / gnsNormSq ω T

theorem gnsNormSq_add_of_ortho {ω : B.Alg →ₚ[ℂ] ℂ} {T Y : B.Alg}
    (hT : IsSelfAdjoint T) (hY : IsSelfAdjoint Y) (horth : (ω (T * Y)).re = 0) :
    gnsNormSq ω (T + Y) = gnsNormSq ω T + gnsNormSq ω Y := by
  rw [gnsNormSq_add_eq ω hT hY, horth]; ring

/-- For any two orthogonal projections `P_A, P_B` (`P_A * P_B = 0`, `0 < (ω P_A).re`,
`0 < (ω P_B).re`) and any traceless self-adjoint involution `T` supported on `P_B` (`T * T = P_B`,
`T * P_B = T`, `ω T = 0`), `Y = blockHypercharge ω P_A P_B` is traceless and `ω`-orthogonal to `T`,
with `normRatio ω T Y = 1 + p_B / p_A`,
`mixingAngle ω T Y = p_A / (2 * p_A + p_B) = 1 / (1 + normRatio ω T Y)`, universal bounds
`1 < normRatio ω T Y` and `0 < mixingAngle ω T Y < 1/2`, and
`mixingAngle ω T Y = 3/8 ↔ 2 * p_A = 3 * p_B`. -/
theorem block_mixing_laws {ω : B.Alg →ₚ[ℂ] ℂ} {P_A P_B T : B.Alg}
    (hPA : IsProjection P_A) (hPB : IsProjection P_B) (hAB : P_A * P_B = 0)
    (hApos : 0 < (ω P_A).re) (hBpos : 0 < (ω P_B).re)
    (hTsa : IsSelfAdjoint T) (hTsq : T * T = P_B) (hTsupp : T * P_B = T) (hTtr : ω T = 0) :
    let Y : B.Alg := blockHypercharge ω P_A P_B
    let pA : ℝ := (ω P_A).re
    let pB : ℝ := (ω P_B).re
    ω Y = 0 ∧
    (ω (T * Y)).re = 0 ∧
    gnsNormSq ω (T + Y) = gnsNormSq ω T + gnsNormSq ω Y ∧
    normRatio ω T Y = 1 + pB / pA ∧
    mixingAngle ω T Y = pA / (2 * pA + pB) ∧
    mixingAngle ω T Y = 1 / (1 + normRatio ω T Y) ∧
    1 < normRatio ω T Y ∧
    0 < mixingAngle ω T Y ∧
    mixingAngle ω T Y < 1 / 2 ∧
    (mixingAngle ω T Y = 3 / 8 ↔ 2 * pA = 3 * pB) := by
  have hBA : P_B * P_A = 0 := by
    have h := congrArg star hAB; simpa [star_mul, hPA.2.star_eq, hPB.2.star_eq] using h
  have hωA : ω P_A = ((ω P_A).re : ℂ) := posMap_proj_eq_ofReal ω hPA
  have hωB : ω P_B = ((ω P_B).re : ℂ) := posMap_proj_eq_ofReal ω hPB
  have hAne : (ω P_A).re ≠ 0 := ne_of_gt hApos
  have hBne : (ω P_B).re ≠ 0 := ne_of_gt hBpos
  have hωA_ne : ω P_A ≠ 0 := by rw [hωA]; exact Complex.ofReal_ne_zero.mpr hAne
  have hrat : ω P_B / ω P_A = (((ω P_B).re / (ω P_A).re : ℝ) : ℂ) := by
    conv_lhs => rw [hωB, hωA]
    push_cast; rfl
  have hrat_s : star (ω P_B / ω P_A) = ω P_B / ω P_A := by
    rw [hrat, Complex.star_def, Complex.conj_ofReal]
  have hYsa : IsSelfAdjoint (blockHypercharge ω P_A P_B) := by
    unfold blockHypercharge; change star _ = _
    rw [star_sub, star_smul, hrat_s, hPB.2.star_eq, hPA.2.star_eq]
  have hωY : ω (blockHypercharge ω P_A P_B) = 0 := by
    unfold blockHypercharge
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hωA_ne, sub_self]
  have hTA : T * P_A = 0 := by
    calc T * P_A = (T * P_B) * P_A := by rw [hTsupp]
      _ = T * (P_B * P_A) := by rw [mul_assoc]
      _ = 0 := by rw [hBA, mul_zero]
  have hTY : T * blockHypercharge ω P_A P_B = T := by
    unfold blockHypercharge
    rw [mul_sub, mul_smul_comm, hTsupp, hTA, smul_zero, sub_zero]
  have horth : (ω (T * blockHypercharge ω P_A P_B)).re = 0 := by
    rw [hTY, hTtr, Complex.zero_re]
  have hpyth : gnsNormSq ω (T + blockHypercharge ω P_A P_B) =
      gnsNormSq ω T + gnsNormSq ω (blockHypercharge ω P_A P_B) :=
    gnsNormSq_add_of_ortho hTsa hYsa horth
  have hTnorm : gnsNormSq ω T = (ω P_B).re := by
    unfold gnsNormSq; rw [hTsa.star_eq, hTsq]
  have hYnorm : gnsNormSq ω (blockHypercharge ω P_A P_B) =
      (ω P_B).re + (ω P_B).re * (ω P_B).re / (ω P_A).re := by
    have hsq : star (blockHypercharge ω P_A P_B) * blockHypercharge ω P_A P_B =
        P_B + (((ω P_B).re / (ω P_A).re * ((ω P_B).re / (ω P_A).re) : ℝ) : ℂ) • P_A := by
      rw [hYsa.star_eq]; unfold blockHypercharge
      rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        hPB.1, hPA.1, hBA, hAB, smul_zero, sub_zero, zero_sub, sub_neg_eq_add, hrat,
        ← Complex.ofReal_mul]
    unfold gnsNormSq
    rw [hsq, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hAne]
  have hk1 : normRatio ω T (blockHypercharge ω P_A P_B) = 1 + (ω P_B).re / (ω P_A).re := by
    unfold normRatio; rw [hYnorm, hTnorm]; field_simp [hAne, hBne]
  have hden_pos : 0 < 2 * (ω P_A).re + (ω P_B).re := by linarith
  have hden_ne : 2 * (ω P_A).re + (ω P_B).re ≠ 0 := ne_of_gt hden_pos
  have hsw : mixingAngle ω T (blockHypercharge ω P_A P_B) =
      (ω P_A).re / (2 * (ω P_A).re + (ω P_B).re) := by
    unfold mixingAngle; rw [hpyth, hTnorm, hYnorm]; field_simp [hAne, hBne, hden_ne]; ring
  have hrel : mixingAngle ω T (blockHypercharge ω P_A P_B) =
      1 / (1 + normRatio ω T (blockHypercharge ω P_A P_B)) := by
    rw [hsw, hk1]; field_simp [hAne, hden_ne]; ring
  refine ⟨hωY, horth, hpyth, hk1, hsw, hrel, ?_, ?_, ?_, ?_⟩
  · rw [hk1]; have hpos : 0 < (ω P_B).re / (ω P_A).re := div_pos hBpos hApos; linarith
  · rw [hsw]; exact div_pos hApos hden_pos
  · rw [hsw, div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
  · rw [hsw, div_eq_div_iff hden_ne (by norm_num : (8 : ℝ) ≠ 0)]
    constructor <;> intro h <;> linarith

/-- `blockHypercharge`, `normRatio`, and `mixingAngle` are invariant under any `ω`-preserving
`*-endomorphism` `Φ` (including `scaleShift s₁ s₂` and `heisenbergEvol H hH`). -/
theorem block_mixing_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (P_A P_B T : B.Alg) :
    blockHypercharge ω (Φ P_A) (Φ P_B) = Φ (blockHypercharge ω P_A P_B) ∧
    normRatio ω (Φ T) (blockHypercharge ω (Φ P_A) (Φ P_B)) =
      normRatio ω T (blockHypercharge ω P_A P_B) ∧
    mixingAngle ω (Φ T) (blockHypercharge ω (Φ P_A) (Φ P_B)) =
      mixingAngle ω T (blockHypercharge ω P_A P_B) := by
  have hY : blockHypercharge ω (Φ P_A) (Φ P_B) = Φ (blockHypercharge ω P_A P_B) := by
    simp only [blockHypercharge, hinv, map_sub, map_smul]
  refine ⟨hY, ?_, ?_⟩
  · unfold normRatio
    rw [hY, gnsNormSq_starAlgHom_of_invariant hinv, gnsNormSq_starAlgHom_of_invariant hinv]
  · unfold mixingAngle
    rw [hY, ← map_add, gnsNormSq_starAlgHom_of_invariant hinv,
      gnsNormSq_starAlgHom_of_invariant hinv]

end GeneralSU5

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a faithful scale-invariant state `ω`, a binary Cuntz splitting
`(s₁, s₂)`, and five equal-weight orthogonal centralizer projections `(P₁, P₂, P₃, P₄, P₅)` carrying
the Georgi–Glashow `su(5)` algebra (color `su(3)` generators `G₁, G₂`, weak `su(2)_L` generators
`W₁, W₂`, off-diagonal leptoquark generator `X₁₄` bridging color and weak with
`0 < ymAction ω G₁ X₁₄`, hypercharge `Y`, and electric charge `Q = T₃ + Y`) and witnessing exact
charge quantization (`-1/3`), `k₁ = 5 / 3`, `sin² θ_W = 3 / 8`, gauge coupling unification
`ymAction ω G₁ G₂ / ymAction ω W₁ W₂ = 1`, and invariance under `scaleShift` and
`heisenbergEvol`. -/
theorem exists_su5_gut_constants_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ P₁ P₂ P₃ P₄ P₅ G₁ G₂ W₁ W₂ X₁₄ : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      (∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x) ∧
      IsProjection P₁ ∧ IsProjection P₂ ∧ IsProjection P₃ ∧ IsProjection P₄ ∧ IsProjection P₅ ∧
      P₁ ∈ stateCentralizer ω ∧ P₂ ∈ stateCentralizer ω ∧ P₃ ∈ stateCentralizer ω ∧
      P₄ ∈ stateCentralizer ω ∧ P₅ ∈ stateCentralizer ω ∧
      G₁ ∈ stateCentralizer ω ∧ G₂ ∈ stateCentralizer ω ∧
      W₁ ∈ stateCentralizer ω ∧ W₂ ∈ stateCentralizer ω ∧ X₁₄ ∈ stateCentralizer ω ∧
      ω (su5WeakT3 P₄ P₅) = 0 ∧
      ω (su5Hypercharge P₁ P₂ P₃ P₄ P₅) = 0 ∧
      ω (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) = 0 ∧
      (∀ Y_q : B.Alg, ω (Y_q + ((1 + 1 : ℂ)⁻¹) • (P₄ + P₅)) = 0 →
        ω Y_q / ω (P₁ + P₂ + P₃) = -(1 : ℂ) / 3) ∧
      gnsNormSq ω (su5Hypercharge P₁ P₂ P₃ P₄ P₅) / gnsNormSq ω (su5WeakT3 P₄ P₅) = 5 / 3 ∧
      gnsNormSq ω (su5WeakT3 P₄ P₅) / gnsNormSq ω (su5ElectricCharge P₁ P₂ P₃ P₄ P₅) = 3 / 8 ∧
      ymAction ω G₁ G₂ / ymAction ω W₁ W₂ = 1 ∧
      fieldStrength G₁ W₁ = 0 ∧
      0 < ymAction ω G₁ X₁₄ ∧
      gnsNormSq ω (su5WeakT3 (scaleShift s₁ s₂ P₄) (scaleShift s₁ s₂ P₅)) /
        gnsNormSq ω (su5ElectricCharge (scaleShift s₁ s₂ P₁) (scaleShift s₁ s₂ P₂)
          (scaleShift s₁ s₂ P₃) (scaleShift s₁ s₂ P₄) (scaleShift s₁ s₂ P₅)) = 3 / 8 := by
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
  -- Five equal-weight 3-step Cuntz isometries (each with ω (tᵢ * star tᵢ) = 1/8)
  let t₁ : B.Alg := s₁ * s₁ * s₁
  let t₂ : B.Alg := s₁ * s₁ * s₂
  let t₃ : B.Alg := s₁ * s₂ * s₁
  let t₄ : B.Alg := s₁ * s₂ * s₂
  let t₅ : B.Alg := s₂ * s₁ * s₁
  have h_iso : ∀ {a b c : B.Alg}, star a * a = 1 → star b * b = 1 → star c * c = 1 →
      star (a * b * c) * (a * b * c) = 1 := fun {a b c} ha hb hc ↦ by
    calc star (a * b * c) * (a * b * c)
        = star c * (star b * (star a * a) * b) * c := by simp only [star_mul, mul_assoc]
      _ = 1 := by rw [ha, mul_one, hb, mul_one, hc]
  have ht1 : star t₁ * t₁ = 1 := h_iso h1 h1 h1
  have ht2 : star t₂ * t₂ = 1 := h_iso h1 h1 h2
  have ht3 : star t₃ * t₃ = 1 := h_iso h1 h2 h1
  have ht4 : star t₄ * t₄ = 1 := h_iso h1 h2 h2
  have ht5 : star t₅ * t₅ = 1 := h_iso h2 h1 h1
  have h_orth1 : ∀ {a b c d e f : B.Alg}, star a * d = 0 →
      star (a * b * c) * (d * e * f) = 0 := fun {a b c d e f} had ↦ by
    calc star (a * b * c) * (d * e * f)
        = star c * star b * (star a * d) * e * f := by simp only [star_mul, mul_assoc]
      _ = 0 := by rw [had, mul_zero, zero_mul, zero_mul]
  have h_orth2 : ∀ {a b c e f : B.Alg}, star a * a = 1 → star b * e = 0 →
      star (a * b * c) * (a * e * f) = 0 := fun {a b c e f} ha hbe ↦ by
    calc star (a * b * c) * (a * e * f)
        = star c * (star b * (star a * a) * e) * f := by simp only [star_mul, mul_assoc]
      _ = 0 := by rw [ha, mul_one, hbe, mul_zero, zero_mul]
  have h_orth3 : ∀ {a b c f : B.Alg}, star a * a = 1 → star b * b = 1 → star c * f = 0 →
      star (a * b * c) * (a * b * f) = 0 := fun {a b c f} ha hb hcf ↦ by
    calc star (a * b * c) * (a * b * f)
        = star c * (star b * (star a * a) * b) * f := by simp only [star_mul, mul_assoc]
      _ = 0 := by rw [ha, mul_one, hb, mul_one, hcf]
  have ht12 : star t₁ * t₂ = 0 := h_orth3 h1 h1 h12
  have ht13 : star t₁ * t₃ = 0 := h_orth2 h1 h12
  have ht14 : star t₁ * t₄ = 0 := h_orth2 h1 h12
  have ht15 : star t₁ * t₅ = 0 := h_orth1 h12
  have ht23 : star t₂ * t₃ = 0 := h_orth2 h1 h12
  have ht24 : star t₂ * t₄ = 0 := h_orth2 h1 h12
  have ht25 : star t₂ * t₅ = 0 := h_orth1 h12
  have ht34 : star t₃ * t₄ = 0 := h_orth3 h1 h2 h12
  have ht35 : star t₃ * t₅ = 0 := h_orth1 h12
  have ht45 : star t₄ * t₅ = 0 := h_orth1 h12
  have ht21 : star t₂ * t₁ = 0 := by have h := congrArg star ht12; simpa [star_mul] using h
  have ht41 : star t₄ * t₁ = 0 := by have h := congrArg star ht14; simpa [star_mul] using h
  have ht42 : star t₄ * t₂ = 0 := by have h := congrArg star ht24; simpa [star_mul] using h
  have ht54 : star t₅ * t₄ = 0 := by have h := congrArg star ht45; simpa [star_mul] using h
  -- KMS modular weight (1/8, 8) for all 3-step isometries
  have hL3 : ∀ {a b c : B.Alg}, (∀ y, ω (a * y) = (2 : ℂ)⁻¹ * ω (y * a)) →
      (∀ y, ω (b * y) = (2 : ℂ)⁻¹ * ω (y * b)) → (∀ y, ω (c * y) = (2 : ℂ)⁻¹ * ω (y * c)) →
      ∀ y, ω ((a * b * c) * y) = (8 : ℂ)⁻¹ * ω (y * (a * b * c)) := fun {a b c} hLa hLb hLc y ↦ by
    calc ω ((a * b * c) * y) = ω (a * (b * c * y)) := by simp only [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω ((b * c * y) * a) := hLa _
      _ = (2 : ℂ)⁻¹ * ω (b * (c * y * a)) := by simp only [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ω ((c * y * a) * b)) := by rw [hLb]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ω (c * (y * a * b))) := by simp only [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ω ((y * a * b) * c))) := by rw [hLc]
      _ = (8 : ℂ)⁻¹ * ω (y * (a * b * c)) := by simp only [mul_assoc]; ring
  have hR3 : ∀ {a b c : B.Alg}, (∀ y, ω (star a * y) = (2 : ℂ) * ω (y * star a)) →
      (∀ y, ω (star b * y) = (2 : ℂ) * ω (y * star b)) →
      (∀ y, ω (star c * y) = (2 : ℂ) * ω (y * star c)) →
      ∀ y, ω (star (a * b * c) * y) = (8 : ℂ) * ω (y * star (a * b * c)) :=
    fun {a b c} hRa hRb hRc y ↦ by
      rw [star_mul, star_mul]
      calc ω ((star c * (star b * star a)) * y) = ω (star c * (star b * star a * y)) := by
            simp only [mul_assoc]
        _ = (2 : ℂ) * ω ((star b * star a * y) * star c) := hRc _
        _ = (2 : ℂ) * ω (star b * (star a * y * star c)) := by simp only [mul_assoc]
        _ = (2 : ℂ) * ((2 : ℂ) * ω ((star a * y * star c) * star b)) := by rw [hRb]
        _ = (2 : ℂ) * ((2 : ℂ) * ω (star a * (y * star c * star b))) := by simp only [mul_assoc]
        _ = (2 : ℂ) * ((2 : ℂ) * ((2 : ℂ) * ω ((y * star c * star b) * star a))) := by rw [hRa]
        _ = (8 : ℂ) * ω (y * (star c * (star b * star a))) := by simp only [mul_assoc]; ring
  have hLt1 := hL3 hL1 hL1 hL1; have hLt2 := hL3 hL1 hL1 hL2; have hLt3 := hL3 hL1 hL2 hL1
  have hLt4 := hL3 hL1 hL2 hL2; have hLt5 := hL3 hL2 hL1 hL1
  have hRt1 := hR3 hR1 hR1 hR1; have hRt2 := hR3 hR1 hR1 hR2; have hRt3 := hR3 hR1 hR2 hR1
  have hRt4 := hR3 hR1 hR2 hR2; have hRt5 := hR3 hR2 hR1 hR1
  have hcent3 : ∀ {u v : B.Alg}, (∀ y, ω (u * y) = (8 : ℂ)⁻¹ * ω (y * u)) →
      (∀ y, ω (star v * y) = (8 : ℂ) * ω (y * star v)) →
      u * star v ∈ stateCentralizer ω := fun {u v} hLu hRv y ↦ by
    calc ω ((u * star v) * y) = ω (u * (star v * y)) := by rw [mul_assoc]
      _ = (8 : ℂ)⁻¹ * ω (star v * (y * u)) := by rw [hLu, mul_assoc]
      _ = (8 : ℂ)⁻¹ * ((8 : ℂ) * ω (y * (u * star v))) := by rw [hRv, mul_assoc]
      _ = ω (y * (u * star v)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (8 : ℂ) ≠ 0), one_mul]
  let P₁ : B.Alg := t₁ * star t₁; let P₂ : B.Alg := t₂ * star t₂; let P₃ : B.Alg := t₃ * star t₃
  let P₄ : B.Alg := t₄ * star t₄; let P₅ : B.Alg := t₅ * star t₅
  have mkP : ∀ {t : B.Alg}, star t * t = 1 → IsProjection (t * star t) := fun {t} ht ↦
    ⟨by rw [mul_assoc, ← mul_assoc (star t) t, ht, one_mul],
     by change star (t * star t) = t * star t; rw [star_mul, star_star]⟩
  have hP₁ : IsProjection P₁ := mkP ht1; have hP₂ : IsProjection P₂ := mkP ht2
  have hP₃ : IsProjection P₃ := mkP ht3; have hP₄ : IsProjection P₄ := mkP ht4
  have hP₅ : IsProjection P₅ := mkP ht5
  have hPorth : ∀ {a b : B.Alg}, star a * b = 0 → (a * star a) * (b * star b) = 0 :=
    fun {a b} hab ↦ by
      calc (a * star a) * (b * star b) = a * (star a * b) * star b := by simp only [mul_assoc]
        _ = 0 := by rw [hab, mul_zero, zero_mul]
  have hP12 : P₁ * P₂ = 0 := hPorth ht12; have hP13 : P₁ * P₃ = 0 := hPorth ht13
  have hP14 : P₁ * P₄ = 0 := hPorth ht14; have hP15 : P₁ * P₅ = 0 := hPorth ht15
  have hP23 : P₂ * P₃ = 0 := hPorth ht23; have hP24 : P₂ * P₄ = 0 := hPorth ht24
  have hP25 : P₂ * P₅ = 0 := hPorth ht25; have hP34 : P₃ * P₄ = 0 := hPorth ht34
  have hP35 : P₃ * P₅ = 0 := hPorth ht35; have hP45 : P₄ * P₅ = 0 := hPorth ht45
  have hωP1 : ω P₁ = (8 : ℂ)⁻¹ := by rw [hLt1 (star t₁), ht1, hω1, mul_one]
  have hωP2 : ω P₂ = (8 : ℂ)⁻¹ := by rw [hLt2 (star t₂), ht2, hω1, mul_one]
  have hωP3 : ω P₃ = (8 : ℂ)⁻¹ := by rw [hLt3 (star t₃), ht3, hω1, mul_one]
  have hωP4 : ω P₄ = (8 : ℂ)⁻¹ := by rw [hLt4 (star t₄), ht4, hω1, mul_one]
  have hωP5 : ω P₅ = (8 : ℂ)⁻¹ := by rw [hLt5 (star t₅), ht5, hω1, mul_one]
  have hw12 : ω P₂ = ω P₁ := hωP2.trans hωP1.symm
  have hw13 : ω P₃ = ω P₁ := hωP3.trans hωP1.symm
  have hw14 : ω P₄ = ω P₁ := hωP4.trans hωP1.symm
  have hw15 : ω P₅ = ω P₁ := hωP5.trans hωP1.symm
  have hw1_ne : ω P₁ ≠ 0 := by rw [hωP1]; norm_num
  have hw1_re : (ω P₁).re ≠ 0 := by rw [hωP1]; norm_num
  -- Color (G₁, G₂), weak (W₁, W₂), and leptoquark X₁₄
  let e₁₂ : B.Alg := t₁ * star t₂; let e₄₅ : B.Alg := t₄ * star t₅
  let e₁₄ : B.Alg := t₁ * star t₄; let e₂₄ : B.Alg := t₂ * star t₄
  let G₁ : B.Alg := e₁₂ + star e₁₂; let G₂ : B.Alg := (-Complex.I) • (e₁₂ - star e₁₂)
  let W₁ : B.Alg := e₄₅ + star e₄₅; let W₂ : B.Alg := (-Complex.I) • (e₄₅ - star e₄₅)
  let X₁₄ : B.Alg := e₁₄ + star e₁₄
  have he12c : e₁₂ ∈ stateCentralizer ω := hcent3 hLt1 hRt2
  have he45c : e₄₅ ∈ stateCentralizer ω := hcent3 hLt4 hRt5
  have he14c : e₁₄ ∈ stateCentralizer ω := hcent3 hLt1 hRt4
  have hG1c : G₁ ∈ stateCentralizer ω := add_mem he12c (star_mem he12c)
  have hG2c : G₂ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he12c (star_mem he12c))
  have hW1c : W₁ ∈ stateCentralizer ω := add_mem he45c (star_mem he45c)
  have hW2c : W₂ ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem he45c (star_mem he45c))
  have hX14c : X₁₄ ∈ stateCentralizer ω := add_mem he14c (star_mem he14c)
  have hsu2_ym : ∀ {a b : B.Alg}, star a * a = 1 → star b * b = 1 →
      star a * b = 0 → star b * a = 0 →
      ω (a * star a) = (8 : ℂ)⁻¹ → ω (b * star b) = (8 : ℂ)⁻¹ →
      ymAction ω (a * star b + star (a * star b))
        ((-Complex.I) • (a * star b - star (a * star b))) = 1 / 2 :=
    fun {a b} ha hb hab hba hωa hωb ↦ by
      have hesq : (a * star b) * (a * star b) = 0 := by
        calc (a * star b) * (a * star b) = a * (star b * a) * star b := by simp only [mul_assoc]
          _ = 0 := by rw [hba, mul_zero, zero_mul]
      have hssq : star (a * star b) * star (a * star b) = 0 := by
        have h := congrArg star hesq; simpa [star_mul] using h
      have hes : (a * star b) * star (a * star b) = a * star a := by
        calc (a * star b) * star (a * star b) = a * (star b * b) * star a := by
              simp only [star_mul, star_star, mul_assoc]
          _ = a * star a := by rw [hb, mul_one]
      have hse : star (a * star b) * (a * star b) = b * star b := by
        calc star (a * star b) * (a * star b) = b * (star a * a) * star b := by
              simp only [star_mul, star_star, mul_assoc]
          _ = b * star b := by rw [ha, mul_one]
      have hF : fieldStrength (a * star b + star (a * star b))
          ((-Complex.I) • (a * star b - star (a * star b))) =
          (-2 : ℂ) • (a * star a - b * star b) := by
        rw [fieldStrength, adOp_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
          mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        have hA : (a * star b + star (a * star b)) * (a * star b - star (a * star b)) =
            b * star b - a * star a := by
          simp only [add_mul, mul_sub, hesq, hssq, hes, hse]; abel
        have hB : (a * star b - star (a * star b)) * (a * star b + star (a * star b)) =
            a * star a - b * star b := by
          simp only [sub_mul, mul_add, hesq, hssq, hes, hse]; abel
        rw [hA, hB, neg_smul, two_smul]; abel
      have hPa := mkP ha; have hPb := mkP hb
      have hPab := hPorth hab; have hPba := hPorth hba
      have h2s : star (-2 : ℂ) = (-2 : ℂ) := by
        rw [star_neg, Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
      rw [ymAction, hF, gnsNormSq, star_smul, h2s, star_sub, hPa.2.star_eq, hPb.2.star_eq,
        smul_mul_smul_comm]
      have hdiff : (a * star a - b * star b) * (a * star a - b * star b) =
          a * star a + b * star b := by
        simp only [sub_mul, mul_sub, hPa.1, hPb.1, hPab, hPba]; abel
      rw [hdiff, map_smul, map_add, hωa, hωb, smul_eq_mul]
      norm_num
  have hymG : ymAction ω G₁ G₂ = 1 / 2 := hsu2_ym ht1 ht2 ht12 ht21 hωP1 hωP2
  have hymW : ymAction ω W₁ W₂ = 1 / 2 := hsu2_ym ht4 ht5 ht45 ht54 hωP4 hωP5
  have hym_ratio : ymAction ω G₁ G₂ / ymAction ω W₁ W₂ = 1 := by rw [hymG, hymW]; norm_num
  have hF_GW : fieldStrength G₁ W₁ = 0 := by
    refine (fieldStrength_eq_zero_iff G₁ W₁).mpr ?_
    have hkill : ∀ {a b c d : B.Alg}, star b * c = 0 → (a * star b) * (c * star d) = 0 :=
      fun {a b c d} hbc ↦ by
        calc (a * star b) * (c * star d) = a * (star b * c) * star d := by simp only [mul_assoc]
          _ = 0 := by rw [hbc, mul_zero, zero_mul]
    have h15' : star t₅ * t₁ = 0 := by have h := congrArg star ht15; simpa [star_mul] using h
    have h25' : star t₅ * t₂ = 0 := by have h := congrArg star ht25; simpa [star_mul] using h
    change (e₁₂ + star e₁₂) * (e₄₅ + star e₄₅) = (e₄₅ + star e₄₅) * (e₁₂ + star e₁₂)
    dsimp only [e₁₂, e₄₅]
    simp only [star_mul, star_star, add_mul, mul_add,
      hkill ht24, hkill ht25, hkill ht14, hkill ht15,
      hkill h15', hkill h25', hkill ht41, hkill ht42, add_zero]
  have hym_lep_pos : 0 < ymAction ω G₁ X₁₄ := by
    have hG1sa : IsSelfAdjoint G₁ := by
      change star (e₁₂ + star e₁₂) = e₁₂ + star e₁₂; rw [star_add, star_star, add_comm]
    have hX14sa : IsSelfAdjoint X₁₄ := by
      change star (e₁₄ + star e₁₄) = e₁₄ + star e₁₄; rw [star_add, star_star, add_comm]
    have hkill : ∀ {a b c d : B.Alg}, star b * c = 0 → (a * star b) * (c * star d) = 0 :=
      fun {a b c d} hbc ↦ by
        calc (a * star b) * (c * star d) = a * (star b * c) * star d := by simp only [mul_assoc]
          _ = 0 := by rw [hbc, mul_zero, zero_mul]
    have hc : star e₁₂ * e₁₄ = e₂₄ := by
      calc star (t₁ * star t₂) * (t₁ * star t₄) = t₂ * (star t₁ * t₁) * star t₄ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = e₂₄ := by rw [ht1, mul_one]
    have hGX : G₁ * X₁₄ = e₂₄ := by
      dsimp only [G₁, X₁₄]; rw [add_mul, mul_add, mul_add]
      have hA : e₁₂ * e₁₄ = 0 := hkill ht21
      have hB : e₁₂ * star e₁₄ = 0 := by
        dsimp only [e₁₂, e₁₄]; simp only [star_mul, star_star]; exact hkill ht24
      have hD : star e₁₂ * star e₁₄ = 0 := by
        dsimp only [e₁₂, e₁₄]; simp only [star_mul, star_star]; exact hkill ht14
      rw [hA, hB, hc, hD, add_zero, zero_add, add_zero]
    have hXG : X₁₄ * G₁ = star e₂₄ := by
      have h := congrArg star hGX; simpa [star_mul, hG1sa.star_eq, hX14sa.star_eq] using h
    have hF_ne : fieldStrength G₁ X₁₄ ≠ 0 := by
      rw [fieldStrength, adOp_apply, hGX, hXG]
      intro h0
      have h := congrArg (fun x : B.Alg ↦ star t₂ * x * t₄) h0
      simp only [mul_zero, zero_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul] at h
      have hl : star t₂ * e₂₄ * t₄ = 1 := by
        calc star t₂ * (t₂ * star t₄) * t₄ = (star t₂ * t₂) * (star t₄ * t₄) := by
              simp only [mul_assoc]
          _ = 1 := by rw [ht2, ht4, mul_one]
      have hr : star t₂ * star e₂₄ * t₄ = 0 := by
        calc star t₂ * star (t₂ * star t₄) * t₄ = (star t₂ * t₄) * (star t₂ * t₄) := by
              simp only [star_mul, star_star, mul_assoc]
          _ = 0 := by rw [ht24, zero_mul]
      rw [hl, hr, sub_zero] at h
      exact one_ne_zero ((smul_eq_zero.mp h).resolve_left Complex.I_ne_zero)
    rw [ymAction]
    have hnn := gnsNormSq_nonneg ω (fieldStrength G₁ X₁₄)
    have hpos : 0 < gnsNormSq ω (fieldStrength G₁ X₁₄) := by
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have hre0 : (ω (star (fieldStrength G₁ X₁₄) * fieldStrength G₁ X₁₄)).re = 0 := h0.symm
      have him0 : (ω (star (fieldStrength G₁ X₁₄) * fieldStrength G₁ X₁₄)).im = 0 :=
        (Complex.nonneg_iff.mp (ω.map_nonneg (star_mul_self_nonneg _))).2.symm
      exact hF_ne (hfaith _ (Complex.ext hre0 him0))
    linarith
  have hk1 := su5_gut_hypercharge_norm hP₁ hP₂ hP₃ hP₄ hP₅ hP12 hP13 hP14 hP15 hP23 hP24 hP25
    hP34 hP35 hP45 hw1_re hw12 hw13 hw14 hw15
  have hsw := (su5_weinberg_angle hP₁ hP₂ hP₃ hP₄ hP₅ hP12 hP13 hP14 hP15 hP23 hP24 hP25
    hP34 hP35 hP45 hw1_re hw12 hw13 hw14 hw15).2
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
  have hsw_sc : gnsNormSq ω (su5WeakT3 (scaleShift s₁ s₂ P₄) (scaleShift s₁ s₂ P₅)) /
      gnsNormSq ω (su5ElectricCharge (scaleShift s₁ s₂ P₁) (scaleShift s₁ s₂ P₂)
        (scaleShift s₁ s₂ P₃) (scaleShift s₁ s₂ P₄) (scaleShift s₁ s₂ P₅)) = 3 / 8 := by
    change gnsNormSq ω (su5WeakT3 (α P₄) (α P₅)) /
      gnsNormSq ω (su5ElectricCharge (α P₁) (α P₂) (α P₃) (α P₄) (α P₅)) = 3 / 8
    rw [(su5_ratios_starAlgHom_of_invariant (Φ := α) hinv P₁ P₂ P₃ P₄ P₅).1, hsw]
  refine ⟨ω, s₁, s₂, P₁, P₂, P₃, P₄, P₅, G₁, G₂, W₁, W₂, X₁₄,
    hω1, hfaith, h1, h2, hsum, hinv, hP₁, hP₂, hP₃, hP₄, hP₅,
    hcent3 hLt1 hRt1, hcent3 hLt2 hRt2, hcent3 hLt3 hRt3, hcent3 hLt4 hRt4, hcent3 hLt5 hRt5,
    hG1c, hG2c, hW1c, hW2c, hX14c,
    posMap_su5WeakT3_eq_zero (hw14.trans hw15.symm),
    posMap_su5Hypercharge_eq_zero hw12 hw13 hw14 hw15,
    posMap_su5ElectricCharge_eq_zero hw12 hw13 hw14 hw15,
    fun Y_q htr ↦ su5_charge_quantization hw1_ne hw12 hw13 hw14 hw15 htr,
    hk1, hsw, hym_ratio, hF_GW, hym_lep_pos, hsw_sc⟩

end BoundedSystem
