module

public import BoundedSystem.Dynamics
public import BoundedSystem.Information
public import BoundedSystem.CausalCutoff
public import BoundedSystem.CausalGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module develops squared GNS seminorm, relative projection entropy, and measurement GNS seminorm
decrease:

- Squared GNS seminorm `gnsNormSq ω ρ`, Hilbert–Schmidt distance `hsDistSq ω ρ₁ ρ₂`, and projection
  entropy `projectionEntropy ω P` / `relProjectionEntropy ω P P₀`.
- Unit bounds `0 ≤ relProjectionEntropy ω P P₀ ≤ 1` for any `ω`-preserving automorphism `Φ` with
  `P₀ + Φ P₀ = 1` (`exists_flipAut_complement_proj`, `exists_maximal_relProjectionEntropy`).
- Pythagorean GNS seminorm drop identities under `projPinch` and pinching refinement when the
  partition lies in `stateCentralizer ω` (`exists_strict_pinch_gnsNormSq_drop`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralEntropy

variable {B : BoundedSystem.{u}}

/-- Squared GNS seminorm `(ω (star ρ * ρ)).re` relative to any positive functional `ω`. -/
noncomputable def gnsNormSq (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) : ℝ :=
  (ω (star ρ * ρ)).re

/-- Squared Hilbert–Schmidt distance `(ω (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).re` relative to `ω`. -/
noncomputable def hsDistSq (ω : B.Alg →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : B.Alg) : ℝ :=
  (ω (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).re

theorem gnsNormSq_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) : 0 ≤ gnsNormSq ω ρ := by
  have h := posMap_nonneg ω (star_mul_self_nonneg ρ)
  exact (Complex.le_def.mp h).1

theorem gnsNormSq_le_norm_sq {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (ρ : B.Alg) :
    gnsNormSq ω ρ ≤ ‖ρ‖ * ‖ρ‖ := by
  unfold gnsNormSq
  calc
    (ω (star ρ * ρ)).re ≤ ‖ω (star ρ * ρ)‖ := Complex.re_le_norm _
    _ ≤ ‖star ρ * ρ‖ := norm_posMap_le_of_state h1 _
    _ = ‖ρ‖ * ‖ρ‖ := CStarRing.norm_star_mul_self

theorem hsDistSq_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : B.Alg) : 0 ≤ hsDistSq ω ρ₁ ρ₂ := by
  have h := posMap_nonneg ω (star_mul_self_nonneg (ρ₁ - ρ₂))
  exact (Complex.le_def.mp h).1

theorem gnsNormSq_sub_one_eq_hsDistSq {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (hωρ : ω ρ = 1) :
    gnsNormSq ω ρ - 1 = hsDistSq ω ρ 1 := by
  unfold gnsNormSq hsDistSq
  have hexp : star (ρ - 1) * (ρ - 1) = star ρ * ρ - (2 : ℂ) • ρ + 1 := by
    rw [star_sub, star_one, hsa.star_eq]
    have h2 : (2 : ℂ) • ρ = ρ + ρ := two_smul ℂ ρ
    rw [h2]
    noncomm_ring
  rw [hexp, map_add, map_sub, map_smul, hωρ, h1]
  simp
  ring

theorem one_le_gnsNormSq {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (hωρ : ω ρ = 1) :
    1 ≤ gnsNormSq ω ρ := by
  have h := gnsNormSq_sub_one_eq_hsDistSq h1 hsa hωρ
  linarith [hsDistSq_nonneg ω ρ 1]

theorem gnsNormSq_aut_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (ρ : B.Alg) :
    gnsNormSq ω (Φ ρ) = gnsNormSq ω ρ := by
  unfold gnsNormSq
  rw [← map_star, ← map_mul, hinv]

/-- Any positive functional `ω` is invariant under conjugation by any isometry
`U ∈ stateCentralizer ω` with `star U * U = 1`. -/
theorem posMap_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (x : B.Alg) : ω (U * x * star U) = ω x := by
  rw [← (star_mem hU_cent) (U * x), ← mul_assoc, hU, one_mul]

/-- `gnsNormSq ω` is invariant under conjugation by any centralizer isometry `star U * U = 1`. -/
theorem gnsNormSq_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (ρ : B.Alg) : gnsNormSq ω (U * ρ * star U) = gnsNormSq ω ρ := by
  have hmul : star (U * ρ * star U) * (U * ρ * star U) = U * (star ρ * ρ) * star U := by
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul]
  change (ω (star (U * ρ * star U) * (U * ρ * star U))).re = _
  rw [hmul, posMap_unitary_conj hU_cent hU]
  rfl

/-- `hsDistSq ω` is invariant under centralizer isometric conjugation. -/
theorem hsDistSq_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (ρ₁ ρ₂ : B.Alg) :
    hsDistSq ω (U * ρ₁ * star U) (U * ρ₂ * star U) = hsDistSq ω ρ₁ ρ₂ := by
  have hsub : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by
    rw [mul_sub, sub_mul]
  change gnsNormSq ω (U * ρ₁ * star U - U * ρ₂ * star U) = gnsNormSq ω (ρ₁ - ρ₂)
  rw [hsub, gnsNormSq_unitary_conj hU_cent hU]

/-- Quadratic expansion of `gnsNormSq ω (ρ₀ + δρ)` for self-adjoint `ρ₀, δρ`. -/
theorem gnsNormSq_add_eq (ω : B.Alg →ₚ[ℂ] ℂ) {ρ₀ δρ : B.Alg} (h0 : IsSelfAdjoint ρ₀)
    (hδ : IsSelfAdjoint δρ) :
    gnsNormSq ω (ρ₀ + δρ) =
      gnsNormSq ω ρ₀ + (ω (ρ₀ * δρ)).re + (ω (δρ * ρ₀)).re + gnsNormSq ω δρ := by
  have hsa : IsSelfAdjoint (ρ₀ + δρ) := by
    change star (ρ₀ + δρ) = ρ₀ + δρ
    rw [star_add, h0.star_eq, hδ.star_eq]
  have hmul : star (ρ₀ + δρ) * (ρ₀ + δρ) =
      star ρ₀ * ρ₀ + ρ₀ * δρ + δρ * ρ₀ + star δρ * δρ := by
    rw [hsa.star_eq, h0.star_eq, hδ.star_eq]
    simp only [add_mul, mul_add]
    abel
  change (ω (star (ρ₀ + δρ) * (ρ₀ + δρ))).re = _
  rw [hmul, map_add, map_add, map_add, Complex.add_re, Complex.add_re, Complex.add_re]
  rfl

/-- Binary projection entropy `H(Re (ω P))` relative to any positive functional `ω`. -/
noncomputable def projectionEntropy (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) : ℝ :=
  -((ω P).re * Real.log (ω P).re) - (1 - (ω P).re) * Real.log (1 - (ω P).re)

theorem posMap_proj_re_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) {P : B.Alg} (hP : IsProjection P) :
    0 ≤ (ω P).re := by
  have hmul : star P * P = P := by rw [hP.2.star_eq, hP.1]
  have hpos : (0 : ℂ) ≤ ω P := by
    simpa [hmul] using posMap_nonneg ω (star_mul_self_nonneg P)
  exact (Complex.le_def.mp hpos).1

theorem posMap_proj_re_le_one {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {P : B.Alg} (hP : IsProjection P) :
    (ω P).re ≤ 1 := by
  have hc := posMap_proj_re_nonneg ω hP.complement
  rw [map_sub, h1, Complex.sub_re, Complex.one_re] at hc
  linarith

theorem projectionEntropy_proj_nonneg {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {P : B.Alg} (hP : IsProjection P) :
    0 ≤ projectionEntropy ω P := by
  have hp0 : 0 ≤ (ω P).re := posMap_proj_re_nonneg ω hP
  have hp1 : (ω P).re ≤ 1 := posMap_proj_re_le_one h1 hP
  unfold projectionEntropy
  have h1' : (ω P).re * Real.log (ω P).re ≤ 0 := by
    by_cases h0 : (ω P).re = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)
  have h2' : (1 - (ω P).re) * Real.log (1 - (ω P).re) ≤ 0 := by
    by_cases h0 : 1 - (ω P).re = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith)
      (by linarith))
  linarith

/-- Pythagorean GNS seminorm identity under projective pinching. -/
theorem gnsNormSq_projPinch_add_hsDistSq {ω : B.Alg →ₚ[ℂ] ℂ} {P Q : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (hsum : P + Q = 1) (horth : P * Q = 0)
    (hcent : P ∈ stateCentralizer ω) (ρ : B.Alg) :
    gnsNormSq ω (projPinch P Q ρ) + hsDistSq ω ρ (projPinch P Q ρ) = gnsNormSq ω ρ := by
  let x := projPinch P Q ρ
  have hcross1 : ω (star x * ρ) = ω (star x * x) :=
    posMap_star_mul_projPinch hP hQ hsum horth hcent ρ ρ
  have hcross2 : ω (star ρ * x) = ω (star x * x) := by
    have h := congrArg star hcross1
    rw [← posMap_star, ← posMap_star, star_mul, star_star, star_mul, star_star] at h; exact h
  have hexp :
      ω (star (ρ - x) * (ρ - x)) = ω (star ρ * ρ) - ω (star x * x) := by
    have hmul : star (ρ - x) * (ρ - x) =
        star ρ * ρ - star ρ * x - star x * ρ + star x * x := by
      rw [star_sub, sub_mul, mul_sub, mul_sub]; abel
    rw [hmul, map_add, map_sub, map_sub, hcross1, hcross2]; ring
  unfold gnsNormSq hsDistSq
  rw [hexp, Complex.sub_re]; ring

/-- Projective pinching never increases `gnsNormSq`. -/
theorem gnsNormSq_projPinch_le {ω : B.Alg →ₚ[ℂ] ℂ} {P Q : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (hsum : P + Q = 1) (horth : P * Q = 0)
    (hcent : P ∈ stateCentralizer ω) (ρ : B.Alg) :
    gnsNormSq ω (projPinch P Q ρ) ≤ gnsNormSq ω ρ := by
  have h := gnsNormSq_projPinch_add_hsDistSq hP hQ hsum horth hcent ρ
  linarith [hsDistSq_nonneg ω ρ (projPinch P Q ρ)]

/-- Any `ω`-preserving unital `*-endomorphism` `Φ` preserves `gnsNormSq ω`. -/
theorem gnsNormSq_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (x : B.Alg) :
    gnsNormSq ω (Φ x) = gnsNormSq ω x := by
  unfold gnsNormSq
  rw [← map_star, ← map_mul, hinv]

theorem hsDistSq_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (x y : B.Alg) :
    hsDistSq ω (Φ x) (Φ y) = hsDistSq ω x y := by
  unfold hsDistSq
  rw [← map_sub, ← map_star, ← map_mul, hinv]

theorem projectionEntropy_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (P : B.Alg) :
    projectionEntropy ω (Φ P) = projectionEntropy ω P := by
  unfold projectionEntropy
  rw [hinv]

/-- Splitting orthogonal centralizer projections `P₁, P₂` refines `(P₁ + P₂) * ρ * (P₁ + P₂)` into
`P₁ * ρ * P₁ + P₂ * ρ * P₂` with a Pythagorean `gnsNormSq` drop. -/
theorem gnsNormSq_pinch_refine_add_hsDistSq {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂)
    (hC₁ : P₁ ∈ stateCentralizer ω) (hC₂ : P₂ ∈ stateCentralizer ω)
    (h12 : P₁ * P₂ = 0) (ρ : B.Alg) :
    gnsNormSq ω (P₁ * ρ * P₁ + P₂ * ρ * P₂) +
      hsDistSq ω ((P₁ + P₂) * ρ * (P₁ + P₂)) (P₁ * ρ * P₁ + P₂ * ρ * P₂) =
      gnsNormSq ω ((P₁ + P₂) * ρ * (P₁ + P₂)) := by
  have h21 : P₂ * P₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, hP₁.2.star_eq, hP₂.2.star_eq] using h
  let P : B.Alg := P₁ + P₂
  let x : B.Alg := P * ρ * P
  let y : B.Alg := P₁ * ρ * P₁ + P₂ * ρ * P₂
  have hP1P : P₁ * P = P₁ := by dsimp only [P]; rw [mul_add, hP₁.1, h12, add_zero]
  have hPP1 : P * P₁ = P₁ := by dsimp only [P]; rw [add_mul, hP₁.1, h21, add_zero]
  have hP2P : P₂ * P = P₂ := by dsimp only [P]; rw [mul_add, h21, hP₂.1, zero_add]
  have hPP2 : P * P₂ = P₂ := by dsimp only [P]; rw [add_mul, h12, hP₂.1, zero_add]
  have hdiag : ∀ Q : B.Alg, IsProjection Q → Q ∈ stateCentralizer ω →
      Q * P = Q → P * Q = Q →
      ω (star (Q * ρ * Q) * x) = ω (star (Q * ρ * Q) * (Q * ρ * Q)) := fun Q hQ hC hQP hPQ ↦ by
    rw [star_mul, star_mul, hQ.2.star_eq, ← mul_assoc Q (star ρ) Q]
    calc ω (Q * star ρ * Q * x)
        = ω (Q * star ρ * (Q * P) * ρ * P) := by dsimp only [x]; simp only [mul_assoc]
      _ = ω ((Q * Q) * star ρ * Q * ρ * P) := by rw [hQP, hQ.1]
      _ = ω (Q * (Q * star ρ * Q * ρ * P)) := by simp only [mul_assoc]
      _ = ω ((Q * star ρ * Q * ρ * P) * Q) := hC _
      _ = ω (Q * star ρ * (Q * Q) * ρ * (P * Q)) := by rw [hQ.1]; simp only [mul_assoc]
      _ = ω (Q * star ρ * Q * (Q * ρ * Q)) := by rw [hPQ]; simp only [mul_assoc]
  have hcross : ∀ Q₁ Q₂ : B.Alg, IsProjection Q₁ → Q₁ * Q₂ = 0 →
      star (Q₁ * ρ * Q₁) * (Q₂ * ρ * Q₂) = 0 := fun Q₁ Q₂ hQ hQ12 ↦ by
    rw [star_mul, star_mul, hQ.2.star_eq, ← mul_assoc Q₁ (star ρ) Q₁]
    calc Q₁ * star ρ * Q₁ * (Q₂ * ρ * Q₂) = Q₁ * star ρ * (Q₁ * Q₂) * ρ * Q₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [hQ12, mul_zero, zero_mul, zero_mul]
  have hyy : ω (star y * y) = ω (star y * x) := by
    dsimp only [y]
    rw [star_add, add_mul, mul_add, mul_add, hcross P₁ P₂ hP₁ h12, hcross P₂ P₁ hP₂ h21]
    simp only [add_zero, zero_add, add_mul, map_add]
    rw [hdiag P₁ hP₁ hC₁ hP1P hPP1, hdiag P₂ hP₂ hC₂ hP2P hPP2]
  have h1 : ω (star y * (x - y)) = 0 := by rw [mul_sub, map_sub, hyy, sub_self]
  have h2 : ω (star (x - y) * y) = 0 := by
    have hs := congrArg star h1
    rw [← posMap_star ω, star_mul, star_star, star_zero] at hs
    exact hs
  have hdecomp : star x * x =
      star y * y + star y * (x - y) + star (x - y) * y + star (x - y) * (x - y) := by
    have hx : x = y + (x - y) := (add_sub_cancel y x).symm
    conv_lhs => rw [hx]
    rw [star_add, add_mul (star y), mul_add (star y) y, mul_add (star (x - y)) y]; abel
  unfold gnsNormSq hsDistSq
  change (ω (star y * y)).re + (ω (star (x - y) * (x - y))).re = (ω (star x * x)).re
  rw [hdecomp, map_add, map_add, map_add, h1, h2, add_zero, add_zero, Complex.add_re]

theorem gnsNormSq_pinch_refine_le {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂)
    (hC₁ : P₁ ∈ stateCentralizer ω) (hC₂ : P₂ ∈ stateCentralizer ω)
    (h12 : P₁ * P₂ = 0) (ρ : B.Alg) :
    gnsNormSq ω (P₁ * ρ * P₁ + P₂ * ρ * P₂) ≤ gnsNormSq ω ((P₁ + P₂) * ρ * (P₁ + P₂)) := by
  have h := gnsNormSq_pinch_refine_add_hsDistSq hP₁ hP₂ hC₁ hC₂ h12 ρ
  have hnn := hsDistSq_nonneg ω ((P₁ + P₂) * ρ * (P₁ + P₂)) (P₁ * ρ * P₁ + P₂ * ρ * P₂)
  linarith

/-- Faddeev recursive grouping law for splitting positive-weight projections `P₁, P₂`. -/
theorem entropy_branch_refine {ω : B.Alg →ₚ[ℂ] ℂ} {P₁ P₂ : B.Alg}
    (h1pos : 0 < (ω P₁).re) (h2pos : 0 < (ω P₂).re) :
    let p₁ : ℝ := (ω P₁).re
    let p₂ : ℝ := (ω P₂).re
    let p : ℝ := (ω (P₁ + P₂)).re;
    -(p₁ * Real.log p₁) - p₂ * Real.log p₂ =
      -(p * Real.log p) +
        p * (-((p₁ / p) * Real.log (p₁ / p)) - (p₂ / p) * Real.log (p₂ / p)) := by
  have hp_eq : (ω (P₁ + P₂)).re = (ω P₁).re + (ω P₂).re := by rw [map_add, Complex.add_re]
  have hp_pos : 0 < (ω (P₁ + P₂)).re := by rw [hp_eq]; linarith
  have hp_ne : (ω (P₁ + P₂)).re ≠ 0 := ne_of_gt hp_pos
  have h1ne : (ω P₁).re ≠ 0 := ne_of_gt h1pos
  have h2ne : (ω P₂).re ≠ 0 := ne_of_gt h2pos
  dsimp only
  rw [Real.log_div h1ne hp_ne, Real.log_div h2ne hp_ne]
  have hmul1 : (ω (P₁ + P₂)).re * ((ω P₁).re / (ω (P₁ + P₂)).re) = (ω P₁).re :=
    mul_div_cancel₀ _ hp_ne
  have hmul2 : (ω (P₁ + P₂)).re * ((ω P₂).re / (ω (P₁ + P₂)).re) = (ω P₂).re :=
    mul_div_cancel₀ _ hp_ne
  calc -((ω P₁).re * Real.log (ω P₁).re) - (ω P₂).re * Real.log (ω P₂).re
      = -(((ω P₁).re + (ω P₂).re) * Real.log (ω (P₁ + P₂)).re) +
          (-((ω P₁).re * (Real.log (ω P₁).re - Real.log (ω (P₁ + P₂)).re)) -
            (ω P₂).re * (Real.log (ω P₂).re - Real.log (ω (P₁ + P₂)).re)) := by ring
    _ = -((ω (P₁ + P₂)).re * Real.log (ω (P₁ + P₂)).re) +
          (ω (P₁ + P₂)).re *
            (-((ω P₁).re / (ω (P₁ + P₂)).re * (Real.log (ω P₁).re - Real.log (ω (P₁ + P₂)).re)) -
              (ω P₂).re / (ω (P₁ + P₂)).re *
                (Real.log (ω P₂).re - Real.log (ω (P₁ + P₂)).re)) := by
          rw [← hp_eq]
          have hA : (ω (P₁ + P₂)).re *
              (-((ω P₁).re / (ω (P₁ + P₂)).re *
                (Real.log (ω P₁).re - Real.log (ω (P₁ + P₂)).re)) -
              (ω P₂).re / (ω (P₁ + P₂)).re *
                (Real.log (ω P₂).re - Real.log (ω (P₁ + P₂)).re)) =
              -((ω (P₁ + P₂)).re * ((ω P₁).re / (ω (P₁ + P₂)).re) *
                (Real.log (ω P₁).re - Real.log (ω (P₁ + P₂)).re)) -
              (ω (P₁ + P₂)).re * ((ω P₂).re / (ω (P₁ + P₂)).re) *
                (Real.log (ω P₂).re - Real.log (ω (P₁ + P₂)).re) := by ring
          rw [hA, hmul1, hmul2]

/-- Relative projection entropy `projectionEntropy ω P / projectionEntropy ω P₀`. -/
noncomputable def relProjectionEntropy (ω : B.Alg →ₚ[ℂ] ℂ) (P P₀ : B.Alg) : ℝ :=
  projectionEntropy ω P / projectionEntropy ω P₀

/-- Changing the logarithm base from `e` to any norm `‖s‖` (`s ≠ 0`, `‖s‖ ≠ 1`) leaves
`relProjectionEntropy ω P P₀` invariant. -/
theorem relProjectionEntropy_base_invariant (ω : B.Alg →ₚ[ℂ] ℂ) {s : B.Alg}
    (hs0 : s ≠ 0) (hs1 : ‖s‖ ≠ 1) (P P₀ : B.Alg) (_hP₀ : projectionEntropy ω P₀ ≠ 0) :
    (-((ω P).re * (Real.log (ω P).re / Real.log ‖s‖)) -
        (1 - (ω P).re) * (Real.log (1 - (ω P).re) / Real.log ‖s‖)) /
      (-((ω P₀).re * (Real.log (ω P₀).re / Real.log ‖s‖)) -
        (1 - (ω P₀).re) * (Real.log (1 - (ω P₀).re) / Real.log ‖s‖)) =
      relProjectionEntropy ω P P₀ := by
  have hlog : Real.log ‖s‖ ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h0 | h1 | hm1
    · exact hs0 (norm_eq_zero.mp h0)
    · exact hs1 h1
    · linarith [norm_nonneg s]
  have hP : -((ω P).re * (Real.log (ω P).re / Real.log ‖s‖)) -
      (1 - (ω P).re) * (Real.log (1 - (ω P).re) / Real.log ‖s‖) =
      (Real.log ‖s‖)⁻¹ * projectionEntropy ω P := by
    unfold projectionEntropy; ring
  have hP₀ : -((ω P₀).re * (Real.log (ω P₀).re / Real.log ‖s‖)) -
      (1 - (ω P₀).re) * (Real.log (1 - (ω P₀).re) / Real.log ‖s‖) =
      (Real.log ‖s‖)⁻¹ * projectionEntropy ω P₀ := by
    unfold projectionEntropy; ring
  rw [hP, hP₀, mul_div_mul_left _ _ (inv_ne_zero hlog)]
  rfl

theorem relProjectionEntropy_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ}
    {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} (hinv : ∀ x, ω (Φ x) = ω x) (P P₀ : B.Alg) :
    relProjectionEntropy ω (Φ P) (Φ P₀) = relProjectionEntropy ω P P₀ := by
  unfold relProjectionEntropy
  rw [projectionEntropy_starAlgHom_of_invariant hinv,
    projectionEntropy_starAlgHom_of_invariant hinv]

/-- Normalized against any flip-invariant split `P₀ + Φ P₀ = 1`, every projection `P` satisfies
`0 ≤ relProjectionEntropy ω P P₀ ≤ 1`. -/
theorem relProjectionEntropy_bounds_of_add_aut_eq_one {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : ∀ x, ω (Φ x) = ω x) {P₀ : B.Alg}
    (hadd : P₀ + Φ P₀ = 1) {P : B.Alg} (hP : IsProjection P) :
    0 ≤ relProjectionEntropy ω P P₀ ∧ relProjectionEntropy ω P P₀ ≤ 1 := by
  let q : ℝ := (ω P₀).re
  have hqadd : q + q = 1 := by
    have hvac : ω P₀ + ω (Φ P₀) = 1 := by rw [← map_add, hadd, h1]
    have hre := congrArg Complex.re hvac
    simpa [q, hinv, Complex.add_re, Complex.one_re] using hre
  have hq_pos : 0 < q := by linarith
  have hq_lt : q < 1 := by linarith
  have h1subq : 1 - q = q := by linarith
  have hH0 : projectionEntropy ω P₀ = -Real.log q := by
    unfold projectionEntropy
    change -(q * Real.log q) - (1 - q) * Real.log (1 - q) = -Real.log q
    rw [h1subq]
    have h : -(q * Real.log q) - q * Real.log q = -(q + q) * Real.log q := by ring
    rw [h, hqadd, neg_mul, one_mul]
  have hH0_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq_pos hq_lt)
  have hHle : projectionEntropy ω P ≤ -Real.log q := by
    have hp0 : 0 ≤ (ω P).re := posMap_proj_re_nonneg ω hP
    have hp1 : (ω P).re ≤ 1 := posMap_proj_re_le_one h1 hP
    unfold projectionEntropy
    by_cases h0 : (ω P).re = 0
    · rw [h0, zero_mul, neg_zero, sub_zero, Real.log_one, mul_zero, sub_zero]
      exact hH0_pos.le
    · by_cases h1' : (ω P).re = 1
      · rw [h1', Real.log_one, mul_zero, neg_zero, sub_self, zero_mul, sub_zero]
        exact hH0_pos.le
      · have hp_pos : 0 < (ω P).re := lt_of_le_of_ne hp0 (Ne.symm h0)
        have hqp_pos : 0 < 1 - (ω P).re := sub_pos.mpr (lt_of_le_of_ne hp1 h1')
        have h1a : Real.log (q / (ω P).re) ≤ q / (ω P).re - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
        have h2a : Real.log (q / (1 - (ω P).re)) ≤ q / (1 - (ω P).re) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hq_pos hqp_pos)
        have hm1 : (ω P).re * Real.log (q / (ω P).re) ≤ q - (ω P).re := by
          have hm := mul_le_mul_of_nonneg_left h1a hp_pos.le
          have hmul : (ω P).re * (q / (ω P).re - 1) = q - (ω P).re := by
            field_simp [hp_pos.ne']
          linarith
        have hm2 : (1 - (ω P).re) * Real.log (q / (1 - (ω P).re)) ≤
            q - (1 - (ω P).re) := by
          have hm := mul_le_mul_of_nonneg_left h2a hqp_pos.le
          have hmul : (1 - (ω P).re) * (q / (1 - (ω P).re) - 1) =
              q - (1 - (ω P).re) := by
            field_simp [hqp_pos.ne']
          linarith
        have hlog1 : Real.log (q / (ω P).re) = Real.log q - Real.log (ω P).re :=
          Real.log_div hq_pos.ne' hp_pos.ne'
        have hlog2 : Real.log (q / (1 - (ω P).re)) =
            Real.log q - Real.log (1 - (ω P).re) :=
          Real.log_div hq_pos.ne' hqp_pos.ne'
        rw [hlog1] at hm1; rw [hlog2] at hm2; linarith
  unfold relProjectionEntropy
  rw [hH0]
  exact ⟨div_nonneg (projectionEntropy_proj_nonneg h1 hP) hH0_pos.le,
    (div_le_one hH0_pos).mpr hHle⟩

/-- Any flip-invariant split `P₀ + Φ P₀ = 1` carries unit relative entropy `1` against itself. -/
theorem relProjectionEntropy_self_of_add_aut_eq_one {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : ∀ x, ω (Φ x) = ω x) {P₀ : B.Alg}
    (hadd : P₀ + Φ P₀ = 1) :
    relProjectionEntropy ω P₀ P₀ = 1 := by
  let q : ℝ := (ω P₀).re
  have hqadd : q + q = 1 := by
    have hvac : ω P₀ + ω (Φ P₀) = 1 := by rw [← map_add, hadd, h1]
    have hre := congrArg Complex.re hvac
    simpa [q, hinv, Complex.add_re, Complex.one_re] using hre
  have hq_pos : 0 < q := by linarith
  have hq_lt : q < 1 := by linarith
  have h1subq : 1 - q = q := by linarith
  have hH0 : projectionEntropy ω P₀ = -Real.log q := by
    unfold projectionEntropy
    change -(q * Real.log q) - (1 - q) * Real.log (1 - q) = -Real.log q
    rw [h1subq]
    have h : -(q * Real.log q) - q * Real.log q = -(q + q) * Real.log q := by ring
    rw [h, hqadd, neg_mul, one_mul]
  unfold relProjectionEntropy
  rw [hH0]
  exact div_self (ne_of_gt (neg_pos.mpr (Real.log_neg hq_pos hq_lt)))

end GeneralEntropy

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem exists_flipAut_complement_proj :
    ∃ (s₁ s₂ : B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P : B.Alg),
      (∀ x : B.Alg, Φ (Φ x) = x) ∧
      (∀ x : B.Alg, x ∈ B.dirOf s₁ s₂ ↔ star (Φ x) ∈ B.dirOf s₁ s₂) ∧
      IsProjection P ∧ P + Φ P = 1 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨_, s₁, s₂, flipAut, _, _, _, hflip_inv, _, _, hflip_dir, _, _, _, _, h1, _, _, _, hsum,
      hflip, _⟩
  refine ⟨s₁, s₂, flipAut, s₁ * star s₁, hflip_inv, hflip_dir, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · calc
        (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    · change star (s₁ * star s₁) = s₁ * star s₁
      rw [star_mul, star_star]
  · rw [map_mul, map_star, hflip, hsum]

/-- `B` admits a causal-reversal-invariant normalized state `ω` and a projection `P` maximizing
`relProjectionEntropy ω · P`. -/
theorem exists_maximal_relProjectionEntropy :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ : B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ (∀ x : B.Alg, Φ (Φ x) = x) ∧
      (∀ x : B.Alg, x ∈ B.dirOf s₁ s₂ ↔ star (Φ x) ∈ B.dirOf s₁ s₂) ∧
      (∀ x : B.Alg, ω (Φ x) = ω x) ∧
      IsProjection P ∧ P + Φ P = 1 ∧
      relProjectionEntropy ω P P = 1 ∧
      ∀ Q : B.Alg, IsProjection Q → relProjectionEntropy ω Q P ≤ 1 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, flipAut, _, hω1, _, hflip_inv, _, _, hflip_dir, _, hωflip, _, _, h1, _, _, _,
      hsum, hflip, _⟩
  have hP : IsProjection (s₁ * star s₁) :=
    ⟨by
      calc
        (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hadd : s₁ * star s₁ + flipAut (s₁ * star s₁) = 1 := by
    rw [map_mul, map_star, hflip, hsum]
  exact ⟨ω, s₁, s₂, flipAut, s₁ * star s₁, hω1, hflip_inv, hflip_dir, hωflip, hP, hadd,
    relProjectionEntropy_self_of_add_aut_eq_one hω1 hωflip hadd,
    fun Q hQ ↦ (relProjectionEntropy_bounds_of_add_aut_eq_one hω1 hωflip hadd hQ).2⟩

/-- `B` admits a normalized faithful state `ω`, complementary centralizer projections `P, Q`,
and a self-adjoint `ρ` with `ω ρ = 1` whose projective pinching lowers `gnsNormSq`. -/
theorem exists_strict_pinch_gnsNormSq_drop :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P Q ρ : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ IsProjection P ∧ IsProjection Q ∧ P + Q = 1 ∧ P * Q = 0 ∧
      P ∈ stateCentralizer ω ∧ IsSelfAdjoint ρ ∧ ω ρ = 1 ∧
      projPinch P Q ρ = 1 ∧
      gnsNormSq ω (projPinch P Q ρ) < gnsNormSq ω ρ := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, _, _, hω1, hfaith, _, _, _, _, _, _, _, _, h1, h2, h12, h21, hsum, _, _, _, _,
      hP1_cent, _, _, _, _, hω12⟩
  let P : B.Alg := s₁ * star s₁
  let Q : B.Alg := s₂ * star s₂
  let e : B.Alg := s₁ * star s₂
  let ρ : B.Alg := 1 + (e + star e)
  have hP : IsProjection P :=
    ⟨by calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hcompl : 1 - P = Q := by change 1 - s₁ * star s₁ = s₂ * star s₂; rw [← hsum]; abel
  have hQ : IsProjection Q := by rw [← hcompl]; exact hP.complement
  have hPQ : P * Q = 0 := by rw [← hcompl]; exact hP.mul_complement
  have hρ_sa : IsSelfAdjoint ρ := by
    change star (1 + (e + star e)) = 1 + (e + star e)
    rw [star_add, star_one, star_add, star_star, add_comm (star e) e]
  have hωe_star : ω (star e) = 0 := by rw [posMap_star, hω12, star_zero]
  have hωe : ω e = 0 := hω12
  have hωρ : ω ρ = 1 := by simp only [ρ, map_add, hω1, hωe, hωe_star, add_zero]
  have hPeP : P * e * P = 0 := by
    calc (s₁ * star s₁) * (s₁ * star s₂) * (s₁ * star s₁)
        = s₁ * (star s₁ * s₁) * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hQeQ : Q * e * Q = 0 := by
    calc (s₂ * star s₂) * (s₁ * star s₂) * (s₂ * star s₂)
        = s₂ * (star s₂ * s₁) * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
  have hpinch_e : projPinch P Q e = 0 := by unfold projPinch; rw [hPeP, hQeQ, add_zero]
  have hpinch_es : projPinch P Q (star e) = 0 := by
    rw [← projPinch_star hP hQ, hpinch_e, star_zero]
  have hpinch_ρ : projPinch P Q ρ = 1 := by
    simp only [ρ, projPinch_add, projPinch_one hP hQ hsum, hpinch_e, hpinch_es, add_zero]
  have hne : e + star e ≠ 0 := by
    intro h0
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) h0
    simp only [e, star_mul, star_star, mul_add, add_mul, mul_zero, zero_mul] at h
    have ha : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    have hb : star s₁ * (s₂ * star s₁) * s₂ = 0 := by
      calc star s₁ * (s₂ * star s₁) * s₂ = (star s₁ * s₂) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul]
    rw [ha, hb, add_zero] at h; exact one_ne_zero h
  have hdist_pos : 0 < hsDistSq ω ρ (projPinch P Q ρ) := by
    rw [hpinch_ρ]
    have hsub : ρ - 1 = e + star e := by simp only [ρ]; abel
    have hpos_val : 0 ≤ hsDistSq ω ρ 1 := hsDistSq_nonneg ω ρ 1
    refine lt_of_le_of_ne hpos_val (Ne.symm ?_)
    intro h0; unfold hsDistSq at h0; rw [hsub] at h0
    have hnonneg : (0 : ℂ) ≤ ω (star (e + star e) * (e + star e)) :=
      posMap_nonneg ω (star_mul_self_nonneg _)
    have him : (ω (star (e + star e) * (e + star e))).im = 0 :=
      (Complex.nonneg_iff.mp hnonneg).2.symm
    exact hne (hfaith _ (Complex.ext h0 him))
  have hpyth := gnsNormSq_projPinch_add_hsDistSq hP hQ hsum hPQ hP1_cent ρ
  exact ⟨ω, P, Q, ρ, hω1, hfaith, hP, hQ, hsum, hPQ, hP1_cent, hρ_sa, hωρ, hpinch_ρ, by linarith⟩

end BoundedSystem
