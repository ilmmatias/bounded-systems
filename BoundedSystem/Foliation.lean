module

public import BoundedSystem.CausalDiamonds

/-!
This module proves foliation invariance, scale-shift covariance, and the centralizer vs full
slice-transfer contrast for any `BoundedSystem`:

- Centralizer slice-transfer obstruction (`posMap_eq_of_centralizer_partial_isometry`,
  `not_exists_centralizer_partial_isometry_of_ne`), where a partial isometry
  `V ∈ stateCentralizer ω` transferring `P = star V * V` to `Q = V * star V` forces `ω P = ω Q`.
- Normalization of complementary projection weights (`posMap_add_compl_proj`).
- Unital `*-hom` laws (`scaleShift_one`, `scaleShift_add`, `scaleShift_mul`, `scaleShift_star`),
  scale-intertwining (`scaleShift_intertwine_left`, `scaleShift_intertwine_right`), horizon
  commutativity (`scaleShift_commute_proj`), injectivity and isometry (`scaleShift_injective`,
  `norm_scaleShift`), and irreversibility (`not_surjective_scaleShift`).
- Existence of a scale-transfer isometry `V` mapping `1` onto a proper projection of weight
  `(2 : ℂ)⁻¹ ≠ 1` (hence `V ∉ stateCentralizer ω`, `exists_scale_transfer_isometry`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralFoliation

variable {B : BoundedSystem.{u}}

/-- Any partial isometry `V ∈ stateCentralizer ω` transferring `P = star V * V` to `Q = V * star V`
forces equal weight `ω P = ω Q`. -/
theorem posMap_eq_of_centralizer_partial_isometry {ω : B.Alg →ₚ[ℂ] ℂ} {V P Q : B.Alg}
    (hV : V ∈ stateCentralizer ω) (hsrc : star V * V = P) (htgt : V * star V = Q) :
    ω P = ω Q := by
  rw [← hsrc, ← htgt]
  exact (star_mem hV) V

/-- Two projections of distinct `ω`-weight cannot be linked by a partial isometry inside
`stateCentralizer ω`. -/
theorem not_exists_centralizer_partial_isometry_of_ne {ω : B.Alg →ₚ[ℂ] ℂ} {P Q : B.Alg}
    (hne : ω P ≠ ω Q) :
    ¬ ∃ V : B.Alg, V ∈ stateCentralizer ω ∧ star V * V = P ∧ V * star V = Q := by
  rintro ⟨V, hV, hsrc, htgt⟩
  exact hne (posMap_eq_of_centralizer_partial_isometry hV hsrc htgt)

/-- Complementary projections have `ω`-weights summing to `1` in every normalized state. -/
theorem posMap_add_compl_proj {ω : B.Alg →ₚ[ℂ] ℂ} (P : B.Alg) (h1 : ω 1 = 1) :
    ω P + ω (1 - P) = 1 := by
  rw [← map_add, add_sub_cancel, h1]

/-- Binary scale-refinement endomorphism `x ↦ s₁ * x * star s₁ + s₂ * x * star s₂`
associated with a Cuntz splitting `(s₁, s₂)`. -/
def scaleShift (s₁ s₂ x : B.Alg) : B.Alg :=
  s₁ * x * star s₁ + s₂ * x * star s₂

private theorem scaleShift_orth {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    star s₁ * s₂ = 0 ∧ star s₂ * s₁ = 0 := by
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁, h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h; exact add_eq_left.mp h
  exact ⟨h12, by have h := congrArg star h12; simpa [star_mul] using h⟩

theorem scaleShift_one {s₁ s₂ : B.Alg} (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    scaleShift s₁ s₂ 1 = 1 := by
  simpa [scaleShift] using hsum

theorem scaleShift_zero (s₁ s₂ : B.Alg) : scaleShift s₁ s₂ 0 = 0 := by
  simp [scaleShift]

theorem scaleShift_add (s₁ s₂ x y : B.Alg) :
    scaleShift s₁ s₂ (x + y) = scaleShift s₁ s₂ x + scaleShift s₁ s₂ y := by
  simp only [scaleShift, mul_add, add_mul]; abel

theorem scaleShift_sub (s₁ s₂ x y : B.Alg) :
    scaleShift s₁ s₂ (x - y) = scaleShift s₁ s₂ x - scaleShift s₁ s₂ y := by
  simp only [scaleShift, mul_sub, sub_mul]; abel

theorem scaleShift_neg (s₁ s₂ x : B.Alg) :
    scaleShift s₁ s₂ (-x) = -scaleShift s₁ s₂ x := by
  simp only [scaleShift, mul_neg, neg_mul, neg_add]

theorem scaleShift_star (s₁ s₂ x : B.Alg) :
    scaleShift s₁ s₂ (star x) = star (scaleShift s₁ s₂ x) := by
  simp only [scaleShift, star_add, star_mul, star_star, mul_assoc]

theorem scaleShift_mul {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (x y : B.Alg) :
    scaleShift s₁ s₂ (x * y) = scaleShift s₁ s₂ x * scaleShift s₁ s₂ y := by
  rcases scaleShift_orth h1 h2 hsum with ⟨h12, h21⟩
  dsimp only [scaleShift]
  rw [add_mul, mul_add, mul_add]
  have h11 : (s₁ * x * star s₁) * (s₁ * y * star s₁) = s₁ * (x * y) * star s₁ := by
    calc (s₁ * x * star s₁) * (s₁ * y * star s₁)
        = s₁ * x * (star s₁ * s₁) * y * star s₁ := by simp only [mul_assoc]
      _ = s₁ * (x * y) * star s₁ := by rw [h1, mul_one]; simp only [mul_assoc]
  have h22 : (s₂ * x * star s₂) * (s₂ * y * star s₂) = s₂ * (x * y) * star s₂ := by
    calc (s₂ * x * star s₂) * (s₂ * y * star s₂)
        = s₂ * x * (star s₂ * s₂) * y * star s₂ := by simp only [mul_assoc]
      _ = s₂ * (x * y) * star s₂ := by rw [h2, mul_one]; simp only [mul_assoc]
  have h12m : (s₁ * x * star s₁) * (s₂ * y * star s₂) = 0 := by
    calc (s₁ * x * star s₁) * (s₂ * y * star s₂)
        = s₁ * x * (star s₁ * s₂) * y * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
  have h21m : (s₂ * x * star s₂) * (s₁ * y * star s₁) = 0 := by
    calc (s₂ * x * star s₂) * (s₁ * y * star s₁)
        = s₂ * x * (star s₂ * s₁) * y * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
  rw [h11, h22, h12m, h21m, add_zero, zero_add]

theorem scaleShift_intertwine_left {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (x : B.Alg) :
    s₁ * x = scaleShift s₁ s₂ x * s₁ := by
  rcases scaleShift_orth h1 h2 hsum with ⟨_, h21⟩
  dsimp only [scaleShift]
  rw [add_mul, mul_assoc, mul_assoc, h1, mul_one, mul_assoc, mul_assoc, h21, mul_zero, mul_zero,
    add_zero]

theorem scaleShift_intertwine_right {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (x : B.Alg) :
    s₂ * x = scaleShift s₁ s₂ x * s₂ := by
  rcases scaleShift_orth h1 h2 hsum with ⟨h12, _⟩
  dsimp only [scaleShift]
  rw [add_mul, mul_assoc, mul_assoc, h12, mul_zero, mul_zero, zero_add, mul_assoc, mul_assoc, h2,
    mul_one]

theorem scaleShift_commute_proj {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (x : B.Alg) :
    Commute (s₁ * star s₁) (scaleShift s₁ s₂ x) := by
  rcases scaleShift_orth h1 h2 hsum with ⟨h12, h21⟩
  change (s₁ * star s₁) * scaleShift s₁ s₂ x = scaleShift s₁ s₂ x * (s₁ * star s₁)
  dsimp only [scaleShift]
  rw [mul_add, add_mul]
  have hL1 : (s₁ * star s₁) * (s₁ * x * star s₁) = s₁ * x * star s₁ := by
    calc (s₁ * star s₁) * (s₁ * x * star s₁)
        = s₁ * (star s₁ * s₁) * x * star s₁ := by simp only [mul_assoc]
      _ = s₁ * x * star s₁ := by rw [h1, mul_one]
  have hL2 : (s₁ * star s₁) * (s₂ * x * star s₂) = 0 := by
    calc (s₁ * star s₁) * (s₂ * x * star s₂)
        = s₁ * (star s₁ * s₂) * x * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
  have hR1 : (s₁ * x * star s₁) * (s₁ * star s₁) = s₁ * x * star s₁ := by
    calc (s₁ * x * star s₁) * (s₁ * star s₁)
        = s₁ * x * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * x * star s₁ := by rw [h1, mul_one]
  have hR2 : (s₂ * x * star s₂) * (s₁ * star s₁) = 0 := by
    calc (s₂ * x * star s₂) * (s₁ * star s₁)
        = s₂ * x * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  rw [hL1, hL2, hR1, hR2]

theorem scaleShift_injective {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    Function.Injective (scaleShift s₁ s₂) := by
  intro x y hxy
  have h0 : s₁ * x = s₁ * y := by
    rw [scaleShift_intertwine_left h1 h2 hsum x, hxy, ← scaleShift_intertwine_left h1 h2 hsum y]
  have h := congrArg (fun u : B.Alg ↦ star s₁ * u) h0
  simpa [← mul_assoc, h1] using h

theorem norm_scaleShift {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (x : B.Alg) :
    ‖scaleShift s₁ s₂ x‖ = ‖x‖ := by
  let φ : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := scaleShift s₁ s₂
      map_one' := scaleShift_one hsum
      map_mul' := scaleShift_mul h1 h2 hsum
      map_zero' := scaleShift_zero s₁ s₂
      map_add' := scaleShift_add s₁ s₂
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, scaleShift, mul_smul_comm, smul_mul_assoc,
          mul_one, ← smul_add, hsum]
      map_star' := scaleShift_star s₁ s₂ }
  exact NonUnitalStarAlgHom.norm_map φ.toNonUnitalStarAlgHom (scaleShift_injective h1 h2 hsum) x

/-- The binary scale-refinement endomorphism `scaleShift s₁ s₂` is non-surjective, as the
cross-branch transition `s₁ * star s₂` does not lie in its range. -/
theorem not_surjective_scaleShift {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    ¬ Function.Surjective (scaleShift s₁ s₂) := by
  rcases scaleShift_orth h1 h2 hsum with ⟨_, h21⟩
  intro hsurj
  rcases hsurj (s₁ * star s₂) with ⟨x, hx⟩
  have hcomm := scaleShift_commute_proj h1 h2 hsum x
  rw [hx] at hcomm
  have hL : (s₁ * star s₁) * (s₁ * star s₂) = s₁ * star s₂ := by
    calc (s₁ * star s₁) * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by
          simp only [mul_assoc]
      _ = s₁ * star s₂ := by rw [h1, mul_one]
  have hR : (s₁ * star s₂) * (s₁ * star s₁) = 0 := by
    calc (s₁ * star s₂) * (s₁ * star s₁) = s₁ * (star s₂ * s₁) * star s₁ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have h0 : s₁ * star s₂ = 0 := by rw [← hL, hcomm.eq, hR]
  have h10 : (1 : B.Alg) = 0 := by
    calc (1 : B.Alg) = (star s₁ * s₁) * (star s₂ * s₂) := by rw [h1, h2, mul_one]
      _ = star s₁ * (s₁ * star s₂) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  exact one_ne_zero h10

end GeneralFoliation

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a normalized state `ω` and a scale-transfer isometry `V : B.Alg` mapping `1` onto a
proper projection of weight `(2 : ℂ)⁻¹ ≠ 1` (hence `V ∉ stateCentralizer ω`). -/
theorem exists_scale_transfer_isometry :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (V : B.Alg),
      ω 1 = 1 ∧ star V * V = 1 ∧ IsProjection (V * star V) ∧
      ω (V * star V) = (2 : ℂ)⁻¹ ∧ ω (V * star V) ≠ ω 1 ∧
      V ∉ stateCentralizer ω := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, _, _, _, hω1, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, _, hwt, _, _⟩
  have hproj : IsProjection (s₁ * star s₁) :=
    ⟨by calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hne : ω (s₁ * star s₁) ≠ ω 1 := by
    rw [hwt, hω1]; norm_num
  have hnotcent : s₁ ∉ stateCentralizer ω := fun hV ↦
    hne (posMap_eq_of_centralizer_partial_isometry hV h1 rfl).symm
  exact ⟨ω, s₁, hω1, h1, hproj, hwt, hne, hnotcent⟩

end BoundedSystem
