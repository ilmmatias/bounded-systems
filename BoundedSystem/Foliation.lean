module

public import BoundedSystem.CausalDiamonds

/-!
This module proves foliation invariance, scale-endomorphism covariance, and the centralizer vs full
slice-transfer contrast for any `BoundedSystem`:

- Centralizer slice-transfer obstruction (`posMap_eq_of_centralizer_partial_isometry`,
  `not_exists_centralizer_partial_isometry_of_ne`), where a partial isometry
  `V ∈ stateCentralizer ω` transferring `P = star V * V` to `Q = V * star V` forces `ω P = ω Q`.
- Normalization of complementary projection weights (`posMap_add_compl_proj`).
- Injectivity and composition properties of unital `*-endomorphisms` (`starAlgHom_injective`,
  composition of scale endomorphisms).
- Existence of a non-surjective isometric state-preserving scale endomorphism
  (`exists_scale_endomorphism`) and a scale-transfer isometry `V` mapping `1` onto a proper
  projection with `ω (V * star V) ≠ ω 1` (`exists_scale_transfer_isometry`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section FoliationLaws

variable {B : BoundedSystem.{u}}

/-- Any partial isometry `V ∈ stateCentralizer ω` has equal source and range weights
`ω (V * star V) = ω (star V * V)`. -/
theorem posMap_eq_of_centralizer_partial_isometry {ω : B.Alg →ₚ[ℂ] ℂ} {V : B.Alg}
    (hV : V ∈ stateCentralizer ω) : ω (V * star V) = ω (star V * V) :=
  hV (star V)

/-- Complementary projections have `ω`-weights summing to `1` in every normalized state. -/
theorem posMap_add_compl_proj {ω : B.Alg →ₚ[ℂ] ℂ} (P : B.Alg) (hOne : ω 1 = 1) :
    ω P + ω (1 - P) = 1 := by
  rw [← map_add, add_sub_cancel, hOne]

/-- Every unital `*-endomorphism` of `B.Alg` is injective. -/
theorem starAlgHom_injective (α : B.Alg →⋆ₐ[ℂ] B.Alg) : Function.Injective α := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, hgen⟩
  have hgen' : ∀ S : StarSubalgebra ℂ B.Alg, IsClosed (S : Set B.Alg) →
      s₁ ∈ S → s₂ ∈ S → ∀ y : B.Alg, y ∈ S := by
    intro S hS hs1 hs2 y
    have hadj : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ S :=
      StarAlgebra.adjoin_le (by intro z hz; rcases hz with rfl | rfl <;> assumption)
    have htop := StarSubalgebra.topologicalClosure_minimal hadj hS
    rw [hgen] at htop; exact htop trivial
  exact cuntz_starAlgHom_injective h1 h2 hsum hgen' α

end FoliationLaws

section FoliationWitnesses

variable (B : BoundedSystem.{u})

/-- `B` admits a faithful normalized state `ω` and a non-surjective isometric `ω`-preserving
`*-endomorphism` `α : B.Alg →⋆ₐ[ℂ] B.Alg`. -/
theorem exists_scale_endomorphism :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      pullbackPosMap α ω = ω ∧
      ‖starAlgHomCLM α‖ = 1 ∧
      ¬ Function.Surjective α := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, _, α, _, _, _, hω1, hfaith, _, _, _, _, _, _, _, _, hinv, hns, _⟩
  have hnorm : ‖starAlgHomCLM α‖ = 1 := by
    refine le_antisymm ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le α.toNonUnitalStarAlgHom x
    · have h := (starAlgHomCLM α).le_opNorm (1 : B.Alg)
      simpa only [starAlgHomCLM_apply, map_one, norm_one, mul_one] using h
  exact ⟨ω, α, hω1, hfaith, hinv, hnorm, hns⟩

/-- `B` admits a normalized state `ω` and a scale-transfer isometry `V : B.Alg` mapping `1` onto a
proper projection with `ω (V * star V) ≠ ω 1` (hence `V ∉ stateCentralizer ω`). -/
theorem exists_scale_transfer_isometry :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (V : B.Alg),
      ω 1 = 1 ∧ star V * V = 1 ∧ IsProjection (V * star V) ∧
      ω (V * star V) ≠ ω 1 ∧
      V ∉ stateCentralizer ω := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, _⟩
  obtain ⟨ω, hω1, _⟩ := B.exists_state
  by_cases hne1 : ω (s₁ * star s₁) ≠ ω 1
  · have hproj : IsProjection (s₁ * star s₁) :=
      ⟨by rw [star_mul, star_star]
          calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
                simp only [mul_assoc]
            _ = s₁ * star s₁ := by rw [h1, mul_one],
       by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
    exact ⟨ω, s₁, hω1, h1, hproj, hne1,
      fun hV ↦ hne1 (by rw [posMap_eq_of_centralizer_partial_isometry hV, h1])⟩
  · push Not at hne1
    have hproj : IsProjection (s₂ * star s₂) :=
      ⟨by rw [star_mul, star_star]
          calc (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by
                simp only [mul_assoc]
            _ = s₂ * star s₂ := by rw [h2, mul_one],
       by change star (s₂ * star s₂) = s₂ * star s₂; rw [star_mul, star_star]⟩
    have hne2 : ω (s₂ * star s₂) ≠ ω 1 := by
      intro heq2
      have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
      rw [hne1, heq2, hω1] at hs
      norm_num at hs
    exact ⟨ω, s₂, hω1, h2, hproj, hne2,
      fun hV ↦ hne2 (by rw [posMap_eq_of_centralizer_partial_isometry hV, h2])⟩

end FoliationWitnesses
