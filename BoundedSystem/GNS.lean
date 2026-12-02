module

public import BoundedSystem.Propagator
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
This module builds the GNS Hilbert-space representation of any positive linear functional on a
unital C⋆-algebra and rules out multiplicative characters on a `BoundedSystem` `B`:

- GNS pre-Hilbert quotient, completion, cyclic vector `gnsCyclicVector ω`, expectation recovery, and
  unitary equivalence for pullbacks along `*-algebra` isomorphisms.
- Every `BoundedSystem` admits no unital `*-algebra` homomorphism `B.Alg →⋆ₐ[ℂ] ℂ`, ruling out
  dispersion-free classical point evaluations.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open UniformSpace

universe u

section GeneralGNS

variable {A A₁ A₂ : Type*}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
  [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]

/-- The cyclic vector `Ω_ω ∈ ω.GNS` obtained from the unit `1 ∈ A` of a unital C⋆-algebra equipped
with a positive linear functional `ω : A →ₚ[ℂ] ℂ`. -/
noncomputable def gnsCyclicVector (ω : A →ₚ[ℂ] ℂ) : ω.GNS :=
  (ω.toPreGNS (1 : A) : ω.GNS)

/-- `⟪Ω_ω, π_ω(a) Ω_ω⟫_ℂ = ω a` for every `a : A`. -/
@[simp]
theorem gns_expectation (ω : A →ₚ[ℂ] ℂ) (a : A) :
    ⟪gnsCyclicVector ω, ω.gnsStarAlgHom a (gnsCyclicVector ω)⟫_ℂ = ω a := by
  unfold gnsCyclicVector
  change ⟪(ω.toPreGNS 1 : ω.GNS), (ω.gnsNonUnitalStarAlgHom a) (ω.toPreGNS 1 : ω.GNS)⟫_ℂ = ω a
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, Completion.inner_coe,
    PositiveLinearMap.preGNS_inner_def]
  simp [PositiveLinearMap.leftMulMapPreGNS]

/-- Squared norm of the GNS cyclic vector equals `(ω 1).re`. -/
theorem gns_cyclicVector_norm_sq (ω : A →ₚ[ℂ] ℂ) :
    ‖gnsCyclicVector ω‖ ^ 2 = (ω 1).re := by
  have h := congrArg Complex.re (PositiveLinearMap.preGNS_norm_sq ω (ω.toPreGNS (1 : A)))
  unfold gnsCyclicVector
  rw [Completion.norm_coe]
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
  simpa using h

/-- If `ω` is a state (`ω 1 = 1`), the GNS cyclic vector `Ω_ω` has unit norm `‖Ω_ω‖ = 1`. -/
theorem gns_cyclicVector_norm_eq_one (ω : A →ₚ[ℂ] ℂ) (hstate : ω 1 = 1) :
    ‖gnsCyclicVector ω‖ = 1 := by
  have hsq : ‖gnsCyclicVector ω‖ ^ 2 = 1 := by
    rw [gns_cyclicVector_norm_sq, hstate, Complex.one_re]
  nlinarith [norm_nonneg (gnsCyclicVector ω)]

/-- The orbit `{π_ω(a) Ω_ω | a : A}` is dense in `ω.GNS`. -/
theorem gns_cyclicVector_denseRange (ω : A →ₚ[ℂ] ℂ) :
    DenseRange (fun a : A ↦ ω.gnsStarAlgHom a (gnsCyclicVector ω)) := by
  have hfun : (fun a : A ↦ ω.gnsStarAlgHom a (gnsCyclicVector ω)) =
      (fun a : A ↦ (ω.toPreGNS a : ω.GNS)) := by
    funext a
    unfold gnsCyclicVector
    change (ω.gnsNonUnitalStarAlgHom a) (ω.toPreGNS 1 : ω.GNS) = (ω.toPreGNS a : ω.GNS)
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
    congr 1
    simp [PositiveLinearMap.leftMulMapPreGNS]
  rw [hfun]
  exact Completion.denseRange_coe.comp (ω.toPreGNS.surjective.denseRange)
    (Completion.continuous_coe _)

/-- Any unital ⋆-algebra homomorphism between star-ordered C⋆-algebras is monotone. -/
theorem starAlgHom_monotone (f : A₁ →⋆ₐ[ℂ] A₂) : Monotone f := by
  intro x y hxy
  rw [StarOrderedRing.le_iff] at hxy ⊢
  rcases hxy with ⟨p, hp, rfl⟩
  refine ⟨f p, ?_, map_add f x p⟩
  induction hp using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    exact AddSubmonoid.subset_closure ⟨f s, by rw [map_mul, map_star]⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add u v _ _ ihu ihv =>
    rw [map_add]
    exact add_mem ihu ihv

/-- Pullback of a positive linear functional `ω₂ : A₂ →ₚ[ℂ] ℂ` along any unital ⋆-algebra
homomorphism `Φ : A₁ →⋆ₐ[ℂ] A₂`. -/
noncomputable def pullbackPosMap (Φ : A₁ →⋆ₐ[ℂ] A₂) (ω₂ : A₂ →ₚ[ℂ] ℂ) : A₁ →ₚ[ℂ] ℂ where
  toLinearMap := ω₂.toLinearMap.comp Φ.toLinearMap
  monotone' := ω₂.monotone'.comp (starAlgHom_monotone Φ)

@[simp]
theorem pullbackPosMap_apply (Φ : A₁ →⋆ₐ[ℂ] A₂) (ω₂ : A₂ →ₚ[ℂ] ℂ) (x : A₁) :
    pullbackPosMap Φ ω₂ x = ω₂ (Φ x) :=
  rfl

/-- Pre-GNS linear isometry induced by a unital ⋆-algebra equivalence `Φ : A₁ ≃⋆ₐ[ℂ] A₂`. -/
noncomputable def preGNSLinearIsometry (Φ : A₁ ≃⋆ₐ[ℂ] A₂) (ω₂ : A₂ →ₚ[ℂ] ℂ) :
    (pullbackPosMap Φ.toStarAlgHom ω₂).PreGNS →ₗᵢ[ℂ] ω₂.PreGNS where
  toLinearMap :=
    ω₂.toPreGNS.toLinearMap ∘ₗ Φ.toStarAlgHom.toLinearMap ∘ₗ
      (pullbackPosMap Φ.toStarAlgHom ω₂).ofPreGNS.toLinearMap
  norm_map' a := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS]
    congr 2
    change ω₂ (star (Φ _) * Φ _) = ω₂ (Φ (star _ * _))
    rw [map_mul Φ, map_star Φ]

/-- Inverse pre-GNS linear isometry induced by `Φ.symm`. -/
noncomputable def preGNSLinearIsometrySymm (Φ : A₁ ≃⋆ₐ[ℂ] A₂) (ω₂ : A₂ →ₚ[ℂ] ℂ) :
    ω₂.PreGNS →ₗᵢ[ℂ] (pullbackPosMap Φ.toStarAlgHom ω₂).PreGNS where
  toLinearMap :=
    (pullbackPosMap Φ.toStarAlgHom ω₂).toPreGNS.toLinearMap ∘ₗ
      Φ.symm.toStarAlgHom.toLinearMap ∘ₗ ω₂.ofPreGNS.toLinearMap
  norm_map' b := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS]
    congr 2
    change ω₂ (Φ (star (Φ.symm _) * Φ.symm _)) = ω₂ (star _ * _)
    rw [map_mul, map_star, Φ.apply_symm_apply]

/-- Pulling back any positive linear functional `ω₂` along a unital ⋆-algebra isomorphism
`Φ : A₁ ≃⋆ₐ[ℂ] A₂` yields a surjective linear isometry (unitary equivalence)
`U : (pullbackPosMap Φ ω₂).GNS ≃ₗᵢ[ℂ] ω₂.GNS`. -/
noncomputable def gnsIntertwiner (Φ : A₁ ≃⋆ₐ[ℂ] A₂) (ω₂ : A₂ →ₚ[ℂ] ℂ) :
    (pullbackPosMap Φ.toStarAlgHom ω₂).GNS ≃ₗᵢ[ℂ] ω₂.GNS where
  toFun := (preGNSLinearIsometry Φ ω₂).toContinuousLinearMap.completion
  map_add' := (preGNSLinearIsometry Φ ω₂).toContinuousLinearMap.completion.map_add'
  map_smul' := (preGNSLinearIsometry Φ ω₂).toContinuousLinearMap.completion.map_smul'
  invFun := (preGNSLinearIsometrySymm Φ ω₂).toContinuousLinearMap.completion
  left_inv := fun ψ ↦ by
    induction ψ using Completion.induction_on with
    | hp =>
      exact isClosed_eq
        ((preGNSLinearIsometrySymm Φ ω₂).toContinuousLinearMap.completion.continuous.comp
          (preGNSLinearIsometry Φ ω₂).toContinuousLinearMap.completion.continuous)
        continuous_id
    | ih a =>
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe]
      congr 1
      simp [preGNSLinearIsometry, preGNSLinearIsometrySymm]
  right_inv := fun ψ ↦ by
    induction ψ using Completion.induction_on with
    | hp =>
      exact isClosed_eq
        ((preGNSLinearIsometry Φ ω₂).toContinuousLinearMap.completion.continuous.comp
          (preGNSLinearIsometrySymm Φ ω₂).toContinuousLinearMap.completion.continuous)
        continuous_id
    | ih b =>
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe]
      congr 1
      simp [preGNSLinearIsometry, preGNSLinearIsometrySymm]
  norm_map' ψ := by
    induction ψ using Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (preGNSLinearIsometry Φ ω₂).toContinuousLinearMap.completion.continuous.norm
        continuous_norm
    | ih a =>
      change ‖(preGNSLinearIsometry Φ ω₂).toContinuousLinearMap.completion
          (a : (pullbackPosMap Φ.toStarAlgHom ω₂).GNS)‖ =
        ‖(a : (pullbackPosMap Φ.toStarAlgHom ω₂).GNS)‖
      rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
      exact (preGNSLinearIsometry Φ ω₂).norm_map a

@[simp]
theorem gnsIntertwiner_apply_coe (Φ : A₁ ≃⋆ₐ[ℂ] A₂) (ω₂ : A₂ →ₚ[ℂ] ℂ)
    (a : (pullbackPosMap Φ.toStarAlgHom ω₂).PreGNS) :
    gnsIntertwiner Φ ω₂ (a : (pullbackPosMap Φ.toStarAlgHom ω₂).GNS) =
      (preGNSLinearIsometry Φ ω₂ a : ω₂.GNS) :=
  ContinuousLinearMap.completion_apply_coe (preGNSLinearIsometry Φ ω₂).toContinuousLinearMap a

/-- The unitary intertwiner maps the cyclic vector `Ω_{ω₂ ∘ Φ}` to `Ω_{ω₂}`. -/
@[simp]
theorem gnsIntertwiner_cyclicVector (Φ : A₁ ≃⋆ₐ[ℂ] A₂) (ω₂ : A₂ →ₚ[ℂ] ℂ) :
    gnsIntertwiner Φ ω₂ (gnsCyclicVector (pullbackPosMap Φ.toStarAlgHom ω₂)) =
      gnsCyclicVector ω₂ := by
  unfold gnsCyclicVector
  rw [gnsIntertwiner_apply_coe]
  congr 1
  simp [preGNSLinearIsometry]

/-- `U (π_{ω₂ ∘ Φ}(x) ψ) = π_{ω₂}(Φ x) (U ψ)` for every observable `x : A₁` and every state vector
`ψ : (ω₂ ∘ Φ).GNS`. -/
theorem gnsIntertwiner_intertwines (Φ : A₁ ≃⋆ₐ[ℂ] A₂) (ω₂ : A₂ →ₚ[ℂ] ℂ)
    (x : A₁) (ψ : (pullbackPosMap Φ.toStarAlgHom ω₂).GNS) :
    gnsIntertwiner Φ ω₂ ((pullbackPosMap Φ.toStarAlgHom ω₂).gnsStarAlgHom x ψ) =
      ω₂.gnsStarAlgHom (Φ x) (gnsIntertwiner Φ ω₂ ψ) := by
  induction ψ using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((gnsIntertwiner Φ ω₂).continuous.comp
        ((pullbackPosMap Φ.toStarAlgHom ω₂).gnsStarAlgHom x).continuous)
      ((ω₂.gnsStarAlgHom (Φ x)).continuous.comp (gnsIntertwiner Φ ω₂).continuous)
  | ih a =>
    change gnsIntertwiner Φ ω₂
        (((pullbackPosMap Φ.toStarAlgHom ω₂).gnsNonUnitalStarAlgHom x) a) =
      (ω₂.gnsNonUnitalStarAlgHom (Φ x)) (gnsIntertwiner Φ ω₂ a)
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, gnsIntertwiner_apply_coe,
      gnsIntertwiner_apply_coe, PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
    congr 1
    simp [preGNSLinearIsometry, PositiveLinearMap.leftMulMapPreGNS]

/-- A positive linear functional `ω` is faithful if `ω (star x * x) = 0 → x = 0`. -/
def IsFaithful (ω : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ x : A, ω (star x * x) = 0 → x = 0

/-- The GNS representation of a faithful positive linear functional is injective. -/
theorem gnsStarAlgHom_injective_of_isFaithful {ω : A →ₚ[ℂ] ℂ} (hf : IsFaithful ω) :
    Function.Injective ω.gnsStarAlgHom := by
  intro x y hxy
  have hsub : ω.gnsStarAlgHom (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hinner : ω (star (x - y) * (x - y)) = 0 := by
    rw [← gns_expectation ω (star (x - y) * (x - y)), map_mul, mul_apply_eq_comp, hsub,
      zero_apply, map_zero, inner_zero_right]
  exact sub_eq_zero.mp (hf (x - y) hinner)

end GeneralGNS

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- No unital `*-algebra` homomorphism `B.Alg →⋆ₐ[ℂ] ℂ` exists on a `BoundedSystem`, ruling out
dispersion-free classical point evaluations. -/
theorem isEmpty_starAlgHom_complex : IsEmpty (B.Alg →⋆ₐ[ℂ] ℂ) := by
  refine ⟨fun χ ↦ ?_⟩
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  have h1 : χ (s₁ * star s₁) = 1 := by
    rw [map_mul, mul_comm, ← map_mul, hs.star_left_mul_left, map_one]
  have h2 : χ (s₂ * star s₂) = 1 := by
    rw [map_mul, mul_comm, ← map_mul, hs.star_right_mul_right, map_one]
  have hsum : χ (s₁ * star s₁) + χ (s₂ * star s₂) = 1 := by
    rw [← map_add, hs.range_add, map_one]
  rw [h1, h2] at hsum
  norm_num at hsum

end BoundedSystem
