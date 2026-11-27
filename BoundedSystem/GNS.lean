module

public import BoundedSystem.InternalAlgebra
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
This module develops the Gelfand–Naimark–Segal (GNS) representation theory of the internal channel
C⋆-subalgebra `𝒜_int(G, ℓ)`, connecting directly to
`Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal` and deriving structural constraints on states
and Hilbert spaces:

* For any positive linear functional `ω : 𝒜_int(G, ℓ) →ₚ[ℂ] ℂ`, we wrap `ω.GNS` and
  `ω.gnsStarAlgHom` and construct the explicit cyclic vector `gnsCyclicVector ω : ω.GNS` satisfying:
  - Expectation recovery: `⟪Ω_ω, π_ω(X) Ω_ω⟫_ℂ = ω X`.
  - Unit norm for states: `‖Ω_ω‖ ^ 2 = (ω 1).re`, hence `‖Ω_ω‖ = 1` when `ω 1 = 1`.
  - Cyclicity: `DenseRange (fun X ↦ π_ω X Ω_ω)`.
* Any unital `StarAlgEquiv` `Φ : A₁ ≃⋆ₐ[ℂ] A₂` between star-ordered unital C⋆-algebras pulls back
  positive linear functionals (`pullbackPosMap`) and induces a canonical unitary equivalence
  `gnsIntertwiner Φ ω₂ : (pullbackPosMap Φ ω₂).GNS ≃ₗᵢ[ℂ] ω₂.GNS` preserving the cyclic vector and
  intertwining the GNS representations. Applied to `internalAlgebraEquivOfIso`, the GNS triple of
  `(G, ℓ)` is invariant up to canonical unitary equivalence across all representatives and labelings
  of `B = [G]_≅`.
* For the null system (`IsEmpty G.Node`), no normalized state (`ω 1 = 1`) exists.
* When `IsEmpty G.Channel`, any two states (`ω₁ 1 = 1`, `ω₂ 1 = 1`) on `𝒜_int(G, ℓ)` are necessarily
  equal.
* Every unital ⋆-character `χ : 𝒜_int(G, ℓ) →⋆ₐ[ℂ] ℂ` annihilates `genA`, `star genA`, and
  `causalPropagatorElem z`, and maps `retardedPropagatorElem z ↦ 1`.
* Whenever `A^(L+1) = 0` and `π_ω(A^L) ≠ 0` (in particular, for every faithful state when `L` is the
  maximal directed walk length), `ω.GNS` contains `L + 1` linearly independent vectors and hence
  satisfies `L + 1 ≤ Module.rank ℂ ω.GNS`. For any system with at least one channel
  (`Nonempty G.Channel`) and any faithful state `ω`, `2 ≤ Module.rank ℂ ω.GNS`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open UniformSpace

universe u

section GeneralGNS

variable {A A₁ A₂ : Type*}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
  [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]

/-- The canonical cyclic vector `Ω_ω ∈ ω.GNS` obtained from the unit `1 ∈ A` of a unital C⋆-algebra
equipped with a positive linear functional `ω : A →ₚ[ℂ] ℂ`. -/
noncomputable def gnsCyclicVector (ω : A →ₚ[ℂ] ℂ) : ω.GNS :=
  (ω.toPreGNS (1 : A) : ω.GNS)

/-- GNS Expectation Recovery: `⟪Ω_ω, π_ω(a) Ω_ω⟫_ℂ = ω a` for every `a : A`. -/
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
`Φ : A₁ ≃⋆ₐ[ℂ] A₂` yields a canonical surjective linear isometry (unitary equivalence)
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

/-- Representation Intertwining: `U (π_{ω₂ ∘ Φ}(x) ψ) = π_{ω₂}(Φ x) (U ψ)` for every observable
`x : A₁` and every state vector `ψ : (ω₂ ∘ Φ).GNS`. -/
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

namespace AcyclicMultigraph

section GaugeInvarianceOfGNS

/-- Any graph isomorphism `φ : G₁ ≅ G₂` and labelings `ℓ₁, ℓ₂` induce a canonical unitary
equivalence between the GNS Hilbert spaces of `G₁.InternalAlgebra ℓ₁` and `G₂.InternalAlgebra ℓ₂`,
independent of which isomorphism `φ` is chosen. -/
noncomputable def gnsIntertwinerOfIso {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node)
    (ω₂ : G₂.InternalAlgebra ℓ₂ →ₚ[ℂ] ℂ) :
    (pullbackPosMap (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂).toStarAlgHom ω₂).GNS ≃ₗᵢ[ℂ] ω₂.GNS :=
  gnsIntertwiner (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂) ω₂

theorem gnsIntertwinerOfIso_intertwines {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node)
    (ω₂ : G₂.InternalAlgebra ℓ₂ →ₚ[ℂ] ℂ)
    (x : G₁.InternalAlgebra ℓ₁)
    (ψ : (pullbackPosMap (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂).toStarAlgHom ω₂).GNS) :
    gnsIntertwinerOfIso φ ℓ₁ ℓ₂ ω₂
        ((pullbackPosMap (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂).toStarAlgHom ω₂).gnsStarAlgHom x ψ) =
      ω₂.gnsStarAlgHom (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ x)
        (gnsIntertwinerOfIso φ ℓ₁ ℓ₂ ω₂ ψ) :=
  gnsIntertwiner_intertwines (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂) ω₂ x ψ

end GaugeInvarianceOfGNS

section AxiomaticStateConstraints

variable (G : AcyclicMultigraph.{u})

/-- When `IsEmpty G.Node` (the null system), no positive linear functional `ω` on `𝒜_int(G, ℓ)` can
be normalized (`ω 1 = 1`). -/
theorem no_state_of_isEmpty_node [IsEmpty G.Node] {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (ω : G.InternalAlgebra ℓ →ₚ[ℂ] ℂ) : ω 1 ≠ 1 := by
  have h10 : (1 : G.InternalAlgebra ℓ) = 0 := by
    apply InternalAlgebra.ext
    rw [map_one, map_zero]
    ext i _
    exact isEmptyElim (ℓ i)
  rw [h10, map_zero]
  exact zero_ne_one

/-- When `G` has no channels (`IsEmpty G.Channel`), there is at most one normalized state
(`ω 1 = 1`) on `𝒜_int(G, ℓ)`. -/
theorem state_unique_of_isEmpty_channel [Finite G.Channel] [IsEmpty G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (ω₁ ω₂ : G.InternalAlgebra ℓ →ₚ[ℂ] ℂ)
    (h₁ : ω₁ 1 = 1) (h₂ : ω₂ 1 = 1) : ω₁ = ω₂ := by
  ext x
  obtain ⟨c, rfl⟩ := G.internalAlgebra_eq_scalars_of_isEmpty_channel ℓ x
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h₁, h₂]

/-- Every unital ⋆-character `χ : 𝒜_int(G, ℓ) →⋆ₐ[ℂ] ℂ` annihilates the adjacency generator `A`, its
adjoint `Aᴴ`, and every causal propagator `Δ(z)`, while evaluating every retarded propagator
`G_ret(z)` to `1`. -/
theorem character_genA_eq_zero [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (χ : G.InternalAlgebra ℓ →⋆ₐ[ℂ] ℂ) : χ (G.genA ℓ) = 0 := by
  have hpow : (χ (G.genA ℓ)) ^ n = 0 := by
    rw [← map_pow, G.genA_pow_card_eq_zero ℓ, map_zero]
  exact eq_zero_of_pow_eq_zero hpow

theorem character_star_genA_eq_zero [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (χ : G.InternalAlgebra ℓ →⋆ₐ[ℂ] ℂ) : χ (star (G.genA ℓ)) = 0 := by
  rw [map_star, G.character_genA_eq_zero ℓ χ, star_zero]

theorem character_retardedPropagatorElem_eq_one [Finite G.Channel] {n : ℕ} [NeZero n]
    (ℓ : Fin n ≃ G.Node) (χ : G.InternalAlgebra ℓ →⋆ₐ[ℂ] ℂ) (z : ℂ) :
    χ (G.retardedPropagatorElem ℓ z) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  unfold retardedPropagatorElem
  rw [Finset.sum_range_succ', map_add, pow_zero, map_one, map_sum]
  have htail : ∑ k ∈ Finset.range m, χ ((z • G.genA ℓ) ^ (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_pow, map_smul, G.character_genA_eq_zero ℓ χ, smul_zero, zero_pow (Nat.succ_ne_zero k)]
  rw [htail, zero_add]

theorem character_causalPropagatorElem_eq_zero [Finite G.Channel] {n : ℕ} [NeZero n]
    (ℓ : Fin n ≃ G.Node) (χ : G.InternalAlgebra ℓ →⋆ₐ[ℂ] ℂ) (z : ℂ) :
    χ (G.causalPropagatorElem ℓ z) = 0 := by
  rw [causalPropagatorElem, map_sub, map_star,
    G.character_retardedPropagatorElem_eq_one ℓ χ z, star_one, sub_self]

/-- If `T : E →ₗ[ℂ] E` satisfies `T ^ (L + 1) = 0` and `(T ^ L) v ≠ 0`, then `{v, T v, ..., T^L v}`
is linearly independent. -/
theorem linearIndependent_nilpotent_orbit {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] E) (L : ℕ) (hzero : T ^ (L + 1) = 0) {v : E} (hne : (T ^ L) v ≠ 0) :
    LinearIndependent ℂ (fun k : Fin (L + 1) ↦ (T ^ (k : ℕ)) v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnotall
  push Not at hnotall
  let S : Finset (Fin (L + 1)) := Finset.univ.filter fun k ↦ c k ≠ 0
  have hS : S.Nonempty := by
    rcases hnotall with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let m : Fin (L + 1) := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_min : ∀ k : Fin (L + 1), k < m → c k = 0 := by
    intro k hk
    by_contra hck
    have hle : m ≤ k := Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩)
    exact not_le_of_gt hk hle
  have happly := congrArg (T ^ (L - (m : ℕ))) hc
  rw [map_zero, map_sum] at happly
  have hterm : ∀ k : Fin (L + 1),
      (T ^ (L - (m : ℕ))) (c k • (T ^ (k : ℕ)) v) =
        if k = m then c m • (T ^ L) v else 0 := by
    intro k
    rw [map_smul, ← mul_apply_eq_comp, ← pow_add]
    by_cases hkm : k = m
    · subst hkm
      have hadd : L - (m : ℕ) + (m : ℕ) = L := Nat.sub_add_cancel (Nat.lt_succ_iff.mp m.isLt)
      simp [hadd]
    · simp only [hkm, ite_false]
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · rw [hm_min k hlt, zero_smul]
      · have hge : L + 1 ≤ L - (m : ℕ) + (k : ℕ) := by
          have : (m : ℕ) + 1 ≤ (k : ℕ) := hgt
          have : (m : ℕ) ≤ L := Nat.lt_succ_iff.mp m.isLt
          omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
        rw [hd, pow_add, hzero, zero_mul, LinearMap.zero_apply, smul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at happly
  rcases smul_eq_zero.mp happly with hcm0 | hTv0
  · exact hcm hcm0
  · exact hne hTv0

/-- For any positive linear functional `ω : 𝒜_int(G, ℓ) →ₚ[ℂ] ℂ`, if `(G.genA ℓ) ^ (L + 1) = 0` and
`π_ω((G.genA ℓ) ^ L) ≠ 0`, then the GNS Hilbert space `ω.GNS` has dimension at least `L + 1`. -/
theorem causal_depth_le_rank_gns {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (ω : G.InternalAlgebra ℓ →ₚ[ℂ] ℂ) (L : ℕ)
    (hzero : (G.genA ℓ) ^ (L + 1) = 0)
    (hne : ω.gnsStarAlgHom ((G.genA ℓ) ^ L) ≠ 0) :
    ((L + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ ω.GNS := by
  let T : ω.GNS →ₗ[ℂ] ω.GNS := (ω.gnsStarAlgHom (G.genA ℓ)).toLinearMap
  have hTpow : ∀ k : ℕ, T ^ k = (ω.gnsStarAlgHom ((G.genA ℓ) ^ k)).toLinearMap := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, map_one]
      rfl
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, map_mul]
      ext v
      rfl
  have hTzero : T ^ (L + 1) = 0 := by
    rw [hTpow (L + 1), hzero, map_zero]
    rfl
  have hTne : T ^ L ≠ 0 := by
    intro h0
    apply hne
    ext v
    have hv := congrFun (congrArg DFunLike.coe h0) v
    rw [hTpow L] at hv
    exact hv
  have hex : ∃ v : ω.GNS, (T ^ L) v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hTne (LinearMap.ext hall)
  rcases hex with ⟨v, hv⟩
  have hli := linearIndependent_nilpotent_orbit T L hTzero hv
  have hrank := hli.cardinal_lift_le_rank
  simpa using hrank

/-- Whenever a finite bounded system has at least one directed channel (`Nonempty G.Channel`) and
`ω` is any faithful positive linear functional on `𝒜_int(G, ℓ)`, the GNS Hilbert space necessarily
has dimension at least `2` (`2 ≤ Module.rank ℂ ω.GNS`). -/
theorem two_le_rank_gns_of_faithful [Finite G.Channel] [Nonempty G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (ω : G.InternalAlgebra ℓ →ₚ[ℂ] ℂ)
    (hf : IsFaithful ω) :
    (2 : Cardinal) ≤ Module.rank ℂ ω.GNS := by
  classical
  have hA_ne : G.genA ℓ ≠ 0 := by
    intro h0
    have hEmpty := (G.genA_eq_zero_iff_isEmpty_channel ℓ).mp h0
    exact not_nonempty_iff.mpr hEmpty inferInstance
  have hA_pow0 : (G.genA ℓ) ^ n = 0 := G.genA_pow_card_eq_zero ℓ
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ (G.genA ℓ) ^ k ≠ 0
  have h1_mem : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by simpa using hA_ne⟩
    by_contra hlt
    have hn1 : n = 0 ∨ n = 1 := by omega
    rcases hn1 with rfl | rfl
    · have e : G.Channel := Classical.arbitrary G.Channel
      exact Fin.elim0 (ℓ.symm (G.src e))
    · simp only [pow_one] at hA_pow0
      exact hA_ne hA_pow0
  let L : ℕ := S.max' ⟨1, h1_mem⟩
  have hL_ge1 : 1 ≤ L := Finset.le_max' S 1 h1_mem
  have hL_mem : L ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  have hL_ne : (G.genA ℓ) ^ L ≠ 0 := (Finset.mem_filter.mp hL_mem).2
  have hL_lt : L < n := by
    have hle : L < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hL_mem).1
    by_contra hge
    have hLn : L = n := by omega
    rw [hLn] at hL_ne
    exact hL_ne hA_pow0
  have hL1_zero : (G.genA ℓ) ^ (L + 1) = 0 := by
    by_contra hne
    have hmem : L + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    have hle : L + 1 ≤ L := Finset.le_max' S (L + 1) hmem
    omega
  have hpi_ne : ω.gnsStarAlgHom ((G.genA ℓ) ^ L) ≠ 0 := by
    intro h0
    apply hL_ne
    apply gnsStarAlgHom_injective_of_isFaithful hf
    rw [h0, map_zero]
  have hbound := G.causal_depth_le_rank_gns ℓ ω L hL1_zero hpi_ne
  have h2le : (2 : Cardinal) ≤ ((L + 1 : ℕ) : Cardinal) := by
    exact_mod_cast (by omega : 2 ≤ L + 1)
  exact h2le.trans hbound

end AxiomaticStateConstraints

end AcyclicMultigraph
