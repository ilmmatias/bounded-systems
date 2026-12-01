module

public import BoundedSystem.Propagator
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
This module builds the GNS Hilbert-space representation of any positive linear functional on a
unital C⋆-algebra and defines Hilbert-space `*-representations` of a `BoundedSystem` `B`:

- GNS pre-Hilbert quotient, completion, cyclic vector `gnsCyclicVector ω`, expectation recovery, and
  unitary equivalence for pullbacks along `*-algebra` isomorphisms.
- `B.HilbertRep ℋ` as unital `*-algebra` homomorphisms `B.Alg →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)`, transporting
  acyclicity, nilpotency at `B.causalDepth`, and scaled partial-isometry laws.
- The `flipAut`-twisted and `signAut`-twisted representations `hilbertRepTwist` and
  `hilbertRepSignTwist`, plus the canonical GNS representation `B.gnsHilbertRep ω`.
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

/-- The canonical cyclic vector `Ω_ω ∈ ω.GNS` obtained from the unit `1 ∈ A` of a unital C⋆-algebra
equipped with a positive linear functional `ω : A →ₚ[ℂ] ℂ`. -/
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

/-- `U (π_{ω₂ ∘ Φ}(x) ψ) = π_{ω₂}(Φ x) (U ψ)` for every observable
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

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- When `B.fwd = 0`, any two normalized states on `B.Alg` coincide. -/
theorem state_unique_of_fwd_eq_zero (hf : B.fwd = 0)
    (ω₁ ω₂ : B.Alg →ₚ[ℂ] ℂ) (h₁ : ω₁ 1 = 1) (h₂ : ω₂ 1 = 1) : ω₁ = ω₂ := by
  ext x
  rcases B.exists_smul_one_of_fwd_eq_zero hf x with ⟨c, rfl⟩
  simp [map_smul, h₁, h₂]

/-- Every unital `*-character` on `B.Alg` annihilates `B.fwd` (Axiom 5). -/
@[simp]
theorem character_fwd_eq_zero (χ : B.Alg →⋆ₐ[ℂ] ℂ) : χ B.fwd = 0 := by
  by_contra hne
  have hu : IsUnit (χ (1 - (χ B.fwd)⁻¹ • B.fwd)) :=
    (B.acyclic (χ B.fwd)⁻¹).map χ.toRingHom
  rw [map_sub, map_one, map_smul, smul_eq_mul, inv_mul_cancel₀ hne, sub_self] at hu
  exact not_isUnit_zero hu

@[simp]
theorem character_bwd_eq_zero (χ : B.Alg →⋆ₐ[ℂ] ℂ) : χ B.bwd = 0 := by
  rw [bwd, map_star, B.character_fwd_eq_zero χ, star_zero]

@[simp]
theorem character_symGen_eq_zero (χ : B.Alg →⋆ₐ[ℂ] ℂ) : χ B.symGen = 0 := by
  rw [symGen, map_add, B.character_fwd_eq_zero χ, B.character_bwd_eq_zero χ, add_zero]

@[simp]
theorem character_fluxGen_eq_zero (χ : B.Alg →⋆ₐ[ℂ] ℂ) : χ B.fluxGen = 0 := by
  rw [fluxGen, map_smul, map_sub, B.character_fwd_eq_zero χ, B.character_bwd_eq_zero χ,
    sub_zero, smul_zero]

@[simp]
theorem character_fwdPropagator_eq_one (χ : B.Alg →⋆ₐ[ℂ] ℂ) (z : ℂ) :
    χ (B.fwdPropagator z) = 1 := by
  have h := congrArg χ (B.fwdPropagator_mul_one_sub z)
  rw [map_mul, map_sub, map_one, map_smul, B.character_fwd_eq_zero χ, smul_zero, sub_zero,
    mul_one] at h
  exact h

@[simp]
theorem character_causalPropagator_eq_zero (χ : B.Alg →⋆ₐ[ℂ] ℂ) (z : ℂ) :
    χ (B.causalPropagator z) = 0 := by
  have hb : χ (B.bwdPropagator z) = 1 := by
    have h := congrArg χ (B.bwdPropagator_mul_one_sub z)
    rw [map_mul, map_sub, map_one, map_smul, B.character_bwd_eq_zero χ, smul_zero, sub_zero,
      mul_one] at h
    exact h
  rw [causalPropagator, map_sub, B.character_fwdPropagator_eq_one χ z, hb, sub_self]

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

/-- If `B.fwd ^ (L + 1) = 0` and `π_ω(B.fwd ^ L) ≠ 0`, then `L + 1 ≤ Module.rank ℂ ω.GNS`. -/
theorem causal_depth_le_rank_gns (ω : B.Alg →ₚ[ℂ] ℂ) (L : ℕ)
    (hzero : B.fwd ^ (L + 1) = 0) (hne : ω.gnsStarAlgHom (B.fwd ^ L) ≠ 0) :
    ((L + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ ω.GNS := by
  have hexv : ∃ v : ω.GNS, ω.gnsStarAlgHom (B.fwd ^ L) v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ContinuousLinearMap.ext hall)
  rcases hexv with ⟨v, hv⟩
  let T : ω.GNS →ₗ[ℂ] ω.GNS := (ω.gnsStarAlgHom B.fwd).toLinearMap
  have hTpow : ∀ k : ℕ, T ^ k = (ω.gnsStarAlgHom (B.fwd ^ k)).toLinearMap := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, map_one]
      rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, map_mul, ih]
      rfl
  have hTz : T ^ (L + 1) = 0 := by
    rw [hTpow, hzero, map_zero]
    rfl
  have hTv : (T ^ L) v ≠ 0 := by
    rw [hTpow]
    exact hv
  have hli := linearIndependent_nilpotent_orbit T L hTz hTv
  have hcard := hli.cardinal_lift_le_rank
  simpa [Cardinal.mk_fin] using hcard

/-- Whenever `B.fwd ≠ 0`, any faithful positive linear functional `ω` on `B.Alg` has a GNS Hilbert
space of dimension at least 2 (`2 ≤ Module.rank ℂ ω.GNS`). -/
theorem two_le_rank_gns_of_faithful (hne : B.fwd ≠ 0)
    {ω : B.Alg →ₚ[ℂ] ℂ} (hfaith : IsFaithful ω) :
    (2 : Cardinal) ≤ Module.rank ℂ ω.GNS := by
  by_contra hlt
  push Not at hlt
  have hcomm_op : Commute (ω.gnsStarAlgHom B.bwd) (ω.gnsStarAlgHom B.fwd) := by
    change ω.gnsStarAlgHom B.bwd * ω.gnsStarAlgHom B.fwd =
      ω.gnsStarAlgHom B.fwd * ω.gnsStarAlgHom B.bwd
    ext v
    by_cases hv : v = 0
    · simp [hv]
    · have hspan : ∀ w : ω.GNS, ∃ c : ℂ, w = c • v := by
        intro w
        by_contra hnot
        have hli : LinearIndependent ℂ ![v, w] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
          by_cases hc1 : c 1 = 0
          · rw [hc1, zero_smul, add_zero] at hc
            have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hv
            intro i
            fin_cases i <;> assumption
          · exfalso
            apply hnot
            refine ⟨-((c 1)⁻¹ * c 0), ?_⟩
            have hw : c 1 • w = -(c 0 • v) := eq_neg_of_add_eq_zero_right hc
            have hw2 := congrArg ((c 1)⁻¹ • ·) hw
            simp only [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_neg] at hw2
            rw [neg_smul]
            exact hw2
        have h2 : (2 : Cardinal) ≤ Module.rank ℂ ω.GNS := by
          have hcard := hli.cardinal_lift_le_rank
          simpa [Cardinal.mk_fin] using hcard
        exact not_le_of_gt hlt h2
      rcases hspan (ω.gnsStarAlgHom B.fwd v) with ⟨c₁, hc₁⟩
      rcases hspan (ω.gnsStarAlgHom B.bwd v) with ⟨c₂, hc₂⟩
      change ω.gnsStarAlgHom B.bwd (ω.gnsStarAlgHom B.fwd v) =
        ω.gnsStarAlgHom B.fwd (ω.gnsStarAlgHom B.bwd v)
      rw [hc₁, hc₂, map_smul, map_smul, hc₁, hc₂, smul_smul, smul_smul, mul_comm]
  have hcomm : Commute B.bwd B.fwd := by
    apply gnsStarAlgHom_injective_of_isFaithful hfaith
    rw [map_mul, map_mul]
    exact hcomm_op.eq
  exact hne (B.commute_bwd_fwd_iff_fwd_eq_zero.mp hcomm)

end BoundedSystem

namespace BoundedSystem

abbrev HilbertRep (B : BoundedSystem.{u})
    (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] :=
  B.Alg →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)

variable (B : BoundedSystem.{u})

section RepProperties

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

theorem hilbertRep_isUnit_one_sub (π : B.HilbertRep ℋ) (z : ℂ) :
    IsUnit (1 - z • π B.fwd) := by
  have hu : IsUnit (π (1 - z • B.fwd)) := (B.acyclic z).map π.toRingHom
  simpa [map_sub, map_one, map_smul] using hu

theorem hilbertRep_fwd_pow_causalDepth (π : B.HilbertRep ℋ) :
    (π B.fwd) ^ B.causalDepth = 0 := by
  rw [← map_pow, B.fwd_pow_causalDepth, map_zero]

theorem hilbertRep_bwd_pow_causalDepth (π : B.HilbertRep ℋ) :
    (π B.bwd) ^ B.causalDepth = 0 := by
  rw [← map_pow, B.bwd_pow_causalDepth, map_zero]

theorem hilbertRep_power_scaled_partial_isometry (π : B.HilbertRep ℋ) (k : ℕ) :
    (π B.fwd) ^ k * star ((π B.fwd) ^ k) * (π B.fwd) ^ k =
      ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • (π B.fwd) ^ k := by
  have h := congrArg π (B.power_scaled_partial_isometry k)
  rw [map_mul, map_mul, map_star, map_smul, map_pow] at h
  exact h

noncomputable def hilbertRepTwist (π : B.HilbertRep ℋ) : B.HilbertRep ℋ :=
  π.comp B.flipAut.toStarAlgHom

noncomputable def hilbertRepSignTwist (π : B.HilbertRep ℋ) : B.HilbertRep ℋ :=
  π.comp B.signAut.toStarAlgHom

@[simp]
theorem hilbertRepTwist_fwd (π : B.HilbertRep ℋ) :
    B.hilbertRepTwist π B.fwd = π B.bwd := by
  change π (B.flipAut B.fwd) = π B.bwd
  rw [B.flipAut_fwd]
  rfl

@[simp]
theorem hilbertRepTwist_bwd (π : B.HilbertRep ℋ) :
    B.hilbertRepTwist π B.bwd = π B.fwd := by
  simp [hilbertRepTwist, flipAut_bwd]

@[simp]
theorem hilbertRepTwist_symGen (π : B.HilbertRep ℋ) :
    B.hilbertRepTwist π B.symGen = π B.symGen := by
  simp [hilbertRepTwist]

@[simp]
theorem hilbertRepTwist_fluxGen (π : B.HilbertRep ℋ) :
    B.hilbertRepTwist π B.fluxGen = -(π B.fluxGen) := by
  simp [hilbertRepTwist]

@[simp]
theorem hilbertRepSignTwist_symGen (π : B.HilbertRep ℋ) :
    B.hilbertRepSignTwist π B.symGen = -(π B.symGen) := by
  simp [hilbertRepSignTwist]

@[simp]
theorem hilbertRepSignTwist_fluxGen (π : B.HilbertRep ℋ) :
    B.hilbertRepSignTwist π B.fluxGen = -(π B.fluxGen) := by
  simp [hilbertRepSignTwist]

end RepProperties

noncomputable def gnsHilbertRep (ω : B.Alg →ₚ[ℂ] ℂ) : B.HilbertRep ω.GNS :=
  ω.gnsStarAlgHom

end BoundedSystem
