module

public import BoundedSystem.FiniteOperators
public import BoundedSystem.CausalThermodynamics
public import BoundedSystem.ChainModels
public import BoundedSystem.QuantumMixingModel
public import BoundedSystem.BranchMixingModels
public import BoundedSystem.SymmetricDiamondModel

/-!
This module proves uniqueness of the normalized tracial state on `FinOp n`, derives
unconditional existence and uniqueness of `B.FaithfulTracialState` for every causal-depth-2
`BoundedSystem`, and instantiates the unique `FaithfulTracialState` on all concrete finite
models (`chainModel`, `mixingModel`, `branchingMixingModel`, `diamond6Model`):

- `finOp_tracial_unique`: every normalized tracial linear functional `f : FinOp n →ₗ[ℂ] ℂ`
  equals `finOpTracePosMap n`.
- `finOpTracePosMap_aut_inv`: `finOpTracePosMap n` is automatically invariant under every
  `*-algebra` automorphism `Φ : FinOp n ≃⋆ₐ[ℂ] FinOp n`.
- `depthTwoTracialState` and `depthTwo_tracialState_unique`: every depth-2 `BoundedSystem`
  (`B.fwd ^ 2 = 0`, `B.fwd ≠ 0`) admits a unique `B.FaithfulTracialState`, with strictly
  positive `causalAsymmetry` and non-trivial `modularAutomorphism`.
- Canonical `FaithfulTracialState` instances on `chainModel n`, `mixingModel`,
  `branchingMixingModel`, and `diamond6Model`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

universe u

namespace BoundedSystem

/-- Every normalized tracial linear functional on `FinOp n` (`n ≥ 1`) coincides with
`finOpTracePosMap n`. -/
theorem finOp_tracial_unique {n : ℕ} [NeZero n] (f : FinOp n →ₗ[ℂ] ℂ)
    (h1 : f 1 = 1) (htr : ∀ S T : FinOp n, f (S * T) = f (T * S)) (T : FinOp n) :
    f T = finOpTracePosMap n T := by
  have hoff : ∀ i j : Fin n, i ≠ j → f (matUnit n i j) = 0 := by
    intro i j hij
    have hmul1 : matUnit n i i * matUnit n i j = matUnit n i j := by
      rw [matUnit_mul, ite_eq_left rfl]
    have hmul2 : matUnit n i j * matUnit n i i = 0 := by
      rw [matUnit_mul, ite_eq_right (Ne.symm hij)]
    rw [← hmul1, htr, hmul2, map_zero]
  have hdiag_eq : ∀ i j : Fin n, f (matUnit n i i) = f (matUnit n j j) := by
    intro i j
    have hmul1 : matUnit n i j * matUnit n j i = matUnit n i i := by
      rw [matUnit_mul, ite_eq_left rfl]
    have hmul2 : matUnit n j i * matUnit n i j = matUnit n j j := by
      rw [matUnit_mul, ite_eq_left rfl]
    rw [← hmul1, htr, hmul2]
  have hone_sum : (1 : FinOp n) = ∑ i : Fin n, matUnit n i i := by
    apply finOp_ext_basis
    intro k
    rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single k]
    · rw [matUnit_basis, ite_eq_left rfl]; rfl
    · intro i _ hik; rw [matUnit_basis, ite_eq_right hik]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have hdiag : ∀ i : Fin n, f (matUnit n i i) = (n : ℂ)⁻¹ := by
    intro i
    have hsum : (n : ℂ) * f (matUnit n i i) = 1 := by
      have h := congrArg f hone_sum
      rw [h1, map_sum] at h
      have hcongr : ∑ j : Fin n, f (matUnit n j j) = (n : ℂ) * f (matUnit n i i) := by
        rw [Finset.sum_congr rfl fun j _ ↦ hdiag_eq j i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hcongr] at h
      exact h.symm
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    calc
      f (matUnit n i i) = (n : ℂ)⁻¹ * ((n : ℂ) * f (matUnit n i i)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      _ = (n : ℂ)⁻¹ := by rw [hsum, mul_one]
  have hmat : ∀ i j : Fin n, f (matUnit n i j) = finOpTracePosMap n (matUnit n i j) := by
    intro i j
    change f (matUnit n i j) =
      (n : ℂ)⁻¹ * ∑ k : Fin n, ⟪stdBasis n k, matUnit n i j (stdBasis n k)⟫_ℂ
    rw [Finset.sum_eq_single j]
    · rw [matUnit_basis, ite_eq_left rfl, inner_stdBasis]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, mul_one, hdiag i]
      · rw [ite_eq_right (Ne.symm hij), mul_zero, hoff i j hij]
    · intro k _ hkj
      rw [matUnit_basis, ite_eq_right (Ne.symm hkj), inner_zero_right]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  conv_lhs => rw [finOp_eq_sum_matUnit T]
  conv_rhs => rw [finOp_eq_sum_matUnit T]
  simp only [map_sum, map_smul, hmat]

/-- `finOpTracePosMap n` is invariant under every `*-algebra` automorphism of `FinOp n`. -/
theorem finOpTracePosMap_aut_inv {n : ℕ} [NeZero n] (Φ : FinOp n ≃⋆ₐ[ℂ] FinOp n) (T : FinOp n) :
    finOpTracePosMap n (Φ T) = finOpTracePosMap n T := by
  let f : FinOp n →ₗ[ℂ] ℂ := (finOpTraceLinearMap n).comp Φ.toAlgEquiv.toLinearMap
  have h1 : f 1 = 1 := by
    change finOpTracePosMap n (Φ 1) = 1
    rw [map_one, finOpTracePosMap_one]
  have htr : ∀ A B : FinOp n, f (A * B) = f (B * A) := by
    intro A B
    change finOpTracePosMap n (Φ (A * B)) = finOpTracePosMap n (Φ (B * A))
    rw [map_mul Φ, map_mul Φ, finOpTracePosMap_tracial]
  exact finOp_tracial_unique f h1 htr T

/-- Canonical (and unique) `FaithfulTracialState` on any causal-depth-2 `BoundedSystem`. -/
noncomputable def depthTwoTracialState (B : BoundedSystem.{u}) (h2 : B.fwd ^ 2 = 0)
    (hf : B.fwd ≠ 0) : B.FaithfulTracialState :=
  let e : B.Alg ≃⋆ₐ[ℂ] FinOp 2 := depthTwoEquivFinOpTwo B h2 hf
  { toPosMap := pullbackPosMap e.toStarAlgHom (finOpTracePosMap 2)
    map_one := by
      rw [pullbackPosMap_apply, map_one, finOpTracePosMap_one]
    tracial := fun x y ↦ by
      rw [pullbackPosMap_apply, pullbackPosMap_apply, map_mul e.toStarAlgHom,
        map_mul e.toStarAlgHom, finOpTracePosMap_tracial]
    faithful := fun x hx ↦ by
      rw [pullbackPosMap_apply, map_mul, map_star] at hx
      have he0 : e x = 0 := finOpTracePosMap_faithful 2 (e x) hx
      exact e.injective (he0.trans (map_zero e).symm)
    flipAut_inv := fun x ↦ by
      rw [pullbackPosMap_apply, pullbackPosMap_apply]
      let Φ : FinOp 2 ≃⋆ₐ[ℂ] FinOp 2 := (e.symm.trans B.flipAut).trans e
      have h := finOpTracePosMap_aut_inv Φ (e x)
      simpa [Φ] using h
    signAut_inv := fun x ↦ by
      rw [pullbackPosMap_apply, pullbackPosMap_apply]
      let Φ : FinOp 2 ≃⋆ₐ[ℂ] FinOp 2 := (e.symm.trans B.signAut).trans e
      have h := finOpTracePosMap_aut_inv Φ (e x)
      simpa [Φ] using h }

/-- Uniqueness of `B.FaithfulTracialState` for every causal-depth-2 `BoundedSystem`. -/
theorem depthTwo_tracialState_unique (B : BoundedSystem.{u}) (h2 : B.fwd ^ 2 = 0)
    (hf : B.fwd ≠ 0) (τ₁ τ₂ : B.FaithfulTracialState) (x : B.Alg) :
    τ₁.toPosMap x = τ₂.toPosMap x := by
  let e : B.Alg ≃⋆ₐ[ℂ] FinOp 2 := depthTwoEquivFinOpTwo B h2 hf
  have huniq : ∀ τ : B.FaithfulTracialState, ∀ T : FinOp 2,
      τ.toPosMap (e.symm T) = finOpTracePosMap 2 T := by
    intro τ T
    let f : FinOp 2 →ₗ[ℂ] ℂ := τ.toPosMap.toLinearMap.comp e.symm.toAlgEquiv.toLinearMap
    have h1 : f 1 = 1 := by
      change τ.toPosMap (e.symm 1) = 1
      rw [map_one, τ.map_one]
    have htr : ∀ A C : FinOp 2, f (A * C) = f (C * A) := by
      intro A C
      change τ.toPosMap (e.symm (A * C)) = τ.toPosMap (e.symm (C * A))
      rw [map_mul e.symm, map_mul e.symm, τ.tracial]
    exact finOp_tracial_unique f h1 htr T
  have h1 := huniq τ₁ (e x)
  have h2' := huniq τ₂ (e x)
  rw [e.symm_apply_apply] at h1 h2'
  exact h1.trans h2'.symm

/-- Every causal-depth-2 `BoundedSystem` unconditionally exhibits strictly positive causal
asymmetry and non-trivial modular flow in its unique `FaithfulTracialState`. -/
theorem depthTwo_causalAsymmetry_pos (B : BoundedSystem.{u}) (h2 : B.fwd ^ 2 = 0)
    (hf : B.fwd ≠ 0) :
    0 < B.causalAsymmetry (depthTwoTracialState B h2 hf) ∧
      B.modularAutomorphism (depthTwoTracialState B h2 hf) ≠ AlgEquiv.refl := by
  have hasym : 0 < B.causalAsymmetry (depthTwoTracialState B h2 hf) :=
    (B.arrow_of_time_asymmetry (depthTwoTracialState B h2 hf) hf).2
  exact ⟨hasym,
    (B.modularAutomorphism_ne_refl_iff_causalAsymmetry_pos
      (depthTwoTracialState B h2 hf)).mpr hasym⟩

/-- Canonical faithful tracial state on `chainModel n` (`n ≥ 1`). -/
noncomputable def chainModelTracialState (n : ℕ) [NeZero n] :
    (chainModel n).FaithfulTracialState where
  toPosMap := finOpTracePosMap n
  map_one := finOpTracePosMap_one n
  tracial := finOpTracePosMap_tracial n
  faithful := finOpTracePosMap_faithful n
  flipAut_inv := fun T ↦ finOpTracePosMap_aut_inv (chainModel n).flipAut T
  signAut_inv := fun T ↦ finOpTracePosMap_aut_inv (chainModel n).signAut T

/-- Canonical faithful tracial state on `mixingModel θ hθ`. -/
noncomputable def mixingModelTracialState (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (mixingModel θ hθ).FaithfulTracialState where
  toPosMap := finOpTracePosMap 4
  map_one := finOpTracePosMap_one 4
  tracial := finOpTracePosMap_tracial 4
  faithful := finOpTracePosMap_faithful 4
  flipAut_inv := fun T ↦ finOpTracePosMap_aut_inv (mixingModel θ hθ).flipAut T
  signAut_inv := fun T ↦ finOpTracePosMap_aut_inv (mixingModel θ hθ).signAut T

/-- Canonical faithful tracial state on `branchingMixingModel m hm θ hθ`. -/
noncomputable def branchingMixingModelTracialState (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (branchingMixingModel m hm θ hθ).FaithfulTracialState where
  toPosMap := finOpTracePosMap (2 * m + 2)
  map_one := finOpTracePosMap_one (2 * m + 2)
  tracial := finOpTracePosMap_tracial (2 * m + 2)
  faithful := finOpTracePosMap_faithful (2 * m + 2)
  flipAut_inv := fun T ↦ finOpTracePosMap_aut_inv (branchingMixingModel m hm θ hθ).flipAut T
  signAut_inv := fun T ↦ finOpTracePosMap_aut_inv (branchingMixingModel m hm θ hθ).signAut T

/-- Canonical faithful tracial state on `diamond6Model θ hθ`. -/
noncomputable def diamond6ModelTracialState (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (diamond6Model θ hθ).FaithfulTracialState where
  toPosMap := finOpTracePosMap 6
  map_one := finOpTracePosMap_one 6
  tracial := finOpTracePosMap_tracial 6
  faithful := finOpTracePosMap_faithful 6
  flipAut_inv := fun T ↦ finOpTracePosMap_aut_inv (diamond6Model θ hθ).flipAut T
  signAut_inv := fun T ↦ finOpTracePosMap_aut_inv (diamond6Model θ hθ).signAut T

/-- Concrete witness of strictly positive causal asymmetry on `diamond6Model θ hθ`. -/
theorem diamond6Model_causalAsymmetry_pos (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    0 < (diamond6Model θ hθ).causalAsymmetry (diamond6ModelTracialState θ hθ) := by
  have hf : (diamond6Model θ hθ).fwd ≠ 0 := by
    intro h0
    have hn : ‖(diamond6Model θ hθ).fwd‖ = 1 := (norm_diamondOp θ : ‖diamondOp θ‖ = 1)
    rw [h0, norm_zero] at hn
    norm_num at hn
  exact ((diamond6Model θ hθ).arrow_of_time_asymmetry (diamond6ModelTracialState θ hθ) hf).2

end BoundedSystem
