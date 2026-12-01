module

public import BoundedSystem.FiniteOperators
public import BoundedSystem.Entropy
public import BoundedSystem.ChainModels
public import BoundedSystem.QuantumMixingModel
public import BoundedSystem.BranchMixingModels
public import BoundedSystem.SymmetricDiamondModel

/-!
This module proves uniqueness of the normalized tracial state on `FinOp n`, identifies `B.tracial`
with `finOpTracePosMap 2` at causal depth 2, and records concrete causal-asymmetry witnesses:

- Every normalized tracial linear functional `f : FinOp n →ₗ[ℂ] ℂ` equals `finOpTracePosMap n`.
- `finOpTracePosMap n` is automatically invariant under every `*-algebra` automorphism
  `Φ : FinOp n ≃⋆ₐ[ℂ] FinOp n`.
- At depth 2 (`B.fwd ^ 2 = 0`, `B.fwd ≠ 0`), `B.tracial` coincides with the pullback of
  `finOpTracePosMap 2` along `depthTwoEquivFinOpTwo B h2 hf`.
- Concrete witness of strictly positive causal asymmetry on `diamond6Model θ hθ`.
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

/-- At depth 2, `B.tracial` coincides with the pullback of `finOpTracePosMap 2` along
`depthTwoEquivFinOpTwo B h2 hf`. -/
theorem depthTwo_tracial_eq_finOpTrace (B : BoundedSystem.{u}) (h2 : B.fwd ^ 2 = 0)
    (hf : B.fwd ≠ 0) (x : B.Alg) :
    B.tracial x = finOpTracePosMap 2 (depthTwoEquivFinOpTwo B h2 hf x) := by
  let e : B.Alg ≃⋆ₐ[ℂ] FinOp 2 := depthTwoEquivFinOpTwo B h2 hf
  let f : FinOp 2 →ₗ[ℂ] ℂ := B.tracial.toLinearMap.comp e.symm.toAlgEquiv.toLinearMap
  have h1 : f 1 = 1 := by
    change B.tracial (e.symm 1) = 1
    rw [map_one, B.tracial_one]
  have htr : ∀ A C : FinOp 2, f (A * C) = f (C * A) := by
    intro A C
    change B.tracial (e.symm (A * C)) = B.tracial (e.symm (C * A))
    rw [map_mul e.symm, map_mul e.symm, B.tracial_mul_comm]
  have h := finOp_tracial_unique f h1 htr (e x)
  change B.tracial (e.symm (e x)) = finOpTracePosMap 2 (e x) at h
  rwa [e.symm_apply_apply] at h

/-- Every causal-depth-2 `BoundedSystem` unconditionally exhibits strictly positive causal asymmetry
and non-trivial modular flow. -/
theorem depthTwo_causalAsymmetry_pos (B : BoundedSystem.{u}) (_h2 : B.fwd ^ 2 = 0)
    (hf : B.fwd ≠ 0) :
    0 < B.causalAsymmetry ∧ B.modularAutomorphism ≠ AlgEquiv.refl := by
  have hasym : 0 < B.causalAsymmetry := (B.arrow_of_time_asymmetry hf).2
  exact ⟨hasym, B.modularAutomorphism_ne_refl_iff_causalAsymmetry_pos.mpr hasym⟩

/-- Concrete witness of strictly positive causal asymmetry on `diamond6Model θ hθ`. -/
theorem diamond6Model_causalAsymmetry_pos (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    0 < (diamond6Model θ hθ).causalAsymmetry := by
  have hf : (diamond6Model θ hθ).fwd ≠ 0 := by
    intro h0
    have hn : ‖(diamond6Model θ hθ).fwd‖ = 1 := (norm_diamondOp θ : ‖diamondOp θ‖ = 1)
    rw [h0, norm_zero] at hn
    norm_num at hn
  exact ((diamond6Model θ hθ).arrow_of_time_asymmetry hf).2

end BoundedSystem
