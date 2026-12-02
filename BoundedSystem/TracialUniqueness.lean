module

public import BoundedSystem.FiniteOperators
public import BoundedSystem.SimpleStructure
public import BoundedSystem.Entropy
public import BoundedSystem.ChainModels
public import BoundedSystem.QuantumMixingModel
public import BoundedSystem.SymmetricDiamondModel

/-!
This module proves uniqueness of the normalized tracial state on `FinOp n`, classifies every
`BoundedSystem` algebra at arbitrary causal depth as `FinOp n` (`n ≥ 1`) with tracial
identification, characterizes non-trivial modular flow and causal asymmetry internally, and records
concrete causal-asymmetry witnesses:

- Every normalized tracial linear functional `f : FinOp n →ₗ[ℂ] ℂ` equals `finOpTracePosMap n`.
- `finOpTracePosMap n` is automatically invariant under every `*-algebra` automorphism
  `Φ : FinOp n ≃⋆ₐ[ℂ] FinOp n`.
- Every `BoundedSystem` at any causal depth satisfies `∃ n, 0 < n ∧ Nonempty (B.Alg ≃⋆ₐ[ℂ] FinOp n)`
  (`exists_starAlgEquiv_finOp`) with `B.tracial` identified as the pullback of `finOpTracePosMap n`
  (`exists_starAlgEquiv_finOp_tracial`), giving `‖B.tracial x‖ ≤ ‖x‖` and `B.purity x ≤ ‖x‖ ^ 2`.
- Strictly positive causal asymmetry and non-trivial modular flow are equivalent to
  non-commutativity of `B.Alg`.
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

/-- Every `BoundedSystem` algebra `B.Alg` at any causal depth is `*-algebra`-isomorphic to `FinOp n`
for some `n ≥ 1`. -/
theorem exists_starAlgEquiv_finOp (B : BoundedSystem.{u}) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (B.Alg ≃⋆ₐ[ℂ] FinOp n) := by
  rcases B.exists_matrixUnits with ⟨n, hn, E, hstar, hmul, hsum, hne, hspan⟩
  let Φ : FinOp n →⋆ₐ[ℂ] B.Alg :=
    { toFun := fun T ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪stdBasis n i, T (stdBasis n j)⟫_ℂ • E i j
      map_one' := by
        have h1 : ∀ i j : Fin n, ⟪stdBasis n i, (1 : FinOp n) (stdBasis n j)⟫_ℂ =
            if i = j then 1 else 0 := fun i j ↦ by
          change ⟪stdBasis n i, stdBasis n j⟫_ℂ = _
          exact inner_stdBasis n i j
        simp only [h1]
        have hrow : ∀ i : Fin n,
            ∑ j : Fin n, (if i = j then (1 : ℂ) else 0) • E i j = E i i := by
          intro i
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; rw [ite_eq_right (Ne.symm hji), zero_smul]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        simp only [hrow, hsum]
      map_mul' := fun S T ↦ by
        have hcomp : ∀ i l : Fin n,
            ⟪stdBasis n i, (S * T) (stdBasis n l)⟫_ℂ =
              ∑ k : Fin n, ⟪stdBasis n i, S (stdBasis n k)⟫_ℂ *
                ⟪stdBasis n k, T (stdBasis n l)⟫_ℂ := by
          intro i l
          have hTl : T (stdBasis n l) =
              ∑ k : Fin n, ⟪stdBasis n k, T (stdBasis n l)⟫_ℂ • stdBasis n k := by
            conv_lhs => rw [finOp_eq_sum_matUnit T]
            rw [FunLike.coe_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single l]
            · simp [matUnit_basis]
            · intro j _ hjl; simp [matUnit_basis, hjl]
            · intro hmem; exact absurd (Finset.mem_univ l) hmem
          change ⟪stdBasis n i, S (T (stdBasis n l))⟫_ℂ = _
          conv_lhs => rw [hTl]
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, inner_smul_right, mul_comm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        have hmid : ∀ j : Fin n,
            (⟪stdBasis n i, S (stdBasis n j)⟫_ℂ • E i j) *
              (∑ k : Fin n, ∑ l : Fin n, ⟪stdBasis n k, T (stdBasis n l)⟫_ℂ • E k l) =
            ∑ l : Fin n, (⟪stdBasis n i, S (stdBasis n j)⟫_ℂ *
              ⟪stdBasis n j, T (stdBasis n l)⟫_ℂ) • E i l := by
          intro j
          rw [Finset.mul_sum, Finset.sum_eq_single j]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, hmul, ite_eq_left rfl]
          · intro k _ hkj
            rw [Finset.mul_sum]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            rw [smul_mul_assoc, mul_smul_comm, hmul, ite_eq_right (Ne.symm hkj), smul_zero,
              smul_zero]
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        simp only [hmid, hcomp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_smul]
      map_zero' := by simp
      map_add' := fun S T ↦ by
        simp only [add_apply, inner_add_right, add_smul, Finset.sum_add_distrib]
      commutes' := fun c ↦ by
        have h1 : ∀ i j : Fin n,
            ⟪stdBasis n i, (algebraMap ℂ (FinOp n) c) (stdBasis n j)⟫_ℂ =
              if i = j then c else 0 := by
          intro i j
          rw [Algebra.algebraMap_eq_smul_one]
          change ⟪stdBasis n i, c • stdBasis n j⟫_ℂ = _
          rw [inner_smul_right, inner_stdBasis]
          split_ifs <;> simp
        simp only [h1]
        have hrow : ∀ i : Fin n,
            ∑ j : Fin n, (if i = j then c else 0) • E i j = c • E i i := by
          intro i
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; rw [ite_eq_right (Ne.symm hji), zero_smul]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        simp only [hrow, ← Finset.smul_sum, hsum, Algebra.algebraMap_eq_smul_one]
      map_star' := fun T ↦ by
        simp only [star_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [star_smul, hstar j i]
        congr 1
        change ⟪stdBasis n i, (ContinuousLinearMap.adjoint T) (stdBasis n j)⟫_ℂ =
          star ⟪stdBasis n j, T (stdBasis n i)⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right, Complex.star_def, inner_conj_symm] }
  have hΦ_mat : ∀ i j : Fin n, Φ (matUnit n i j) = E i j := by
    intro i j
    change ∑ a : Fin n, ∑ b : Fin n,
      ⟪stdBasis n a, matUnit n i j (stdBasis n b)⟫_ℂ • E a b = E i j
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [matUnit_basis, ite_eq_left rfl, inner_stdBasis, ite_eq_left rfl, one_smul]
      · intro b _ hbj
        rw [matUnit_basis, ite_eq_right (Ne.symm hbj), inner_zero_right, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [matUnit_basis]
      split_ifs
      · rw [inner_stdBasis, ite_eq_right hai, zero_smul]
      · rw [inner_zero_right, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hinj : Function.Injective Φ := by
    intro S T hST
    have hdiff : Φ (S - T) = 0 := by rw [map_sub, hST, sub_self]
    have hcoeff : ∀ i0 j0 : Fin n, ⟪stdBasis n i0, (S - T) (stdBasis n j0)⟫_ℂ = 0 := by
      intro i0 j0
      have h0 : E i0 i0 * Φ (S - T) * E j0 j0 = 0 := by rw [hdiff, mul_zero, zero_mul]
      change E i0 i0 *
          (∑ i : Fin n, ∑ j : Fin n, ⟪stdBasis n i, (S - T) (stdBasis n j)⟫_ℂ • E i j) *
          E j0 j0 = 0 at h0
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i0] at h0
      · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j0] at h0
        · rw [mul_smul_comm, smul_mul_assoc, hmul, ite_eq_left rfl, hmul, ite_eq_left rfl] at h0
          exact (smul_eq_zero.mp h0).resolve_right (hne i0 j0)
        · intro j _ hne_j
          rw [mul_smul_comm, smul_mul_assoc, hmul, ite_eq_left rfl, hmul,
            ite_eq_right hne_j, smul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j0) hmem
      · intro i _ hne_i
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, hmul, ite_eq_right (Ne.symm hne_i), zero_mul, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    have hST0 : S - T = 0 := by
      rw [finOp_eq_sum_matUnit (S - T)]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hcoeff i j, zero_smul]
    exact sub_eq_zero.mp hST0
  have hsurj : Function.Surjective Φ := by
    intro x
    rcases hspan x with ⟨c, hcx⟩
    refine ⟨∑ i : Fin n, ∑ j : Fin n, c i j • matUnit n i j, ?_⟩
    rw [map_sum]
    rw [hcx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hΦ_mat i j]
  exact ⟨n, hn, ⟨(StarAlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩).symm⟩⟩

/-- Every `BoundedSystem` algebra `B.Alg` at any causal depth is `*-algebra`-isomorphic to `FinOp n`
for some `n ≥ 1` with `B.tracial` pulled back from `finOpTracePosMap n`. -/
theorem exists_starAlgEquiv_finOp_tracial (B : BoundedSystem.{u}) :
    ∃ (n : ℕ) (_ : 0 < n) (e : B.Alg ≃⋆ₐ[ℂ] FinOp n),
      ∀ x : B.Alg, B.tracial x = finOpTracePosMap n (e x) := by
  rcases B.exists_starAlgEquiv_finOp with ⟨n, hn, ⟨e⟩⟩
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨n, hn, e, fun x ↦ ?_⟩
  let f : FinOp n →ₗ[ℂ] ℂ := B.tracial.toLinearMap.comp e.symm.toAlgEquiv.toLinearMap
  have h1 : f 1 = 1 := by
    change B.tracial (e.symm 1) = 1
    rw [map_one, B.tracial_one]
  have htr : ∀ A C : FinOp n, f (A * C) = f (C * A) := by
    intro A C
    change B.tracial (e.symm (A * C)) = B.tracial (e.symm (C * A))
    rw [map_mul e.symm, map_mul e.symm, B.tracial_mul_comm]
  have h := finOp_tracial_unique f h1 htr (e x)
  change B.tracial (e.symm (e x)) = finOpTracePosMap n (e x) at h
  rwa [e.symm_apply_apply] at h

/-- Operator-norm contractivity `‖finOpTracePosMap n T‖ ≤ ‖T‖` of the normalized trace on
`FinOp n`. -/
theorem finOpTracePosMap_norm_le (n : ℕ) [NeZero n] (T : FinOp n) :
    ‖finOpTracePosMap n T‖ ≤ ‖T‖ := by
  change ‖(n : ℂ)⁻¹ * ∑ i : Fin n, ⟪stdBasis n i, T (stdBasis n i)⟫_ℂ‖ ≤ ‖T‖
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ i : Fin n, ⟪stdBasis n i, T (stdBasis n i)⟫_ℂ‖ ≤ (n : ℝ) * ‖T‖ := by
    calc
      ‖∑ i : Fin n, ⟪stdBasis n i, T (stdBasis n i)⟫_ℂ‖
        ≤ ∑ i : Fin n, ‖⟪stdBasis n i, T (stdBasis n i)⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ‖T‖ := Finset.sum_le_sum fun i _ ↦ by
          calc
            ‖⟪stdBasis n i, T (stdBasis n i)⟫_ℂ‖
              ≤ ‖stdBasis n i‖ * ‖T (stdBasis n i)‖ := norm_inner_le_norm _ _
            _ ≤ ‖stdBasis n i‖ * (‖T‖ * ‖stdBasis n i‖) :=
                mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
            _ = ‖T‖ := by rw [norm_stdBasis, one_mul, mul_one]
      _ = (n : ℝ) * ‖T‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  calc
    (n : ℝ)⁻¹ * ‖∑ i : Fin n, ⟪stdBasis n i, T (stdBasis n i)⟫_ℂ‖
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ‖T‖) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = ‖T‖ := by rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- The canonical tracial state `B.tracial` is contractive (`‖B.tracial x‖ ≤ ‖x‖`). -/
theorem norm_tracial_le (B : BoundedSystem.{u}) (x : B.Alg) :
    ‖B.tracial x‖ ≤ ‖x‖ := by
  rcases B.exists_starAlgEquiv_finOp_tracial with ⟨n, hn, e, he⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [he x]
  exact (finOpTracePosMap_norm_le n (e x)).trans_eq (StarAlgEquiv.norm_map e x)

/-- Hilbert–Schmidt purity `B.purity x = (B.tracial (star x * x)).re` is bounded by `‖x‖ ^ 2`. -/
theorem purity_le_norm_sq (B : BoundedSystem.{u}) (x : B.Alg) :
    B.purity x ≤ ‖x‖ ^ 2 := by
  calc
    B.purity x = (B.tracial (star x * x)).re := rfl
    _ ≤ ‖B.tracial (star x * x)‖ := Complex.re_le_norm _
    _ ≤ ‖star x * x‖ := B.norm_tracial_le (star x * x)
    _ = ‖x‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]

/-- Strictly positive causal asymmetry and non-trivial modular flow hold if and only if `B.Alg` is
non-commutative. -/
theorem causalAsymmetry_pos_and_modularAutomorphism_ne_refl_iff (B : BoundedSystem.{u}) :
    (0 < B.causalAsymmetry ∧ B.modularAutomorphism ≠ AlgEquiv.refl) ↔
      ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · exact fun h ↦ B.arrow_of_time_asymmetry_iff.mp h.1
  · intro hnc
    have hasym : 0 < B.causalAsymmetry := B.arrow_of_time_asymmetry_iff.mpr hnc
    exact ⟨hasym, B.modularAutomorphism_ne_refl_iff_causalAsymmetry_pos.mpr hasym⟩

/-- Concrete witness of strictly positive causal asymmetry on `diamond6Model θ hθ`. -/
theorem diamond6Model_causalAsymmetry_pos (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    0 < (diamond6Model θ hθ).causalAsymmetry := by
  have hf : (diamond6Model θ hθ).fwd ≠ 0 := by
    intro h0
    have hn : ‖(diamond6Model θ hθ).fwd‖ = 1 := (norm_diamondOp θ : ‖diamondOp θ‖ = 1)
    rw [h0, norm_zero] at hn
    norm_num at hn
  exact (diamond6Model θ hθ).arrow_of_time_asymmetry_iff.mpr
    ((diamond6Model θ hθ).exists_not_commute_iff_fwd_ne_zero.mpr hf)

end BoundedSystem
