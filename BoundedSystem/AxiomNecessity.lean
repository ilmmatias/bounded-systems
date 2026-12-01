module

public import BoundedSystem.ChainModels
public import BoundedSystem.Projections

/-!
This module gives concrete finite-dimensional witnesses showing the necessity of the Axiom 3
structural conditions (`trivial_center` and `power_scaled_partial_isometry`):

- `palindromicChain a b = a • E₀₁ + b • E₁₂ + a • E₂₃` on `FinOp 4` (`a, b > 0`, `a ≠ b`) satisfies
  `flipAut`, `signAut`, `acyclic`, and `trivial_center`, yet fails `power_scaled_partial_isometry`
  at `k = 1`.
- `twoBlockOp a b = a • E₀₁ + b • E₂₃` on `FinOp 4` admits a non-scalar projection `E₀₀ + E₁₁`
  commuting with both `twoBlockOp a b` and its adjoint.
- On `chain5Model`, the even-parity projection `E₀₀ + E₂₂ + E₄₄` lies inside
  `StarAlgebra.elemental ℂ (chain5Model.fwd ^ 2)`, commutes with the entire subalgebra, and is
  non-scalar, directly violating `trivial_center` inside the derived subalgebra.
-/

@[expose] public section

open scoped ComplexOrder

namespace BoundedSystem

/-- Palindromic depth-4 weighted chain `a • E₀₁ + b • E₁₂ + a • E₂₃` on `FinOp 4`. -/
noncomputable def palindromicChain (a b : ℝ) : FinOp 4 :=
  (a : ℂ) • matUnit 4 0 1 + (b : ℂ) • matUnit 4 1 2 + (a : ℂ) • matUnit 4 2 3

theorem palindromicChain_basis (a b : ℝ) :
    palindromicChain a b (stdBasis 4 0) = 0 ∧
    palindromicChain a b (stdBasis 4 1) = (a : ℂ) • stdBasis 4 0 ∧
    palindromicChain a b (stdBasis 4 2) = (b : ℂ) • stdBasis 4 1 ∧
    palindromicChain a b (stdBasis 4 3) = (a : ℂ) • stdBasis 4 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [palindromicChain]

theorem star_palindromicChain_basis (a b : ℝ) :
    star (palindromicChain a b) (stdBasis 4 0) = (a : ℂ) • stdBasis 4 1 ∧
    star (palindromicChain a b) (stdBasis 4 1) = (b : ℂ) • stdBasis 4 2 ∧
    star (palindromicChain a b) (stdBasis 4 2) = (a : ℂ) • stdBasis 4 3 ∧
    star (palindromicChain a b) (stdBasis 4 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [palindromicChain, star_add, star_smul]

/-- `palindromicChain a b` is nilpotent of index `≤ 4` (hence satisfies `acyclic`). -/
theorem palindromicChain_pow_four (a b : ℝ) : palindromicChain a b ^ 4 = 0 := by
  have h := palindromicChain_basis a b
  apply finOp_ext_basis
  intro k
  fin_cases k <;> simp [pow_succ, h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- `palindromicChain a b` satisfies causal-reversal symmetry under `revUnitary 4`. -/
theorem revUnitary_conj_palindromicChain (a b : ℝ) :
    revUnitary 4 * palindromicChain a b * revUnitary 4 = star (palindromicChain a b) := by
  have h := palindromicChain_basis a b
  have hs := star_palindromicChain_basis a b
  apply finOp_ext_basis
  intro k
  change revUnitary 4 (palindromicChain a b (revUnitary 4 (stdBasis 4 k))) =
    star (palindromicChain a b) (stdBasis 4 k)
  fin_cases k <;>
    simp [revUnitary_basis, Fin.rev, h.1, h.2.1, h.2.2.1, h.2.2.2,
      hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

/-- `palindromicChain a b` satisfies sign-flip symmetry under `signUnitary 4`. -/
theorem signUnitary_conj_palindromicChain (a b : ℝ) :
    signUnitary 4 * palindromicChain a b * signUnitary 4 = -palindromicChain a b := by
  have h := palindromicChain_basis a b
  have h3 : (-1 : ℂ) ^ 3 = -1 := by norm_num
  apply finOp_ext_basis
  intro k
  change signUnitary 4 (palindromicChain a b (signUnitary 4 (stdBasis 4 k))) =
    -(palindromicChain a b (stdBasis 4 k))
  fin_cases k <;>
    simp [signUnitary_basis, h.1, h.2.1, h.2.2.1, h.2.2.2, h3]

/-- Whenever `a, b > 0` and `a ≠ b`, `palindromicChain a b` fails `X * star X * X = c • X` for every
scalar `c : ℂ`. -/
theorem palindromicChain_not_scaled_partial_isometry {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (c : ℂ) :
    palindromicChain a b * star (palindromicChain a b) * palindromicChain a b ≠
      c • palindromicChain a b := by
  intro heq
  have h := palindromicChain_basis a b
  have hs := star_palindromicChain_basis a b
  have h1 := congrArg (fun f : FinOp 4 ↦ f (stdBasis 4 1)) heq
  have h2 := congrArg (fun f : FinOp 4 ↦ f (stdBasis 4 2)) heq
  change palindromicChain a b (star (palindromicChain a b) (palindromicChain a b (stdBasis 4 1))) =
    c • palindromicChain a b (stdBasis 4 1) at h1
  change palindromicChain a b (star (palindromicChain a b) (palindromicChain a b (stdBasis 4 2))) =
    c • palindromicChain a b (stdBasis 4 2) at h2
  rw [h.2.1, map_smul, hs.1, map_smul, map_smul, h.2.1, smul_smul, smul_smul, smul_smul] at h1
  rw [h.2.2.1, map_smul, hs.2.1, map_smul, map_smul, h.2.2.1, smul_smul, smul_smul, smul_smul] at h2
  have hc1 : (a : ℂ) * (a : ℂ) * (a : ℂ) = c * (a : ℂ) := by
    have hsub : ((a : ℂ) * (a : ℂ) * (a : ℂ) - c * (a : ℂ)) • stdBasis 4 0 = 0 := by
      rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (stdBasis_ne_zero 4 0))
  have hc2 : (b : ℂ) * (b : ℂ) * (b : ℂ) = c * (b : ℂ) := by
    have hsub : ((b : ℂ) * (b : ℂ) * (b : ℂ) - c * (b : ℂ)) • stdBasis 4 1 = 0 := by
      rw [sub_smul, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (stdBasis_ne_zero 4 1))
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hca : c = (a : ℂ) * (a : ℂ) :=
    mul_right_cancel₀ haC (by rw [← hc1] : c * (a : ℂ) = ((a : ℂ) * (a : ℂ)) * (a : ℂ))
  have hcb : c = (b : ℂ) * (b : ℂ) :=
    mul_right_cancel₀ hbC (by rw [← hc2] : c * (b : ℂ) = ((b : ℂ) * (b : ℂ)) * (b : ℂ))
  have habC : ((a * a : ℝ) : ℂ) = ((b * b : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hca, hcb]
  have hab : a * a = b * b := Complex.ofReal_injective habC
  exact hne (by nlinarith)

/-- Disconnected 2-block unequal-weight operator `a • E₀₁ + b • E₂₃` on `FinOp 4`. -/
noncomputable def twoBlockOp (a b : ℝ) : FinOp 4 :=
  (a : ℂ) • matUnit 4 0 1 + (b : ℂ) • matUnit 4 2 3

/-- Non-scalar block projection `P₀ = E₀₀ + E₁₁` separating the two blocks of `twoBlockOp a b`. -/
noncomputable def firstBlockProj : FinOp 4 :=
  matUnit 4 0 0 + matUnit 4 1 1

theorem twoBlockOp_sq_eq_zero (a b : ℝ) : twoBlockOp a b ^ 2 = 0 := by
  apply finOp_ext_basis
  intro k
  fin_cases k <;> simp [twoBlockOp, sq]

/-- `firstBlockProj` commutes with both `twoBlockOp a b` and its adjoint, yet is not a scalar
multiple of `1`, violating `trivial_center` on the algebra generated by `twoBlockOp a b`. -/
theorem firstBlockProj_commute_twoBlockOp (a b : ℝ) :
    Commute firstBlockProj (twoBlockOp a b) ∧
    Commute firstBlockProj (star (twoBlockOp a b)) ∧
    ∀ c : ℂ, firstBlockProj ≠ c • (1 : FinOp 4) := by
  refine ⟨?_, ?_, ?_⟩
  · change firstBlockProj * twoBlockOp a b = twoBlockOp a b * firstBlockProj
    apply finOp_ext_basis
    intro k
    fin_cases k <;> simp [firstBlockProj, twoBlockOp]
  · change firstBlockProj * star (twoBlockOp a b) = star (twoBlockOp a b) * firstBlockProj
    apply finOp_ext_basis
    intro k
    fin_cases k <;> simp [firstBlockProj, twoBlockOp, star_add, star_smul]
  · intro c hc
    have h0 := congrArg (fun f : FinOp 4 ↦ f (stdBasis 4 0)) hc
    have h2 := congrArg (fun f : FinOp 4 ↦ f (stdBasis 4 2)) hc
    have h0' : stdBasis 4 0 = c • stdBasis 4 0 := by simpa [firstBlockProj] using h0
    have h2' : (0 : EuclideanSpace ℂ (Fin 4)) = c • stdBasis 4 2 := by
      simpa [firstBlockProj] using h2
    have hc0 : c = 0 := (smul_eq_zero.mp h2'.symm).resolve_right (stdBasis_ne_zero 4 2)
    rw [hc0, zero_smul] at h0'
    exact stdBasis_ne_zero 4 0 h0'

/-- Even-parity projection `E₀₀ + E₂₂ + E₄₄` on `FinOp 5`. -/
noncomputable def evenParityProj5 : FinOp 5 :=
  matUnit 5 0 0 + matUnit 5 2 2 + matUnit 5 4 4

theorem evenParityProj5_basis :
    evenParityProj5 (stdBasis 5 0) = stdBasis 5 0 ∧
    evenParityProj5 (stdBasis 5 1) = 0 ∧
    evenParityProj5 (stdBasis 5 2) = stdBasis 5 2 ∧
    evenParityProj5 (stdBasis 5 3) = 0 ∧
    evenParityProj5 (stdBasis 5 4) = stdBasis 5 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [evenParityProj5]

theorem evenParityProj5_isProjection : IsProjection evenParityProj5 := by
  have h := evenParityProj5_basis
  refine ⟨?_, ?_⟩
  · apply finOp_ext_basis
    intro k
    change evenParityProj5 (evenParityProj5 (stdBasis 5 k)) = evenParityProj5 (stdBasis 5 k)
    fin_cases k <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  · change star evenParityProj5 = evenParityProj5
    simp [evenParityProj5, star_add]

/-- On `chain5Model`, `evenParityProj5` lies inside `StarAlgebra.elemental ℂ (chain5Model.fwd ^ 2)`
because the even parity block has depth 3 while the odd parity block has depth 2. -/
theorem evenParityProj5_mem_elemental_sq :
    evenParityProj5 ∈ StarAlgebra.elemental ℂ (chain5Model.fwd ^ 2) := by
  change evenParityProj5 ∈ StarAlgebra.elemental ℂ (chainOp 5 ^ 2)
  let W2 : FinOp 5 := chainOp 5 ^ 2
  let S : StarSubalgebra ℂ (FinOp 5) := StarAlgebra.elemental ℂ W2
  have hW2 : W2 ∈ S := StarAlgebra.elemental.self_mem ℂ W2
  have hW2s : star W2 ∈ S := star_mem hW2
  have hW4 : W2 ^ 2 ∈ S := pow_mem hW2 2
  have hW4s : star (W2 ^ 2) ∈ S := star_mem hW4
  have hpoly : evenParityProj5 =
      W2 ^ 2 * star (W2 ^ 2) + W2 * (star (W2 ^ 2) * W2 ^ 2) * star W2 +
        star (W2 ^ 2) * W2 ^ 2 := by
    have h4 : W2 ^ 2 = chainOp 5 ^ 4 := by
      change (chainOp 5 ^ 2) ^ 2 = chainOp 5 ^ 4
      rw [← pow_mul]
    apply finOp_ext_basis
    intro k
    rw [h4, star_pow, star_pow]
    have hP := evenParityProj5_basis
    fin_cases k <;>
      simp [W2, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2,
        chainOp_pow_basis, star_chainOp_pow_basis]
  rw [hpoly]
  exact add_mem (add_mem (mul_mem hW4 hW4s) (mul_mem (mul_mem hW2 (mul_mem hW4s hW4)) hW2s))
    (mul_mem hW4s hW4)

/-- `evenParityProj5` commutes with every element of
`StarAlgebra.elemental ℂ (chain5Model.fwd ^ 2)`. -/
theorem evenParityProj5_commute_elemental_sq :
    ∀ x ∈ StarAlgebra.elemental ℂ (chain5Model.fwd ^ 2), Commute evenParityProj5 x := by
  change ∀ x ∈ StarAlgebra.elemental ℂ (chainOp 5 ^ 2), Commute evenParityProj5 x
  let C : StarSubalgebra ℂ (FinOp 5) :=
    { carrier := { x : FinOp 5 | Commute evenParityProj5 x ∧ Commute evenParityProj5 (star x) }
      mul_mem' {a b} ha hb := by
        refine ⟨ha.1.mul_right hb.1, ?_⟩
        rw [star_mul]
        exact hb.2.mul_right ha.2
      one_mem' := by
        refine ⟨Commute.one_right _, ?_⟩
        rw [star_one]
        exact Commute.one_right _
      add_mem' {a b} ha hb := by
        refine ⟨ha.1.add_right hb.1, ?_⟩
        rw [star_add]
        exact ha.2.add_right hb.2
      zero_mem' := by
        refine ⟨Commute.zero_right _, ?_⟩
        rw [star_zero]
        exact Commute.zero_right _
      algebraMap_mem' c := by
        refine ⟨?_, ?_⟩
        · change evenParityProj5 * algebraMap ℂ (FinOp 5) c =
            algebraMap ℂ (FinOp 5) c * evenParityProj5
          exact (Algebra.commutes c evenParityProj5).symm
        · rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
          change evenParityProj5 * algebraMap ℂ (FinOp 5) (star c) =
            algebraMap ℂ (FinOp 5) (star c) * evenParityProj5
          exact (Algebra.commutes (star c) evenParityProj5).symm
      star_mem' {a} ha := by
        refine ⟨ha.2, ?_⟩
        rw [star_star]
        exact ha.1 }
  have hP := evenParityProj5_basis
  have hcomm_W2 : Commute evenParityProj5 (chainOp 5 ^ 2) := by
    change evenParityProj5 * (chainOp 5 ^ 2) = (chainOp 5 ^ 2) * evenParityProj5
    apply finOp_ext_basis
    intro k
    change evenParityProj5 ((chainOp 5 ^ 2) (stdBasis 5 k)) =
      (chainOp 5 ^ 2) (evenParityProj5 (stdBasis 5 k))
    fin_cases k <;>
      simp [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2, chainOp_pow_basis]
  have hcomm_W2s : Commute evenParityProj5 (star (chainOp 5 ^ 2)) := by
    have hs := congrArg star hcomm_W2.eq
    rw [star_mul, star_mul, evenParityProj5_isProjection.2.star_eq] at hs
    exact hs.symm
  have hle_adjoin : StarAlgebra.adjoin ℂ ({chainOp 5 ^ 2} : Set (FinOp 5)) ≤ C := by
    rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨hcomm_W2, hcomm_W2s⟩
  have hclosed : IsClosed (C : Set (FinOp 5)) := by
    have h1 : IsClosed { x : FinOp 5 | evenParityProj5 * x = x * evenParityProj5 } :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    have h2 : IsClosed { x : FinOp 5 | evenParityProj5 * star x = star x * evenParityProj5 } :=
      isClosed_eq (continuous_const.mul continuous_star) (continuous_star.mul continuous_const)
    exact h1.inter h2
  have hle := StarSubalgebra.topologicalClosure_minimal hle_adjoin hclosed
  intro x hx
  exact (hle hx).1

/-- `evenParityProj5` is not a scalar multiple of `1`, so
`StarAlgebra.elemental ℂ (chain5Model.fwd ^ 2)` has a non-trivial center and violates
`trivial_center` (Axiom 3). -/
theorem evenParityProj5_not_scalar (c : ℂ) : evenParityProj5 ≠ c • (1 : FinOp 5) := by
  intro hc
  have hP := evenParityProj5_basis
  have h0 := congrArg (fun f : FinOp 5 ↦ f (stdBasis 5 0)) hc
  have h1 := congrArg (fun f : FinOp 5 ↦ f (stdBasis 5 1)) hc
  have h0' : stdBasis 5 0 = c • stdBasis 5 0 := by simpa [hP.1] using h0
  have h1' : (0 : EuclideanSpace ℂ (Fin 5)) = c • stdBasis 5 1 := by simpa [hP.2.1] using h1
  have hc0 : c = 0 := (smul_eq_zero.mp h1'.symm).resolve_right (stdBasis_ne_zero 5 1)
  rw [hc0, zero_smul] at h0'
  exact stdBasis_ne_zero 5 0 h0'

end BoundedSystem
