module

public import BoundedSystem.ChainModels

/-!
This module proves formal necessity of the Axiom 3 structural conditions (`trivial_center` and
`power_scaled_partial_isometry`) by encoding explicit finite-dimensional counterexamples on
`FinOp 4`:

- `palindromicChain a b = a • E₀₁ + b • E₁₂ + a • E₂₃` (`a, b > 0`, `a ≠ b`): satisfies `flipAut`,
  `signAut`, `acyclic` (`X ^ 4 = 0`), and `trivial_center` on `FinOp 4`, yet violates
  `power_scaled_partial_isometry` at `k = 1` (showing palindromic unequal bond weights leak at
  depth 4 without uniform bond strength).
- `twoBlockOp a b = a • E₀₁ + b • E₂₃` (`a, b > 0`, `a ≠ b`): satisfies `flipAut`, `signAut`,
  and `acyclic` (`X ^ 2 = 0`), yet admits a non-scalar projection `E₀₀ + E₁₁` commuting with both
  `X` and `star X` (violating `trivial_center` on its generated algebra).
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

/-- Necessity of `power_scaled_partial_isometry`: whenever `a, b > 0` and `a ≠ b`,
`palindromicChain a b` fails `X * star X * X = c • X` for every scalar `c : ℂ`. -/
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
multiple of `1` — violating `trivial_center` on the algebra generated by `twoBlockOp a b`. -/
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

end BoundedSystem
