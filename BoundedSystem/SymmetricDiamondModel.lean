module

public import BoundedSystem.FiniteOperators
public import BoundedSystem.CausalGrowth

/-!
This module constructs the 6-node depth-4 symmetric diamond Level-2 quantum-mixing model
`diamond6Model θ hθ : BoundedSystem.{0}` on `FinOp 6` for `θ ∈ (0, π / 2)`:

- Layer profile `1 → 2 → 2 → 1`: sink `e₀`, interior pairs `(e₁, e₂)` and `(e₃, e₄)`, source `e₅`.
- Generator `diamondOp θ = E₀₁ + E₁₃ + E₂₄ + cos θ • E₃₅ + sin θ • E₄₅`, with rank-2 middle
  bridge, `‖W‖ = 1`, `‖W ^ 2‖ = 1`, `‖W ^ 3‖ = cos θ`, and `W ^ 4 = 0`.
- `diamond6Model_causalDepth`: `(diamond6Model θ hθ).causalDepth = 4`.
- Delayed higher-order quantum mixing: `Commute (sourceProj 1) (targetProj 1)` holds and
  `branchingFraction = 0` (`survivalRatio 2 = 1`, `branchingRate 2 = 0`), yet
  `¬ Commute (sourceProj 1) (targetProj 2)` and `survivalRatio 3 = Real.cos θ ^ 2 < 1`,
  witnessing strict superadditivity `branchingRate 1 + branchingRate 2 < branchingRate 3`.
-/

@[expose] public section

open scoped ComplexOrder

namespace BoundedSystem

/-- 6-node symmetric diamond generator `W₆(θ) = E₀₁ + E₁₃ + E₂₄ + cos θ • E₃₅ + sin θ • E₄₅`. -/
noncomputable def diamondOp (θ : ℝ) : FinOp 6 :=
  matUnit 6 0 1 + matUnit 6 1 3 + matUnit 6 2 4 +
  (Real.cos θ : ℂ) • matUnit 6 3 5 + (Real.sin θ : ℂ) • matUnit 6 4 5

private theorem finOp6_mul_apply (A B : FinOp 6) (v : EuclideanSpace ℂ (Fin 6)) :
    (A * B) v = A (B v) := rfl

private theorem diamondOp_basis (θ : ℝ) (k : Fin 6) :
    diamondOp θ (stdBasis 6 k) =
      match k with
      | 0 => 0
      | 1 => stdBasis 6 0
      | 2 => 0
      | 3 => stdBasis 6 1
      | 4 => stdBasis 6 2
      | 5 => (Real.cos θ : ℂ) • stdBasis 6 3 + (Real.sin θ : ℂ) • stdBasis 6 4 := by
  rw [diamondOp, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      smul_zero, add_zero, zero_add]

private theorem star_diamondOp_basis (θ : ℝ) (k : Fin 6) :
    star (diamondOp θ) (stdBasis 6 k) =
      match k with
      | 0 => stdBasis 6 1
      | 1 => stdBasis 6 3
      | 2 => stdBasis 6 4
      | 3 => (Real.cos θ : ℂ) • stdBasis 6 5
      | 4 => (Real.sin θ : ℂ) • stdBasis 6 5
      | 5 => 0 := by
  rw [diamondOp, star_add, star_add, star_add, star_add, star_smul, star_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit, star_matUnit, star_matUnit,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      smul_zero, add_zero, zero_add]

private theorem diamondOp_sq_basis (θ : ℝ) (k : Fin 6) :
    (diamondOp θ ^ 2) (stdBasis 6 k) =
      match k with
      | 0 => 0
      | 1 => 0
      | 2 => 0
      | 3 => stdBasis 6 0
      | 4 => 0
      | 5 => (Real.cos θ : ℂ) • stdBasis 6 1 + (Real.sin θ : ℂ) • stdBasis 6 2 := by
  rw [sq, finOp6_mul_apply, diamondOp_basis]
  fin_cases k
  · rw [map_zero]
  · exact diamondOp_basis θ 0
  · rw [map_zero]
  · exact diamondOp_basis θ 1
  · exact diamondOp_basis θ 2
  · rw [map_add, map_smul, map_smul, diamondOp_basis θ 3, diamondOp_basis θ 4]

private theorem star_diamondOp_sq_basis (θ : ℝ) (k : Fin 6) :
    star (diamondOp θ ^ 2) (stdBasis 6 k) =
      match k with
      | 0 => stdBasis 6 3
      | 1 => (Real.cos θ : ℂ) • stdBasis 6 5
      | 2 => (Real.sin θ : ℂ) • stdBasis 6 5
      | 3 => 0
      | 4 => 0
      | 5 => 0 := by
  rw [star_pow, sq, finOp6_mul_apply, star_diamondOp_basis]
  fin_cases k
  · exact star_diamondOp_basis θ 1
  · exact star_diamondOp_basis θ 3
  · exact star_diamondOp_basis θ 4
  · rw [map_smul, star_diamondOp_basis θ 5, smul_zero]
  · rw [map_smul, star_diamondOp_basis θ 5, smul_zero]
  · rw [map_zero]

theorem diamondOp_cube (θ : ℝ) :
    diamondOp θ ^ 3 = (Real.cos θ : ℂ) • matUnit 6 0 5 := by
  apply finOp_ext_basis
  intro k
  have h3 : diamondOp θ ^ 3 = diamondOp θ * diamondOp θ ^ 2 := by rw [pow_succ']
  rw [h3, finOp6_mul_apply, diamondOp_sq_basis, FunLike.coe_smul, Pi.smul_apply, matUnit_basis]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.reduceEq, ↓reduceIte, map_zero, smul_zero]
  · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, map_zero, smul_zero]
  · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, map_zero, smul_zero]
  · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, smul_zero]
    exact diamondOp_basis θ 0
  · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, map_zero, smul_zero]
  · simp only [Fin.reduceFinMk, ↓reduceIte]
    rw [map_add, map_smul, map_smul, diamondOp_basis θ 1, diamondOp_basis θ 2, smul_zero, add_zero]

theorem diamondOp_pow_four (θ : ℝ) : diamondOp θ ^ 4 = 0 := by
  apply finOp_ext_basis
  intro k
  have h4 : diamondOp θ ^ 4 = diamondOp θ * diamondOp θ ^ 3 := by rw [pow_succ']
  rw [h4, finOp6_mul_apply, diamondOp_cube, FunLike.coe_smul, Pi.smul_apply, matUnit_basis,
    zero_apply]
  split_ifs
  · rw [map_smul, diamondOp_basis θ 0, smul_zero]
  · rw [smul_zero, map_zero]

theorem diamondOp_partial_isometry (θ : ℝ) :
    diamondOp θ * star (diamondOp θ) * diamondOp θ = diamondOp θ := by
  have htrig : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  apply finOp_ext_basis
  intro k
  rw [finOp6_mul_apply, finOp6_mul_apply, diamondOp_basis]
  fin_cases k
  · simp only [map_zero]
  · rw [star_diamondOp_basis θ 0, diamondOp_basis θ 1]
  · simp only [map_zero]
  · rw [star_diamondOp_basis θ 1, diamondOp_basis θ 3]
  · rw [star_diamondOp_basis θ 2, diamondOp_basis θ 4]
  · rw [map_add, map_smul, map_smul, star_diamondOp_basis θ 3, star_diamondOp_basis θ 4,
      smul_smul, smul_smul, ← add_smul, htrig, one_smul, diamondOp_basis θ 5]

theorem diamondOp_sq_partial_isometry (θ : ℝ) :
    diamondOp θ ^ 2 * star (diamondOp θ ^ 2) * diamondOp θ ^ 2 = diamondOp θ ^ 2 := by
  have htrig : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  apply finOp_ext_basis
  intro k
  rw [finOp6_mul_apply, finOp6_mul_apply, diamondOp_sq_basis]
  fin_cases k
  · simp only [map_zero]
  · simp only [map_zero]
  · simp only [map_zero]
  · rw [star_diamondOp_sq_basis θ 0, diamondOp_sq_basis θ 3]
  · simp only [map_zero]
  · rw [map_add, map_smul, map_smul, star_diamondOp_sq_basis θ 1, star_diamondOp_sq_basis θ 2,
      smul_smul, smul_smul, ← add_smul, htrig, one_smul, diamondOp_sq_basis θ 5]

theorem norm_diamondOp (θ : ℝ) : ‖diamondOp θ‖ = 1 := by
  refine norm_eq_one_of_partial_isometry (diamondOp_partial_isometry θ) ?_
  intro h0
  have happ := congrArg (fun f : FinOp 6 ↦ f (stdBasis 6 1)) h0
  rw [diamondOp_basis θ 1, zero_apply] at happ
  exact stdBasis_ne_zero 6 0 happ

theorem norm_diamondOp_sq (θ : ℝ) : ‖diamondOp θ ^ 2‖ = 1 := by
  refine norm_eq_one_of_partial_isometry (diamondOp_sq_partial_isometry θ) ?_
  intro h0
  have happ := congrArg (fun f : FinOp 6 ↦ f (stdBasis 6 3)) h0
  rw [diamondOp_sq_basis θ 3, zero_apply] at happ
  exact stdBasis_ne_zero 6 0 happ

theorem norm_diamondOp_cube {θ : ℝ} (hc : 0 < Real.cos θ) : ‖diamondOp θ ^ 3‖ = Real.cos θ := by
  have hpi : matUnit 6 0 5 * star (matUnit 6 0 5) * matUnit 6 0 5 = matUnit 6 0 5 := by
    rw [star_matUnit, matUnit_mul, ite_eq_left rfl, matUnit_mul, ite_eq_left rfl]
  have hne : matUnit 6 0 5 ≠ 0 := by
    intro h0
    have happ := congrArg (fun f : FinOp 6 ↦ f (stdBasis 6 5)) h0
    rw [matUnit_basis, ite_eq_left rfl, zero_apply] at happ
    exact stdBasis_ne_zero 6 0 happ
  have hnm : ‖matUnit 6 0 5‖ = 1 := norm_eq_one_of_partial_isometry hpi hne
  rw [diamondOp_cube, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, hnm, mul_one]

theorem diamondOp_cube_ne_zero {θ : ℝ} (hc : 0 < Real.cos θ) : diamondOp θ ^ 3 ≠ 0 := by
  intro h0
  have hnorm := norm_diamondOp_cube hc
  rw [h0, norm_zero] at hnorm
  linarith

/-- Symmetric involution unitary `U₆(θ)` implementing `flipAut` on `diamondOp θ`. -/
noncomputable def diamondFlipUnitary (θ : ℝ) : FinOp 6 :=
  matUnit 6 0 5 + matUnit 6 5 0 +
  (Real.cos θ : ℂ) • matUnit 6 1 3 + (Real.sin θ : ℂ) • matUnit 6 1 4 +
  (Real.sin θ : ℂ) • matUnit 6 2 3 + (-(Real.cos θ : ℂ)) • matUnit 6 2 4 +
  (Real.cos θ : ℂ) • matUnit 6 3 1 + (Real.sin θ : ℂ) • matUnit 6 3 2 +
  (Real.sin θ : ℂ) • matUnit 6 4 1 + (-(Real.cos θ : ℂ)) • matUnit 6 4 2

private theorem diamondFlipUnitary_basis (θ : ℝ) (k : Fin 6) :
    diamondFlipUnitary θ (stdBasis 6 k) =
      match k with
      | 0 => stdBasis 6 5
      | 1 => (Real.cos θ : ℂ) • stdBasis 6 3 + (Real.sin θ : ℂ) • stdBasis 6 4
      | 2 => (Real.sin θ : ℂ) • stdBasis 6 3 + (-(Real.cos θ : ℂ)) • stdBasis 6 4
      | 3 => (Real.cos θ : ℂ) • stdBasis 6 1 + (Real.sin θ : ℂ) • stdBasis 6 2
      | 4 => (Real.sin θ : ℂ) • stdBasis 6 1 + (-(Real.cos θ : ℂ)) • stdBasis 6 2
      | 5 => stdBasis 6 0 := by
  rw [diamondFlipUnitary,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
    FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis,
    matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      smul_zero, add_zero, zero_add]

theorem star_diamondFlipUnitary (θ : ℝ) :
    star (diamondFlipUnitary θ) = diamondFlipUnitary θ := by
  rw [diamondFlipUnitary,
    star_add, star_add, star_add, star_add, star_add,
    star_add, star_add, star_add, star_add,
    star_smul, star_smul, star_smul, star_smul,
    star_smul, star_smul, star_smul, star_smul,
    Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit, star_matUnit, star_matUnit,
    star_matUnit, star_matUnit, star_matUnit, star_matUnit, star_matUnit]
  abel

theorem diamondFlipUnitary_mul_self (θ : ℝ) :
    diamondFlipUnitary θ * diamondFlipUnitary θ = 1 := by
  have htrig : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have htrig' : (Real.sin θ : ℂ) * (Real.sin θ : ℂ) +
      (-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ)) = 1 := by
    rw [neg_mul_neg, add_comm, htrig]
  have hcross : (Real.cos θ : ℂ) * (Real.sin θ : ℂ) +
      (Real.sin θ : ℂ) * (-(Real.cos θ : ℂ)) = 0 := by ring
  have hcross' : (Real.sin θ : ℂ) * (Real.cos θ : ℂ) +
      (-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ) = 0 := by ring
  apply finOp_ext_basis
  intro k
  rw [finOp6_mul_apply, diamondFlipUnitary_basis]
  change diamondFlipUnitary θ _ = stdBasis 6 k
  fin_cases k
  · exact diamondFlipUnitary_basis θ 5
  · rw [map_add, map_smul, map_smul, diamondFlipUnitary_basis θ 3, diamondFlipUnitary_basis θ 4,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc
      ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 6 1 +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 2 +
        (((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 1 +
          ((Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) • stdBasis 6 2)
        = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
            stdBasis 6 1 +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) + (Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) •
            stdBasis 6 2 := by rw [add_smul, add_smul]; abel
      _ = stdBasis 6 1 := by rw [htrig, hcross, one_smul, zero_smul, add_zero]
  · rw [map_add, map_smul, map_smul, diamondFlipUnitary_basis θ 3, diamondFlipUnitary_basis θ 4,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc
      ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 6 1 +
          ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 2 +
        (((-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) • stdBasis 6 1 +
          ((-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ))) • stdBasis 6 2)
        = ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) + (-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) •
            stdBasis 6 1 +
          ((Real.sin θ : ℂ) * (Real.sin θ : ℂ) + (-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ))) •
            stdBasis 6 2 := by rw [add_smul, add_smul]; abel
      _ = stdBasis 6 2 := by rw [hcross', htrig', zero_smul, one_smul, zero_add]
  · rw [map_add, map_smul, map_smul, diamondFlipUnitary_basis θ 1, diamondFlipUnitary_basis θ 2,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc
      ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 6 3 +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 4 +
        (((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 3 +
          ((Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) • stdBasis 6 4)
        = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
            stdBasis 6 3 +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) + (Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) •
            stdBasis 6 4 := by rw [add_smul, add_smul]; abel
      _ = stdBasis 6 3 := by rw [htrig, hcross, one_smul, zero_smul, add_zero]
  · rw [map_add, map_smul, map_smul, diamondFlipUnitary_basis θ 1, diamondFlipUnitary_basis θ 2,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc
      ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 6 3 +
          ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 4 +
        (((-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) • stdBasis 6 3 +
          ((-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ))) • stdBasis 6 4)
        = ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) + (-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) •
            stdBasis 6 3 +
          ((Real.sin θ : ℂ) * (Real.sin θ : ℂ) + (-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ))) •
            stdBasis 6 4 := by rw [add_smul, add_smul]; abel
      _ = stdBasis 6 4 := by rw [hcross', htrig', zero_smul, one_smul, zero_add]
  · exact diamondFlipUnitary_basis θ 0

theorem diamondFlipUnitary_conj_diamondOp (θ : ℝ) :
    diamondFlipUnitary θ * diamondOp θ * diamondFlipUnitary θ = star (diamondOp θ) := by
  have htrig : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have htrig' : (Real.sin θ : ℂ) * (Real.sin θ : ℂ) +
      (-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ)) = 1 := by
    rw [neg_mul_neg, add_comm, htrig]
  have hcross : (Real.cos θ : ℂ) * (Real.sin θ : ℂ) +
      (Real.sin θ : ℂ) * (-(Real.cos θ : ℂ)) = 0 := by ring
  have hcross' : (Real.sin θ : ℂ) * (Real.cos θ : ℂ) +
      (-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ) = 0 := by ring
  apply finOp_ext_basis
  intro k
  rw [finOp6_mul_apply, finOp6_mul_apply, diamondFlipUnitary_basis, star_diamondOp_basis]
  fin_cases k
  · rw [diamondOp_basis θ 5, map_add, map_smul, map_smul,
      diamondFlipUnitary_basis θ 3, diamondFlipUnitary_basis θ 4,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc
      ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 6 1 +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 2 +
        (((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 1 +
          ((Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) • stdBasis 6 2)
        = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
            stdBasis 6 1 +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) + (Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) •
            stdBasis 6 2 := by rw [add_smul, add_smul]; abel
      _ = stdBasis 6 1 := by rw [htrig, hcross, one_smul, zero_smul, add_zero]
  · rw [map_add, map_smul, map_smul, diamondOp_basis θ 3, diamondOp_basis θ 4,
      map_add, map_smul, map_smul, diamondFlipUnitary_basis θ 1, diamondFlipUnitary_basis θ 2,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc
      ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 6 3 +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 4 +
        (((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 3 +
          ((Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) • stdBasis 6 4)
        = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
            stdBasis 6 3 +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) + (Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) •
            stdBasis 6 4 := by rw [add_smul, add_smul]; abel
      _ = stdBasis 6 3 := by rw [htrig, hcross, one_smul, zero_smul, add_zero]
  · rw [map_add, map_smul, map_smul, diamondOp_basis θ 3, diamondOp_basis θ 4,
      map_add, map_smul, map_smul, diamondFlipUnitary_basis θ 1, diamondFlipUnitary_basis θ 2,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc
      ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 6 3 +
          ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 6 4 +
        (((-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) • stdBasis 6 3 +
          ((-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ))) • stdBasis 6 4)
        = ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) + (-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) •
            stdBasis 6 3 +
          ((Real.sin θ : ℂ) * (Real.sin θ : ℂ) + (-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ))) •
            stdBasis 6 4 := by rw [add_smul, add_smul]; abel
      _ = stdBasis 6 4 := by rw [hcross', htrig', zero_smul, one_smul, zero_add]
  · rw [map_add, map_smul, map_smul, diamondOp_basis θ 1, diamondOp_basis θ 2,
      smul_zero, add_zero, map_smul, diamondFlipUnitary_basis θ 0]
  · rw [map_add, map_smul, map_smul, diamondOp_basis θ 1, diamondOp_basis θ 2,
      smul_zero, add_zero, map_smul, diamondFlipUnitary_basis θ 0]
  · rw [diamondOp_basis θ 0, map_zero]

/-- Layer-parity unitary `C₆ = diag(1, -1, -1, 1, 1, -1)` implementing `signAut`
on `diamondOp θ`. -/
noncomputable def diamondSignUnitary : FinOp 6 :=
  matUnit 6 0 0 - matUnit 6 1 1 - matUnit 6 2 2 +
  matUnit 6 3 3 + matUnit 6 4 4 - matUnit 6 5 5

private theorem diamondSignUnitary_basis (k : Fin 6) :
    diamondSignUnitary (stdBasis 6 k) =
      match k with
      | 0 => stdBasis 6 0
      | 1 => -stdBasis 6 1
      | 2 => -stdBasis 6 2
      | 3 => stdBasis 6 3
      | 4 => stdBasis 6 4
      | 5 => -stdBasis 6 5 := by
  rw [diamondSignUnitary,
    FunLike.coe_sub, FunLike.coe_add, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_sub,
    Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      sub_zero, zero_sub, add_zero, zero_add]

theorem star_diamondSignUnitary : star diamondSignUnitary = diamondSignUnitary := by
  rw [diamondSignUnitary,
    star_sub, star_add, star_add, star_sub, star_sub,
    star_matUnit, star_matUnit, star_matUnit, star_matUnit, star_matUnit, star_matUnit]

theorem diamondSignUnitary_mul_self : diamondSignUnitary * diamondSignUnitary = 1 := by
  apply finOp_ext_basis
  intro k
  rw [finOp6_mul_apply, diamondSignUnitary_basis]
  change diamondSignUnitary _ = stdBasis 6 k
  match k with
  | 0 => exact diamondSignUnitary_basis 0
  | 1 => rw [map_neg, diamondSignUnitary_basis 1, neg_neg]
  | 2 => rw [map_neg, diamondSignUnitary_basis 2, neg_neg]
  | 3 => exact diamondSignUnitary_basis 3
  | 4 => exact diamondSignUnitary_basis 4
  | 5 => rw [map_neg, diamondSignUnitary_basis 5, neg_neg]

theorem diamondSignUnitary_conj_diamondOp (θ : ℝ) :
    diamondSignUnitary * diamondOp θ * diamondSignUnitary = -diamondOp θ := by
  apply finOp_ext_basis
  intro k
  rw [finOp6_mul_apply, finOp6_mul_apply, diamondSignUnitary_basis, FunLike.coe_neg, Pi.neg_apply,
    diamondOp_basis]
  fin_cases k
  · rw [diamondOp_basis θ 0, map_zero, neg_zero]
  · rw [map_neg, diamondOp_basis θ 1, map_neg, diamondSignUnitary_basis 0]
  · rw [map_neg, diamondOp_basis θ 2, neg_zero, map_zero]
  · rw [diamondOp_basis θ 3, diamondSignUnitary_basis 1]
  · rw [diamondOp_basis θ 4, diamondSignUnitary_basis 2]
  · rw [map_neg, diamondOp_basis θ 5, map_neg, map_add, map_smul, map_smul,
      diamondSignUnitary_basis 3, diamondSignUnitary_basis 4]

/-- Irreducibility: `diamondOp θ` generates all of `FinOp 6` whenever
`cos θ ≠ 0` and `sin θ ≠ 0`. -/
theorem elemental_diamondOp_eq_top {θ : ℝ} (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    StarAlgebra.elemental ℂ (diamondOp θ) = ⊤ := by
  let S := StarAlgebra.elemental ℂ (diamondOp θ)
  have hW : diamondOp θ ∈ S := StarAlgebra.elemental.self_mem ℂ (diamondOp θ)
  have hWs : star (diamondOp θ) ∈ S := star_mem hW
  have hcC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have h05 : matUnit 6 0 5 ∈ S := by
    have heq : matUnit 6 0 5 = (Real.cos θ : ℂ)⁻¹ • diamondOp θ ^ 3 := by
      rw [diamondOp_cube, smul_smul, inv_mul_cancel₀ hcC, one_smul]
    rw [heq]
    exact S.smul_mem (pow_mem hW 3) _
  have h55 : matUnit 6 5 5 ∈ S := by
    have heq : matUnit 6 5 5 = star (matUnit 6 0 5) * matUnit 6 0 5 := by
      rw [star_matUnit, matUnit_mul, ite_eq_left rfl]
    rw [heq]
    exact mul_mem (star_mem h05) h05
  have h15 : matUnit 6 1 5 ∈ S := by
    have heq : matUnit 6 1 5 = star (diamondOp θ) * matUnit 6 0 5 := by
      apply finOp_ext_basis; intro k
      rw [finOp6_mul_apply, matUnit_basis, matUnit_basis]
      split_ifs
      · exact (star_diamondOp_basis θ 0).symm
      · rw [map_zero]
    rw [heq]
    exact mul_mem hWs h05
  have h35 : matUnit 6 3 5 ∈ S := by
    have heq : matUnit 6 3 5 = star (diamondOp θ) * matUnit 6 1 5 := by
      apply finOp_ext_basis; intro k
      rw [finOp6_mul_apply, matUnit_basis, matUnit_basis]
      split_ifs
      · exact (star_diamondOp_basis θ 1).symm
      · rw [map_zero]
    rw [heq]
    exact mul_mem hWs h15
  have h45 : matUnit 6 4 5 ∈ S := by
    have heq : matUnit 6 4 5 =
        (Real.sin θ : ℂ)⁻¹ • (diamondOp θ * matUnit 6 5 5 - (Real.cos θ : ℂ) • matUnit 6 3 5) := by
      apply finOp_ext_basis; intro k
      rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply, finOp6_mul_apply,
        FunLike.coe_smul, Pi.smul_apply, matUnit_basis, matUnit_basis, matUnit_basis]
      split_ifs
      · rw [diamondOp_basis θ 5, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsC, one_smul]
      · rw [map_zero, smul_zero, sub_zero, smul_zero]
    rw [heq]
    exact S.smul_mem (sub_mem (mul_mem hW h55) (S.smul_mem h35 _)) _
  have h25 : matUnit 6 2 5 ∈ S := by
    have heq : matUnit 6 2 5 = diamondOp θ * matUnit 6 4 5 := by
      apply finOp_ext_basis; intro k
      rw [finOp6_mul_apply, matUnit_basis, matUnit_basis]
      split_ifs
      · exact (diamondOp_basis θ 4).symm
      · rw [map_zero]
    rw [heq]
    exact mul_mem hW h45
  have hcol : ∀ i : Fin 6, matUnit 6 i 5 ∈ S := by
    intro i; fin_cases i
    · exact h05
    · exact h15
    · exact h25
    · exact h35
    · exact h45
    · exact h55
  apply top_unique
  intro T _
  rw [finOp_eq_sum_matUnit T]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ S.smul_mem ?_ _
  have heq : matUnit 6 i j = matUnit 6 i 5 * star (matUnit 6 j 5) := by
    rw [star_matUnit, matUnit_mul, ite_eq_left rfl]
  rw [heq]
  exact mul_mem (hcol i) (star_mem (hcol j))

/-- The 6-node depth-4 symmetric diamond Level-2 `BoundedSystem` on `FinOp 6`. -/
noncomputable def diamond6Model (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) : BoundedSystem.{0} where
  Alg := FinOp 6
  cstar := instCStarAlgebraFinOp 6
  partialOrder := CStarAlgebra.spectralOrder (FinOp 6)
  starOrdered := CStarAlgebra.spectralOrderedRing (FinOp 6)
  nontrivial := finOp_nontrivial 6
  fwd := diamondOp θ
  flipAut := conjStarAlgEquiv (diamondFlipUnitary θ)
    (diamondFlipUnitary_mul_self θ) (star_diamondFlipUnitary θ)
  flipAut_involutive x := by
    change diamondFlipUnitary θ * (diamondFlipUnitary θ * x * diamondFlipUnitary θ) *
      diamondFlipUnitary θ = x
    have hmul := diamondFlipUnitary_mul_self θ
    calc
      diamondFlipUnitary θ * (diamondFlipUnitary θ * x * diamondFlipUnitary θ) *
          diamondFlipUnitary θ
        = (diamondFlipUnitary θ * diamondFlipUnitary θ) * x *
            (diamondFlipUnitary θ * diamondFlipUnitary θ) := by simp only [mul_assoc]
      _ = x := by rw [hmul, one_mul, mul_one]
  flipAut_fwd := diamondFlipUnitary_conj_diamondOp θ
  signAut := conjStarAlgEquiv diamondSignUnitary
    diamondSignUnitary_mul_self star_diamondSignUnitary
  signAut_involutive x := by
    change diamondSignUnitary * (diamondSignUnitary * x * diamondSignUnitary) *
      diamondSignUnitary = x
    have hmul := diamondSignUnitary_mul_self
    calc
      diamondSignUnitary * (diamondSignUnitary * x * diamondSignUnitary) * diamondSignUnitary
        = (diamondSignUnitary * diamondSignUnitary) * x *
            (diamondSignUnitary * diamondSignUnitary) := by simp only [mul_assoc]
      _ = x := by rw [hmul, one_mul, mul_one]
  signAut_fwd := diamondSignUnitary_conj_diamondOp θ
  uniform_scale := by
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
    have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    refine ⟨Real.cos θ, hc, fun k hk ↦ ?_⟩
    match k with
    | 0 => simp
    | 1 => rw [pow_one, pow_one, norm_diamondOp]; exact hc1
    | 2 =>
      rw [norm_diamondOp_sq]
      exact pow_le_one₀ hc.le hc1
    | 3 =>
      rw [norm_diamondOp_cube hc]
      calc
        Real.cos θ ^ 3 = Real.cos θ * Real.cos θ ^ 2 := by ring
        _ ≤ Real.cos θ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le hc1) hc.le
        _ = Real.cos θ := mul_one _
    | k + 4 =>
      exfalso
      apply hk
      rw [pow_add, diamondOp_pow_four, mul_zero]
  power_scaled_partial_isometry k := by
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
    match k with
    | 0 => simp
    | 1 =>
      rw [pow_one, norm_diamondOp, one_pow, Complex.ofReal_one, one_smul]
      exact diamondOp_partial_isometry θ
    | 2 =>
      rw [norm_diamondOp_sq, one_pow, Complex.ofReal_one, one_smul]
      exact diamondOp_sq_partial_isometry θ
    | 3 =>
      rw [norm_diamondOp_cube hc, diamondOp_cube, star_smul, Complex.star_def,
        Complex.conj_ofReal, star_matUnit, smul_mul_smul_comm, smul_mul_smul_comm,
        matUnit_mul, ite_eq_left rfl, matUnit_mul, ite_eq_left rfl,
        ← Complex.ofReal_mul, ← sq, smul_smul]
    | k + 4 =>
      have h0 : diamondOp θ ^ (k + 4) = 0 := by rw [pow_add, diamondOp_pow_four, mul_zero]
      rw [h0, star_zero, mul_zero, smul_zero]
  trivial_center := finOp_trivial_center
  generated := by
    have hc : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩).ne'
    have hs : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])).ne'
    exact elemental_diamondOp_eq_top hc hs
  acyclic z := by
    let inv : FinOp 6 := ∑ k ∈ Finset.range 4, (z • diamondOp θ) ^ k
    have h4 : (z • diamondOp θ) ^ 4 = 0 := by
      rw [smul_pow, diamondOp_pow_four, smul_zero]
    have hright : (1 - z • diamondOp θ) * inv = 1 := by
      have h := mul_neg_geom_sum (z • diamondOp θ) 4
      rw [h4, sub_zero] at h
      exact h
    have hleft : inv * (1 - z • diamondOp θ) = 1 := by
      have h := geom_sum_mul_neg (z • diamondOp θ) 4
      rw [h4, sub_zero] at h
      exact h
    exact ⟨⟨1 - z • diamondOp θ, inv, hright, hleft⟩, rfl⟩

theorem diamond6Model_causalDepth (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (diamond6Model θ hθ).causalDepth = 4 := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
  apply le_antisymm
  · exact @Nat.find_min' (fun d ↦ (diamond6Model θ hθ).fwd ^ d = 0) (Classical.decPred _)
      (diamond6Model θ hθ).isNilpotent_fwd 4 (diamondOp_pow_four θ)
  · by_contra hlt
    have hle : (diamond6Model θ hθ).causalDepth ≤ 3 := by omega
    have h3 : diamondOp θ ^ 3 = 0 := by
      have h := (diamond6Model θ hθ).fwd_pow_eq_zero_of_causalDepth_le hle
      exact h
    exact diamondOp_cube_ne_zero hc h3

/-- Delayed mixing: `diamond6Model θ hθ` has zero 2-step branching (`branchingFraction = 0`),
yet strictly sub-unit 3-step survival (`survivalRatio 3 = Real.cos θ ^ 2 < 1`). -/
theorem diamond6Model_branchingFraction (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (diamond6Model θ hθ).branchingFraction = 0 := by
  unfold branchingFraction
  have h1 : ‖(diamond6Model θ hθ).fwd‖ = 1 := (norm_diamondOp θ : ‖diamondOp θ‖ = 1)
  have h2 : ‖(diamond6Model θ hθ).fwd ^ 2‖ = 1 := (norm_diamondOp_sq θ : ‖diamondOp θ ^ 2‖ = 1)
  rw [h1, h2]
  norm_num

theorem diamond6Model_survivalRatio_three (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (diamond6Model θ hθ).survivalRatio 3 = Real.cos θ ^ 2 := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
  unfold survivalRatio
  have h1 : ‖(diamond6Model θ hθ).fwd‖ = 1 := (norm_diamondOp θ : ‖diamondOp θ‖ = 1)
  have h3 : ‖(diamond6Model θ hθ).fwd ^ 3‖ = Real.cos θ :=
    (norm_diamondOp_cube hc : ‖diamondOp θ ^ 3‖ = Real.cos θ)
  rw [h1, h3, one_pow, div_one]

/-- Strict superadditivity witness for the intrinsic branching rate:
`branchingRate 1 + branchingRate 2 = 0 < branchingRate 3 = -2 * log (cos θ)`. -/
theorem diamond6Model_branchingRate_strict_superadditive (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (diamond6Model θ hθ).branchingRate 1 + (diamond6Model θ hθ).branchingRate 2 <
      (diamond6Model θ hθ).branchingRate 3 := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  have hc1 : Real.cos θ < 1 := by
    have hsq := Real.cos_sq_add_sin_sq θ
    nlinarith
  have h1 : (diamond6Model θ hθ).branchingRate 1 = 0 := by
    unfold branchingRate survivalRatio
    have hn : ‖(diamond6Model θ hθ).fwd‖ = 1 := (norm_diamondOp θ : ‖diamondOp θ‖ = 1)
    rw [pow_one, hn, one_pow, div_one, Real.log_one, neg_zero]
  have h2 : (diamond6Model θ hθ).branchingRate 2 = 0 := by
    rw [branchingRate, survivalRatio_two, diamond6Model_branchingFraction θ hθ, sub_zero,
      Real.log_one, neg_zero]
  rw [h1, h2, add_zero, branchingRate, diamond6Model_survivalRatio_three θ hθ]
  have hlt1 : Real.cos θ ^ 2 < 1 := by nlinarith
  have hlog : Real.log (Real.cos θ ^ 2) < 0 := Real.log_neg (sq_pos_of_pos hc) hlt1
  linarith

/-- Higher-order non-commutativity: in `diamond6Model θ hθ`, `sourceProj 1` and `targetProj 2`
fail to commute even though `branchingFraction = 0`. -/
theorem diamond6Model_not_commute_sourceProj_one_targetProj_two (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    ¬ Commute ((diamond6Model θ hθ).sourceProj 1) ((diamond6Model θ hθ).targetProj 2) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  intro hcomm
  have heq := congrArg (fun f : FinOp 6 ↦ f (stdBasis 6 2)) hcomm.eq
  have hP1 : (diamond6Model θ hθ).sourceProj 1 = star (diamondOp θ) * diamondOp θ := by
    unfold sourceProj
    have hn : ‖(diamond6Model θ hθ).fwd‖ = 1 := (norm_diamondOp θ : ‖diamondOp θ‖ = 1)
    rw [pow_one, pow_one, hn, one_pow, inv_one, Complex.ofReal_one, one_smul]
    rfl
  have hQ2 : (diamond6Model θ hθ).targetProj 2 = diamondOp θ ^ 2 * star (diamondOp θ ^ 2) := by
    unfold targetProj
    have hn : ‖(diamond6Model θ hθ).fwd ^ 2‖ = 1 :=
      (norm_diamondOp_sq θ : ‖diamondOp θ ^ 2‖ = 1)
    rw [hn, one_pow, inv_one, Complex.ofReal_one, one_smul]
    change diamondOp θ ^ 2 * star (diamondOp θ) ^ 2 = diamondOp θ ^ 2 * star (diamondOp θ ^ 2)
    rw [star_pow]; rfl
  rw [hP1, hQ2] at heq
  change (star (diamondOp θ) * diamondOp θ) ((diamondOp θ ^ 2 * star (diamondOp θ ^ 2))
      (stdBasis 6 2)) =
    (diamondOp θ ^ 2 * star (diamondOp θ ^ 2)) ((star (diamondOp θ) * diamondOp θ)
      (stdBasis 6 2)) at heq
  rw [finOp6_mul_apply, finOp6_mul_apply, finOp6_mul_apply, finOp6_mul_apply,
    diamondOp_basis θ 2, map_zero, map_zero, map_zero,
    star_diamondOp_sq_basis θ 2, map_smul, diamondOp_sq_basis θ 5,
    map_smul, map_smul, map_add, map_smul, map_smul,
    diamondOp_basis θ 1, diamondOp_basis θ 2] at heq
  dsimp only at heq
  rw [smul_zero, add_zero, map_smul, star_diamondOp_basis θ 0] at heq
  have hzero : ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 6 1 = 0 := by
    rwa [smul_smul] at heq
  rcases smul_eq_zero.mp hzero with hsc | hb
  · have hne : (Real.sin θ : ℂ) * (Real.cos θ : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Complex.ofReal_ne_zero.mpr hc.ne')
    exact hne hsc
  · exact stdBasis_ne_zero 6 1 hb

end BoundedSystem
