module

public import BoundedSystem.FiniteOperators
public import BoundedSystem.CausalGrowth
public import BoundedSystem.TracialUniqueness

/-!
This module constructs an infinite two-parameter family of delayed-mixing symmetric diamond
bounded systems `delayedDiamondModel m θ hθ : BoundedSystem.{0}` on `FinOp (2 * m + 4)` for
every `m : ℕ` (dimension `N = 2m + 4 = 4, 6, 8, ...`, causal depth `d = m + 3`) and mixing
angle `θ ∈ (0, π / 2)`:

- Layer `0` has a single sink `e₀`; interior layers `r + 1` (`0 ≤ r ≤ m`) carry a rank-2
  parallel bridge `(e_{2r+1}, e_{2r+2})`; layer `m + 2` has a single source `e_{2m+3}`.
- Every power `W ^ k` for `1 ≤ k ≤ m + 1` is an exact partial isometry (`‖W ^ k‖ = 1`,
  `survivalRatio k = 1`, `branchingRate k = 0`), while `W ^ (m + 2) = cos θ • E_{0, 2m+3}`
  (`survivalRatio (m + 2) = cos θ ^ 2 < 1`, `branchingRate (m + 2) = -2 * log (cos θ) > 0`)
  and `W ^ (m + 3) = 0`.
- For every `m ≥ 1`, `delayedDiamondModel m θ hθ` witnesses delayed higher-order quantum mixing
  at tunable step `m + 2`: `branchingRate 1 + branchingRate (m + 1) < branchingRate (m + 2)`
  and `¬ Commute (sourceProj 1) (targetProj (m + 1))`.
-/

@[expose] public section

open scoped ComplexOrder

namespace BoundedSystem

/-- Layer index `0, 1, ..., m + 2` of basis vector `k : Fin (2 * m + 4)`. -/
def delayedDiamondLayer (m : ℕ) (k : Fin (2 * m + 4)) : ℕ :=
  if k.val = 2 * m + 3 then m + 2 else (k.val + 1) / 2

private theorem finOpD_mul_apply {n : ℕ} (A B : FinOp n) (v : EuclideanSpace ℂ (Fin n)) :
    (A * B) v = A (B v) := rfl

private theorem finOpD_one_apply {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    (1 : FinOp n) v = v := rfl

/-- Case-split principle for `Fin (2 * m + 4)`: sink `0`, rail A `2r+1`, rail B `2r+2`,
and source `2m+3`. -/
theorem fin_diamond_cases {m : ℕ} (P : Fin (2 * m + 4) → Prop)
    (h0 : P ⟨0, by omega⟩)
    (hA : ∀ r : Fin (m + 1), P ⟨2 * r.val + 1, by omega⟩)
    (hB : ∀ r : Fin (m + 1), P ⟨2 * r.val + 2, by omega⟩)
    (htop : P ⟨2 * m + 3, by omega⟩) :
    ∀ k : Fin (2 * m + 4), P k := by
  intro k
  by_cases hk0 : k.val = 0
  · have : k = ⟨0, by omega⟩ := by ext; exact hk0
    rw [this]; exact h0
  · by_cases hkt : k.val = 2 * m + 3
    · have : k = ⟨2 * m + 3, by omega⟩ := by ext; exact hkt
      rw [this]; exact htop
    · by_cases hodd : k.val % 2 = 1
      · let r : Fin (m + 1) := ⟨k.val / 2, by omega⟩
        have : k = ⟨2 * r.val + 1, by omega⟩ := by ext; simp only [r]; omega
        rw [this]; exact hA r
      · let r : Fin (m + 1) := ⟨k.val / 2 - 1, by omega⟩
        have : k = ⟨2 * r.val + 2, by omega⟩ := by ext; simp only [r]; omega
        rw [this]; exact hB r

/-- Delayed-mixing symmetric diamond generator `W_m(θ)` on `FinOp (2 * m + 4)`. -/
noncomputable def delayedDiamondOp (m : ℕ) (θ : ℝ) : FinOp (2 * m + 4) :=
  matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨1, by omega⟩ +
  (∑ r : Fin m,
    (matUnit (2 * m + 4) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 3, by omega⟩ +
     matUnit (2 * m + 4) ⟨2 * r.val + 2, by omega⟩ ⟨2 * r.val + 4, by omega⟩)) +
  (Real.cos θ : ℂ) • matUnit (2 * m + 4) ⟨2 * m + 1, by omega⟩ ⟨2 * m + 3, by omega⟩ +
  (Real.sin θ : ℂ) • matUnit (2 * m + 4) ⟨2 * m + 2, by omega⟩ ⟨2 * m + 3, by omega⟩

private theorem delayedDiamondOp_sum_apply_of_ne (m : ℕ) (x : Fin (2 * m + 4))
    (h1 : ∀ r : Fin m, x.val ≠ 2 * r.val + 3) (h2 : ∀ r : Fin m, x.val ≠ 2 * r.val + 4) :
    (∑ r : Fin m,
      (matUnit (2 * m + 4) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 3, by omega⟩ +
       matUnit (2 * m + 4) ⟨2 * r.val + 2, by omega⟩ ⟨2 * r.val + 4, by omega⟩)
        (stdBasis (2 * m + 4) x)) = 0 := by
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [FunLike.coe_add, Pi.add_apply, matUnit_basis, matUnit_basis]
  have hne1 : (⟨2 * r.val + 3, by omega⟩ : Fin (2 * m + 4)) ≠ x :=
    fun h ↦ h1 r (congrArg Fin.val h).symm
  have hne2 : (⟨2 * r.val + 4, by omega⟩ : Fin (2 * m + 4)) ≠ x :=
    fun h ↦ h2 r (congrArg Fin.val h).symm
  rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]

theorem delayedDiamondOp_apply_zero (m : ℕ) (θ : ℝ) :
    delayedDiamondOp m θ (stdBasis (2 * m + 4) ⟨0, by omega⟩) = 0 := by
  rw [delayedDiamondOp, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, delayedDiamondOp_sum_apply_of_ne]
  · have h1 : (⟨1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨0, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    have ht : (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right h1, ite_eq_right ht, ite_eq_right ht,
      add_zero, smul_zero, add_zero, smul_zero, add_zero]
  · intro r; dsimp; omega
  · intro r; dsimp; omega

theorem delayedDiamondOp_apply_railA (m : ℕ) (θ : ℝ) (r : Fin (m + 1)) :
    delayedDiamondOp m θ (stdBasis (2 * m + 4) ⟨2 * r.val + 1, by omega⟩) =
      if _h : r.val = 0 then
        stdBasis (2 * m + 4) ⟨0, by omega⟩
      else
        stdBasis (2 * m + 4) ⟨2 * (r.val - 1) + 1, by omega⟩ := by
  rw [delayedDiamondOp, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis]
  have ht : (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases hr0 : r.val = 0
  · rw [dite_eq_left hr0, delayedDiamondOp_sum_apply_of_ne]
    · have h1 : (⟨1, by omega⟩ : Fin (2 * m + 4)) = ⟨2 * r.val + 1, by omega⟩ := by
        rw [Fin.mk.injEq]; omega
      rw [ite_eq_left h1, ite_eq_right ht, ite_eq_right ht,
        add_zero, smul_zero, add_zero, smul_zero, add_zero]
    · intro i; dsimp; omega
    · intro i; dsimp; omega
  · rw [dite_eq_right hr0]
    have h1 : (⟨1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    let r' : Fin m := ⟨r.val - 1, by omega⟩
    have hsum : (∑ i : Fin m,
        (matUnit (2 * m + 4) ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val + 3, by omega⟩ +
         matUnit (2 * m + 4) ⟨2 * i.val + 2, by omega⟩ ⟨2 * i.val + 4, by omega⟩)
          (stdBasis (2 * m + 4) ⟨2 * r.val + 1, by omega⟩)) =
        stdBasis (2 * m + 4) ⟨2 * (r.val - 1) + 1, by omega⟩ := by
      rw [Finset.sum_eq_single r']
      · rw [FunLike.coe_add, Pi.add_apply, matUnit_basis, matUnit_basis]
        have ha : (⟨2 * r'.val + 3, by omega⟩ : Fin (2 * m + 4)) = ⟨2 * r.val + 1, by omega⟩ := by
          ext; simp only [r']; omega
        have hb : (⟨2 * r'.val + 4, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp only [r'] at this; omega
        rw [ite_eq_left ha, ite_eq_right hb, add_zero]
      · intro i _ hne
        rw [FunLike.coe_add, Pi.add_apply, matUnit_basis, matUnit_basis]
        have ha : (⟨2 * i.val + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
          intro h; apply hne; ext; have := congrArg Fin.val h; simp only [r'] at *; omega
        have hb : (⟨2 * i.val + 4, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right ha, ite_eq_right hb, add_zero]
      · intro hmem; exact absurd (Finset.mem_univ r') hmem
    rw [hsum, ite_eq_right h1, ite_eq_right ht, ite_eq_right ht,
      zero_add, smul_zero, add_zero, smul_zero, add_zero]

theorem delayedDiamondOp_apply_railB (m : ℕ) (θ : ℝ) (r : Fin (m + 1)) :
    delayedDiamondOp m θ (stdBasis (2 * m + 4) ⟨2 * r.val + 2, by omega⟩) =
      if _h : r.val = 0 then
        0
      else
        stdBasis (2 * m + 4) ⟨2 * (r.val - 1) + 2, by omega⟩ := by
  rw [delayedDiamondOp, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis]
  have h1 : (⟨1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
    intro h; have := Fin.mk.inj h; omega
  have ht : (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases hr0 : r.val = 0
  · rw [dite_eq_left hr0, delayedDiamondOp_sum_apply_of_ne]
    · rw [ite_eq_right h1, ite_eq_right ht, ite_eq_right ht,
        add_zero, smul_zero, add_zero, smul_zero, add_zero]
    · intro i; dsimp; omega
    · intro i; dsimp; omega
  · rw [dite_eq_right hr0]
    let r' : Fin m := ⟨r.val - 1, by omega⟩
    have hsum : (∑ i : Fin m,
        (matUnit (2 * m + 4) ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val + 3, by omega⟩ +
         matUnit (2 * m + 4) ⟨2 * i.val + 2, by omega⟩ ⟨2 * i.val + 4, by omega⟩)
          (stdBasis (2 * m + 4) ⟨2 * r.val + 2, by omega⟩)) =
        stdBasis (2 * m + 4) ⟨2 * (r.val - 1) + 2, by omega⟩ := by
      rw [Finset.sum_eq_single r']
      · rw [FunLike.coe_add, Pi.add_apply, matUnit_basis, matUnit_basis]
        have ha : (⟨2 * r'.val + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp only [r'] at this; omega
        have hb : (⟨2 * r'.val + 4, by omega⟩ : Fin (2 * m + 4)) = ⟨2 * r.val + 2, by omega⟩ := by
          ext; simp only [r']; omega
        rw [ite_eq_right ha, ite_eq_left hb, zero_add]
      · intro i _ hne
        rw [FunLike.coe_add, Pi.add_apply, matUnit_basis, matUnit_basis]
        have ha : (⟨2 * i.val + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hb : (⟨2 * i.val + 4, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
          intro h; apply hne; ext; have := congrArg Fin.val h; simp only [r'] at *; omega
        rw [ite_eq_right ha, ite_eq_right hb, add_zero]
      · intro hmem; exact absurd (Finset.mem_univ r') hmem
    rw [hsum, ite_eq_right h1, ite_eq_right ht, ite_eq_right ht,
      zero_add, smul_zero, add_zero, smul_zero, add_zero]

theorem delayedDiamondOp_apply_top (m : ℕ) (θ : ℝ) :
    delayedDiamondOp m θ (stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩) =
      (Real.cos θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * m + 1, by omega⟩ +
      (Real.sin θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * m + 2, by omega⟩ := by
  rw [delayedDiamondOp, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, delayedDiamondOp_sum_apply_of_ne]
  · have h1 : (⟨1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * m + 3, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl, add_zero, zero_add]
  · intro i; dsimp; omega
  · intro i; dsimp; omega

private theorem star_delayedDiamondOp_sum_apply_of_ne (m : ℕ) (x : Fin (2 * m + 4))
    (h1 : ∀ r : Fin m, x.val ≠ 2 * r.val + 1) (h2 : ∀ r : Fin m, x.val ≠ 2 * r.val + 2) :
    (∑ r : Fin m,
      (star (matUnit (2 * m + 4) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 3, by omega⟩ +
             matUnit (2 * m + 4) ⟨2 * r.val + 2, by omega⟩ ⟨2 * r.val + 4, by omega⟩))
        (stdBasis (2 * m + 4) x)) = 0 := by
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [star_add, star_matUnit, star_matUnit, FunLike.coe_add, Pi.add_apply,
    matUnit_basis, matUnit_basis]
  have hne1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 4)) ≠ x :=
    fun h ↦ h1 r (congrArg Fin.val h).symm
  have hne2 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 4)) ≠ x :=
    fun h ↦ h2 r (congrArg Fin.val h).symm
  rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]

theorem star_delayedDiamondOp_apply_zero (m : ℕ) (θ : ℝ) :
    star (delayedDiamondOp m θ) (stdBasis (2 * m + 4) ⟨0, by omega⟩) =
      stdBasis (2 * m + 4) ⟨1, by omega⟩ := by
  rw [delayedDiamondOp, star_add, star_add, star_add, star_sum, star_smul, star_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, star_delayedDiamondOp_sum_apply_of_ne]
  · have ha : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hb : (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_left rfl, ite_eq_right ha, ite_eq_right hb,
      add_zero, smul_zero, add_zero, smul_zero, add_zero]
  · intro i; dsimp; omega
  · intro i; dsimp; omega

theorem star_delayedDiamondOp_apply_railA (m : ℕ) (θ : ℝ) (r : Fin (m + 1)) :
    star (delayedDiamondOp m θ) (stdBasis (2 * m + 4) ⟨2 * r.val + 1, by omega⟩) =
      if _h : r.val < m then
        stdBasis (2 * m + 4) ⟨2 * r.val + 3, by omega⟩
      else
        (Real.cos θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩ := by
  rw [delayedDiamondOp, star_add, star_add, star_add, star_sum, star_smul, star_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis]
  have h0 : (⟨0, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hb : (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases hrm : r.val < m
  · rw [dite_eq_left hrm]
    have ha : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    let r' : Fin m := ⟨r.val, hrm⟩
    have hsum : (∑ i : Fin m,
        (star (matUnit (2 * m + 4) ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val + 3, by omega⟩ +
               matUnit (2 * m + 4) ⟨2 * i.val + 2, by omega⟩ ⟨2 * i.val + 4, by omega⟩))
          (stdBasis (2 * m + 4) ⟨2 * r.val + 1, by omega⟩)) =
        stdBasis (2 * m + 4) ⟨2 * r.val + 3, by omega⟩ := by
      rw [Finset.sum_eq_single r']
      · rw [star_add, star_matUnit, star_matUnit, FunLike.coe_add, Pi.add_apply,
          matUnit_basis, matUnit_basis]
        have h1 : (⟨2 * r'.val + 1, by omega⟩ : Fin (2 * m + 4)) = ⟨2 * r.val + 1, by omega⟩ := by
          ext; simp only [r']
        have h2 : (⟨2 * r'.val + 2, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp only [r'] at this; omega
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      · intro i _ hne
        rw [star_add, star_matUnit, star_matUnit, FunLike.coe_add, Pi.add_apply,
          matUnit_basis, matUnit_basis]
        have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
          intro h; apply hne; ext; have := congrArg Fin.val h; simp only [r'] at *; omega
        have h2 : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      · intro hmem; exact absurd (Finset.mem_univ r') hmem
    rw [hsum, ite_eq_right h0, ite_eq_right ha, ite_eq_right hb,
      zero_add, smul_zero, add_zero, smul_zero, add_zero]
  · rw [dite_eq_right hrm, star_delayedDiamondOp_sum_apply_of_ne]
    · have ha : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 4)) = ⟨2 * r.val + 1, by omega⟩ := by
        ext; dsimp; omega
      rw [ite_eq_right h0, ite_eq_left ha, ite_eq_right hb,
        add_zero, zero_add, smul_zero, add_zero]
    · intro i; dsimp; omega
    · intro i; dsimp; omega

theorem star_delayedDiamondOp_apply_railB (m : ℕ) (θ : ℝ) (r : Fin (m + 1)) :
    star (delayedDiamondOp m θ) (stdBasis (2 * m + 4) ⟨2 * r.val + 2, by omega⟩) =
      if _h : r.val < m then
        stdBasis (2 * m + 4) ⟨2 * r.val + 4, by omega⟩
      else
        (Real.sin θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩ := by
  rw [delayedDiamondOp, star_add, star_add, star_add, star_sum, star_smul, star_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis]
  have h0 : (⟨0, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have ha : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases hrm : r.val < m
  · rw [dite_eq_left hrm]
    have hb : (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    let r' : Fin m := ⟨r.val, hrm⟩
    have hsum : (∑ i : Fin m,
        (star (matUnit (2 * m + 4) ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val + 3, by omega⟩ +
               matUnit (2 * m + 4) ⟨2 * i.val + 2, by omega⟩ ⟨2 * i.val + 4, by omega⟩))
          (stdBasis (2 * m + 4) ⟨2 * r.val + 2, by omega⟩)) =
        stdBasis (2 * m + 4) ⟨2 * r.val + 4, by omega⟩ := by
      rw [Finset.sum_eq_single r']
      · rw [star_add, star_matUnit, star_matUnit, FunLike.coe_add, Pi.add_apply,
          matUnit_basis, matUnit_basis]
        have h1 : (⟨2 * r'.val + 1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp only [r'] at this; omega
        have h2 : (⟨2 * r'.val + 2, by omega⟩ : Fin (2 * m + 4)) = ⟨2 * r.val + 2, by omega⟩ := by
          ext; simp only [r']
        rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      · intro i _ hne
        rw [star_add, star_matUnit, star_matUnit, FunLike.coe_add, Pi.add_apply,
          matUnit_basis, matUnit_basis]
        have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
          intro h; apply hne; ext; have := congrArg Fin.val h; simp only [r'] at *; omega
        rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      · intro hmem; exact absurd (Finset.mem_univ r') hmem
    rw [hsum, ite_eq_right h0, ite_eq_right ha, ite_eq_right hb,
      zero_add, smul_zero, add_zero, smul_zero, add_zero]
  · rw [dite_eq_right hrm, star_delayedDiamondOp_sum_apply_of_ne]
    · have hb : (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 4)) = ⟨2 * r.val + 2, by omega⟩ := by
        ext; dsimp; omega
      rw [ite_eq_right h0, ite_eq_right ha, ite_eq_left hb,
        add_zero, smul_zero, add_zero, zero_add]
    · intro i; dsimp; omega
    · intro i; dsimp; omega

theorem star_delayedDiamondOp_apply_top (m : ℕ) (θ : ℝ) :
    star (delayedDiamondOp m θ) (stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩) = 0 := by
  rw [delayedDiamondOp, star_add, star_add, star_add, star_sum, star_smul, star_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, star_delayedDiamondOp_sum_apply_of_ne]
  · have h0 : (⟨0, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * m + 3, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have ha : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * m + 3, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hb : (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * m + 3, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right h0, ite_eq_right ha, ite_eq_right hb,
      add_zero, smul_zero, add_zero, smul_zero, add_zero]
  · intro i; dsimp; omega
  · intro i; dsimp; omega

theorem delayedDiamondOp_pow_succ_apply_zero (m : ℕ) (θ : ℝ) (k : ℕ) :
    (delayedDiamondOp m θ ^ (k + 1)) (stdBasis (2 * m + 4) ⟨0, by omega⟩) = 0 := by
  rw [pow_succ, finOpD_mul_apply, delayedDiamondOp_apply_zero, map_zero]

theorem delayedDiamondOp_pow_apply_railA (m : ℕ) (θ : ℝ) (k : ℕ) (r : Fin (m + 1)) :
    (delayedDiamondOp m θ ^ k) (stdBasis (2 * m + 4) ⟨2 * r.val + 1, by omega⟩) =
      if _h : k ≤ r.val then
        stdBasis (2 * m + 4) ⟨2 * (r.val - k) + 1, by omega⟩
      else if _h' : k = r.val + 1 then
        stdBasis (2 * m + 4) ⟨0, by omega⟩
      else 0 := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero, finOpD_one_apply, dite_eq_left (Nat.zero_le _)]
    rfl
  | succ k ih =>
    rw [pow_succ, finOpD_mul_apply, delayedDiamondOp_apply_railA]
    by_cases hr0 : r.val = 0
    · rw [dite_eq_left hr0]
      cases k with
      | zero =>
        rw [pow_zero, finOpD_one_apply, dite_eq_right (by omega), dite_eq_left (by omega)]
      | succ k' =>
        rw [delayedDiamondOp_pow_succ_apply_zero, dite_eq_right (by omega),
          dite_eq_right (by omega)]
    · rw [dite_eq_right hr0, ih ⟨r.val - 1, by omega⟩]
      simp only [Fin.val_mk]
      by_cases h1 : k + 1 ≤ r.val
      · rw [dite_eq_left (by omega), dite_eq_left h1]
        exact congrArg (stdBasis (2 * m + 4)) (by rw [Fin.mk.injEq]; omega)
      · rw [dite_eq_right (by omega), dite_eq_right h1]
        by_cases h2 : k + 1 = r.val + 1
        · rw [dite_eq_left (by omega), dite_eq_left h2]
        · rw [dite_eq_right (by omega), dite_eq_right h2]

theorem delayedDiamondOp_pow_apply_railB (m : ℕ) (θ : ℝ) (k : ℕ) (r : Fin (m + 1)) :
    (delayedDiamondOp m θ ^ k) (stdBasis (2 * m + 4) ⟨2 * r.val + 2, by omega⟩) =
      if _h : k ≤ r.val then
        stdBasis (2 * m + 4) ⟨2 * (r.val - k) + 2, by omega⟩
      else 0 := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero, finOpD_one_apply, dite_eq_left (Nat.zero_le _)]
    rfl
  | succ k ih =>
    rw [pow_succ, finOpD_mul_apply, delayedDiamondOp_apply_railB]
    by_cases hr0 : r.val = 0
    · rw [dite_eq_left hr0, map_zero, dite_eq_right (by omega)]
    · rw [dite_eq_right hr0, ih ⟨r.val - 1, by omega⟩]
      dsimp only
      by_cases h1 : k + 1 ≤ r.val
      · rw [dite_eq_left (by omega), dite_eq_left h1]
        exact congrArg (stdBasis (2 * m + 4)) (by rw [Fin.mk.injEq]; omega)
      · rw [dite_eq_right (by omega), dite_eq_right h1]

theorem delayedDiamondOp_pow_succ_apply_top (m : ℕ) (θ : ℝ) (k : ℕ) :
    (delayedDiamondOp m θ ^ (k + 1)) (stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩) =
      if _h : k ≤ m then
        (Real.cos θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * (m - k) + 1, by omega⟩ +
        (Real.sin θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * (m - k) + 2, by omega⟩
      else if _h' : k = m + 1 then
        (Real.cos θ : ℂ) • stdBasis (2 * m + 4) ⟨0, by omega⟩
      else 0 := by
  rw [pow_succ, finOpD_mul_apply, delayedDiamondOp_apply_top, map_add, map_smul, map_smul,
    delayedDiamondOp_pow_apply_railA m θ k ⟨m, by omega⟩,
    delayedDiamondOp_pow_apply_railB m θ k ⟨m, by omega⟩]
  by_cases hkm : k ≤ m
  · rw [dite_eq_left hkm, dite_eq_left hkm, dite_eq_left hkm]
  · rw [dite_eq_right hkm, dite_eq_right hkm, dite_eq_right hkm, smul_zero, add_zero]
    by_cases hkeq : k = m + 1
    · rw [dite_eq_left hkeq, dite_eq_left hkeq]
    · rw [dite_eq_right hkeq, dite_eq_right hkeq, smul_zero]

theorem delayedDiamondOp_pow_top_eq (m : ℕ) (θ : ℝ) :
    delayedDiamondOp m θ ^ (m + 2) =
      (Real.cos θ : ℂ) • matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ := by
  apply finOp_ext_basis
  refine fin_diamond_cases _ ?_ ?_ ?_ ?_
  · rw [delayedDiamondOp_pow_succ_apply_zero, FunLike.coe_smul, Pi.smul_apply, matUnit_basis]
    have hne : (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right hne, smul_zero]
  · intro r
    rw [delayedDiamondOp_pow_apply_railA, dite_eq_right (by omega), dite_eq_right (by omega),
      FunLike.coe_smul, Pi.smul_apply, matUnit_basis]
    have hne : (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right hne, smul_zero]
  · intro r
    rw [delayedDiamondOp_pow_apply_railB, dite_eq_right (by omega),
      FunLike.coe_smul, Pi.smul_apply, matUnit_basis]
    have hne : (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * r.val + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right hne, smul_zero]
  · rw [delayedDiamondOp_pow_succ_apply_top, dite_eq_right (by omega), dite_eq_left rfl,
      FunLike.coe_smul, Pi.smul_apply, matUnit_basis, ite_eq_left rfl]

theorem delayedDiamondOp_pow_nilpotent (m : ℕ) (θ : ℝ) :
    delayedDiamondOp m θ ^ (m + 3) = 0 := by
  apply finOp_ext_basis
  intro k
  rw [pow_succ', finOpD_mul_apply, delayedDiamondOp_pow_top_eq, FunLike.coe_smul, Pi.smul_apply,
    matUnit_basis, zero_apply]
  split_ifs
  · rw [map_smul, delayedDiamondOp_apply_zero, smul_zero]
  · rw [smul_zero, map_zero]

private theorem star_delayedDiamondOp_pow_apply_railA (m : ℕ) (θ : ℝ) (k : ℕ) (r : Fin (m + 1)) :
    (star (delayedDiamondOp m θ) ^ k) (stdBasis (2 * m + 4) ⟨2 * r.val + 1, by omega⟩) =
      if _h : r.val + k ≤ m then
        stdBasis (2 * m + 4) ⟨2 * (r.val + k) + 1, by omega⟩
      else if _h' : r.val + k = m + 1 then
        (Real.cos θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩
      else 0 := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero, finOpD_one_apply, dite_eq_left (by omega)]
    rfl
  | succ k ih =>
    rw [pow_succ, finOpD_mul_apply, star_delayedDiamondOp_apply_railA]
    by_cases hrm : r.val < m
    · rw [dite_eq_left hrm]
      have hidx : (⟨2 * r.val + 3, by omega⟩ : Fin (2 * m + 4)) =
          ⟨2 * (⟨r.val + 1, by omega⟩ : Fin (m + 1)).val + 1, by omega⟩ := by
        rw [Fin.mk.injEq]; dsimp only; omega
      rw [hidx, ih ⟨r.val + 1, by omega⟩]
      simp only [Fin.val_mk]
      by_cases h1 : r.val + (k + 1) ≤ m
      · rw [dite_eq_left (by omega), dite_eq_left h1]
        exact congrArg (stdBasis (2 * m + 4)) (by rw [Fin.mk.injEq]; omega)
      · rw [dite_eq_right (by omega), dite_eq_right h1]
        by_cases h2 : r.val + (k + 1) = m + 1
        · rw [dite_eq_left (by omega), dite_eq_left h2]
        · rw [dite_eq_right (by omega), dite_eq_right h2]
    · rw [dite_eq_right hrm, map_smul]
      cases k with
      | zero =>
        rw [pow_zero, finOpD_one_apply, dite_eq_right (by omega), dite_eq_left (by omega)]
      | succ k' =>
        rw [pow_succ, finOpD_mul_apply, star_delayedDiamondOp_apply_top, map_zero, smul_zero,
          dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem star_delayedDiamondOp_pow_apply_railB (m : ℕ) (θ : ℝ) (k : ℕ) (r : Fin (m + 1)) :
    (star (delayedDiamondOp m θ) ^ k) (stdBasis (2 * m + 4) ⟨2 * r.val + 2, by omega⟩) =
      if _h : r.val + k ≤ m then
        stdBasis (2 * m + 4) ⟨2 * (r.val + k) + 2, by omega⟩
      else if _h' : r.val + k = m + 1 then
        (Real.sin θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩
      else 0 := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero, finOpD_one_apply, dite_eq_left (by omega)]
    rfl
  | succ k ih =>
    rw [pow_succ, finOpD_mul_apply, star_delayedDiamondOp_apply_railB]
    by_cases hrm : r.val < m
    · rw [dite_eq_left hrm]
      have hidx : (⟨2 * r.val + 4, by omega⟩ : Fin (2 * m + 4)) =
          ⟨2 * (⟨r.val + 1, by omega⟩ : Fin (m + 1)).val + 2, by omega⟩ := by
        rw [Fin.mk.injEq]; dsimp only; omega
      rw [hidx, ih ⟨r.val + 1, by omega⟩]
      simp only [Fin.val_mk]
      by_cases h1 : r.val + (k + 1) ≤ m
      · rw [dite_eq_left (by omega), dite_eq_left h1]
        exact congrArg (stdBasis (2 * m + 4)) (by rw [Fin.mk.injEq]; omega)
      · rw [dite_eq_right (by omega), dite_eq_right h1]
        by_cases h2 : r.val + (k + 1) = m + 1
        · rw [dite_eq_left (by omega), dite_eq_left h2]
        · rw [dite_eq_right (by omega), dite_eq_right h2]
    · rw [dite_eq_right hrm, map_smul]
      cases k with
      | zero =>
        rw [pow_zero, finOpD_one_apply, dite_eq_right (by omega), dite_eq_left (by omega)]
      | succ k' =>
        rw [pow_succ, finOpD_mul_apply, star_delayedDiamondOp_apply_top, map_zero, smul_zero,
          dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem star_delayedDiamondOp_pow_succ_apply_zero (m : ℕ) (θ : ℝ) (k : ℕ) :
    (star (delayedDiamondOp m θ) ^ (k + 1)) (stdBasis (2 * m + 4) ⟨0, by omega⟩) =
      if _h : k ≤ m then
        stdBasis (2 * m + 4) ⟨2 * k + 1, by omega⟩
      else if _h' : k = m + 1 then
        (Real.cos θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩
      else 0 := by
  rw [pow_succ, finOpD_mul_apply, star_delayedDiamondOp_apply_zero]
  have hidx : (⟨1, by omega⟩ : Fin (2 * m + 4)) =
      ⟨2 * (⟨0, by omega⟩ : Fin (m + 1)).val + 1, by omega⟩ := rfl
  rw [hidx, star_delayedDiamondOp_pow_apply_railA m θ k ⟨0, by omega⟩]
  simp only [Fin.val_mk]
  by_cases hkm : k ≤ m
  · rw [dite_eq_left (by omega), dite_eq_left hkm]
    exact congrArg (stdBasis (2 * m + 4)) (by rw [Fin.mk.injEq]; omega)
  · rw [dite_eq_right (by omega), dite_eq_right hkm]
    by_cases hkeq : k = m + 1
    · rw [dite_eq_left (by omega), dite_eq_left hkeq]
    · rw [dite_eq_right (by omega), dite_eq_right hkeq]

/-- Every power `W ^ (k + 1)` with `k ≤ m` is an exact partial isometry (`‖W ^ (k + 1)‖ = 1`). -/
theorem delayedDiamondOp_pow_succ_partial_isometry (m : ℕ) (θ : ℝ) {k : ℕ} (hk : k ≤ m) :
    delayedDiamondOp m θ ^ (k + 1) * star (delayedDiamondOp m θ ^ (k + 1)) *
      delayedDiamondOp m θ ^ (k + 1) = delayedDiamondOp m θ ^ (k + 1) := by
  have htrig : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  apply finOp_ext_basis
  refine fin_diamond_cases _ ?_ ?_ ?_ ?_
  · rw [finOpD_mul_apply, finOpD_mul_apply, delayedDiamondOp_pow_succ_apply_zero,
      map_zero, map_zero]
  · intro r
    rw [finOpD_mul_apply, finOpD_mul_apply, star_pow, delayedDiamondOp_pow_apply_railA]
    by_cases h1 : k + 1 ≤ r.val
    · rw [dite_eq_left h1,
        star_delayedDiamondOp_pow_apply_railA m θ (k + 1) ⟨r.val - (k + 1), by omega⟩]
      simp only [Fin.val_mk]
      rw [dite_eq_left (by omega)]
      have heq : (⟨2 * (r.val - (k + 1) + (k + 1)) + 1, by omega⟩ : Fin (2 * m + 4)) =
          ⟨2 * r.val + 1, by omega⟩ := by rw [Fin.mk.injEq]; omega
      rw [heq, delayedDiamondOp_pow_apply_railA, dite_eq_left h1]
    · rw [dite_eq_right h1]
      by_cases h2 : k + 1 = r.val + 1
      · rw [dite_eq_left h2, star_delayedDiamondOp_pow_succ_apply_zero, dite_eq_left hk]
        have heq : (⟨2 * k + 1, by omega⟩ : Fin (2 * m + 4)) = ⟨2 * r.val + 1, by omega⟩ := by
          ext; dsimp; omega
        rw [heq, delayedDiamondOp_pow_apply_railA, dite_eq_right h1, dite_eq_left h2]
      · rw [dite_eq_right h2, map_zero, map_zero]
  · intro r
    rw [finOpD_mul_apply, finOpD_mul_apply, star_pow, delayedDiamondOp_pow_apply_railB]
    by_cases h1 : k + 1 ≤ r.val
    · rw [dite_eq_left h1,
        star_delayedDiamondOp_pow_apply_railB m θ (k + 1) ⟨r.val - (k + 1), by omega⟩]
      simp only [Fin.val_mk]
      rw [dite_eq_left (by omega)]
      have heq : (⟨2 * (r.val - (k + 1) + (k + 1)) + 2, by omega⟩ : Fin (2 * m + 4)) =
          ⟨2 * r.val + 2, by omega⟩ := by rw [Fin.mk.injEq]; omega
      rw [heq, delayedDiamondOp_pow_apply_railB, dite_eq_left h1]
    · rw [dite_eq_right h1, map_zero, map_zero]
  · rw [finOpD_mul_apply, finOpD_mul_apply, star_pow, delayedDiamondOp_pow_succ_apply_top,
      dite_eq_left hk, map_add, map_smul, map_smul,
      star_delayedDiamondOp_pow_apply_railA m θ (k + 1) ⟨m - k, by omega⟩,
      star_delayedDiamondOp_pow_apply_railB m θ (k + 1) ⟨m - k, by omega⟩]
    simp only [Fin.val_mk]
    rw [dite_eq_right (by omega), dite_eq_left (by omega),
      dite_eq_right (by omega), dite_eq_left (by omega),
      smul_smul, smul_smul, ← add_smul, htrig, one_smul,
      delayedDiamondOp_pow_succ_apply_top, dite_eq_left hk]

theorem norm_delayedDiamondOp_pow_succ (m : ℕ) (θ : ℝ) {k : ℕ} (hk : k ≤ m) :
    ‖delayedDiamondOp m θ ^ (k + 1)‖ = 1 := by
  refine norm_eq_one_of_partial_isometry (delayedDiamondOp_pow_succ_partial_isometry m θ hk) ?_
  intro h0
  have happ := congrArg
    (fun f : FinOp (2 * m + 4) ↦ f (stdBasis (2 * m + 4) ⟨2 * k + 1, by omega⟩)) h0
  rw [delayedDiamondOp_pow_apply_railA m θ (k + 1) ⟨k, by omega⟩] at happ
  dsimp only at happ
  rw [dite_eq_right (by omega), dite_eq_left rfl, zero_apply] at happ
  exact stdBasis_ne_zero (2 * m + 4) ⟨0, by omega⟩ happ

theorem norm_delayedDiamondOp_pow_top (m : ℕ) {θ : ℝ} (hc : 0 < Real.cos θ) :
    ‖delayedDiamondOp m θ ^ (m + 2)‖ = Real.cos θ := by
  have hpi : matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ *
      star (matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩) *
      matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ =
      matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ := by
    rw [star_matUnit, matUnit_mul, ite_eq_left rfl, matUnit_mul, ite_eq_left rfl]
  have hne : matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ ≠ 0 := by
    intro h0
    have happ := congrArg
      (fun f : FinOp (2 * m + 4) ↦ f (stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩)) h0
    rw [matUnit_basis, ite_eq_left rfl, zero_apply] at happ
    exact stdBasis_ne_zero (2 * m + 4) ⟨0, by omega⟩ happ
  have hnm : ‖matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩‖ = 1 :=
    norm_eq_one_of_partial_isometry hpi hne
  rw [delayedDiamondOp_pow_top_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le,
    hnm, mul_one]

/-- Symmetric involution unitary `U_m(θ)` reversing layers and reflecting each interior pair
by `O(θ) = [[cos θ, sin θ], [sin θ, -cos θ]]`. -/
noncomputable def delayedDiamondFlipUnitary (m : ℕ) (θ : ℝ) : FinOp (2 * m + 4) :=
  matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ +
  matUnit (2 * m + 4) ⟨2 * m + 3, by omega⟩ ⟨0, by omega⟩ +
  ∑ r : Fin (m + 1),
    ((Real.cos θ : ℂ) •
        matUnit (2 * m + 4) ⟨2 * (m - r.val) + 1, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
      (Real.sin θ : ℂ) •
        matUnit (2 * m + 4) ⟨2 * (m - r.val) + 2, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
      (Real.sin θ : ℂ) •
        matUnit (2 * m + 4) ⟨2 * (m - r.val) + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩ +
      (-(Real.cos θ : ℂ)) •
        matUnit (2 * m + 4) ⟨2 * (m - r.val) + 2, by omega⟩ ⟨2 * r.val + 2, by omega⟩)

private theorem delayedDiamondFlipUnitary_sum_apply_of_ne (m : ℕ) (θ : ℝ) (x : Fin (2 * m + 4))
    (hA : ∀ r : Fin (m + 1), x.val ≠ 2 * r.val + 1)
    (hB : ∀ r : Fin (m + 1), x.val ≠ 2 * r.val + 2) :
    (∑ r : Fin (m + 1),
      ((Real.cos θ : ℂ) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 1, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 2, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩ +
        (-(Real.cos θ : ℂ)) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 2, by omega⟩ ⟨2 * r.val + 2, by omega⟩)
        (stdBasis (2 * m + 4) x)) = 0 := by
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
  have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 4)) ≠ x :=
    fun h ↦ hA r (congrArg Fin.val h).symm
  have h2 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 4)) ≠ x :=
    fun h ↦ hB r (congrArg Fin.val h).symm
  rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
    smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]

theorem delayedDiamondFlipUnitary_apply_zero (m : ℕ) (θ : ℝ) :
    delayedDiamondFlipUnitary m θ (stdBasis (2 * m + 4) ⟨0, by omega⟩) =
      stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩ := by
  rw [delayedDiamondFlipUnitary, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    FunLike.coe_sum, Finset.sum_apply, matUnit_basis, matUnit_basis,
    delayedDiamondFlipUnitary_sum_apply_of_ne]
  · have ht : (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right ht, ite_eq_left rfl, zero_add, add_zero]
  · intro r; dsimp; omega
  · intro r; dsimp; omega

theorem delayedDiamondFlipUnitary_apply_top (m : ℕ) (θ : ℝ) :
    delayedDiamondFlipUnitary m θ (stdBasis (2 * m + 4) ⟨2 * m + 3, by omega⟩) =
      stdBasis (2 * m + 4) ⟨0, by omega⟩ := by
  rw [delayedDiamondFlipUnitary, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    FunLike.coe_sum, Finset.sum_apply, matUnit_basis, matUnit_basis,
    delayedDiamondFlipUnitary_sum_apply_of_ne]
  · have h0 : (⟨0, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * m + 3, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_left rfl, ite_eq_right h0, add_zero, add_zero]
  · intro r; dsimp; omega
  · intro r; dsimp; omega

theorem delayedDiamondFlipUnitary_apply_railA (m : ℕ) (θ : ℝ) (j : Fin (m + 1)) :
    delayedDiamondFlipUnitary m θ (stdBasis (2 * m + 4) ⟨2 * j.val + 1, by omega⟩) =
      (Real.cos θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * (m - j.val) + 1, by omega⟩ +
      (Real.sin θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * (m - j.val) + 2, by omega⟩ := by
  rw [delayedDiamondFlipUnitary, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    FunLike.coe_sum, Finset.sum_apply, matUnit_basis, matUnit_basis]
  have h0 : (⟨0, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have ht : (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hsum : (∑ r : Fin (m + 1),
      ((Real.cos θ : ℂ) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 1, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 2, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩ +
        (-(Real.cos θ : ℂ)) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 2, by omega⟩ ⟨2 * r.val + 2, by omega⟩)
        (stdBasis (2 * m + 4) ⟨2 * j.val + 1, by omega⟩)) =
      (Real.cos θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * (m - j.val) + 1, by omega⟩ +
      (Real.sin θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * (m - j.val) + 2, by omega⟩ := by
    rw [Finset.sum_eq_single j]
    · rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
        Pi.add_apply, Pi.add_apply, Pi.add_apply,
        FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
      have hne : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, ite_eq_right hne,
        smul_zero, smul_zero, add_zero, add_zero]
    · intro r _ hne
      rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
        Pi.add_apply, Pi.add_apply, Pi.add_apply,
        FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
      have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
        intro h; apply hne; ext; have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
        smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [ite_eq_right ht, ite_eq_right h0, add_zero, zero_add, hsum]

theorem delayedDiamondFlipUnitary_apply_railB (m : ℕ) (θ : ℝ) (j : Fin (m + 1)) :
    delayedDiamondFlipUnitary m θ (stdBasis (2 * m + 4) ⟨2 * j.val + 2, by omega⟩) =
      (Real.sin θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * (m - j.val) + 1, by omega⟩ +
      (-(Real.cos θ : ℂ)) • stdBasis (2 * m + 4) ⟨2 * (m - j.val) + 2, by omega⟩ := by
  rw [delayedDiamondFlipUnitary, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    FunLike.coe_sum, Finset.sum_apply, matUnit_basis, matUnit_basis]
  have h0 : (⟨0, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have ht : (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hsum : (∑ r : Fin (m + 1),
      ((Real.cos θ : ℂ) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 1, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 2, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩ +
        (-(Real.cos θ : ℂ)) •
          matUnit (2 * m + 4) ⟨2 * (m - r.val) + 2, by omega⟩ ⟨2 * r.val + 2, by omega⟩)
        (stdBasis (2 * m + 4) ⟨2 * j.val + 2, by omega⟩)) =
      (Real.sin θ : ℂ) • stdBasis (2 * m + 4) ⟨2 * (m - j.val) + 1, by omega⟩ +
      (-(Real.cos θ : ℂ)) • stdBasis (2 * m + 4) ⟨2 * (m - j.val) + 2, by omega⟩ := by
    rw [Finset.sum_eq_single j]
    · rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
        Pi.add_apply, Pi.add_apply, Pi.add_apply,
        FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
      have hne : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right hne, ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl,
        smul_zero, smul_zero, add_zero, zero_add]
    · intro r _ hne
      rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
        Pi.add_apply, Pi.add_apply, Pi.add_apply,
        FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
      have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 4)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
        intro h; apply hne; ext; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
        smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [ite_eq_right ht, ite_eq_right h0, add_zero, zero_add, hsum]

theorem star_delayedDiamondFlipUnitary (m : ℕ) (θ : ℝ) :
    star (delayedDiamondFlipUnitary m θ) = delayedDiamondFlipUnitary m θ := by
  rw [delayedDiamondFlipUnitary, star_add, star_add, star_sum, star_matUnit, star_matUnit]
  have htop : matUnit (2 * m + 4) ⟨2 * m + 3, by omega⟩ ⟨0, by omega⟩ +
        matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ =
      matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ +
        matUnit (2 * m + 4) ⟨2 * m + 3, by omega⟩ ⟨0, by omega⟩ := add_comm _ _
  rw [htop]
  congr 1
  let e : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := fun r ↦ ⟨m - r.val, by omega⟩
      invFun := fun r ↦ ⟨m - r.val, by omega⟩
      left_inv := fun r ↦ by ext; dsimp; omega
      right_inv := fun r ↦ by ext; dsimp; omega }
  refine Equiv.sum_comp e.symm _ |>.symm.trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsymm : (e.symm r).val = m - r.val := rfl
  rw [star_add, star_add, star_add, star_smul, star_smul, star_smul, star_smul,
    Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit, star_matUnit]
  have heq1 : (⟨2 * (m - (e.symm r).val) + 1, by omega⟩ : Fin (2 * m + 4)) =
      ⟨2 * r.val + 1, by omega⟩ := by ext; dsimp; omega
  have heq2 : (⟨2 * (m - (e.symm r).val) + 2, by omega⟩ : Fin (2 * m + 4)) =
      ⟨2 * r.val + 2, by omega⟩ := by ext; dsimp; omega
  have heq3 : (⟨2 * (e.symm r).val + 1, by omega⟩ : Fin (2 * m + 4)) =
      ⟨2 * (m - r.val) + 1, by omega⟩ := by ext; dsimp; omega
  have heq4 : (⟨2 * (e.symm r).val + 2, by omega⟩ : Fin (2 * m + 4)) =
      ⟨2 * (m - r.val) + 2, by omega⟩ := by ext; dsimp; omega
  simp only [heq1, heq2, heq3, heq4]
  abel

theorem delayedDiamondFlipUnitary_mul_self (m : ℕ) (θ : ℝ) :
    delayedDiamondFlipUnitary m θ * delayedDiamondFlipUnitary m θ = 1 := by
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
  refine fin_diamond_cases _ ?_ ?_ ?_ ?_
  · rw [finOpD_mul_apply, delayedDiamondFlipUnitary_apply_zero,
      delayedDiamondFlipUnitary_apply_top, finOpD_one_apply]
  · intro j
    rw [finOpD_mul_apply, delayedDiamondFlipUnitary_apply_railA, map_add, map_smul, map_smul,
      delayedDiamondFlipUnitary_apply_railA m θ ⟨m - j.val, by omega⟩,
      delayedDiamondFlipUnitary_apply_railB m θ ⟨m - j.val, by omega⟩,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, finOpD_one_apply]
    have heq1 : (⟨2 * (m - (m - j.val)) + 1, by omega⟩ : Fin (2 * m + 4)) =
        ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp; omega
    have heq2 : (⟨2 * (m - (m - j.val)) + 2, by omega⟩ : Fin (2 * m + 4)) =
        ⟨2 * j.val + 2, by omega⟩ := by ext; dsimp; omega
    simp only [heq1, heq2]
    calc
      ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis (2 * m + 4) ⟨2 * j.val + 1, by omega⟩ +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis (2 * m + 4) ⟨2 * j.val + 2, by omega⟩ +
        (((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis (2 * m + 4) ⟨2 * j.val + 1, by omega⟩ +
          ((Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) •
            stdBasis (2 * m + 4) ⟨2 * j.val + 2, by omega⟩)
        = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
            stdBasis (2 * m + 4) ⟨2 * j.val + 1, by omega⟩ +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) + (Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) •
            stdBasis (2 * m + 4) ⟨2 * j.val + 2, by omega⟩ := by rw [add_smul, add_smul]; abel
      _ = stdBasis (2 * m + 4) ⟨2 * j.val + 1, by omega⟩ := by
            rw [htrig, hcross, one_smul, zero_smul, add_zero]
  · intro j
    rw [finOpD_mul_apply, delayedDiamondFlipUnitary_apply_railB, map_add, map_smul, map_smul,
      delayedDiamondFlipUnitary_apply_railA m θ ⟨m - j.val, by omega⟩,
      delayedDiamondFlipUnitary_apply_railB m θ ⟨m - j.val, by omega⟩,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, finOpD_one_apply]
    have heq1 : (⟨2 * (m - (m - j.val)) + 1, by omega⟩ : Fin (2 * m + 4)) =
        ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp; omega
    have heq2 : (⟨2 * (m - (m - j.val)) + 2, by omega⟩ : Fin (2 * m + 4)) =
        ⟨2 * j.val + 2, by omega⟩ := by ext; dsimp; omega
    simp only [heq1, heq2]
    calc
      ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis (2 * m + 4) ⟨2 * j.val + 1, by omega⟩ +
          ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis (2 * m + 4) ⟨2 * j.val + 2, by omega⟩ +
        (((-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) •
            stdBasis (2 * m + 4) ⟨2 * j.val + 1, by omega⟩ +
          ((-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ))) •
            stdBasis (2 * m + 4) ⟨2 * j.val + 2, by omega⟩)
        = ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) + (-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) •
            stdBasis (2 * m + 4) ⟨2 * j.val + 1, by omega⟩ +
          ((Real.sin θ : ℂ) * (Real.sin θ : ℂ) + (-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ))) •
            stdBasis (2 * m + 4) ⟨2 * j.val + 2, by omega⟩ := by rw [add_smul, add_smul]; abel
      _ = stdBasis (2 * m + 4) ⟨2 * j.val + 2, by omega⟩ := by
            rw [hcross', htrig', zero_smul, one_smul, zero_add]
  · rw [finOpD_mul_apply, delayedDiamondFlipUnitary_apply_top,
      delayedDiamondFlipUnitary_apply_zero, finOpD_one_apply]

theorem delayedDiamondFlipUnitary_conj_op (m : ℕ) (θ : ℝ) :
    delayedDiamondFlipUnitary m θ * delayedDiamondOp m θ * delayedDiamondFlipUnitary m θ =
      star (delayedDiamondOp m θ) := by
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
  refine fin_diamond_cases _ ?_ ?_ ?_ ?_
  · rw [finOpD_mul_apply, finOpD_mul_apply, delayedDiamondFlipUnitary_apply_zero,
      delayedDiamondOp_apply_top, star_delayedDiamondOp_apply_zero,
      map_add, map_smul, map_smul,
      delayedDiamondFlipUnitary_apply_railA m θ ⟨m, by omega⟩,
      delayedDiamondFlipUnitary_apply_railB m θ ⟨m, by omega⟩,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have heq1 : (⟨2 * (m - m) + 1, by omega⟩ : Fin (2 * m + 4)) = ⟨1, by omega⟩ := by
      rw [Fin.mk.injEq]; omega
    have heq2 : (⟨2 * (m - m) + 2, by omega⟩ : Fin (2 * m + 4)) = ⟨2, by omega⟩ := by
      rw [Fin.mk.injEq]; omega
    simp only [heq1, heq2]
    calc
      ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis (2 * m + 4) ⟨1, by omega⟩ +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis (2 * m + 4) ⟨2, by omega⟩ +
        (((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis (2 * m + 4) ⟨1, by omega⟩ +
          ((Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) • stdBasis (2 * m + 4) ⟨2, by omega⟩)
        = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
            stdBasis (2 * m + 4) ⟨1, by omega⟩ +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) + (Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) •
            stdBasis (2 * m + 4) ⟨2, by omega⟩ := by rw [add_smul, add_smul]; abel
      _ = stdBasis (2 * m + 4) ⟨1, by omega⟩ := by
            rw [htrig, hcross, one_smul, zero_smul, add_zero]
  · intro j
    rw [finOpD_mul_apply, finOpD_mul_apply, delayedDiamondFlipUnitary_apply_railA,
      star_delayedDiamondOp_apply_railA, map_add, map_smul, map_smul,
      delayedDiamondOp_apply_railA m θ ⟨m - j.val, by omega⟩,
      delayedDiamondOp_apply_railB m θ ⟨m - j.val, by omega⟩]
    dsimp only
    by_cases hjm : j.val < m
    · rw [dite_eq_left hjm, dite_eq_right (by omega), dite_eq_right (by omega),
        map_add, map_smul, map_smul,
        delayedDiamondFlipUnitary_apply_railA m θ ⟨m - j.val - 1, by omega⟩,
        delayedDiamondFlipUnitary_apply_railB m θ ⟨m - j.val - 1, by omega⟩,
        smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have heq1 : (⟨2 * (m - (m - j.val - 1)) + 1, by omega⟩ : Fin (2 * m + 4)) =
          ⟨2 * j.val + 3, by omega⟩ := by ext; dsimp; omega
      have heq2 : (⟨2 * (m - (m - j.val - 1)) + 2, by omega⟩ : Fin (2 * m + 4)) =
          ⟨2 * j.val + 4, by omega⟩ := by ext; dsimp; omega
      simp only [heq1, heq2]
      calc
        ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis (2 * m + 4) ⟨2 * j.val + 3, by omega⟩ +
            ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) •
              stdBasis (2 * m + 4) ⟨2 * j.val + 4, by omega⟩ +
          (((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
              stdBasis (2 * m + 4) ⟨2 * j.val + 3, by omega⟩ +
            ((Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) •
              stdBasis (2 * m + 4) ⟨2 * j.val + 4, by omega⟩)
          = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
              stdBasis (2 * m + 4) ⟨2 * j.val + 3, by omega⟩ +
            ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) + (Real.sin θ : ℂ) * (-(Real.cos θ : ℂ))) •
              stdBasis (2 * m + 4) ⟨2 * j.val + 4, by omega⟩ := by rw [add_smul, add_smul]; abel
        _ = stdBasis (2 * m + 4) ⟨2 * j.val + 3, by omega⟩ := by
              rw [htrig, hcross, one_smul, zero_smul, add_zero]
    · rw [dite_eq_right hjm, dite_eq_left (by omega), dite_eq_left (by omega),
        smul_zero, add_zero, map_smul, delayedDiamondFlipUnitary_apply_zero]
  · intro j
    rw [finOpD_mul_apply, finOpD_mul_apply, delayedDiamondFlipUnitary_apply_railB,
      star_delayedDiamondOp_apply_railB, map_add, map_smul, map_smul,
      delayedDiamondOp_apply_railA m θ ⟨m - j.val, by omega⟩,
      delayedDiamondOp_apply_railB m θ ⟨m - j.val, by omega⟩]
    dsimp only
    by_cases hjm : j.val < m
    · rw [dite_eq_left hjm, dite_eq_right (by omega), dite_eq_right (by omega),
        map_add, map_smul, map_smul,
        delayedDiamondFlipUnitary_apply_railA m θ ⟨m - j.val - 1, by omega⟩,
        delayedDiamondFlipUnitary_apply_railB m θ ⟨m - j.val - 1, by omega⟩,
        smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have heq1 : (⟨2 * (m - (m - j.val - 1)) + 1, by omega⟩ : Fin (2 * m + 4)) =
          ⟨2 * j.val + 3, by omega⟩ := by ext; dsimp; omega
      have heq2 : (⟨2 * (m - (m - j.val - 1)) + 2, by omega⟩ : Fin (2 * m + 4)) =
          ⟨2 * j.val + 4, by omega⟩ := by ext; dsimp; omega
      simp only [heq1, heq2]
      calc
        ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis (2 * m + 4) ⟨2 * j.val + 3, by omega⟩ +
            ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
              stdBasis (2 * m + 4) ⟨2 * j.val + 4, by omega⟩ +
          (((-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) •
              stdBasis (2 * m + 4) ⟨2 * j.val + 3, by omega⟩ +
            ((-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ))) •
              stdBasis (2 * m + 4) ⟨2 * j.val + 4, by omega⟩)
          = ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) + (-(Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) •
              stdBasis (2 * m + 4) ⟨2 * j.val + 3, by omega⟩ +
            ((Real.sin θ : ℂ) * (Real.sin θ : ℂ) + (-(Real.cos θ : ℂ)) * (-(Real.cos θ : ℂ))) •
              stdBasis (2 * m + 4) ⟨2 * j.val + 4, by omega⟩ := by rw [add_smul, add_smul]; abel
        _ = stdBasis (2 * m + 4) ⟨2 * j.val + 4, by omega⟩ := by
              rw [hcross', htrig', zero_smul, one_smul, zero_add]
    · rw [dite_eq_right hjm, dite_eq_left (by omega), dite_eq_left (by omega),
        smul_zero, add_zero, map_smul, delayedDiamondFlipUnitary_apply_zero]
  · rw [finOpD_mul_apply, finOpD_mul_apply, delayedDiamondFlipUnitary_apply_top,
      delayedDiamondOp_apply_zero, map_zero, star_delayedDiamondOp_apply_top]

/-- Layer-parity sign-flip unitary `C_m : e_k ↦ (-1)^(delayedDiamondLayer m k) • e_k`. -/
noncomputable def delayedDiamondSignUnitary (m : ℕ) : FinOp (2 * m + 4) :=
  ∑ i : Fin (2 * m + 4), ((-1 : ℂ) ^ delayedDiamondLayer m i) • matUnit (2 * m + 4) i i

theorem delayedDiamondSignUnitary_basis (m : ℕ) (k : Fin (2 * m + 4)) :
    delayedDiamondSignUnitary m (stdBasis (2 * m + 4) k) =
      ((-1 : ℂ) ^ delayedDiamondLayer m k) • stdBasis (2 * m + 4) k := by
  rw [delayedDiamondSignUnitary, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · rw [FunLike.coe_smul, Pi.smul_apply, matUnit_basis, ite_eq_left rfl]
  · intro i _ hne
    rw [FunLike.coe_smul, Pi.smul_apply, matUnit_basis, ite_eq_right hne, smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

theorem delayedDiamondSignUnitary_mul_self (m : ℕ) :
    delayedDiamondSignUnitary m * delayedDiamondSignUnitary m = 1 := by
  apply finOp_ext_basis
  intro k
  rw [finOpD_mul_apply, delayedDiamondSignUnitary_basis, map_smul,
    delayedDiamondSignUnitary_basis, smul_smul, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul, finOpD_one_apply]

theorem star_delayedDiamondSignUnitary (m : ℕ) :
    star (delayedDiamondSignUnitary m) = delayedDiamondSignUnitary m := by
  rw [delayedDiamondSignUnitary, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_smul, star_pow, star_neg, star_one, star_matUnit]

theorem delayedDiamondSignUnitary_conj_op (m : ℕ) (θ : ℝ) :
    delayedDiamondSignUnitary m * delayedDiamondOp m θ * delayedDiamondSignUnitary m =
      -delayedDiamondOp m θ := by
  have hneg : ∀ n : ℕ, (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n = -1 := fun n ↦ by
    rw [← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
  apply finOp_ext_basis
  refine fin_diamond_cases _ ?_ ?_ ?_ ?_
  · rw [finOpD_mul_apply, finOpD_mul_apply, FunLike.coe_neg, Pi.neg_apply,
      delayedDiamondSignUnitary_basis, map_smul, delayedDiamondOp_apply_zero,
      smul_zero, map_zero, neg_zero]
  · intro r
    rw [finOpD_mul_apply, finOpD_mul_apply, FunLike.coe_neg, Pi.neg_apply,
      delayedDiamondSignUnitary_basis, map_smul, delayedDiamondOp_apply_railA]
    by_cases hr0 : r.val = 0
    · rw [dite_eq_left hr0, map_smul, delayedDiamondSignUnitary_basis]
      have hl1 : delayedDiamondLayer m ⟨2 * r.val + 1, by omega⟩ = 1 := by
        simp only [delayedDiamondLayer]; split_ifs <;> omega
      have hl0 : delayedDiamondLayer m ⟨0, by omega⟩ = 0 := by
        simp only [delayedDiamondLayer]; split_ifs <;> omega
      rw [hl1, hl0, pow_one, pow_zero, one_smul, neg_one_smul]
    · rw [dite_eq_right hr0, map_smul, delayedDiamondSignUnitary_basis, smul_smul]
      have hl1 : delayedDiamondLayer m ⟨2 * r.val + 1, by omega⟩ = r.val + 1 := by
        simp only [delayedDiamondLayer]; split_ifs <;> omega
      have hl2 : delayedDiamondLayer m ⟨2 * (r.val - 1) + 1, by omega⟩ = r.val := by
        simp only [delayedDiamondLayer]; split_ifs <;> omega
      rw [hl1, hl2, hneg r.val, neg_one_smul]
  · intro r
    rw [finOpD_mul_apply, finOpD_mul_apply, FunLike.coe_neg, Pi.neg_apply,
      delayedDiamondSignUnitary_basis, map_smul, delayedDiamondOp_apply_railB]
    by_cases hr0 : r.val = 0
    · rw [dite_eq_left hr0, smul_zero, map_zero, neg_zero]
    · rw [dite_eq_right hr0, map_smul, delayedDiamondSignUnitary_basis, smul_smul]
      have hl1 : delayedDiamondLayer m ⟨2 * r.val + 2, by omega⟩ = r.val + 1 := by
        simp only [delayedDiamondLayer]; split_ifs <;> omega
      have hl2 : delayedDiamondLayer m ⟨2 * (r.val - 1) + 2, by omega⟩ = r.val := by
        simp only [delayedDiamondLayer]; split_ifs <;> omega
      rw [hl1, hl2, hneg r.val, neg_one_smul]
  · rw [finOpD_mul_apply, finOpD_mul_apply, FunLike.coe_neg, Pi.neg_apply,
      delayedDiamondSignUnitary_basis, map_smul, delayedDiamondOp_apply_top,
      map_smul, map_add, map_smul, map_smul,
      delayedDiamondSignUnitary_basis, delayedDiamondSignUnitary_basis]
    have hlt : delayedDiamondLayer m ⟨2 * m + 3, by omega⟩ = m + 2 := by
      simp [delayedDiamondLayer]
    have hl1 : delayedDiamondLayer m ⟨2 * m + 1, by omega⟩ = m + 1 := by
      simp only [delayedDiamondLayer]; split_ifs <;> omega
    have hl2 : delayedDiamondLayer m ⟨2 * m + 2, by omega⟩ = m + 1 := by
      simp only [delayedDiamondLayer]; split_ifs <;> omega
    rw [hlt, hl1, hl2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have hcomm1 : (-1 : ℂ) ^ (m + 2) * ((Real.cos θ : ℂ) * (-1 : ℂ) ^ (m + 1)) =
        -(Real.cos θ : ℂ) := by
      rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ (m + 2)) (Real.cos θ : ℂ), mul_assoc,
        hneg (m + 1), mul_neg_one]
    have hcomm2 : (-1 : ℂ) ^ (m + 2) * ((Real.sin θ : ℂ) * (-1 : ℂ) ^ (m + 1)) =
        -(Real.sin θ : ℂ) := by
      rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ (m + 2)) (Real.sin θ : ℂ), mul_assoc,
        hneg (m + 1), mul_neg_one]
    rw [mul_assoc ((-1 : ℂ) ^ (m + 2)) (Real.cos θ : ℂ),
      mul_assoc ((-1 : ℂ) ^ (m + 2)) (Real.sin θ : ℂ),
      hcomm1, hcomm2, neg_smul, neg_smul, neg_add]

/-- Irreducibility: `delayedDiamondOp m θ` generates all of `FinOp (2 * m + 4)`. -/
theorem elemental_delayedDiamondOp_eq_top (m : ℕ) {θ : ℝ}
    (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    StarAlgebra.elemental ℂ (delayedDiamondOp m θ) = ⊤ := by
  let S := StarAlgebra.elemental ℂ (delayedDiamondOp m θ)
  have hW : delayedDiamondOp m θ ∈ S := StarAlgebra.elemental.self_mem ℂ (delayedDiamondOp m θ)
  have hWs : star (delayedDiamondOp m θ) ∈ S := star_mem hW
  have hcC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have h0t : matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ ∈ S := by
    have heq : matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ =
        (Real.cos θ : ℂ)⁻¹ • delayedDiamondOp m θ ^ (m + 2) := by
      rw [delayedDiamondOp_pow_top_eq, smul_smul, inv_mul_cancel₀ hcC, one_smul]
    rw [heq]
    exact S.smul_mem (pow_mem hW (m + 2)) _
  have htt : matUnit (2 * m + 4) ⟨2 * m + 3, by omega⟩ ⟨2 * m + 3, by omega⟩ ∈ S := by
    have heq : matUnit (2 * m + 4) ⟨2 * m + 3, by omega⟩ ⟨2 * m + 3, by omega⟩ =
        star (matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩) *
          matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ := by
      rw [star_matUnit, matUnit_mul, ite_eq_left rfl]
    rw [heq]
    exact mul_mem (star_mem h0t) h0t
  have hAt : ∀ r : Fin (m + 1),
      matUnit (2 * m + 4) ⟨2 * r.val + 1, by omega⟩ ⟨2 * m + 3, by omega⟩ ∈ S := by
    intro r
    have heq : matUnit (2 * m + 4) ⟨2 * r.val + 1, by omega⟩ ⟨2 * m + 3, by omega⟩ =
        (star (delayedDiamondOp m θ) ^ (r.val + 1)) *
          matUnit (2 * m + 4) ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ := by
      apply finOp_ext_basis; intro k
      rw [finOpD_mul_apply, matUnit_basis, matUnit_basis]
      split_ifs
      · rw [star_delayedDiamondOp_pow_succ_apply_zero, dite_eq_left (by omega)]
      · rw [map_zero]
    rw [heq]
    exact mul_mem (pow_mem hWs (r.val + 1)) h0t
  have hBm : matUnit (2 * m + 4) ⟨2 * m + 2, by omega⟩ ⟨2 * m + 3, by omega⟩ ∈ S := by
    have heq : matUnit (2 * m + 4) ⟨2 * m + 2, by omega⟩ ⟨2 * m + 3, by omega⟩ =
        (Real.sin θ : ℂ)⁻¹ •
          (delayedDiamondOp m θ *
            matUnit (2 * m + 4) ⟨2 * m + 3, by omega⟩ ⟨2 * m + 3, by omega⟩ -
           (Real.cos θ : ℂ) •
            matUnit (2 * m + 4) ⟨2 * m + 1, by omega⟩ ⟨2 * m + 3, by omega⟩) := by
      apply finOp_ext_basis; intro k
      rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply, finOpD_mul_apply,
        FunLike.coe_smul, Pi.smul_apply, matUnit_basis, matUnit_basis, matUnit_basis]
      split_ifs
      · rw [delayedDiamondOp_apply_top, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hsC, one_smul]
      · rw [map_zero, smul_zero, sub_zero, smul_zero]
    rw [heq]
    exact S.smul_mem (sub_mem (mul_mem hW htt) (S.smul_mem (hAt ⟨m, by omega⟩) _)) _
  have hBt : ∀ r : Fin (m + 1),
      matUnit (2 * m + 4) ⟨2 * r.val + 2, by omega⟩ ⟨2 * m + 3, by omega⟩ ∈ S := by
    intro r
    have heq : matUnit (2 * m + 4) ⟨2 * r.val + 2, by omega⟩ ⟨2 * m + 3, by omega⟩ =
        (delayedDiamondOp m θ ^ (m - r.val)) *
          matUnit (2 * m + 4) ⟨2 * m + 2, by omega⟩ ⟨2 * m + 3, by omega⟩ := by
      apply finOp_ext_basis; intro k
      rw [finOpD_mul_apply, matUnit_basis, matUnit_basis]
      split_ifs
      · rw [delayedDiamondOp_pow_apply_railB m θ (m - r.val) ⟨m, by omega⟩]
        dsimp only
        rw [dite_eq_left (by omega)]
        exact congrArg (stdBasis (2 * m + 4)) (by rw [Fin.mk.injEq]; omega)
      · rw [map_zero]
    rw [heq]
    exact mul_mem (pow_mem hW (m - r.val)) hBm
  have hcol : ∀ i : Fin (2 * m + 4),
      matUnit (2 * m + 4) i ⟨2 * m + 3, by omega⟩ ∈ S :=
    fin_diamond_cases _ h0t hAt hBt htt
  apply top_unique
  intro T _
  rw [finOp_eq_sum_matUnit T]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ S.smul_mem ?_ _
  have heq : matUnit (2 * m + 4) i j =
      matUnit (2 * m + 4) i ⟨2 * m + 3, by omega⟩ *
      star (matUnit (2 * m + 4) j ⟨2 * m + 3, by omega⟩) := by
    rw [star_matUnit, matUnit_mul, ite_eq_left rfl]
  rw [heq]
  exact mul_mem (hcol i) (star_mem (hcol j))

/-- Infinite family of delayed-mixing symmetric diamond bounded systems on `FinOp (2 * m + 4)`
with causal depth `m + 3` and mixing delayed until step `m + 2`. -/
noncomputable def delayedDiamondModel (m : ℕ) (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    BoundedSystem.{0} where
  Alg := FinOp (2 * m + 4)
  cstar := instCStarAlgebraFinOp (2 * m + 4)
  partialOrder := CStarAlgebra.spectralOrder (FinOp (2 * m + 4))
  starOrdered := CStarAlgebra.spectralOrderedRing (FinOp (2 * m + 4))
  nontrivial := finOp_nontrivial (2 * m + 4)
  fwd := delayedDiamondOp m θ
  flipAut := conjStarAlgEquiv (delayedDiamondFlipUnitary m θ)
    (delayedDiamondFlipUnitary_mul_self m θ) (star_delayedDiamondFlipUnitary m θ)
  flipAut_involutive x := by
    change delayedDiamondFlipUnitary m θ *
        (delayedDiamondFlipUnitary m θ * x * delayedDiamondFlipUnitary m θ) *
        delayedDiamondFlipUnitary m θ = x
    have hmul := delayedDiamondFlipUnitary_mul_self m θ
    calc
      delayedDiamondFlipUnitary m θ *
          (delayedDiamondFlipUnitary m θ * x * delayedDiamondFlipUnitary m θ) *
          delayedDiamondFlipUnitary m θ
        = (delayedDiamondFlipUnitary m θ * delayedDiamondFlipUnitary m θ) * x *
            (delayedDiamondFlipUnitary m θ * delayedDiamondFlipUnitary m θ) := by
            simp only [mul_assoc]
      _ = x := by rw [hmul, one_mul, mul_one]
  flipAut_fwd := delayedDiamondFlipUnitary_conj_op m θ
  signAut := conjStarAlgEquiv (delayedDiamondSignUnitary m)
    (delayedDiamondSignUnitary_mul_self m) (star_delayedDiamondSignUnitary m)
  signAut_involutive x := by
    change delayedDiamondSignUnitary m *
        (delayedDiamondSignUnitary m * x * delayedDiamondSignUnitary m) *
        delayedDiamondSignUnitary m = x
    have hmul := delayedDiamondSignUnitary_mul_self m
    calc
      delayedDiamondSignUnitary m *
          (delayedDiamondSignUnitary m * x * delayedDiamondSignUnitary m) *
          delayedDiamondSignUnitary m
        = (delayedDiamondSignUnitary m * delayedDiamondSignUnitary m) * x *
            (delayedDiamondSignUnitary m * delayedDiamondSignUnitary m) := by
            simp only [mul_assoc]
      _ = x := by rw [hmul, one_mul, mul_one]
  signAut_fwd := delayedDiamondSignUnitary_conj_op m θ
  uniform_scale := by
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
    have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    refine ⟨Real.cos θ, hc, fun k hk ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hkm : k' ≤ m
      · rw [norm_delayedDiamondOp_pow_succ m θ hkm]
        exact pow_le_one₀ hc.le hc1
      · by_cases hkeq : k' = m + 1
        · subst hkeq
          rw [norm_delayedDiamondOp_pow_top m hc]
          calc
            Real.cos θ ^ (m + 2) = Real.cos θ * Real.cos θ ^ (m + 1) := by rw [pow_succ']
            _ ≤ Real.cos θ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le hc1) hc.le
            _ = Real.cos θ := mul_one _
        · exfalso
          apply hk
          have hge : m + 3 ≤ k' + 1 := by omega
          rw [← Nat.add_sub_of_le hge, pow_add, delayedDiamondOp_pow_nilpotent, zero_mul]
  power_scaled_partial_isometry k := by
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hkm : k' ≤ m
      · rw [norm_delayedDiamondOp_pow_succ m θ hkm, one_pow, Complex.ofReal_one, one_smul]
        exact delayedDiamondOp_pow_succ_partial_isometry m θ hkm
      · by_cases hkeq : k' = m + 1
        · subst hkeq
          rw [norm_delayedDiamondOp_pow_top m hc, delayedDiamondOp_pow_top_eq,
            star_smul, Complex.star_def, Complex.conj_ofReal, star_matUnit,
            smul_mul_smul_comm, smul_mul_smul_comm,
            matUnit_mul, ite_eq_left rfl, matUnit_mul, ite_eq_left rfl,
            ← Complex.ofReal_mul, ← sq, smul_smul]
        · have hge : m + 3 ≤ k' + 1 := by omega
          have h0 : delayedDiamondOp m θ ^ (k' + 1) = 0 := by
            rw [← Nat.add_sub_of_le hge, pow_add, delayedDiamondOp_pow_nilpotent, zero_mul]
          rw [h0, star_zero, mul_zero, smul_zero]
  trivial_center := finOp_trivial_center
  generated := by
    have hc : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩).ne'
    have hs : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])).ne'
    exact elemental_delayedDiamondOp_eq_top m hc hs
  acyclic z := by
    let inv : FinOp (2 * m + 4) := ∑ k ∈ Finset.range (m + 3), (z • delayedDiamondOp m θ) ^ k
    have hnil : (z • delayedDiamondOp m θ) ^ (m + 3) = 0 := by
      rw [smul_pow, delayedDiamondOp_pow_nilpotent, smul_zero]
    have hright : (1 - z • delayedDiamondOp m θ) * inv = 1 := by
      have h := mul_neg_geom_sum (z • delayedDiamondOp m θ) (m + 3)
      rw [hnil, sub_zero] at h
      exact h
    have hleft : inv * (1 - z • delayedDiamondOp m θ) = 1 := by
      have h := geom_sum_mul_neg (z • delayedDiamondOp m θ) (m + 3)
      rw [hnil, sub_zero] at h
      exact h
    exact ⟨⟨1 - z • delayedDiamondOp m θ, inv, hright, hleft⟩, rfl⟩

theorem delayedDiamondModel_causalDepth (m : ℕ) (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (delayedDiamondModel m θ hθ).causalDepth = m + 3 := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
  apply le_antisymm
  · exact @Nat.find_min' (fun d ↦ (delayedDiamondModel m θ hθ).fwd ^ d = 0) (Classical.decPred _)
      (delayedDiamondModel m θ hθ).isNilpotent_fwd (m + 3) (delayedDiamondOp_pow_nilpotent m θ)
  · by_contra hlt
    have hle : (delayedDiamondModel m θ hθ).causalDepth ≤ m + 2 := by omega
    have h0 : delayedDiamondOp m θ ^ (m + 2) = 0 :=
      (delayedDiamondModel m θ hθ).fwd_pow_eq_zero_of_causalDepth_le hle
    have hn := norm_delayedDiamondOp_pow_top m hc
    rw [h0, norm_zero] at hn
    linarith

/-- For every `1 ≤ k ≤ m + 1`, `delayedDiamondModel m θ hθ` has unit survival ratio and zero
branching rate. -/
theorem delayedDiamondModel_branchingRate_eq_zero (m : ℕ) (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) {k : ℕ} (hk : k ≤ m) :
    (delayedDiamondModel m θ hθ).branchingRate (k + 1) = 0 := by
  unfold branchingRate survivalRatio
  have h1 : ‖(delayedDiamondModel m θ hθ).fwd‖ = 1 :=
    (by simpa [pow_one] using norm_delayedDiamondOp_pow_succ m θ (Nat.zero_le m) :
      ‖delayedDiamondOp m θ‖ = 1)
  have hk' : ‖(delayedDiamondModel m θ hθ).fwd ^ (k + 1)‖ = 1 :=
    (norm_delayedDiamondOp_pow_succ m θ hk : ‖delayedDiamondOp m θ ^ (k + 1)‖ = 1)
  rw [h1, hk', one_pow, one_pow, div_one, Real.log_one, neg_zero]

/-- At step `m + 2`, the survival ratio drops strictly to `Real.cos θ ^ 2 < 1`. -/
theorem delayedDiamondModel_survivalRatio_top (m : ℕ) (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (delayedDiamondModel m θ hθ).survivalRatio (m + 2) = Real.cos θ ^ 2 := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
  unfold survivalRatio
  have h1 : ‖(delayedDiamondModel m θ hθ).fwd‖ = 1 :=
    (by simpa [pow_one] using norm_delayedDiamondOp_pow_succ m θ (Nat.zero_le m) :
      ‖delayedDiamondOp m θ‖ = 1)
  have ht : ‖(delayedDiamondModel m θ hθ).fwd ^ (m + 2)‖ = Real.cos θ :=
    (norm_delayedDiamondOp_pow_top m hc : ‖delayedDiamondOp m θ ^ (m + 2)‖ = Real.cos θ)
  rw [h1, ht, one_pow, div_one]

/-- Delayed higher-order quantum mixing at tunable order `m + 2`: for every `m ≥ 1`,
`sourceProj 1` and `targetProj (m + 1)` fail to commute (via strict superadditivity of
`branchingRate` and `not_commute_proj_of_branchingRate_lt`). -/
theorem delayedDiamondModel_not_commute_proj (m : ℕ) (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    ¬ Commute ((delayedDiamondModel m θ hθ).sourceProj 1)
      ((delayedDiamondModel m θ hθ).targetProj (m + 1)) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  have hc1 : Real.cos θ < 1 := by
    have hsq := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hlt_d : 1 + (m + 1) < (delayedDiamondModel m θ hθ).causalDepth := by
    rw [delayedDiamondModel_causalDepth]; omega
  refine (delayedDiamondModel m θ hθ).not_commute_proj_of_branchingRate_lt hlt_d ?_
  have h1 : (delayedDiamondModel m θ hθ).branchingRate 1 = 0 :=
    delayedDiamondModel_branchingRate_eq_zero m θ hθ (Nat.zero_le m)
  have hm1 : (delayedDiamondModel m θ hθ).branchingRate (m + 1) = 0 :=
    delayedDiamondModel_branchingRate_eq_zero m θ hθ le_rfl
  rw [h1, hm1, add_zero, show 1 + (m + 1) = m + 2 by omega, branchingRate,
    delayedDiamondModel_survivalRatio_top m θ hθ]
  have hsq1 : Real.cos θ ^ 2 < 1 := by nlinarith
  have hlog : Real.log (Real.cos θ ^ 2) < 0 := Real.log_neg (sq_pos_of_pos hc) hsq1
  linarith

/-- Canonical faithful tracial state on `delayedDiamondModel m θ hθ`. -/
noncomputable def delayedDiamondModelTracialState (m : ℕ) (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (delayedDiamondModel m θ hθ).FaithfulTracialState where
  toPosMap := finOpTracePosMap (2 * m + 4)
  map_one := finOpTracePosMap_one (2 * m + 4)
  tracial := finOpTracePosMap_tracial (2 * m + 4)
  faithful := finOpTracePosMap_faithful (2 * m + 4)
  flipAut_inv := fun T ↦ finOpTracePosMap_aut_inv (delayedDiamondModel m θ hθ).flipAut T
  signAut_inv := fun T ↦ finOpTracePosMap_aut_inv (delayedDiamondModel m θ hθ).signAut T

end BoundedSystem
