module

public import BoundedSystem.FiniteOperators
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
This module constructs an infinite two-parameter family of high-dimensional irreducible Level-2
quantum-mixing bounded systems `branchingMixingModel m hm θ hθ : BoundedSystem.{0}` on
`FinOp (2 * m + 2)` for every `m ≥ 1` (dimension `N = 2m + 2 = 4, 6, 8, 10, ...`, causal depth
`d = m + 2 = 3, 4, 5, 6, ...`) and mixing angle `θ ∈ (0, π / 2)`:

- Layer `0` has a single sink `e₀`; each interior layer `r + 1` (`0 ≤ r < m`) has a 2D branching
  pair `(e_{2r+1}, e_{2r+2})`; layer `m + 1` has a single source `e_{2m+1}`.
- `branchingOp m hm θ` is a partial isometry (`‖W‖ = 1`) whose `k`-th power (`1 ≤ k ≤ m + 1`) is a
  scaled partial isometry of uniform norm `(sin θ) ^ (k - 1)`, with `W ^ (m + 2) = 0`.
- Exact causal depth `(branchingMixingModel m hm θ hθ).causalDepth = m + 2`.
- Non-commutativity `¬ Commute (sourceProj 1) (targetProj 1)` for every
  `m ≥ 1` and `θ ∈ (0, π / 2)`, giving irreducible Level-2 witnesses at `N = 6, 8, 10, ...`.
-/

@[expose] public section

open scoped ComplexOrder

namespace BoundedSystem

/-- Layer index `0, 1, ..., m + 1` of basis vector `k : Fin (2 * m + 2)`. -/
def branchingLayer (m : ℕ) (k : Fin (2 * m + 2)) : ℕ :=
  if k.val = 2 * m + 1 then m + 1 else (k.val + 1) / 2

private theorem finOp_mul_apply {n : ℕ} (A B : FinOp n) (v : EuclideanSpace ℂ (Fin n)) :
    (A * B) v = A (B v) := rfl

private theorem finOp_one_apply {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    (1 : FinOp n) v = v := rfl

/-- Branching mixing generator `W_m(θ)` on `FinOp (2 * m + 2)` for `m ≥ 1`. -/
noncomputable def branchingOp (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) : FinOp (2 * m + 2) :=
  matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨2, by omega⟩ +
  (∑ r : Fin m, if h : r.val + 1 < m then
    (Real.cos θ : ℂ) •
      matUnit (2 * m + 2) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 4, by omega⟩ +
    (Real.sin θ : ℂ) •
      matUnit (2 * m + 2) ⟨2 * r.val + 2, by omega⟩ ⟨2 * r.val + 4, by omega⟩
   else 0) +
  (Real.cos θ : ℂ) •
    matUnit (2 * m + 2) ⟨2 * (m - 1) + 1, by omega⟩ ⟨2 * m + 1, by omega⟩ +
  (Real.sin θ : ℂ) •
    matUnit (2 * m + 2) ⟨2 * (m - 1) + 2, by omega⟩ ⟨2 * m + 1, by omega⟩

private theorem branchingOp_sum_apply_of_ne (m : ℕ) (θ : ℝ) (x : Fin (2 * m + 2))
    (hx : ∀ r : Fin m, r.val + 1 < m → x.val ≠ 2 * r.val + 4) :
    (∑ r : Fin m, (if h : r.val + 1 < m then
      (Real.cos θ : ℂ) •
        matUnit (2 * m + 2) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 4, by omega⟩ +
      (Real.sin θ : ℂ) •
        matUnit (2 * m + 2) ⟨2 * r.val + 2, by omega⟩ ⟨2 * r.val + 4, by omega⟩
      else (0 : FinOp (2 * m + 2))) (stdBasis (2 * m + 2) x)) = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  split_ifs with hr
  · rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_smul, Pi.smul_apply, matUnit_basis, matUnit_basis]
    have hne : (⟨2 * r.val + 4, by omega⟩ : Fin (2 * m + 2)) ≠ x := by
      intro h; exact hx r hr (congrArg Fin.val h).symm
    rw [ite_eq_right hne, ite_eq_right hne, smul_zero, smul_zero, add_zero]
  · rfl

theorem branchingOp_apply_zero (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    branchingOp m hm θ (stdBasis (2 * m + 2) ⟨0, by omega⟩) = 0 := by
  rw [branchingOp, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, branchingOp_sum_apply_of_ne]
  · have h2 : (⟨2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have htop : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right h2, ite_eq_right htop, ite_eq_right htop,
      add_zero, smul_zero, add_zero, smul_zero, add_zero]
  · intro r _; dsimp; omega

theorem branchingOp_apply_side (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (j : Fin m) :
    branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩) = 0 := by
  rw [branchingOp, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, branchingOp_sum_apply_of_ne]
  · have h2 : (⟨2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have htop : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right h2, ite_eq_right htop, ite_eq_right htop,
      add_zero, smul_zero, add_zero, smul_zero, add_zero]
  · intro r _; dsimp; omega

theorem branchingOp_apply_main_zero (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2, by omega⟩) =
      stdBasis (2 * m + 2) ⟨0, by omega⟩ := by
  rw [branchingOp, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, branchingOp_sum_apply_of_ne]
  · have htop : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_left rfl, ite_eq_right htop, ite_eq_right htop,
      add_zero, smul_zero, add_zero, smul_zero, add_zero]
  · intro r _; dsimp; omega

theorem branchingOp_apply_main_succ (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (r : Fin m)
    (hr : r.val + 1 < m) :
    branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * r.val + 4, by omega⟩) =
      (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * r.val + 1, by omega⟩ +
      (Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * r.val + 2, by omega⟩ := by
  rw [branchingOp, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis]
  have hsum : (∑ i : Fin m, (if h : i.val + 1 < m then
      (Real.cos θ : ℂ) •
        matUnit (2 * m + 2) ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val + 4, by omega⟩ +
      (Real.sin θ : ℂ) •
        matUnit (2 * m + 2) ⟨2 * i.val + 2, by omega⟩ ⟨2 * i.val + 4, by omega⟩
      else (0 : FinOp (2 * m + 2))) (stdBasis (2 * m + 2) ⟨2 * r.val + 4, by omega⟩)) =
      (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * r.val + 1, by omega⟩ +
      (Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * r.val + 2, by omega⟩ := by
    rw [Finset.sum_eq_single r]
    · rw [dite_eq_left hr, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        FunLike.coe_smul, Pi.smul_apply, matUnit_basis, matUnit_basis,
        ite_eq_left rfl, ite_eq_left rfl]
    · intro i _ hne
      split_ifs with hi
      · rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          FunLike.coe_smul, Pi.smul_apply, matUnit_basis, matUnit_basis]
        have hne' : (⟨2 * i.val + 4, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * r.val + 4, by omega⟩ := by
          intro h; apply hne; ext; have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne', ite_eq_right hne', smul_zero, smul_zero, add_zero]
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  have h2 : (⟨2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * r.val + 4, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have htop : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * r.val + 4, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [hsum, ite_eq_right h2, ite_eq_right htop, ite_eq_right htop,
    zero_add, smul_zero, add_zero, smul_zero, add_zero]

theorem branchingOp_apply_top (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩) =
      (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * (m - 1) + 1, by omega⟩ +
      (Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * (m - 1) + 2, by omega⟩ := by
  rw [branchingOp, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, branchingOp_sum_apply_of_ne]
  · have h2 : (⟨2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * m + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right h2, ite_eq_left rfl, ite_eq_left rfl, add_zero, zero_add]
  · intro r _; dsimp; omega

/-- Mixed unit vector `v_r(θ) = cos θ • e_{2r+1} + sin θ • e_{2r+2}` in interior layer `r + 1`. -/
noncomputable def mixVec (m : ℕ) (θ : ℝ) (r : Fin m) : EuclideanSpace ℂ (Fin (2 * m + 2)) :=
  (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * r.val + 1, by omega⟩ +
  (Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * r.val + 2, by omega⟩

theorem branchingOp_apply_mixVec (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (r : Fin m) :
    branchingOp m hm θ (mixVec m θ r) =
      if _h : r.val = 0 then
        (Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨0, by omega⟩
      else
        (Real.sin θ : ℂ) • mixVec m θ ⟨r.val - 1, by omega⟩ := by
  rw [mixVec, map_add, map_smul, map_smul, branchingOp_apply_side m hm θ r, smul_zero, zero_add]
  by_cases hr0 : r.val = 0
  · rw [dite_eq_left hr0]
    have heq : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2, by omega⟩ := by
      ext; dsimp; omega
    rw [heq, branchingOp_apply_main_zero]
  · rw [dite_eq_right hr0]
    let r' : Fin m := ⟨r.val - 1, by omega⟩
    have hr' : r'.val + 1 < m := by simp only [r']; omega
    have heq : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2 * r'.val + 4, by omega⟩ := by
      ext; simp only [r']; omega
    rw [heq, branchingOp_apply_main_succ m hm θ r' hr']
    rfl

private theorem star_branchingOp_sum_apply_of_ne (m : ℕ) (θ : ℝ) (x : Fin (2 * m + 2))
    (hodd : ∀ r : Fin m, r.val + 1 < m → x.val ≠ 2 * r.val + 1)
    (heven : ∀ r : Fin m, r.val + 1 < m → x.val ≠ 2 * r.val + 2) :
    (∑ r : Fin m, star (if h : r.val + 1 < m then
      (Real.cos θ : ℂ) •
        matUnit (2 * m + 2) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 4, by omega⟩ +
      (Real.sin θ : ℂ) •
        matUnit (2 * m + 2) ⟨2 * r.val + 2, by omega⟩ ⟨2 * r.val + 4, by omega⟩
      else (0 : FinOp (2 * m + 2))) (stdBasis (2 * m + 2) x)) = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  split_ifs with hr
  · rw [star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, star_matUnit, star_matUnit,
      FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_smul, Pi.smul_apply, matUnit_basis, matUnit_basis]
    have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 2)) ≠ x := by
      intro h; exact hodd r hr (congrArg Fin.val h).symm
    have h2 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2)) ≠ x := by
      intro h; exact heven r hr (congrArg Fin.val h).symm
    rw [ite_eq_right h1, ite_eq_right h2, smul_zero, smul_zero, add_zero]
  · rw [star_zero, zero_apply]

theorem star_branchingOp_apply_zero (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    star (branchingOp m hm θ) (stdBasis (2 * m + 2) ⟨0, by omega⟩) =
      stdBasis (2 * m + 2) ⟨2, by omega⟩ := by
  rw [branchingOp, star_add, star_add, star_add, star_sum, star_smul, star_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, star_branchingOp_sum_apply_of_ne]
  · have ha : (⟨2 * (m - 1) + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hb : (⟨2 * (m - 1) + 2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_left rfl, ite_eq_right ha, ite_eq_right hb,
      add_zero, smul_zero, add_zero, smul_zero, add_zero]
  · intro r _; dsimp; omega
  · intro r _; dsimp; omega

theorem star_branchingOp_apply_side (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (j : Fin m) :
    star (branchingOp m hm θ) (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩) =
      if h : j.val + 1 < m then
        (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * j.val + 4, by omega⟩
      else
        (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩ := by
  rw [branchingOp, star_add, star_add, star_add, star_sum, star_smul, star_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis]
  have h0 : (⟨0, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hb : (⟨2 * (m - 1) + 2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases hj : j.val + 1 < m
  · rw [dite_eq_left hj]
    have ha : (⟨2 * (m - 1) + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsum : (∑ r : Fin m, star (if h : r.val + 1 < m then
        (Real.cos θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 4, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * r.val + 2, by omega⟩ ⟨2 * r.val + 4, by omega⟩
        else (0 : FinOp (2 * m + 2)))
        (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩)) =
        (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * j.val + 4, by omega⟩ := by
      rw [Finset.sum_eq_single j]
      · rw [dite_eq_left hj, star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_ofReal, star_matUnit, star_matUnit,
          FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          FunLike.coe_smul, Pi.smul_apply, matUnit_basis, matUnit_basis]
        have hne : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_left rfl, ite_eq_right hne, smul_zero, add_zero]
      · intro r _ hne
        split_ifs with hr
        · rw [star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
            Complex.conj_ofReal, star_matUnit, star_matUnit,
            FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
            FunLike.coe_smul, Pi.smul_apply, matUnit_basis, matUnit_basis]
          have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
            intro h; apply hne; ext; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [ite_eq_right h1, ite_eq_right h2, smul_zero, smul_zero, add_zero]
        · rw [star_zero, zero_apply]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [ite_eq_right h0, hsum, zero_add, ite_eq_right ha, ite_eq_right hb,
      smul_zero, add_zero, smul_zero, add_zero]
  · rw [dite_eq_right hj]
    have ha : (⟨2 * (m - 1) + 1, by omega⟩ : Fin (2 * m + 2)) = ⟨2 * j.val + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [star_branchingOp_sum_apply_of_ne]
    · rw [ite_eq_right h0, zero_add, ite_eq_left ha, ite_eq_right hb,
        smul_zero, add_zero, zero_add]
    · intro r hr; dsimp; omega
    · intro r _; dsimp; omega

theorem star_branchingOp_apply_main (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (j : Fin m) :
    star (branchingOp m hm θ) (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩) =
      if h : j.val + 1 < m then
        (Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * j.val + 4, by omega⟩
      else
        (Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩ := by
  rw [branchingOp, star_add, star_add, star_add, star_sum, star_smul, star_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis]
  have h0 : (⟨0, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have ha : (⟨2 * (m - 1) + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases hj : j.val + 1 < m
  · rw [dite_eq_left hj]
    have hb : (⟨2 * (m - 1) + 2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsum : (∑ r : Fin m, star (if h : r.val + 1 < m then
        (Real.cos θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 4, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * r.val + 2, by omega⟩ ⟨2 * r.val + 4, by omega⟩
        else (0 : FinOp (2 * m + 2)))
        (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩)) =
        (Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * j.val + 4, by omega⟩ := by
      rw [Finset.sum_eq_single j]
      · rw [dite_eq_left hj, star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_ofReal, star_matUnit, star_matUnit,
          FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          FunLike.coe_smul, Pi.smul_apply, matUnit_basis, matUnit_basis]
        have hne : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne, ite_eq_left rfl, smul_zero, zero_add]
      · intro r _ hne
        split_ifs with hr
        · rw [star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
            Complex.conj_ofReal, star_matUnit, star_matUnit,
            FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
            FunLike.coe_smul, Pi.smul_apply, matUnit_basis, matUnit_basis]
          have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
            intro h; apply hne; ext; have := congrArg Fin.val h; dsimp at this; omega
          rw [ite_eq_right h1, ite_eq_right h2, smul_zero, smul_zero, add_zero]
        · rw [star_zero, zero_apply]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [ite_eq_right h0, hsum, zero_add, ite_eq_right ha, ite_eq_right hb,
      smul_zero, add_zero, smul_zero, add_zero]
  · rw [dite_eq_right hj]
    have hb : (⟨2 * (m - 1) + 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2 * j.val + 2, by omega⟩ := by
      ext; dsimp; omega
    rw [star_branchingOp_sum_apply_of_ne]
    · rw [ite_eq_right h0, zero_add, ite_eq_right ha, ite_eq_left hb,
        smul_zero, add_zero, zero_add]
    · intro r _; dsimp; omega
    · intro r hr; dsimp; omega

theorem star_branchingOp_apply_top (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    star (branchingOp m hm θ) (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩) = 0 := by
  rw [branchingOp, star_add, star_add, star_add, star_sum, star_smul, star_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit,
    FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, star_branchingOp_sum_apply_of_ne]
  · have h0 : (⟨0, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * m + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have ha : (⟨2 * (m - 1) + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * m + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hb : (⟨2 * (m - 1) + 2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * m + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right h0, ite_eq_right ha, ite_eq_right hb,
      add_zero, smul_zero, add_zero, smul_zero, add_zero]
  · intro r _; dsimp; omega
  · intro r _; dsimp; omega

theorem star_branchingOp_apply_mixVec (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (r : Fin m) :
    star (branchingOp m hm θ) (mixVec m θ r) =
      if h : r.val + 1 < m then
        stdBasis (2 * m + 2) ⟨2 * r.val + 4, by omega⟩
      else
        stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩ := by
  have htrig : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  rw [mixVec, map_add, map_smul, map_smul, star_branchingOp_apply_side m hm θ r,
    star_branchingOp_apply_main m hm θ r]
  by_cases hr : r.val + 1 < m
  · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr,
      smul_smul, smul_smul, ← add_smul, htrig, one_smul]
  · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr,
      smul_smul, smul_smul, ← add_smul, htrig, one_smul]

/-- Explicit closed-form action of `branchingOp m hm θ ^ (k + 1)` on every basis vector. -/
theorem branchingOp_pow_succ_apply_zero (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k : ℕ) :
    (branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨0, by omega⟩) = 0 := by
  rw [pow_succ]
  change (branchingOp m hm θ ^ k) (branchingOp m hm θ (stdBasis (2 * m + 2) ⟨0, by omega⟩)) = 0
  rw [branchingOp_apply_zero, map_zero]

theorem branchingOp_pow_succ_apply_side (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k : ℕ) (j : Fin m) :
    (branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩) = 0 := by
  rw [pow_succ]
  change (branchingOp m hm θ ^ k)
    (branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩)) = 0
  rw [branchingOp_apply_side, map_zero]

theorem branchingOp_pow_apply_mixVec (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k : ℕ) (r : Fin m) :
    (branchingOp m hm θ ^ k) (mixVec m θ r) =
      if h : k ≤ r.val then
        ((Real.sin θ : ℂ) ^ k) • mixVec m θ ⟨r.val - k, by omega⟩
      else if _h' : k = r.val + 1 then
        ((Real.sin θ : ℂ) ^ k) • stdBasis (2 * m + 2) ⟨0, by omega⟩
      else 0 := by
  induction k generalizing r with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ]
      change (branchingOp m hm θ ^ k) (branchingOp m hm θ (mixVec m θ r)) = _
      rw [branchingOp_apply_mixVec]
      by_cases hr0 : r.val = 0
      · rw [dite_eq_left hr0, map_smul]
        cases k with
        | zero =>
            rw [pow_zero, finOp_one_apply, dite_eq_right (by omega),
              dite_eq_left (by omega), pow_one]
        | succ k' =>
            rw [branchingOp_pow_succ_apply_zero, smul_zero,
              dite_eq_right (by omega), dite_eq_right (by omega)]
      · rw [dite_eq_right hr0, map_smul, ih ⟨r.val - 1, by omega⟩]
        by_cases h1 : k + 1 ≤ r.val
        · have h1' : k ≤ r.val - 1 := by omega
          rw [dite_eq_left h1', dite_eq_left h1, smul_smul, ← pow_succ']
          congr 2; ext; dsimp; omega
        · have h1' : ¬ k ≤ r.val - 1 := by omega
          rw [dite_eq_right h1', dite_eq_right h1]
          by_cases h2 : k + 1 = r.val + 1
          · have h2' : k = r.val - 1 + 1 := by omega
            rw [dite_eq_left h2', dite_eq_left h2, smul_smul, ← pow_succ']
          · have h2' : ¬ k = r.val - 1 + 1 := by omega
            rw [dite_eq_right h2', dite_eq_right h2, smul_zero]

theorem branchingOp_pow_succ_apply_main (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k : ℕ) (j : Fin m) :
    (branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩) =
      if h : k + 1 ≤ j.val then
        ((Real.sin θ : ℂ) ^ k) • mixVec m θ ⟨j.val - (k + 1), by omega⟩
      else if _h' : k = j.val then
        ((Real.sin θ : ℂ) ^ k) • stdBasis (2 * m + 2) ⟨0, by omega⟩
      else 0 := by
  rw [pow_succ]
  change (branchingOp m hm θ ^ k)
    (branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩)) = _
  by_cases hj0 : j.val = 0
  · have heq : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2, by omega⟩ := by
      ext; dsimp; omega
    rw [heq, branchingOp_apply_main_zero]
    cases k with
    | zero =>
        rw [pow_zero, finOp_one_apply, dite_eq_right (by omega),
          dite_eq_left hj0.symm, pow_zero, one_smul]
    | succ k' =>
        rw [branchingOp_pow_succ_apply_zero, dite_eq_right (by omega), dite_eq_right (by omega)]
  · let r' : Fin m := ⟨j.val - 1, by omega⟩
    have hr' : r'.val + 1 < m := by simp only [r']; omega
    have heq : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2 * r'.val + 4, by omega⟩ := by
      ext; simp only [r']; omega
    rw [heq, branchingOp_apply_main_succ m hm θ r' hr']
    change (branchingOp m hm θ ^ k) (mixVec m θ r') = _
    rw [branchingOp_pow_apply_mixVec]
    by_cases h1 : k + 1 ≤ j.val
    · have h1' : k ≤ r'.val := by simp only [r']; omega
      rw [dite_eq_left h1', dite_eq_left h1]
      congr 2; ext; simp only [r']; omega
    · have h1' : ¬ k ≤ r'.val := by simp only [r']; omega
      rw [dite_eq_right h1', dite_eq_right h1]
      by_cases h2 : k = j.val
      · have h2' : k = r'.val + 1 := by simp only [r']; omega
        rw [dite_eq_left h2', dite_eq_left h2]
      · have h2' : ¬ k = r'.val + 1 := by simp only [r']; omega
        rw [dite_eq_right h2', dite_eq_right h2]

theorem branchingOp_pow_succ_apply_top (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k : ℕ) :
    (branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩) =
      if h : k + 1 ≤ m then
        ((Real.sin θ : ℂ) ^ k) • mixVec m θ ⟨m - (k + 1), by omega⟩
      else if h' : k = m then
        ((Real.sin θ : ℂ) ^ k) • stdBasis (2 * m + 2) ⟨0, by omega⟩
      else 0 := by
  rw [pow_succ]
  change (branchingOp m hm θ ^ k)
    (branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩)) = _
  rw [branchingOp_apply_top]
  change (branchingOp m hm θ ^ k) (mixVec m θ ⟨m - 1, by omega⟩) = _
  rw [branchingOp_pow_apply_mixVec]
  by_cases h1 : k + 1 ≤ m
  · have h1' : k ≤ m - 1 := by omega
    rw [dite_eq_left h1', dite_eq_left h1]
    congr 2; ext; dsimp; omega
  · have h1' : ¬ k ≤ m - 1 := by omega
    rw [dite_eq_right h1', dite_eq_right h1]
    by_cases h2 : k = m
    · have h2' : k = m - 1 + 1 := by omega
      rw [dite_eq_left h2', dite_eq_left h2]
    · have h2' : ¬ k = m - 1 + 1 := by omega
      rw [dite_eq_right h2', dite_eq_right h2]

/-- Case splitter for `Fin (2 * m + 2)` into `0`, `side`, `main`, or `top`. -/
theorem fin_branching_cases {m : ℕ} (P : Fin (2 * m + 2) → Prop)
    (h0 : P ⟨0, by omega⟩)
    (hside : ∀ j : Fin m, P ⟨2 * j.val + 1, by omega⟩)
    (hmain : ∀ j : Fin m, P ⟨2 * j.val + 2, by omega⟩)
    (htop : P ⟨2 * m + 1, by omega⟩)
    (k : Fin (2 * m + 2)) : P k := by
  by_cases hk0 : k.val = 0
  · have heq : k = ⟨0, by omega⟩ := by ext; exact hk0
    rwa [heq]
  · by_cases hkt : k.val = 2 * m + 1
    · have heq : k = ⟨2 * m + 1, by omega⟩ := by ext; exact hkt
      rwa [heq]
    · by_cases hodd : k.val % 2 = 1
      · let j : Fin m := ⟨(k.val - 1) / 2, by omega⟩
        have heq : k = ⟨2 * j.val + 1, by omega⟩ := by ext; simp only [j]; omega
        rw [heq]
        exact hside j
      · let j : Fin m := ⟨(k.val - 2) / 2, by omega⟩
        have heq : k = ⟨2 * j.val + 2, by omega⟩ := by ext; simp only [j]; omega
        rw [heq]
        exact hmain j

theorem branchingOp_pow_nilpotent (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    branchingOp m hm θ ^ (m + 2) = 0 := by
  apply finOp_ext_basis
  refine fin_branching_cases _ ?_ ?_ ?_ ?_
  · rw [branchingOp_pow_succ_apply_zero, zero_apply]
  · intro j; rw [branchingOp_pow_succ_apply_side, zero_apply]
  · intro j
    rw [branchingOp_pow_succ_apply_main, dite_eq_right (by omega),
      dite_eq_right (by omega), zero_apply]
  · rw [branchingOp_pow_succ_apply_top, dite_eq_right (by omega),
      dite_eq_right (by omega), zero_apply]

theorem star_branchingOp_pow_succ_apply_zero (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k : ℕ) :
    (star (branchingOp m hm θ) ^ (k + 1)) (stdBasis (2 * m + 2) ⟨0, by omega⟩) =
      if h : k < m then
        ((Real.sin θ : ℂ) ^ k) • stdBasis (2 * m + 2) ⟨2 * k + 2, by omega⟩
      else if _ : k = m then
        ((Real.sin θ : ℂ) ^ k) • stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩
      else 0 := by
  induction k with
  | zero =>
      rw [pow_one, star_branchingOp_apply_zero,
        dite_eq_left (by omega : 0 < m), pow_zero, one_smul]
  | succ k ih =>
      rw [pow_succ']
      change star (branchingOp m hm θ)
        ((star (branchingOp m hm θ) ^ (k + 1)) (stdBasis (2 * m + 2) ⟨0, by omega⟩)) = _
      rw [ih]
      by_cases hkm : k < m
      · rw [dite_eq_left hkm, map_smul, star_branchingOp_apply_main m hm θ ⟨k, hkm⟩]
        by_cases hkm1 : k + 1 < m
        · rw [dite_eq_left hkm1, dite_eq_left hkm1, smul_smul, ← pow_succ]
          exact congrArg (((Real.sin θ : ℂ) ^ (k + 1)) • stdBasis (2 * m + 2) ·)
            (Fin.ext (by dsimp; omega))
        · have hkeq : k + 1 = m := by omega
          rw [dite_eq_right hkm1, dite_eq_right hkm1, dite_eq_left hkeq, smul_smul, ← pow_succ]
      · rw [dite_eq_right hkm, dite_eq_right (by omega : ¬ k + 1 < m)]
        by_cases hkeq : k = m
        · rw [dite_eq_left hkeq, map_smul, star_branchingOp_apply_top, smul_zero,
            dite_eq_right (by omega : ¬ k + 1 = m)]
        · rw [dite_eq_right hkeq, map_zero, dite_eq_right (by omega : ¬ k + 1 = m)]

theorem star_branchingOp_pow_succ_apply_mixVec (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k : ℕ) (r : Fin m) :
    (star (branchingOp m hm θ) ^ (k + 1)) (mixVec m θ r) =
      if h : r.val + k + 1 < m then
        ((Real.sin θ : ℂ) ^ k) • stdBasis (2 * m + 2) ⟨2 * (r.val + k + 1) + 2, by omega⟩
      else if _ : r.val + k + 1 = m then
        ((Real.sin θ : ℂ) ^ k) • stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩
      else 0 := by
  induction k with
  | zero =>
      rw [pow_one, star_branchingOp_apply_mixVec]
      by_cases hr : r.val + 1 < m
      · rw [dite_eq_left hr, dite_eq_left hr, pow_zero, one_smul]
        exact congrArg (stdBasis (2 * m + 2)) (Fin.ext (by dsimp; omega))
      · have hreq : r.val + 1 = m := by omega
        rw [dite_eq_right hr, dite_eq_right hr, dite_eq_left hreq, pow_zero, one_smul]
  | succ k ih =>
      rw [pow_succ']
      change star (branchingOp m hm θ)
        ((star (branchingOp m hm θ) ^ (k + 1)) (mixVec m θ r)) = _
      rw [ih]
      by_cases h1 : r.val + k + 1 < m
      · rw [dite_eq_left h1, map_smul, star_branchingOp_apply_main m hm θ ⟨r.val + k + 1, h1⟩]
        by_cases h2 : r.val + (k + 1) + 1 < m
        · have h2' : r.val + k + 1 + 1 < m := by omega
          rw [dite_eq_left h2', dite_eq_left h2, smul_smul, ← pow_succ]
          exact congrArg (((Real.sin θ : ℂ) ^ (k + 1)) • stdBasis (2 * m + 2) ·)
            (Fin.ext (by dsimp; omega))
        · have h2' : ¬ r.val + k + 1 + 1 < m := by omega
          have heq : r.val + (k + 1) + 1 = m := by omega
          rw [dite_eq_right h2', dite_eq_right h2, dite_eq_left heq, smul_smul, ← pow_succ]
      · rw [dite_eq_right h1, dite_eq_right (by omega : ¬ r.val + (k + 1) + 1 < m)]
        by_cases h2 : r.val + k + 1 = m
        · rw [dite_eq_left h2, map_smul, star_branchingOp_apply_top, smul_zero,
            dite_eq_right (by omega : ¬ r.val + (k + 1) + 1 = m)]
        · rw [dite_eq_right h2, map_zero, dite_eq_right (by omega : ¬ r.val + (k + 1) + 1 = m)]

/-- Level-2 scaled partial-isometry identity for every power `k + 1` (`k ≤ m`)
`W^(k+1) * (W*)^(k+1) * W^(k+1) = (sin θ)^(2k) • W^(k+1)`. -/
theorem branchingOp_pow_succ_scaled_pi (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k : ℕ) :
    branchingOp m hm θ ^ (k + 1) * star (branchingOp m hm θ ^ (k + 1)) *
      branchingOp m hm θ ^ (k + 1) =
    (((Real.sin θ ^ k) ^ 2 : ℝ) : ℂ) • branchingOp m hm θ ^ (k + 1) := by
  have hsq : (((Real.sin θ ^ k) ^ 2 : ℝ) : ℂ) = (Real.sin θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ k := by
    rw [sq, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hsq, star_pow]
  apply finOp_ext_basis
  refine fin_branching_cases _ ?_ ?_ ?_ ?_
  · change (branchingOp m hm θ ^ (k + 1))
      ((star (branchingOp m hm θ) ^ (k + 1))
        ((branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨0, by omega⟩))) =
      ((Real.sin θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ k) •
        (branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨0, by omega⟩)
    rw [branchingOp_pow_succ_apply_zero, map_zero, map_zero, smul_zero]
  · intro j
    change (branchingOp m hm θ ^ (k + 1))
      ((star (branchingOp m hm θ) ^ (k + 1))
        ((branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩))) =
      ((Real.sin θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ k) •
        (branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩)
    rw [branchingOp_pow_succ_apply_side, map_zero, map_zero, smul_zero]
  · intro j
    change (branchingOp m hm θ ^ (k + 1))
      ((star (branchingOp m hm θ) ^ (k + 1))
        ((branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩))) =
      ((Real.sin θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ k) •
        (branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩)
    rw [branchingOp_pow_succ_apply_main]
    by_cases h1 : k + 1 ≤ j.val
    · rw [dite_eq_left h1, map_smul, star_branchingOp_pow_succ_apply_mixVec]
      have hlt : j.val - (k + 1) + k + 1 < m := by omega
      rw [dite_eq_left hlt, map_smul]
      have heq : (⟨2 * (j.val - (k + 1) + k + 1) + 2, by omega⟩ : Fin (2 * m + 2)) =
          ⟨2 * j.val + 2, by omega⟩ := by ext; dsimp; omega
      rw [heq, map_smul, branchingOp_pow_succ_apply_main, dite_eq_left h1, smul_smul]
    · rw [dite_eq_right h1]
      by_cases h2 : k = j.val
      · rw [dite_eq_left h2, map_smul, star_branchingOp_pow_succ_apply_zero]
        have hlt : k < m := by omega
        rw [dite_eq_left hlt, map_smul]
        have heq : (⟨2 * k + 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2 * j.val + 2, by omega⟩ := by
          ext; dsimp; omega
        rw [heq, map_smul, branchingOp_pow_succ_apply_main,
          dite_eq_right h1, dite_eq_left h2, smul_smul]
      · rw [dite_eq_right h2, map_zero, map_zero, smul_zero]
  · change (branchingOp m hm θ ^ (k + 1))
      ((star (branchingOp m hm θ) ^ (k + 1))
        ((branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩))) =
      ((Real.sin θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ k) •
        (branchingOp m hm θ ^ (k + 1)) (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩)
    rw [branchingOp_pow_succ_apply_top]
    by_cases h1 : k + 1 ≤ m
    · rw [dite_eq_left h1, map_smul, star_branchingOp_pow_succ_apply_mixVec]
      have hlt : ¬ m - (k + 1) + k + 1 < m := by omega
      have heq : m - (k + 1) + k + 1 = m := by omega
      rw [dite_eq_right hlt, dite_eq_left heq, map_smul, map_smul,
        branchingOp_pow_succ_apply_top, dite_eq_left h1, smul_smul]
    · rw [dite_eq_right h1]
      by_cases h2 : k = m
      · rw [dite_eq_left h2, map_smul, star_branchingOp_pow_succ_apply_zero]
        have hlt : ¬ k < m := by omega
        rw [dite_eq_right hlt, dite_eq_left h2, map_smul, map_smul,
          branchingOp_pow_succ_apply_top, dite_eq_right h1, dite_eq_left h2, smul_smul]
      · rw [dite_eq_right h2, map_zero, map_zero, smul_zero]

theorem branchingOp_pow_succ_ne_zero {m k : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hs : 0 < Real.sin θ)
    (hk : k ≤ m) : branchingOp m hm θ ^ (k + 1) ≠ 0 := by
  intro h0
  have happ := congrArg
    (fun f : FinOp (2 * m + 2) ↦ f (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩)) h0
  rw [branchingOp_pow_succ_apply_top] at happ
  by_cases h1 : k + 1 ≤ m
  · rw [dite_eq_left h1, zero_apply] at happ
    have hsp : (Real.sin θ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hs.ne')
    have hmv : mixVec m θ ⟨m - (k + 1), by omega⟩ = 0 := (smul_eq_zero.mp happ).resolve_left hsp
    have hinner := congrArg (inner ℂ (stdBasis (2 * m + 2) ⟨2 * (m - (k + 1)) + 2, by omega⟩)) hmv
    rw [mixVec, inner_add_right, inner_smul_right, inner_smul_right, inner_stdBasis, inner_stdBasis,
      inner_zero_right] at hinner
    have hne : (⟨2 * (m - (k + 1)) + 2, by omega⟩ : Fin (2 * m + 2)) ≠
        ⟨2 * (m - (k + 1)) + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right hne, ite_eq_left rfl, mul_zero, zero_add, mul_one] at hinner
    exact Complex.ofReal_ne_zero.mpr hs.ne' hinner
  · have h2 : k = m := by omega
    rw [dite_eq_right h1, dite_eq_left h2, zero_apply] at happ
    have hsp : (Real.sin θ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hs.ne')
    exact stdBasis_ne_zero (2 * m + 2) ⟨0, by omega⟩ ((smul_eq_zero.mp happ).resolve_left hsp)

theorem norm_branchingOp_pow_succ {m k : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hs : 0 < Real.sin θ)
    (hk : k ≤ m) : ‖branchingOp m hm θ ^ (k + 1)‖ = Real.sin θ ^ k := by
  have hs_pos : 0 < Real.sin θ ^ k := pow_pos hs k
  let T : FinOp (2 * m + 2) := (((Real.sin θ ^ k : ℝ)⁻¹ : ℝ) : ℂ) • branchingOp m hm θ ^ (k + 1)
  have hT_pi : T * star T * T = T := by
    change (((Real.sin θ ^ k : ℝ)⁻¹ : ℝ) : ℂ) • branchingOp m hm θ ^ (k + 1) *
      star ((((Real.sin θ ^ k : ℝ)⁻¹ : ℝ) : ℂ) • branchingOp m hm θ ^ (k + 1)) *
      (((Real.sin θ ^ k : ℝ)⁻¹ : ℝ) : ℂ) • branchingOp m hm θ ^ (k + 1) = _
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, smul_mul_smul_comm,
      branchingOp_pow_succ_scaled_pi, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hne : Real.sin θ ^ k ≠ 0 := hs_pos.ne'
    field_simp [hne]
  have hT_ne : T ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hs_pos.ne'))
    (branchingOp_pow_succ_ne_zero hm hs hk)
  have hT_norm : ‖T‖ = 1 := norm_eq_one_of_partial_isometry hT_pi hT_ne
  have hT_eq : ‖T‖ = (Real.sin θ ^ k)⁻¹ * ‖branchingOp m hm θ ^ (k + 1)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
  have hinv : (Real.sin θ ^ k)⁻¹ * ‖branchingOp m hm θ ^ (k + 1)‖ = 1 := by
    rw [← hT_eq, hT_norm]
  calc
    ‖branchingOp m hm θ ^ (k + 1)‖
      = Real.sin θ ^ k * ((Real.sin θ ^ k)⁻¹ * ‖branchingOp m hm θ ^ (k + 1)‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
    _ = Real.sin θ ^ k := by rw [hinv, mul_one]

/-- Causal-reversal unitary involution `T_m(θ)` on `FinOp (2 * m + 2)`. -/
noncomputable def branchingFlipUnitary (m : ℕ) (θ : ℝ) : FinOp (2 * m + 2) :=
  matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨2 * m + 1, by omega⟩ +
  matUnit (2 * m + 2) ⟨2 * m + 1, by omega⟩ ⟨0, by omega⟩ +
  ∑ r : Fin m,
    ((-Real.sin θ : ℂ) •
        matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 1, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
      (Real.cos θ : ℂ) •
        matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 2, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
      (Real.cos θ : ℂ) •
        matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩ +
      (Real.sin θ : ℂ) •
        matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 2, by omega⟩ ⟨2 * r.val + 2, by omega⟩)

private theorem branchingFlipUnitary_sum_apply_of_ne (m : ℕ) (θ : ℝ) (x : Fin (2 * m + 2))
    (hodd : ∀ r : Fin m, x.val ≠ 2 * r.val + 1)
    (heven : ∀ r : Fin m, x.val ≠ 2 * r.val + 2) :
    (∑ r : Fin m,
      (((-Real.sin θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 1, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.cos θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 2, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.cos θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 2, by omega⟩ ⟨2 * r.val + 2, by omega⟩)
        (stdBasis (2 * m + 2) x))) = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply,
    FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
  have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 2)) ≠ x := by
    intro h; exact hodd r (congrArg Fin.val h).symm
  have h2 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2)) ≠ x := by
    intro h; exact heven r (congrArg Fin.val h).symm
  rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
    smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]

theorem branchingFlipUnitary_apply_zero (m : ℕ) (θ : ℝ) :
    branchingFlipUnitary m θ (stdBasis (2 * m + 2) ⟨0, by omega⟩) =
      stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩ := by
  rw [branchingFlipUnitary, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    FunLike.coe_sum, Finset.sum_apply, matUnit_basis, matUnit_basis,
    branchingFlipUnitary_sum_apply_of_ne]
  · have htop : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right htop, ite_eq_left rfl, zero_add, add_zero]
  · intro r; dsimp; omega
  · intro r; dsimp; omega

theorem branchingFlipUnitary_apply_top (m : ℕ) (θ : ℝ) :
    branchingFlipUnitary m θ (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩) =
      stdBasis (2 * m + 2) ⟨0, by omega⟩ := by
  rw [branchingFlipUnitary, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    FunLike.coe_sum, Finset.sum_apply, matUnit_basis, matUnit_basis,
    branchingFlipUnitary_sum_apply_of_ne]
  · have h0 : (⟨0, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * m + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_left rfl, ite_eq_right h0, add_zero, add_zero]
  · intro r; dsimp; omega
  · intro r; dsimp; omega

theorem branchingFlipUnitary_apply_side (m : ℕ) (θ : ℝ) (j : Fin m) :
    branchingFlipUnitary m θ (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩) =
      (-Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 1, by omega⟩ +
      (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 2, by omega⟩ := by
  rw [branchingFlipUnitary, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    FunLike.coe_sum, Finset.sum_apply, matUnit_basis, matUnit_basis]
  have h0 : (⟨0, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have htop : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hsum : (∑ r : Fin m,
      (((-Real.sin θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 1, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.cos θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 2, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.cos θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 2, by omega⟩ ⟨2 * r.val + 2, by omega⟩)
        (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩))) =
      (-Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 1, by omega⟩ +
      (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 2, by omega⟩ := by
    rw [Finset.sum_eq_single j]
    · rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
        Pi.add_apply, Pi.add_apply, Pi.add_apply,
        FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
      have hne : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, ite_eq_right hne,
        smul_zero, smul_zero, add_zero, add_zero]
    · intro r _ hne
      rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
        Pi.add_apply, Pi.add_apply, Pi.add_apply,
        FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
      have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
        intro h; apply hne; ext; have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
        smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [ite_eq_right htop, ite_eq_right h0, add_zero, zero_add, hsum]

theorem branchingFlipUnitary_apply_main (m : ℕ) (θ : ℝ) (j : Fin m) :
    branchingFlipUnitary m θ (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩) =
      mixVec m θ ⟨m - 1 - j.val, by omega⟩ := by
  rw [branchingFlipUnitary, mixVec, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    FunLike.coe_sum, Finset.sum_apply, matUnit_basis, matUnit_basis]
  have h0 : (⟨0, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have htop : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hsum : (∑ r : Fin m,
      (((-Real.sin θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 1, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.cos θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 2, by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        (Real.cos θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩ +
        (Real.sin θ : ℂ) •
          matUnit (2 * m + 2) ⟨2 * (m - 1 - r.val) + 2, by omega⟩ ⟨2 * r.val + 2, by omega⟩)
        (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩))) =
      (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 1, by omega⟩ +
      (Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 2, by omega⟩ := by
    rw [Finset.sum_eq_single j]
    · rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
        Pi.add_apply, Pi.add_apply, Pi.add_apply,
        FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
      have hne : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right hne, ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl,
        smul_zero, smul_zero, add_zero, zero_add]
    · intro r _ hne
      rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
        Pi.add_apply, Pi.add_apply, Pi.add_apply,
        FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        matUnit_basis, matUnit_basis, matUnit_basis, matUnit_basis]
      have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
        intro h; apply hne; ext; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
        smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [ite_eq_right htop, ite_eq_right h0, add_zero, zero_add, hsum]

theorem branchingFlipUnitary_apply_mixVec (m : ℕ) (θ : ℝ) (j : Fin m) :
    branchingFlipUnitary m θ (mixVec m θ j) =
      stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 2, by omega⟩ := by
  have htrig : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  rw [mixVec, map_add, map_smul, map_smul, branchingFlipUnitary_apply_side,
    branchingFlipUnitary_apply_main, mixVec, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : (Real.cos θ : ℂ) * (-(Real.sin θ : ℂ)) +
      (Real.sin θ : ℂ) * (Real.cos θ : ℂ) = 0 := by ring
  calc
    (((Real.cos θ : ℂ) * -(Real.sin θ : ℂ)) •
        stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 1, by omega⟩ +
      ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) •
        stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 2, by omega⟩) +
    (((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) •
        stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 1, by omega⟩ +
      ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
        stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 2, by omega⟩)
      = ((Real.cos θ : ℂ) * -(Real.sin θ : ℂ) + (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) •
          stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 1, by omega⟩ +
        ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
          stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 2, by omega⟩ := by
          rw [add_smul, add_smul]; abel
    _ = stdBasis (2 * m + 2) ⟨2 * (m - 1 - j.val) + 2, by omega⟩ := by
          rw [h1, htrig, zero_smul, one_smul, zero_add]

theorem branchingFlipUnitary_mul_self (m : ℕ) (θ : ℝ) :
    branchingFlipUnitary m θ * branchingFlipUnitary m θ = 1 := by
  have htrig : (Real.sin θ : ℂ) * (Real.sin θ : ℂ) + (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.sin_sq_add_cos_sq, Complex.ofReal_one]
  apply finOp_ext_basis
  refine fin_branching_cases _ ?_ ?_ ?_ ?_
  · change branchingFlipUnitary m θ
      (branchingFlipUnitary m θ (stdBasis (2 * m + 2) ⟨0, by omega⟩)) =
      stdBasis (2 * m + 2) ⟨0, by omega⟩
    rw [branchingFlipUnitary_apply_zero, branchingFlipUnitary_apply_top]
  · intro j
    change branchingFlipUnitary m θ
      (branchingFlipUnitary m θ (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩)) =
      stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩
    let j' : Fin m := ⟨m - 1 - j.val, by omega⟩
    rw [branchingFlipUnitary_apply_side, map_add, map_smul, map_smul]
    change (-(Real.sin θ : ℂ)) • branchingFlipUnitary m θ
        (stdBasis (2 * m + 2) ⟨2 * j'.val + 1, by omega⟩) +
      (Real.cos θ : ℂ) • branchingFlipUnitary m θ
        (stdBasis (2 * m + 2) ⟨2 * j'.val + 2, by omega⟩) = _
    rw [branchingFlipUnitary_apply_side, branchingFlipUnitary_apply_main, mixVec,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : (-(Real.sin θ : ℂ)) * (-(Real.sin θ : ℂ)) +
        (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 := by rw [neg_mul_neg, htrig]
    have h2 : (-(Real.sin θ : ℂ)) * (Real.cos θ : ℂ) +
        (Real.cos θ : ℂ) * (Real.sin θ : ℂ) = 0 := by ring
    have heq1 : (⟨2 * (m - 1 - j'.val) + 1, by omega⟩ : Fin (2 * m + 2)) =
        ⟨2 * j.val + 1, by omega⟩ := by ext; simp only [j']; omega
    have heq2 : (⟨2 * (m - 1 - j'.val) + 2, by omega⟩ : Fin (2 * m + 2)) =
        ⟨2 * j.val + 2, by omega⟩ := by ext; simp only [j']; omega
    rw [heq1, heq2]
    calc
      ((-(Real.sin θ : ℂ) * -(Real.sin θ : ℂ)) • stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩ +
        (-(Real.sin θ : ℂ) * (Real.cos θ : ℂ)) •
          stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩) +
      (((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩ +
        ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) •
          stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩)
        = (-(Real.sin θ : ℂ) * -(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * (Real.cos θ : ℂ)) •
            stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩ +
          (-(Real.sin θ : ℂ) * (Real.cos θ : ℂ) + (Real.cos θ : ℂ) * (Real.sin θ : ℂ)) •
            stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩ := by rw [add_smul, add_smul]; abel
      _ = stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩ := by
            rw [h1, h2, one_smul, zero_smul, add_zero]
  · intro j
    change branchingFlipUnitary m θ
      (branchingFlipUnitary m θ (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩)) =
      stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩
    rw [branchingFlipUnitary_apply_main, branchingFlipUnitary_apply_mixVec]
    congr 1; ext; dsimp; omega
  · change branchingFlipUnitary m θ
      (branchingFlipUnitary m θ (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩)) =
      stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩
    rw [branchingFlipUnitary_apply_top, branchingFlipUnitary_apply_zero]

theorem star_branchingFlipUnitary (m : ℕ) (θ : ℝ) :
    star (branchingFlipUnitary m θ) = branchingFlipUnitary m θ := by
  rw [branchingFlipUnitary, star_add, star_add, star_matUnit, star_matUnit, star_sum]
  have htop :
      matUnit (2 * m + 2) ⟨2 * m + 1, by omega⟩ ⟨0, by omega⟩ +
        matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨2 * m + 1, by omega⟩ =
      matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨2 * m + 1, by omega⟩ +
        matUnit (2 * m + 2) ⟨2 * m + 1, by omega⟩ ⟨0, by omega⟩ := add_comm _ _
  rw [htop]
  congr 1
  let e : Fin m ≃ Fin m :=
    { toFun := fun r ↦ ⟨m - 1 - r.val, by omega⟩
      invFun := fun r ↦ ⟨m - 1 - r.val, by omega⟩
      left_inv := fun r ↦ by ext; dsimp; omega
      right_inv := fun r ↦ by ext; dsimp; omega }
  refine Equiv.sum_comp e.symm _ |>.symm.trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsymm : (e.symm r).val = m - 1 - r.val := rfl
  rw [star_add, star_add, star_add, star_smul, star_smul, star_smul, star_smul,
    Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_ofReal,
    star_matUnit, star_matUnit, star_matUnit, star_matUnit]
  have heq1 : (⟨2 * (m - 1 - (e.symm r).val) + 1, by omega⟩ : Fin (2 * m + 2)) =
      ⟨2 * r.val + 1, by omega⟩ := by ext; dsimp; omega
  have heq2 : (⟨2 * (m - 1 - (e.symm r).val) + 2, by omega⟩ : Fin (2 * m + 2)) =
      ⟨2 * r.val + 2, by omega⟩ := by ext; dsimp; omega
  have heq3 : (⟨2 * (e.symm r).val + 1, by omega⟩ : Fin (2 * m + 2)) =
      ⟨2 * (m - 1 - r.val) + 1, by omega⟩ := by ext; dsimp; omega
  have heq4 : (⟨2 * (e.symm r).val + 2, by omega⟩ : Fin (2 * m + 2)) =
      ⟨2 * (m - 1 - r.val) + 2, by omega⟩ := by ext; dsimp; omega
  simp only [heq1, heq2, heq3, heq4]
  abel

theorem branchingFlipUnitary_conj_branchingOp (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    branchingFlipUnitary m θ * branchingOp m hm θ * branchingFlipUnitary m θ =
      star (branchingOp m hm θ) := by
  apply finOp_ext_basis
  refine fin_branching_cases _ ?_ ?_ ?_ ?_
  · rw [finOp_mul_apply, finOp_mul_apply]
    rw [branchingFlipUnitary_apply_zero, branchingOp_apply_top, star_branchingOp_apply_zero]
    change branchingFlipUnitary m θ (mixVec m θ ⟨m - 1, by omega⟩) = _
    rw [branchingFlipUnitary_apply_mixVec]
    congr 1; ext; dsimp; omega
  · intro j
    rw [finOp_mul_apply, finOp_mul_apply]
    let j' : Fin m := ⟨m - 1 - j.val, by omega⟩
    rw [branchingFlipUnitary_apply_side, star_branchingOp_apply_side, map_add, map_smul, map_smul]
    change branchingFlipUnitary m θ
      ((-(Real.sin θ : ℂ)) • branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * j'.val + 1, by omega⟩) +
        (Real.cos θ : ℂ) • branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * j'.val + 2, by omega⟩)) = _
    rw [branchingOp_apply_side, smul_zero, zero_add, map_smul]
    by_cases hj : j.val + 1 < m
    · rw [dite_eq_left hj]
      let r' : Fin m := ⟨j'.val - 1, by omega⟩
      have hr' : r'.val + 1 < m := by simp only [r', j']; omega
      have heq : (⟨2 * j'.val + 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2 * r'.val + 4, by omega⟩ := by
        ext; simp only [r', j']; omega
      rw [heq, branchingOp_apply_main_succ m hm θ r' hr']
      change (Real.cos θ : ℂ) • branchingFlipUnitary m θ (mixVec m θ r') = _
      rw [branchingFlipUnitary_apply_mixVec]
      congr 2; ext; simp only [r', j']; omega
    · rw [dite_eq_right hj]
      have heq : (⟨2 * j'.val + 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2, by omega⟩ := by
        ext; simp only [j']; omega
      rw [heq, branchingOp_apply_main_zero, branchingFlipUnitary_apply_zero]
  · intro j
    rw [finOp_mul_apply, finOp_mul_apply]
    rw [branchingFlipUnitary_apply_main, branchingOp_apply_mixVec, star_branchingOp_apply_main]
    by_cases hj : j.val + 1 < m
    · have hne0 : ¬ (m - 1 - j.val = 0) := by omega
      rw [dite_eq_left hj, dite_eq_right hne0, map_smul, branchingFlipUnitary_apply_mixVec]
      congr 2; ext; dsimp; omega
    · have h0 : m - 1 - j.val = 0 := by omega
      rw [dite_eq_right hj, dite_eq_left h0, map_smul, branchingFlipUnitary_apply_zero]
  · rw [finOp_mul_apply, finOp_mul_apply]
    rw [branchingFlipUnitary_apply_top, branchingOp_apply_zero, map_zero,
      star_branchingOp_apply_top]

/-- Layer-parity sign-flip unitary `C_m : e_k ↦ (-1)^(branchingLayer m k) • e_k`. -/
noncomputable def branchingSignUnitary (m : ℕ) : FinOp (2 * m + 2) :=
  ∑ i : Fin (2 * m + 2), ((-1 : ℂ) ^ branchingLayer m i) • matUnit (2 * m + 2) i i

theorem branchingSignUnitary_basis (m : ℕ) (k : Fin (2 * m + 2)) :
    branchingSignUnitary m (stdBasis (2 * m + 2) k) =
      ((-1 : ℂ) ^ branchingLayer m k) • stdBasis (2 * m + 2) k := by
  rw [branchingSignUnitary, FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · rw [FunLike.coe_smul, Pi.smul_apply, matUnit_basis, ite_eq_left rfl]
  · intro i _ hne
    rw [FunLike.coe_smul, Pi.smul_apply, matUnit_basis, ite_eq_right hne, smul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem branchingSignUnitary_mul_self (m : ℕ) :
    branchingSignUnitary m * branchingSignUnitary m = 1 := by
  apply finOp_ext_basis
  intro k
  change branchingSignUnitary m (branchingSignUnitary m (stdBasis (2 * m + 2) k)) =
    stdBasis (2 * m + 2) k
  rw [branchingSignUnitary_basis, map_smul, branchingSignUnitary_basis, smul_smul, ← mul_pow]
  simp

theorem star_branchingSignUnitary (m : ℕ) :
    star (branchingSignUnitary m) = branchingSignUnitary m := by
  rw [branchingSignUnitary, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_smul, star_matUnit, star_pow]
  simp

theorem branchingSignUnitary_conj_branchingOp (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    branchingSignUnitary m * branchingOp m hm θ * branchingSignUnitary m =
      -branchingOp m hm θ := by
  have hneg : ∀ n : ℕ, (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n = -1 := fun n ↦ by
    rw [← pow_add]
    have h : n + 1 + n = 2 * n + 1 := by omega
    rw [h, pow_succ, pow_mul]
    simp
  apply finOp_ext_basis
  refine fin_branching_cases _ ?_ ?_ ?_ ?_
  · change branchingSignUnitary m
      (branchingOp m hm θ (branchingSignUnitary m (stdBasis (2 * m + 2) ⟨0, by omega⟩))) =
      -(branchingOp m hm θ (stdBasis (2 * m + 2) ⟨0, by omega⟩))
    rw [branchingSignUnitary_basis, map_smul, branchingOp_apply_zero, smul_zero, map_zero, neg_zero]
  · intro j
    change branchingSignUnitary m
      (branchingOp m hm θ
        (branchingSignUnitary m (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩))) =
      -(branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩))
    rw [branchingSignUnitary_basis, map_smul, branchingOp_apply_side, smul_zero, map_zero, neg_zero]
  · intro j
    change branchingSignUnitary m
      (branchingOp m hm θ
        (branchingSignUnitary m (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩))) =
      -(branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩))
    rw [branchingSignUnitary_basis, map_smul]
    have hlj : branchingLayer m ⟨2 * j.val + 2, by omega⟩ = j.val + 1 := by
      simp only [branchingLayer]; split_ifs <;> omega
    rw [hlj]
    by_cases hj0 : j.val = 0
    · have heq : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2, by omega⟩ := by
        ext; dsimp; omega
      rw [heq, branchingOp_apply_main_zero, map_smul, branchingSignUnitary_basis, smul_smul]
      have hl0 : branchingLayer m ⟨0, by omega⟩ = 0 := by simp [branchingLayer]
      rw [hl0, hj0]
      simp
    · let r' : Fin m := ⟨j.val - 1, by omega⟩
      have hr' : r'.val + 1 < m := by simp only [r']; omega
      have heq : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2 * r'.val + 4, by omega⟩ := by
        ext; simp only [r']; omega
      rw [heq, branchingOp_apply_main_succ m hm θ r' hr', map_smul, map_add, map_smul, map_smul,
        branchingSignUnitary_basis, branchingSignUnitary_basis]
      have hl1 : branchingLayer m ⟨2 * r'.val + 1, by omega⟩ = j.val := by
        simp only [branchingLayer, r']; split_ifs <;> omega
      have hl2 : branchingLayer m ⟨2 * r'.val + 2, by omega⟩ = j.val := by
        simp only [branchingLayer, r']; split_ifs <;> omega
      rw [hl1, hl2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have hcomm1 : (-1 : ℂ) ^ (j.val + 1) * ((Real.cos θ : ℂ) * (-1 : ℂ) ^ j.val) =
          -(Real.cos θ : ℂ) := by
        rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ (j.val + 1)) (Real.cos θ : ℂ), mul_assoc,
          hneg j.val, mul_neg_one]
      have hcomm2 : (-1 : ℂ) ^ (j.val + 1) * ((Real.sin θ : ℂ) * (-1 : ℂ) ^ j.val) =
          -(Real.sin θ : ℂ) := by
        rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ (j.val + 1)) (Real.sin θ : ℂ), mul_assoc,
          hneg j.val, mul_neg_one]
      rw [mul_assoc ((-1 : ℂ) ^ (j.val + 1)) (Real.cos θ : ℂ),
        mul_assoc ((-1 : ℂ) ^ (j.val + 1)) (Real.sin θ : ℂ),
        hcomm1, hcomm2, neg_smul, neg_smul, neg_add]
  · change branchingSignUnitary m
      (branchingOp m hm θ
        (branchingSignUnitary m (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩))) =
      -(branchingOp m hm θ (stdBasis (2 * m + 2) ⟨2 * m + 1, by omega⟩))
    rw [branchingSignUnitary_basis, map_smul, branchingOp_apply_top, map_smul, map_add,
      map_smul, map_smul, branchingSignUnitary_basis, branchingSignUnitary_basis]
    have hlt : branchingLayer m ⟨2 * m + 1, by omega⟩ = m + 1 := by simp [branchingLayer]
    have hl1 : branchingLayer m ⟨2 * (m - 1) + 1, by omega⟩ = m := by
      simp only [branchingLayer]; split_ifs <;> omega
    have hl2 : branchingLayer m ⟨2 * (m - 1) + 2, by omega⟩ = m := by
      simp only [branchingLayer]; split_ifs <;> omega
    rw [hlt, hl1, hl2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have hcomm1 : (-1 : ℂ) ^ (m + 1) * ((Real.cos θ : ℂ) * (-1 : ℂ) ^ m) =
        -(Real.cos θ : ℂ) := by
      rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ (m + 1)) (Real.cos θ : ℂ), mul_assoc,
        hneg m, mul_neg_one]
    have hcomm2 : (-1 : ℂ) ^ (m + 1) * ((Real.sin θ : ℂ) * (-1 : ℂ) ^ m) =
        -(Real.sin θ : ℂ) := by
      rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ (m + 1)) (Real.sin θ : ℂ), mul_assoc,
        hneg m, mul_neg_one]
    rw [mul_assoc ((-1 : ℂ) ^ (m + 1)) (Real.cos θ : ℂ),
      mul_assoc ((-1 : ℂ) ^ (m + 1)) (Real.sin θ : ℂ),
      hcomm1, hcomm2, neg_smul, neg_smul, neg_add]

/-- `branchingOp m hm θ` generates all of `FinOp (2 * m + 2)` for `cos θ ≠ 0`, `sin θ ≠ 0`. -/
theorem elemental_branchingOp_eq_top {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    StarAlgebra.elemental ℂ (branchingOp m hm θ) = ⊤ := by
  let S := StarAlgebra.elemental ℂ (branchingOp m hm θ)
  have hW : branchingOp m hm θ ∈ S := StarAlgebra.elemental.self_mem ℂ (branchingOp m hm θ)
  have hWs : star (branchingOp m hm θ) ∈ S := star_mem hW
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hcC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have h0top : matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨2 * m + 1, by omega⟩ ∈ S := by
    have heq : matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨2 * m + 1, by omega⟩ =
        ((Real.sin θ : ℂ) ^ m)⁻¹ • (branchingOp m hm θ ^ (m + 1)) := by
      apply finOp_ext_basis
      refine fin_branching_cases _ ?_ ?_ ?_ ?_
      · rw [matUnit_basis]
        have hne : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne, FunLike.coe_smul, Pi.smul_apply,
          branchingOp_pow_succ_apply_zero, smul_zero]
      · intro j
        rw [matUnit_basis]
        have hne : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne, FunLike.coe_smul, Pi.smul_apply,
          branchingOp_pow_succ_apply_side, smul_zero]
      · intro j
        rw [matUnit_basis]
        have hne : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * j.val + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne, FunLike.coe_smul, Pi.smul_apply, branchingOp_pow_succ_apply_main,
          dite_eq_right (by omega), dite_eq_right (by omega), smul_zero]
      · rw [matUnit_basis, ite_eq_left rfl, FunLike.coe_smul, Pi.smul_apply,
          branchingOp_pow_succ_apply_top, dite_eq_right (by omega), dite_eq_left rfl, smul_smul,
          inv_mul_cancel₀ (pow_ne_zero m hsC), one_smul]
    rw [heq]
    exact S.smul_mem (pow_mem hW (m + 1)) _
  have htop0 : matUnit (2 * m + 2) ⟨2 * m + 1, by omega⟩ ⟨0, by omega⟩ ∈ S := by
    simpa [star_matUnit] using star_mem h0top
  have h00 : matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨0, by omega⟩ ∈ S := by
    have heq : matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨0, by omega⟩ =
        matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨2 * m + 1, by omega⟩ *
        matUnit (2 * m + 2) ⟨2 * m + 1, by omega⟩ ⟨0, by omega⟩ := by rw [matUnit_mul]; simp
    rw [heq]; exact mul_mem h0top htop0
  have htoptop : matUnit (2 * m + 2) ⟨2 * m + 1, by omega⟩ ⟨2 * m + 1, by omega⟩ ∈ S := by
    have heq : matUnit (2 * m + 2) ⟨2 * m + 1, by omega⟩ ⟨2 * m + 1, by omega⟩ =
        matUnit (2 * m + 2) ⟨2 * m + 1, by omega⟩ ⟨0, by omega⟩ *
        matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨2 * m + 1, by omega⟩ := by rw [matUnit_mul]; simp
    rw [heq]; exact mul_mem htop0 h0top
  have hmain_top : ∀ j : Fin m,
      matUnit (2 * m + 2) ⟨2 * j.val + 2, by omega⟩ ⟨2 * m + 1, by omega⟩ ∈ S := by
    intro j
    have heq : matUnit (2 * m + 2) ⟨2 * j.val + 2, by omega⟩ ⟨2 * m + 1, by omega⟩ =
        ((Real.sin θ : ℂ) ^ j.val)⁻¹ •
          (star (branchingOp m hm θ) ^ (j.val + 1) *
            matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨2 * m + 1, by omega⟩) := by
      apply finOp_ext_basis
      intro k
      rw [matUnit_basis, FunLike.coe_smul, Pi.smul_apply]
      change (if (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) = k then
          stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩ else 0) =
        ((Real.sin θ : ℂ) ^ j.val)⁻¹ • (star (branchingOp m hm θ) ^ (j.val + 1))
          (matUnit (2 * m + 2) ⟨0, by omega⟩ ⟨2 * m + 1, by omega⟩ (stdBasis (2 * m + 2) k))
      rw [matUnit_basis]
      by_cases hkt : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) = k
      · rw [ite_eq_left hkt, ite_eq_left hkt, star_branchingOp_pow_succ_apply_zero,
          dite_eq_left j.isLt,
          smul_smul, inv_mul_cancel₀ (pow_ne_zero j.val hsC), one_smul]
      · rw [ite_eq_right hkt, ite_eq_right hkt, map_zero, smul_zero]
    rw [heq]
    exact S.smul_mem (mul_mem (pow_mem hWs (j.val + 1)) h0top) _
  have hside_top : ∀ j : Fin m,
      matUnit (2 * m + 2) ⟨2 * j.val + 1, by omega⟩ ⟨2 * m + 1, by omega⟩ ∈ S := by
    intro j
    let srcIdx : Fin (2 * m + 2) :=
      if h : j.val + 1 < m then ⟨2 * j.val + 4, by omega⟩ else ⟨2 * m + 1, by omega⟩
    have hsrc : matUnit (2 * m + 2) srcIdx ⟨2 * m + 1, by omega⟩ ∈ S := by
      by_cases hj : j.val + 1 < m
      · simp only [srcIdx, hj, ↓reduceDIte]
        have heq : (⟨2 * j.val + 4, by omega⟩ : Fin (2 * m + 2)) =
            ⟨2 * (j.val + 1) + 2, by omega⟩ := by ext; dsimp; omega
        rw [heq]
        exact hmain_top ⟨j.val + 1, hj⟩
      · simp only [srcIdx, hj, ↓reduceDIte]
        exact htoptop
    have hWsrc : branchingOp m hm θ (stdBasis (2 * m + 2) srcIdx) =
        (Real.cos θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩ +
        (Real.sin θ : ℂ) • stdBasis (2 * m + 2) ⟨2 * j.val + 2, by omega⟩ := by
      by_cases hj : j.val + 1 < m
      · simp only [srcIdx, hj, ↓reduceDIte]
        exact branchingOp_apply_main_succ m hm θ j hj
      · simp only [srcIdx, hj, ↓reduceDIte, branchingOp_apply_top]
        have hjeq : m - 1 = j.val := by omega
        simp [hjeq]
    have heq : matUnit (2 * m + 2) ⟨2 * j.val + 1, by omega⟩ ⟨2 * m + 1, by omega⟩ =
        (Real.cos θ : ℂ)⁻¹ •
          (branchingOp m hm θ * matUnit (2 * m + 2) srcIdx ⟨2 * m + 1, by omega⟩ -
            (Real.sin θ : ℂ) •
              matUnit (2 * m + 2) ⟨2 * j.val + 2, by omega⟩ ⟨2 * m + 1, by omega⟩) := by
      apply finOp_ext_basis
      intro k
      rw [matUnit_basis, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
        FunLike.coe_smul, Pi.smul_apply]
      change (if (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) = k then
          stdBasis (2 * m + 2) ⟨2 * j.val + 1, by omega⟩ else 0) =
        (Real.cos θ : ℂ)⁻¹ • (branchingOp m hm θ
            (matUnit (2 * m + 2) srcIdx ⟨2 * m + 1, by omega⟩ (stdBasis (2 * m + 2) k)) -
          (Real.sin θ : ℂ) •
            matUnit (2 * m + 2) ⟨2 * j.val + 2, by omega⟩ ⟨2 * m + 1, by omega⟩
              (stdBasis (2 * m + 2) k))
      rw [matUnit_basis, matUnit_basis]
      by_cases hkt : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) = k
      · rw [ite_eq_left hkt, ite_eq_left hkt, ite_eq_left hkt, hWsrc,
          add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hcC, one_smul]
      · rw [ite_eq_right hkt, ite_eq_right hkt, ite_eq_right hkt,
          map_zero, smul_zero, sub_zero, smul_zero]
    rw [heq]
    exact S.smul_mem (sub_mem (mul_mem hW hsrc) (S.smul_mem (hmain_top j) _)) _
  have hcol : ∀ i : Fin (2 * m + 2),
      matUnit (2 * m + 2) i ⟨2 * m + 1, by omega⟩ ∈ S :=
    fin_branching_cases _ h0top hside_top hmain_top htoptop
  apply top_unique
  intro T _
  rw [finOp_eq_sum_matUnit T]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ S.smul_mem ?_ _
  have heq : matUnit (2 * m + 2) i j =
      matUnit (2 * m + 2) i ⟨2 * m + 1, by omega⟩ *
      star (matUnit (2 * m + 2) j ⟨2 * m + 1, by omega⟩) := by
    rw [star_matUnit, matUnit_mul]
    simp
  rw [heq]
  exact mul_mem (hcol i) (star_mem (hcol j))

/-- High-dimensional irreducible Level-2 quantum-mixing `BoundedSystem` on `FinOp (2 * m + 2)`
for every `m ≥ 1` (`N = 2m + 2 = 4, 6, 8, 10, ...`, `causalDepth = m + 2`) and `θ ∈ (0, π / 2)`. -/
noncomputable def branchingMixingModel (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) : BoundedSystem.{0} where
  Alg := FinOp (2 * m + 2)
  cstar := inferInstance
  partialOrder := CStarAlgebra.spectralOrder (FinOp (2 * m + 2))
  starOrdered := CStarAlgebra.spectralOrderedRing (FinOp (2 * m + 2))
  nontrivial := finOp_nontrivial (2 * m + 2)
  fwd := branchingOp m hm θ
  flipAut :=
    conjStarAlgEquiv (branchingFlipUnitary m θ) (branchingFlipUnitary_mul_self m θ)
      (star_branchingFlipUnitary m θ)
  flipAut_involutive x := by
    change branchingFlipUnitary m θ *
      (branchingFlipUnitary m θ * x * branchingFlipUnitary m θ) *
      branchingFlipUnitary m θ = x
    calc
      branchingFlipUnitary m θ * (branchingFlipUnitary m θ * x * branchingFlipUnitary m θ) *
          branchingFlipUnitary m θ
        = (branchingFlipUnitary m θ * branchingFlipUnitary m θ) * x *
            (branchingFlipUnitary m θ * branchingFlipUnitary m θ) := by simp only [mul_assoc]
      _ = x := by rw [branchingFlipUnitary_mul_self, one_mul, mul_one]
  flipAut_fwd := branchingFlipUnitary_conj_branchingOp m hm θ
  signAut :=
    conjStarAlgEquiv (branchingSignUnitary m) (branchingSignUnitary_mul_self m)
      (star_branchingSignUnitary m)
  signAut_involutive x := by
    change branchingSignUnitary m * (branchingSignUnitary m * x * branchingSignUnitary m) *
      branchingSignUnitary m = x
    calc
      branchingSignUnitary m * (branchingSignUnitary m * x * branchingSignUnitary m) *
          branchingSignUnitary m
        = (branchingSignUnitary m * branchingSignUnitary m) * x *
            (branchingSignUnitary m * branchingSignUnitary m) := by simp only [mul_assoc]
      _ = x := by rw [branchingSignUnitary_mul_self, one_mul, mul_one]
  signAut_fwd := branchingSignUnitary_conj_branchingOp m hm θ
  uniform_scale := by
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
    have hs1 : Real.sin θ ≤ 1 := by
      have hsq := Real.sin_sq_add_cos_sq θ
      nlinarith
    refine ⟨Real.sin θ, hs, fun k hk ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k =>
        have hkm : k ≤ m := by
          by_contra hgt
          push Not at hgt
          apply hk
          have hadd : (m + 2) + (k + 1 - (m + 2)) = k + 1 := by omega
          rw [← hadd, pow_add, branchingOp_pow_nilpotent, zero_mul]
        rw [norm_branchingOp_pow_succ hm hs hkm, pow_succ]
        nlinarith [pow_nonneg hs.le k]
  power_scaled_partial_isometry k := by
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
    cases k with
    | zero => simp
    | succ k =>
        by_cases hkm : k ≤ m
        · rw [norm_branchingOp_pow_succ hm hs hkm, branchingOp_pow_succ_scaled_pi]
        · have hadd : (m + 2) + (k + 1 - (m + 2)) = k + 1 := by omega
          have h0 : branchingOp m hm θ ^ (k + 1) = 0 := by
            rw [← hadd, pow_add, branchingOp_pow_nilpotent, zero_mul]
          rw [h0]
          simp
  trivial_center := finOp_trivial_center
  generated := by
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
    exact elemental_branchingOp_eq_top hm hc.ne' hs.ne'
  acyclic z := by
    let inv : FinOp (2 * m + 2) := ∑ k ∈ Finset.range (m + 2), (z • branchingOp m hm θ) ^ k
    have hnil : (z • branchingOp m hm θ) ^ (m + 2) = 0 := by
      rw [smul_pow, branchingOp_pow_nilpotent, smul_zero]
    have h1 : (1 - z • branchingOp m hm θ) * inv = 1 := by
      have h := mul_neg_geom_sum (z • branchingOp m hm θ) (m + 2)
      rwa [hnil, sub_zero] at h
    have h2 : inv * (1 - z • branchingOp m hm θ) = 1 := by
      have h := geom_sum_mul_neg (z • branchingOp m hm θ) (m + 2)
      rwa [hnil, sub_zero] at h
    exact ⟨⟨1 - z • branchingOp m hm θ, inv, h1, h2⟩, rfl⟩

/-- `(branchingMixingModel m hm θ hθ).causalDepth = m + 2`. -/
theorem branchingMixingModel_causalDepth (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (branchingMixingModel m hm θ hθ).causalDepth = m + 2 := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  apply le_antisymm
  · have h0 : (branchingMixingModel m hm θ hθ).fwd ^ (m + 2) = 0 :=
      branchingOp_pow_nilpotent m hm θ
    exact @Nat.find_min' (fun d ↦ (branchingMixingModel m hm θ hθ).fwd ^ d = 0)
      (Classical.decPred _) (branchingMixingModel m hm θ hθ).isNilpotent_fwd (m + 2) h0
  · by_contra hlt
    push Not at hlt
    have h1 : 1 ≤ (branchingMixingModel m hm θ hθ).causalDepth :=
      (branchingMixingModel m hm θ hθ).one_le_causalDepth
    have hpow : branchingOp m hm θ ^ (branchingMixingModel m hm θ hθ).causalDepth = 0 :=
      (branchingMixingModel m hm θ hθ).fwd_pow_causalDepth
    let k : ℕ := (branchingMixingModel m hm θ hθ).causalDepth - 1
    have hk : k + 1 = (branchingMixingModel m hm θ hθ).causalDepth := by omega
    have hkm : k ≤ m := by omega
    rw [← hk] at hpow
    exact branchingOp_pow_succ_ne_zero hm hs hkm hpow

/-- Non-commuting source and target projections for every `m ≥ 1` (`N = 2m + 2`) and
`θ ∈ (0, π / 2)`. -/
theorem branchingMixingModel_not_commute_proj (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    ¬ Commute ((branchingMixingModel m hm θ hθ).sourceProj 1)
      ((branchingMixingModel m hm θ hθ).targetProj 1) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
  have hs1 : Real.sin θ < 1 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    nlinarith
  have h2ne : (branchingMixingModel m hm θ hθ).fwd ^ 2 ≠ 0 :=
    branchingOp_pow_succ_ne_zero hm hs hm
  have hlt : ‖branchingOp m hm θ ^ 2‖ < ‖branchingOp m hm θ‖ ^ 2 := by
    have h1 : ‖branchingOp m hm θ‖ = 1 := by
      simpa [pow_one] using norm_branchingOp_pow_succ hm hs (Nat.zero_le m)
    have h2 : ‖branchingOp m hm θ ^ 2‖ = Real.sin θ := by
      simpa [pow_one] using norm_branchingOp_pow_succ hm hs hm
    rw [h1, h2, one_pow]
    exact hs1
  rcases (branchingMixingModel m hm θ hθ).quantum_mixing_dichotomy with h0 | heq | hnc
  · exact absurd h0 h2ne
  · exact absurd heq hlt.ne
  · exact hnc

/-- Explicit 6-node depth-4 irreducible Level-2 quantum-mixing model (`N = 6`, `d = 4`). -/
noncomputable abbrev branching6Model (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) : BoundedSystem.{0} :=
  branchingMixingModel 2 (by omega) θ hθ

/-- Explicit 8-node depth-5 irreducible Level-2 quantum-mixing model (`N = 8`, `d = 5`). -/
noncomputable abbrev branching8Model (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) : BoundedSystem.{0} :=
  branchingMixingModel 3 (by omega) θ hθ

/-- Explicit 10-node depth-6 irreducible Level-2 quantum-mixing model (`N = 10`, `d = 6`). -/
noncomputable abbrev branching10Model (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) : BoundedSystem.{0} :=
  branchingMixingModel 4 (by omega) θ hθ

end BoundedSystem
