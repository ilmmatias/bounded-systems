module

public import BoundedSystem.TracialUniqueness
public import BoundedSystem.DelayedDiamondModels
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central

/-!
This module proves the large-depth continuum-limit convergence theorems for intrinsic intensive
observables and spectral moments along the infinite `BoundedSystem` families:

- Intensive branching-rate limits as causal depth grows (`0` on `chainModel`, bulk rate
  `-2 * Real.log (Real.sin θ) > 0` on `branchingMixingModel`, and boundary-only rate `0` on
  `delayedDiamondModel`).
- Exact tracial identification `(chainModel n).tracial = finOpTracePosMap n`, exact linear
  horizon-volume profile `(chainModel n).horizonVolume k = k / n`, and convergence of fractional
  horizon volume `⌊x * n⌋₊` to `x ∈ [0, 1]` as `n → ∞`.
- Exact continuum spectral-moment convergence on `chainModel n`, where for every `k : ℕ`,
  `(chainModel (n + 1)).tracial ((chainModel (n + 1)).symGen ^ (2 * k))` converges to the
  1D arcsine/Chebyshev moment `Nat.centralBinom k` (`(2k)! / (k!)²`) as `n → ∞`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open Filter

namespace BoundedSystem

/-- On `chainModel n`, the intensive branching rate vanishes identically for every step `k < n`. -/
theorem chainModel_intensive_branchingRate_tendsto :
    Tendsto (fun n : ℕ ↦ (chainModel (n + 2)).branchingRate (n + 1) / ((n + 1 : ℕ) : ℝ))
      atTop (nhds 0) := by
  have hzero : (fun n : ℕ ↦ (chainModel (n + 2)).branchingRate (n + 1) / ((n + 1 : ℕ) : ℝ)) =
      fun _ ↦ 0 := by
    ext n
    rw [chainModel_branchingRate (n := n + 2) (k := n + 1) (by omega), zero_div]
  rw [hzero]
  exact tendsto_const_nhds

/-- On `branchingMixingModel`, the intensive branching rate per step converges to the strictly
positive bulk mixing density `-2 * Real.log (Real.sin θ)` as depth grows. -/
theorem branchingMixingModel_intensive_branchingRate_tendsto (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    Tendsto
      (fun m : ℕ ↦
        (branchingMixingModel (m + 1) (by omega) θ hθ).branchingRate (m + 2) / ((m + 2 : ℕ) : ℝ))
      atTop (nhds (-2 * Real.log (Real.sin θ))) := by
  have heq : (fun m : ℕ ↦
        (branchingMixingModel (m + 1) (by omega) θ hθ).branchingRate (m + 2) /
          ((m + 2 : ℕ) : ℝ)) =
      fun m : ℕ ↦ (1 - ((m + 2 : ℕ) : ℝ)⁻¹) * (-2 * Real.log (Real.sin θ)) := by
    ext m
    have hbr := branchingMixingModel_branchingRate (m + 1) (by omega) θ hθ (k := m + 1) le_rfl
    have hpos : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hbr]
    push_cast
    field_simp
    ring
  rw [heq]
  have hinv : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2)
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m + 2 : ℕ) : ℝ)⁻¹) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  simpa using h1.mul_const (-2 * Real.log (Real.sin θ))

/-- On `delayedDiamondModel`, mixing occurs only at the boundary step `m + 2`, so the intensive
branching rate per step converges to `0` as depth grows. -/
theorem delayedDiamondModel_intensive_branchingRate_tendsto (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    Tendsto
      (fun m : ℕ ↦ (delayedDiamondModel m θ hθ).branchingRate (m + 2) / ((m + 2 : ℕ) : ℝ))
      atTop (nhds 0) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
  have hconst : ∀ m : ℕ,
      (delayedDiamondModel m θ hθ).branchingRate (m + 2) = -2 * Real.log (Real.cos θ) := by
    intro m
    unfold branchingRate
    rw [delayedDiamondModel_survivalRatio_top m θ hθ, Real.log_pow]
    push_cast
    ring
  have hinv : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2)
  have hmul : Tendsto (fun m : ℕ ↦ (-2 * Real.log (Real.cos θ)) * ((m + 2 : ℕ) : ℝ)⁻¹)
      atTop (nhds ((-2 * Real.log (Real.cos θ)) * 0)) :=
    tendsto_const_nhds.mul hinv
  rw [mul_zero] at hmul
  simpa only [hconst, div_eq_mul_inv] using hmul

/-- On `chainModel n`, the canonical tracial state `tracial` coincides with `finOpTracePosMap n`. -/
theorem chainModel_tracial_eq (n : ℕ) [NeZero n] (T : FinOp n) :
    (chainModel n).tracial T = finOpTracePosMap n T :=
  finOp_tracial_unique (chainModel n).tracial.toLinearMap (chainModel n).tracial_one
    (chainModel n).tracial_mul_comm T

private def asFinOp {n : ℕ} [NeZero n] (T : (chainModel n).Alg) : FinOp n := T

private theorem chainModel_sourceProj_basis (n : ℕ) [NeZero n] (k : ℕ) (x : Fin n) :
    asFinOp ((chainModel n).sourceProj k) (stdBasis n x) =
      if k ≤ x.val then stdBasis n x else 0 := by
  by_cases hkn : k < n
  · change ((((‖chainOp n ^ k‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) •
      (star (chainOp n) ^ k * chainOp n ^ k)) (stdBasis n x) = _
    rw [norm_chainOp_pow hkn, one_pow, inv_one, Complex.ofReal_one, one_smul]
    change (star (chainOp n) ^ k) ((chainOp n ^ k) (stdBasis n x)) = _
    rw [chainOp_pow_basis]
    split_ifs with hkx
    · rw [star_chainOp_pow_basis, dite_eq_left (by dsimp only; omega)]
      exact congrArg (stdBasis n) (Fin.ext (by dsimp only; omega))
    · rw [map_zero]
  · have h0 : (chainModel n).sourceProj k = 0 :=
      (chainModel n).sourceProj_eq_zero_of_causalDepth_le (by
        rw [chainModel_causalDepth]; omega)
    rw [h0]
    change (0 : FinOp n) (stdBasis n x) = _
    rw [zero_apply, ite_eq_right (by omega)]

/-- On `chainModel n`, the `k`-th past causal-layer projection is the rank-1 projection
`matUnit n ⟨k, hk⟩ ⟨k, hk⟩`. -/
theorem chainModel_pastLayerProj (n : ℕ) [NeZero n] {k : ℕ} (hk : k < n) :
    (chainModel n).pastLayerProj k = matUnit n ⟨k, hk⟩ ⟨k, hk⟩ := by
  apply finOp_ext_basis
  intro x
  change (asFinOp ((chainModel n).sourceProj k) -
      asFinOp ((chainModel n).sourceProj (k + 1))) (stdBasis n x) = _
  rw [sub_apply, chainModel_sourceProj_basis, chainModel_sourceProj_basis, matUnit_basis]
  by_cases hkx : x.val = k
  · have hxe : (⟨k, hk⟩ : Fin n) = x := Fin.ext hkx.symm
    rw [ite_eq_left (by omega), ite_eq_right (by omega), sub_zero, ite_eq_left hxe, hxe]
  · have hne : (⟨k, hk⟩ : Fin n) ≠ x := fun h ↦ hkx (congrArg Fin.val h).symm
    rw [ite_eq_right hne]
    by_cases hle : k ≤ x.val
    · rw [ite_eq_left hle, ite_eq_left (by omega), sub_self]
    · rw [ite_eq_right hle, ite_eq_right (by omega), sub_self]

/-- On `chainModel n`, the `k`-th cumulative horizon volume equals `k / n` for every `k ≤ n`. -/
theorem chainModel_horizonVolume (n : ℕ) [NeZero n] {k : ℕ} (hk : k ≤ n) :
    (chainModel n).horizonVolume k = (k : ℝ) / (n : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < n := by omega
    rw [horizonVolume_succ, ih (by omega), chainModel_pastLayerProj n hlt,
      chainModel_tracial_eq n]
    have htr : finOpTracePosMap n (matUnit n ⟨k, hlt⟩ ⟨k, hlt⟩) = (n : ℂ)⁻¹ := by
      change (n : ℂ)⁻¹ *
        ∑ i : Fin n, ⟪stdBasis n i, matUnit n ⟨k, hlt⟩ ⟨k, hlt⟩ (stdBasis n i)⟫_ℂ = (n : ℂ)⁻¹
      rw [Finset.sum_eq_single ⟨k, hlt⟩]
      · rw [matUnit_basis, ite_eq_left rfl, inner_stdBasis, ite_eq_left rfl, mul_one]
      · intro i _ hne
        rw [matUnit_basis, ite_eq_right hne.symm, inner_zero_right]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [htr]
    have hre : ((n : ℂ)⁻¹).re = (n : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hre, Nat.cast_succ, add_div, one_div]

/-- For every fractional cut `x ∈ [0, 1]`, `(chainModel (n + 1)).horizonVolume ⌊x * (n + 1)⌋₊`
converges to `x` as `n → ∞`. -/
theorem chainModel_horizonVolume_tendsto {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun n : ℕ ↦ (chainModel (n + 1)).horizonVolume ⌊x * ((n + 1 : ℕ) : ℝ)⌋₊)
      atTop (nhds x) := by
  have hle : ∀ n : ℕ, ⌊x * ((n + 1 : ℕ) : ℝ)⌋₊ ≤ n + 1 := by
    intro n
    exact Nat.floor_le_of_le (by
      have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith)
  have hlower : ∀ n : ℕ,
      x - ((n + 1 : ℕ) : ℝ)⁻¹ ≤
        (chainModel (n + 1)).horizonVolume ⌊x * ((n + 1 : ℕ) : ℝ)⌋₊ := by
    intro n
    rw [chainModel_horizonVolume (n + 1) (hle n)]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hlt := Nat.lt_floor_add_one (x * ((n + 1 : ℕ) : ℝ))
    rw [sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hpos]
    linarith
  have hupper : ∀ n : ℕ,
      (chainModel (n + 1)).horizonVolume ⌊x * ((n + 1 : ℕ) : ℝ)⌋₊ ≤ x := by
    intro n
    rw [chainModel_horizonVolume (n + 1) (hle n)]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    rw [div_le_iff₀ hpos]
    exact Nat.floor_le (mul_nonneg hx0 hpos.le)
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  have hlow_lim : Tendsto (fun n : ℕ ↦ x - ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds x) := by
    simpa using tendsto_const_nhds.sub hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds hlower hupper

private def walkCount : ℕ → ℤ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | m + 1, d => walkCount m (d - 1) + walkCount m (d + 1)

private theorem walkCount_eq_zero_of_lt {m : ℕ} {d : ℤ} (h : (m : ℤ) < |d|) :
    walkCount m d = 0 := by
  induction m generalizing d with
  | zero =>
    have hd : d ≠ 0 := by
      intro h0; subst h0; simp at h
    simp [walkCount, hd]
  | succ m ih =>
    rw [walkCount, ih, ih]
    · have : (m : ℤ) < |d + 1| := by
        rcases le_or_gt 0 d with h0 | h0
        · rw [abs_of_nonneg h0] at h
          rw [abs_of_nonneg (by omega)]
          omega
        · rw [abs_of_neg h0] at h
          rw [abs_of_neg (by omega)]
          omega
      exact this
    · have : (m : ℤ) < |d - 1| := by
        rcases le_or_gt 0 d with h0 | h0
        · rw [abs_of_nonneg h0] at h
          rw [abs_of_nonneg (by omega)]
          omega
        · rw [abs_of_neg h0] at h
          rw [abs_of_neg (by omega)]
          omega
      exact this

private theorem walkCount_eq_choose :
    ∀ (m a b : ℕ), m = a + b → walkCount m ((a : ℤ) - (b : ℤ)) = Nat.choose (a + b) a
  | 0, a, b, h => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [walkCount]
  | m + 1, 0, b, h => by
    have hb : b = m + 1 := by omega
    subst hb
    rw [walkCount, walkCount_eq_zero_of_lt (by rw [abs_of_neg (by omega)]; omega), zero_add]
    have h1 : ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) + 1 = ((0 : ℕ) : ℤ) - (m : ℤ) := by omega
    rw [h1, walkCount_eq_choose m 0 m (by omega)]
    simp
  | m + 1, a + 1, 0, h => by
    have hm : m = a := by omega
    subst m
    rw [walkCount]
    have h0 : walkCount a (((a + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + 1) = 0 :=
      walkCount_eq_zero_of_lt (by rw [abs_of_pos (by omega)]; omega)
    have h1 : ((a + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 = (a : ℤ) - ((0 : ℕ) : ℤ) := by omega
    rw [h0, add_zero, h1, walkCount_eq_choose a a 0 (by omega)]
    simp
  | m + 1, a + 1, b + 1, h => by
    rw [walkCount]
    have h1 : ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) - 1 = (a : ℤ) - ((b + 1 : ℕ) : ℤ) :=
      by omega
    have h2 : ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) - (b : ℤ) :=
      by omega
    rw [h1, h2, walkCount_eq_choose m a (b + 1) (by omega),
      walkCount_eq_choose m (a + 1) b (by omega)]
    have hsum : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
    have hsum1 : a + (b + 1) = a + b + 1 := by omega
    have hsum2 : (a + 1) + b = a + b + 1 := by omega
    rw [hsum, hsum1, hsum2, Nat.choose_succ_succ (a + b + 1) a]

private theorem chainModel_symGen_interior_basis (n : ℕ) [NeZero n] (x : Fin n)
    (hx0 : 0 < x.val) (hxn : x.val + 1 < n) :
    asFinOp (chainModel n).symGen (stdBasis n x) =
      stdBasis n ⟨x.val - 1, by omega⟩ + stdBasis n ⟨x.val + 1, hxn⟩ := by
  change (chainOp n + star (chainOp n)) (stdBasis n x) = _
  rw [add_apply, chainOp_basis, star_chainOp_basis,
    dite_eq_left hx0, dite_eq_left hxn]

private theorem inner_chainModel_symGen_pow_interior (n : ℕ) [NeZero n] :
    ∀ (m : ℕ) (i j : Fin n), m ≤ j.val → j.val + m < n →
      ⟪stdBasis n i, asFinOp ((chainModel n).symGen ^ m) (stdBasis n j)⟫_ℂ =
        (walkCount m ((i.val : ℤ) - (j.val : ℤ)) : ℂ)
  | 0, i, j, _, _ => by
    rw [pow_zero]
    change ⟪stdBasis n i, stdBasis n j⟫_ℂ = _
    rw [inner_stdBasis]
    by_cases hij : i = j
    · subst hij; simp [walkCount]
    · have hne : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := fun h0 ↦ hij (Fin.ext (by omega))
      simp [walkCount, hij, hne]
  | m + 1, i, j, hj0, hjn => by
    rw [pow_succ]
    change ⟪stdBasis n i, asFinOp ((chainModel n).symGen ^ m)
      (asFinOp (chainModel n).symGen (stdBasis n j))⟫_ℂ = _
    rw [chainModel_symGen_interior_basis n j (by omega) (by omega), map_add, inner_add_right,
      inner_chainModel_symGen_pow_interior n m i ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega),
      inner_chainModel_symGen_pow_interior n m i ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega)]
    dsimp only
    have h1 : (i.val : ℤ) - ((j.val - 1 : ℕ) : ℤ) = ((i.val : ℤ) - (j.val : ℤ)) + 1 := by omega
    have h2 : (i.val : ℤ) - ((j.val + 1 : ℕ) : ℤ) = ((i.val : ℤ) - (j.val : ℤ)) - 1 := by omega
    rw [h1, h2, walkCount, Nat.cast_add, add_comm]

private theorem norm_chainModel_symGen_le (n : ℕ) [NeZero n] :
    ‖(chainModel n).symGen‖ ≤ 2 := by
  have h1 : ‖chainOp n‖ ≤ 1 := by
    by_cases hn : 1 < n
    · rw [show chainOp n = chainOp n ^ 1 from (pow_one _).symm, norm_chainOp_pow hn]
    · have hn1 : n = 1 := by have := NeZero.pos n; omega
      subst hn1
      have h0 : chainOp 1 = 0 := by simpa using chainOp_pow_eq_zero 1
      rw [h0, norm_zero]
      norm_num
  have h2 : ‖star (chainOp n)‖ ≤ 1 := by rw [norm_star]; exact h1
  calc
    ‖(chainModel n).symGen‖ = ‖chainOp n + star (chainOp n)‖ := rfl
    _ ≤ ‖chainOp n‖ + ‖star (chainOp n)‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- For every `k : ℕ`, the normalized `2k`-th moment of `symGen` converges to the 1D
arcsine/Chebyshev moment `Nat.centralBinom k` as causal depth `n → ∞`. -/
theorem chainModel_symGen_even_moment_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (chainModel (n + 1)).tracial ((chainModel (n + 1)).symGen ^ (2 * k)))
      atTop (nhds (Nat.centralBinom k : ℂ)) := by
  have hcb : walkCount (2 * k) 0 = Nat.centralBinom k := by
    have h := walkCount_eq_choose (2 * k) k k (by omega)
    simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using h
  have hbound : ∀ n : ℕ,
      ‖(chainModel (n + 1)).tracial ((chainModel (n + 1)).symGen ^ (2 * k)) -
        (Nat.centralBinom k : ℂ)‖ ≤
      ((4 * k : ℕ) : ℝ) * (2 ^ (2 * k) + (Nat.centralBinom k : ℝ)) * (((n + 1 : ℕ) : ℝ)⁻¹) := by
    intro n
    rw [chainModel_tracial_eq (n + 1) ((chainModel (n + 1)).symGen ^ (2 * k))]
    let S : FinOp (n + 1) := asFinOp ((chainModel (n + 1)).symGen ^ (2 * k))
    change ‖(((n + 1 : ℕ) : ℂ)⁻¹) *
        (∑ i : Fin (n + 1), ⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ) -
        (Nat.centralBinom k : ℂ)‖ ≤ _
    have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hdiff : (((n + 1 : ℕ) : ℂ)⁻¹) *
          (∑ i : Fin (n + 1), ⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ) -
          (Nat.centralBinom k : ℂ) =
        (((n + 1 : ℕ) : ℂ)⁻¹) *
          ∑ i : Fin (n + 1),
            (⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ -
              (Nat.centralBinom k : ℂ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    let Bset : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < 2 * k ∨ n + 1 ≤ i.val + 2 * k
    have hsum_eq :
        ∑ i : Fin (n + 1),
          (⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ - (Nat.centralBinom k : ℂ)) =
        ∑ i ∈ Bset,
          (⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ - (Nat.centralBinom k : ℂ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have hnot : ¬ (i.val < 2 * k ∨ n + 1 ≤ i.val + 2 * k) := by
        intro h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have h1 : 2 * k ≤ i.val := by omega
      have h2 : i.val + 2 * k < n + 1 := by omega
      dsimp only [S]
      rw [inner_chainModel_symGen_pow_interior (n + 1) (2 * k) i i h1 h2, sub_self, hcb, sub_self]
    have hterm_le : ∀ i ∈ Bset,
        ‖⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ - (Nat.centralBinom k : ℂ)‖ ≤
        2 ^ (2 * k) + (Nat.centralBinom k : ℝ) := by
      intro i _
      have hnorm_op : ‖S‖ ≤ (2 : ℝ) ^ (2 * k) := by
        calc
          ‖S‖ = ‖(chainModel (n + 1)).symGen ^ (2 * k)‖ := rfl
          _ ≤ ‖(chainModel (n + 1)).symGen‖ ^ (2 * k) := norm_pow_le _ _
          _ ≤ 2 ^ (2 * k) :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_chainModel_symGen_le (n + 1)) (2 * k)
      have hnorm_in :
          ‖⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ‖ ≤ (2 : ℝ) ^ (2 * k) := by
        calc
          ‖⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ‖
            ≤ ‖stdBasis (n + 1) i‖ * ‖S (stdBasis (n + 1) i)‖ := norm_inner_le_norm _ _
          _ ≤ ‖stdBasis (n + 1) i‖ * (‖S‖ * ‖stdBasis (n + 1) i‖) :=
              mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
          _ = ‖S‖ := by rw [norm_stdBasis, one_mul, mul_one]
          _ ≤ 2 ^ (2 * k) := hnorm_op
      calc
        ‖⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ - (Nat.centralBinom k : ℂ)‖
          ≤ ‖⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ‖ +
            ‖(Nat.centralBinom k : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 ^ (2 * k) + (Nat.centralBinom k : ℝ) := by
            rw [Complex.norm_natCast]
            linarith
    have hcard_le : Bset.card ≤ 4 * k := by
      let B1 : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < 2 * k
      let B2 : Finset (Fin (n + 1)) :=
        Finset.univ.filter fun i : Fin (n + 1) ↦ n + 1 ≤ i.val + 2 * k
      have hsub : Bset ⊆ B1 ∪ B2 := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
      have hc1 : B1.card ≤ 2 * k := by
        have hinj : B1.card ≤ (Finset.range (2 * k)).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        simpa using hinj
      have hc2 : B2.card ≤ 2 * k := by
        have hinj : B2.card ≤ (Finset.range (2 * k)).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin (n + 1) ↦ n - i.val) (fun i hi ↦ ?_)
            (fun a _ b _ h ↦ Fin.ext (by dsimp only at h; omega))
          have hlt := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (by dsimp only; omega)
        simpa using hinj
      calc
        Bset.card ≤ (B1 ∪ B2).card := Finset.card_le_card hsub
        _ ≤ B1.card + B2.card := Finset.card_union_le B1 B2
        _ ≤ 2 * k + 2 * k := Nat.add_le_add hc1 hc2
        _ = 4 * k := by omega
    have hsum_le :
        ‖∑ i : Fin (n + 1),
          (⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ - (Nat.centralBinom k : ℂ))‖ ≤
        ((4 * k : ℕ) : ℝ) * (2 ^ (2 * k) + (Nat.centralBinom k : ℝ)) := by
      rw [hsum_eq]
      calc
        ‖∑ i ∈ Bset,
            (⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ - (Nat.centralBinom k : ℂ))‖
          ≤ ∑ i ∈ Bset,
              ‖⟪stdBasis (n + 1) i, S (stdBasis (n + 1) i)⟫_ℂ -
                (Nat.centralBinom k : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Bset, (2 ^ (2 * k) + (Nat.centralBinom k : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = (Bset.card : ℝ) * (2 ^ (2 * k) + (Nat.centralBinom k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((4 * k : ℕ) : ℝ) * (2 ^ (2 * k) + (Nat.centralBinom k : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
    rw [mul_comm (((n + 1 : ℕ) : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_right hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto
      (fun n : ℕ ↦ ((4 * k : ℕ) : ℝ) * (2 ^ (2 * k) + (Nat.centralBinom k : ℝ)) *
        (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hinv
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

end BoundedSystem
