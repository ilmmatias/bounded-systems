module

public import BoundedSystem.Foliation
public import BoundedSystem.LocalNet
public import BoundedSystem.ChainModels
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module derives the causal growth and branching mechanism of a `BoundedSystem` `B`:

- Every `B : BoundedSystem` has non-vanishing initial sink and source layers
  (`B.pastLayerProj 0 ≠ 0`, `B.futureLayerProj 0 ≠ 0`), together with the two-sided exponential
  amplitude envelope `c ^ k ≤ ‖B.fwd ^ k‖ ≤ ‖B.fwd‖ ^ k` for `k < B.causalDepth`.
- Intrinsic causal-horizon filtration `B.pastHorizon k := B.pastLayerNet.region (range k)` forms a
  monotone filtration from `B.pastHorizon 0 = ⊥` to `B.pastHorizon B.causalDepth = ⊤`, with strict
  initial growth `B.pastHorizon 0 < B.pastHorizon 1` equivalent to non-commutativity of `B.Alg`.
- Orthogonal step-splitting (`fwd_step_orthogonal_split`) and 2-step branching fraction
  `B.branchingFraction = 1 - ‖B.fwd ^ 2‖ ^ 2 / ‖B.fwd‖ ^ 4 ∈ [0, 1]`.
- Multi-step survival ratio `B.survivalRatio k = ‖B.fwd ^ k‖ ^ 2 / ‖B.fwd‖ ^ (2 * k) ∈ [0, 1]`
  (submultiplicative `σ_{j+k} ≤ σ_j * σ_k`) and intrinsic branching-rate functional
  `B.branchingRate k = -Real.log (B.survivalRatio k)` (non-negative and superadditive for
  `j + k < B.causalDepth`), evaluated explicitly on `chainModel` (`σ_k = 1`, rate `0`), together
  with the finite-depth Fekete lower bound and depth-independent propagator mass-gap bounds.
-/

@[expose] public section

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- No bounded system can have `B.sourceProj 1 = 1` (otherwise `B.fwd` would be a scaled isometry,
contradicting nilpotency at `B.causalDepth`). -/
theorem sourceProj_one_ne_one : B.sourceProj 1 ≠ 1 := by
  intro h1
  by_cases hf : B.fwd = 0
  · have hs0 : B.sourceProj 1 = 0 := by simp [sourceProj, hf]
    rw [hs0] at h1
    exact zero_ne_one h1
  · have hnorm : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
    have hsq : ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hnorm)
    have hbf : B.bwd * B.fwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
      have hsp : (((‖B.fwd‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B.bwd * B.fwd) = 1 := by
        simpa [sourceProj] using h1
      have hmul := congrArg (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • ·) hsp
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hnorm),
        Complex.ofReal_one, one_smul] at hmul
      exact hmul
    have hpow : ∀ k : ℕ, B.bwd ^ k * B.fwd ^ k = (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) ^ k) • (1 : B.Alg) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          B.bwd ^ (k + 1) * B.fwd ^ (k + 1)
            = B.bwd ^ k * (B.bwd * B.fwd) * B.fwd ^ k := by
                rw [pow_succ, pow_succ']; simp only [mul_assoc]
          _ = B.bwd ^ k * (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) * B.fwd ^ k := by rw [hbf]
          _ = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (B.bwd ^ k * B.fwd ^ k) := by
                rw [mul_smul_comm, mul_one, smul_mul_assoc]
          _ = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • ((((‖B.fwd‖ ^ 2 : ℝ) : ℂ) ^ k) • (1 : B.Alg)) := by
                rw [ih]
          _ = (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) ^ (k + 1)) • (1 : B.Alg) := by
                rw [smul_smul, ← pow_succ']
    have hd := hpow B.causalDepth
    rw [B.fwd_pow_causalDepth, mul_zero] at hd
    have hzero : (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) ^ B.causalDepth) • (1 : B.Alg) = 0 := hd.symm
    rcases smul_eq_zero.mp hzero with hc | h10
    · exact pow_ne_zero B.causalDepth hsq hc
    · exact one_ne_zero h10

/-- Every bounded system has a non-empty past boundary slice `B.pastLayerProj 0 ≠ 0`. -/
theorem pastLayerProj_zero_ne_zero : B.pastLayerProj 0 ≠ 0 := by
  intro h0
  rw [pastLayerProj, B.sourceProj_zero, sub_eq_zero] at h0
  exact B.sourceProj_one_ne_one h0.symm

/-- Every bounded system has a non-empty future boundary slice `B.futureLayerProj 0 ≠ 0`. -/
theorem futureLayerProj_zero_ne_zero : B.futureLayerProj 0 ≠ 0 := by
  intro h0
  have h1 := congrArg B.flipAut h0
  rw [B.flipAut_futureLayerProj 0, map_zero] at h1
  exact B.pastLayerProj_zero_ne_zero h1

/-- Submultiplicative upper bound `‖B.fwd ^ k‖ ≤ ‖B.fwd‖ ^ k` for every `k : ℕ`. -/
theorem norm_fwd_pow_le (k : ℕ) : ‖B.fwd ^ k‖ ≤ ‖B.fwd‖ ^ k := by
  cases k with
  | zero => simp
  | succ k => exact norm_pow_le' B.fwd (Nat.succ_pos k)

/-- Two-sided exponential amplitude envelope on all active causal steps `k < B.causalDepth`. -/
theorem exists_exp_bounds_norm_fwd_pow :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, k < B.causalDepth →
      c ^ k ≤ ‖B.fwd ^ k‖ ∧ ‖B.fwd ^ k‖ ≤ ‖B.fwd‖ ^ k := by
  rcases B.uniform_scale with ⟨c, hc, hlow⟩
  refine ⟨c, hc, fun k hk ↦ ⟨hlow k (B.fwd_pow_ne_zero_of_lt_causalDepth hk), B.norm_fwd_pow_le k⟩⟩

/-- The internal algebra of observables accessible within the first `k` past causal layers. -/
noncomputable def pastHorizon (k : ℕ) : StarSubalgebra ℂ B.Alg :=
  B.pastLayerNet.region (Finset.range k)

theorem pastHorizon_mono : Monotone B.pastHorizon :=
  fun _ _ hle ↦ B.pastLayerNet.isotone (Finset.range_mono hle)

@[simp]
theorem pastHorizon_zero : B.pastHorizon 0 = ⊥ := by
  rw [pastHorizon, Finset.range_zero, B.pastLayerNet_empty]

@[simp]
theorem pastHorizon_causalDepth : B.pastHorizon B.causalDepth = ⊤ :=
  B.pastLayerNet_range_causalDepth

/-- The initial causal horizon grows strictly beyond the scalar algebra
(`B.pastHorizon 0 < B.pastHorizon 1`) if and only if `B.Alg` is non-commutative. -/
theorem pastHorizon_zero_lt_one_iff :
    B.pastHorizon 0 < B.pastHorizon 1 ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · intro hlt
    by_contra hall
    push Not at hall
    have htop0 : B.pastHorizon 0 = ⊤ := top_unique fun x _ ↦ by
      rcases B.exists_smul_one_iff_commute.mpr hall x with ⟨c, rfl⟩
      exact (B.pastHorizon 0).smul_mem (B.pastHorizon 0).one_mem c
    rw [htop0] at hlt
    exact not_top_lt hlt
  · intro hnc
    have hf : B.fwd ≠ 0 := B.exists_not_commute_iff_fwd_ne_zero.mp hnc
    refine lt_of_le_of_ne (B.pastHorizon_mono (Nat.zero_le 1)) ?_
    intro heq
    have hmem1 : B.pastLayerProj 0 ∈ B.pastHorizon 1 := by
      have hr : Finset.range 1 = {0} := by decide
      rw [pastHorizon, hr]
      exact B.pastLayerProj_mem_pastLayerNet 0
    rw [← heq] at hmem1
    have hloc : B.pastHorizon 0 = B.localizedSubalgebra 0 B.isProjection_zero := by
      rw [pastHorizon, Finset.range_zero]
      exact B.localizedSubalgebra_congr (B.isProjection_pastRegionProj ∅) B.isProjection_zero
        B.pastRegionProj_empty
    rw [hloc] at hmem1
    rcases hmem1 with ⟨c, hc, _⟩
    rw [sub_zero, one_mul] at hc
    have hsq : B.pastLayerProj 0 * B.pastLayerProj 0 = B.pastLayerProj 0 :=
      B.pastLayerProj_mul_self 0
    rw [hc, smul_mul_smul_comm, mul_one] at hsq
    have hzero : (c * c - c) • (1 : B.Alg) = 0 := by
      rw [sub_smul, hsq, sub_self]
    have hcc : c * c - c = 0 := (smul_eq_zero.mp hzero).resolve_right one_ne_zero
    have h01 : c = 0 ∨ c = 1 := by
      have hfac : c * (c - 1) = 0 := by linear_combination hcc
      rcases mul_eq_zero.mp hfac with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h01 with rfl | rfl
    · rw [zero_smul] at hc
      exact B.pastLayerProj_zero_ne_zero hc
    · rw [one_smul, pastLayerProj, B.sourceProj_zero] at hc
      have hs0 : B.sourceProj 1 = 0 := sub_eq_self.mp hc
      have hmul := B.fwd_pow_mul_sourceProj 1
      rw [pow_one, hs0, mul_zero] at hmul
      exact hf hmul.symm

/-- `B.fwd` acting on the active subspace `P_{k+1}` splits orthogonally into its continuing piece
inside `P_k` and its branching-off piece in `1 - P_k`. -/
theorem fwd_step_orthogonal_split (k : ℕ) :
    star (B.fwd * B.sourceProj (k + 1)) * (B.fwd * B.sourceProj (k + 1)) =
      star (B.sourceProj k * B.fwd * B.sourceProj (k + 1)) *
        (B.sourceProj k * B.fwd * B.sourceProj (k + 1)) +
      star ((1 - B.sourceProj k) * B.fwd * B.sourceProj (k + 1)) *
        ((1 - B.sourceProj k) * B.fwd * B.sourceProj (k + 1)) := by
  have hPk := B.isProjection_sourceProj k
  have hPkc := hPk.complement
  have hP1 := B.isProjection_sourceProj (k + 1)
  have hcont : star (B.sourceProj k * B.fwd * B.sourceProj (k + 1)) *
      (B.sourceProj k * B.fwd * B.sourceProj (k + 1)) =
      B.sourceProj (k + 1) * star B.fwd * B.sourceProj k * B.fwd * B.sourceProj (k + 1) := by
    rw [star_mul, star_mul, hPk.2.star_eq, hP1.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc (B.sourceProj k) (B.sourceProj k), hPk.1]
  have hterm : star ((1 - B.sourceProj k) * B.fwd * B.sourceProj (k + 1)) *
      ((1 - B.sourceProj k) * B.fwd * B.sourceProj (k + 1)) =
      B.sourceProj (k + 1) * star B.fwd * (1 - B.sourceProj k) * B.fwd * B.sourceProj (k + 1) := by
    rw [star_mul, star_mul, hPkc.2.star_eq, hP1.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc (1 - B.sourceProj k) (1 - B.sourceProj k), hPkc.1]
  rw [hcont, hterm, star_mul, hP1.2.star_eq]
  noncomm_ring

/-- Intrinsic 2-step branching fraction `β(B) = 1 - ‖B.fwd ^ 2‖ ^ 2 / ‖B.fwd‖ ^ 4 ∈ [0, 1]`
(automatically equals `1` when `B.fwd = 0` since `0 / 0 = 0` in `ℝ`). -/
noncomputable def branchingFraction : ℝ :=
  1 - ‖B.fwd ^ 2‖ ^ 2 / ‖B.fwd‖ ^ 4

theorem branchingFraction_nonneg : 0 ≤ B.branchingFraction := by
  unfold branchingFraction
  by_cases hf : B.fwd = 0
  · simp [hf]
  · have hpos : 0 < ‖B.fwd‖ ^ 4 := pow_pos (norm_pos_iff.mpr hf) 4
    have hle : ‖B.fwd ^ 2‖ ^ 2 ≤ ‖B.fwd‖ ^ 4 := by
      have h1 : ‖B.fwd ^ 2‖ ≤ ‖B.fwd‖ ^ 2 := B.norm_fwd_pow_le 2
      have h2 : ‖B.fwd ^ 2‖ ^ 2 ≤ (‖B.fwd‖ ^ 2) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (B.fwd ^ 2), sq_nonneg ‖B.fwd‖]) h1
      simpa [← pow_mul] using h2
    have hdiv : ‖B.fwd ^ 2‖ ^ 2 / ‖B.fwd‖ ^ 4 ≤ 1 := (div_le_one hpos).mpr hle
    linarith

theorem branchingFraction_le_one : B.branchingFraction ≤ 1 := by
  unfold branchingFraction
  have hnn : 0 ≤ ‖B.fwd ^ 2‖ ^ 2 / ‖B.fwd‖ ^ 4 := by positivity
  linarith

/-- `B.branchingFraction = 1` holds if and only if `B.Alg` satisfies Wagner's quadratic commutator
identity. -/
theorem branchingFraction_eq_one_iff :
    B.branchingFraction = 1 ↔ ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [B.commute_sq_commutator_iff_fwd_sq_eq_zero]
  unfold branchingFraction
  constructor
  · intro h1
    by_cases hf : B.fwd = 0
    · simp [hf]
    · have hpos : 0 < ‖B.fwd‖ ^ 4 := pow_pos (norm_pos_iff.mpr hf) 4
      have hdiv0 : ‖B.fwd ^ 2‖ ^ 2 / ‖B.fwd‖ ^ 4 = 0 := by linarith
      have hnum0 : ‖B.fwd ^ 2‖ ^ 2 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hpos.ne'
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnum0)
  · intro h2
    rw [h2, norm_zero, zero_pow (by norm_num), zero_div, sub_zero]

/-- `B.branchingFraction < 1` holds if and only if `B.Alg` violates Wagner's quadratic commutator
identity. -/
theorem branchingFraction_lt_one_iff :
    B.branchingFraction < 1 ↔ ∃ x y z : B.Alg, ¬ Commute ((x * y - y * x) ^ 2) z := by
  have hlt : B.branchingFraction < 1 ↔ B.branchingFraction ≠ 1 :=
    ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne B.branchingFraction_le_one hne⟩
  rw [hlt, ne_eq, B.branchingFraction_eq_one_iff]
  push Not
  rfl

/-- Every bounded system satisfies either `B.fwd ^ 2 = 0`, zero branching
(`B.branchingFraction = 0`), or genuine quantum mixing
(`¬ Commute (B.sourceProj 1) (B.targetProj 1)`). -/
theorem branchingFraction_dichotomy :
    B.fwd ^ 2 = 0 ∨ B.branchingFraction = 0 ∨ ¬ Commute (B.sourceProj 1) (B.targetProj 1) := by
  rcases B.quantum_mixing_dichotomy with h2 | hnorm | hnc
  · exact Or.inl h2
  · by_cases hf : B.fwd = 0
    · exact Or.inl (by rw [hf, zero_pow (by norm_num)])
    · refine Or.inr (Or.inl ?_)
      unfold branchingFraction
      rw [hnorm]
      have hpos : ‖B.fwd‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hf)
      have h4 : (‖B.fwd‖ ^ 2) ^ 2 = ‖B.fwd‖ ^ 4 := by ring
      rw [h4, div_self hpos, sub_self]
  · exact Or.inr (Or.inr hnc)

/-- `k`-step survival ratio `σ_k(B) = ‖B.fwd ^ k‖ ^ 2 / ‖B.fwd‖ ^ (2 * k) ∈ [0, 1]`. -/
noncomputable def survivalRatio (k : ℕ) : ℝ :=
  ‖B.fwd ^ k‖ ^ 2 / ‖B.fwd‖ ^ (2 * k)

@[simp]
theorem survivalRatio_zero : B.survivalRatio 0 = 1 := by
  simp [survivalRatio]

/-- `B.survivalRatio 1 = 1` holds if and only if `B.Alg` is non-commutative. -/
theorem survivalRatio_one_eq_one_iff :
    B.survivalRatio 1 = 1 ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  rw [B.exists_not_commute_iff_fwd_ne_zero]
  unfold survivalRatio
  constructor
  · intro h1 hf
    simp [hf] at h1
  · intro hf
    have hpos : ‖B.fwd‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
    simpa [pow_one] using div_self hpos

theorem survivalRatio_two : B.survivalRatio 2 = 1 - B.branchingFraction := by
  unfold survivalRatio branchingFraction
  ring

theorem survivalRatio_nonneg (k : ℕ) : 0 ≤ B.survivalRatio k := by
  unfold survivalRatio
  positivity

theorem survivalRatio_le_one (k : ℕ) : B.survivalRatio k ≤ 1 := by
  cases k with
  | zero => rw [B.survivalRatio_zero]
  | succ k =>
    unfold survivalRatio
    by_cases hf : B.fwd = 0
    · rw [hf, zero_pow (Nat.succ_ne_zero k), norm_zero, zero_pow (by norm_num), zero_div]
      exact zero_le_one
    · have hpos : 0 < ‖B.fwd‖ ^ (2 * (k + 1)) := pow_pos (norm_pos_iff.mpr hf) _
      have h1 : ‖B.fwd ^ (k + 1)‖ ≤ ‖B.fwd‖ ^ (k + 1) := B.norm_fwd_pow_le (k + 1)
      have h2 : ‖B.fwd ^ (k + 1)‖ ^ 2 ≤ (‖B.fwd‖ ^ (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖B.fwd‖ ^ (k + 1)) ^ 2 = ‖B.fwd‖ ^ (2 * (k + 1)) := by
        rw [← pow_mul, mul_comm]
      rw [h3] at h2
      exact (div_le_one hpos).mpr h2

theorem survivalRatio_pos_of_lt_causalDepth {k : ℕ} (hk : k < B.causalDepth) :
    0 < B.survivalRatio k := by
  cases k with
  | zero => rw [B.survivalRatio_zero]; exact zero_lt_one
  | succ k =>
    unfold survivalRatio
    have hne : B.fwd ^ (k + 1) ≠ 0 := B.fwd_pow_ne_zero_of_lt_causalDepth hk
    have hf : B.fwd ≠ 0 := by
      intro h0
      exact hne (by rw [h0, zero_pow (Nat.succ_ne_zero k)])
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (pow_pos (norm_pos_iff.mpr hf) _)

theorem survivalRatio_eq_zero_of_causalDepth_le {k : ℕ} (hk : B.causalDepth ≤ k) :
    B.survivalRatio k = 0 := by
  unfold survivalRatio
  rw [B.fwd_pow_eq_zero_of_causalDepth_le hk, norm_zero, zero_pow (by norm_num), zero_div]

/-- Submultiplicativity of the multi-step survival ratio `σ_{j+k}(B) ≤ σ_j(B) * σ_k(B)` for all
`j, k : ℕ`. -/
theorem survivalRatio_add_le (j k : ℕ) :
    B.survivalRatio (j + k) ≤ B.survivalRatio j * B.survivalRatio k := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_add, B.survivalRatio_zero, one_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [add_zero, B.survivalRatio_zero, mul_one]
  by_cases hf : B.fwd = 0
  · have hjk : B.fwd ^ (j + k) = 0 := by rw [hf, zero_pow (by omega)]
    unfold survivalRatio
    rw [hjk, norm_zero, zero_pow (by norm_num), zero_div]
    positivity
  · unfold survivalRatio
    have hpos : 0 < ‖B.fwd‖ ^ (2 * j) * ‖B.fwd‖ ^ (2 * k) :=
      mul_pos (pow_pos (norm_pos_iff.mpr hf) _) (pow_pos (norm_pos_iff.mpr hf) _)
    have hden : ‖B.fwd‖ ^ (2 * (j + k)) = ‖B.fwd‖ ^ (2 * j) * ‖B.fwd‖ ^ (2 * k) := by
      rw [mul_add, pow_add]
    rw [hden, ← mul_div_mul_comm]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have hmul : ‖B.fwd ^ (j + k)‖ ≤ ‖B.fwd ^ j‖ * ‖B.fwd ^ k‖ := by
      rw [pow_add]
      exact norm_mul_le _ _
    have hsq : ‖B.fwd ^ (j + k)‖ ^ 2 ≤ (‖B.fwd ^ j‖ * ‖B.fwd ^ k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmul 2
    simpa [mul_pow] using hsq

/-- Intrinsic cumulative branching-rate functional `-log (σ_k(B)) ≥ 0`. -/
noncomputable def branchingRate (k : ℕ) : ℝ :=
  -Real.log (B.survivalRatio k)

@[simp]
theorem branchingRate_zero : B.branchingRate 0 = 0 := by
  simp [branchingRate]

theorem branchingRate_nonneg (k : ℕ) : 0 ≤ B.branchingRate k := by
  unfold branchingRate
  have hle := Real.log_nonpos (B.survivalRatio_nonneg k) (B.survivalRatio_le_one k)
  linarith

/-- Superadditivity of the intrinsic branching rate on all active causal steps
`j + k < B.causalDepth`. -/
theorem branchingRate_superadditive {j k : ℕ} (hjk : j + k < B.causalDepth) :
    B.branchingRate j + B.branchingRate k ≤ B.branchingRate (j + k) := by
  unfold branchingRate
  have hj : 0 < B.survivalRatio j := B.survivalRatio_pos_of_lt_causalDepth (by omega)
  have hk : 0 < B.survivalRatio k := B.survivalRatio_pos_of_lt_causalDepth (by omega)
  have hpos : 0 < B.survivalRatio (j + k) := B.survivalRatio_pos_of_lt_causalDepth hjk
  have hlog : Real.log (B.survivalRatio (j + k)) ≤
      Real.log (B.survivalRatio j * B.survivalRatio k) :=
    Real.log_le_log hpos (B.survivalRatio_add_le j k)
  rw [Real.log_mul hj.ne' hk.ne'] at hlog
  linarith

/-- Whenever `B.sourceProj j` and `B.targetProj k` commute on an active step `j + k < d`, the
survival ratio is strictly multiplicative (`σ_{j+k} = σ_j * σ_k`). -/
theorem survivalRatio_add_eq_of_commute_proj {j k : ℕ} (hjk : j + k < B.causalDepth)
    (hcomm : Commute (B.sourceProj j) (B.targetProj k)) :
    B.survivalRatio (j + k) = B.survivalRatio j * B.survivalRatio k := by
  have hne : B.fwd ^ (j + k) ≠ 0 := B.fwd_pow_ne_zero_of_lt_causalDepth hjk
  have hnorm : ‖B.fwd ^ (j + k)‖ = ‖B.fwd ^ j‖ * ‖B.fwd ^ k‖ :=
    (B.fwd_pow_add_eq_zero_or_norm_eq_of_commute_proj hcomm).resolve_left hne
  unfold survivalRatio
  rw [hnorm, mul_pow, mul_add, pow_add, mul_div_mul_comm]

/-- Whenever `B.sourceProj j` and `B.targetProj k` commute on an active step `j + k < d`, the
intrinsic branching rate is strictly additive. -/
theorem branchingRate_add_eq_of_commute_proj {j k : ℕ} (hjk : j + k < B.causalDepth)
    (hcomm : Commute (B.sourceProj j) (B.targetProj k)) :
    B.branchingRate (j + k) = B.branchingRate j + B.branchingRate k := by
  unfold branchingRate
  have hj : 0 < B.survivalRatio j := B.survivalRatio_pos_of_lt_causalDepth (by omega)
  have hk : 0 < B.survivalRatio k := B.survivalRatio_pos_of_lt_causalDepth (by omega)
  rw [B.survivalRatio_add_eq_of_commute_proj hjk hcomm, Real.log_mul hj.ne' hk.ne']
  ring

/-- Strict superadditivity of `B.branchingRate` at `(j, k)` forces non-commutativity of
`B.sourceProj j` and `B.targetProj k`. -/
theorem not_commute_proj_of_branchingRate_lt {j k : ℕ} (hjk : j + k < B.causalDepth)
    (hlt : B.branchingRate j + B.branchingRate k < B.branchingRate (j + k)) :
    ¬ Commute (B.sourceProj j) (B.targetProj k) := by
  intro hcomm
  exact hlt.ne (B.branchingRate_add_eq_of_commute_proj hjk hcomm).symm

theorem chainModel_branchingFraction (n : ℕ) (hn : 3 ≤ n) [NeZero n] :
    (chainModel n).branchingFraction = 0 := by
  unfold branchingFraction
  have h1 : ‖(chainModel n).fwd‖ = 1 :=
    (by simpa [pow_one] using norm_chainOp_pow (n := n) (m := 1) (by omega) : ‖chainOp n‖ = 1)
  have h2 : ‖(chainModel n).fwd ^ 2‖ = 1 :=
    (norm_chainOp_pow (n := n) (m := 2) (by omega) : ‖chainOp n ^ 2‖ = 1)
  rw [h1, h2]
  norm_num

theorem chainModel_survivalRatio {n k : ℕ} [NeZero n] (hk : k < n) :
    (chainModel n).survivalRatio k = 1 := by
  cases k with
  | zero => exact (chainModel n).survivalRatio_zero
  | succ k =>
    unfold survivalRatio
    have h1 : ‖(chainModel n).fwd‖ = 1 :=
      (by simpa [pow_one] using norm_chainOp_pow (n := n) (m := 1) (by omega) : ‖chainOp n‖ = 1)
    have hk' : ‖(chainModel n).fwd ^ (k + 1)‖ = 1 :=
      (norm_chainOp_pow (n := n) (m := k + 1) hk : ‖chainOp n ^ (k + 1)‖ = 1)
    rw [h1, hk']
    norm_num

theorem chainModel_branchingRate {n k : ℕ} [NeZero n] (hk : k < n) :
    (chainModel n).branchingRate k = 0 := by
  rw [branchingRate, chainModel_survivalRatio hk, Real.log_one, neg_zero]

/-- Repeated superadditivity of `B.branchingRate` on multiples `q * m < B.causalDepth`. -/
theorem mul_branchingRate_le {q m : ℕ} (hqm : q * m < B.causalDepth) :
    (q : ℝ) * B.branchingRate m ≤ B.branchingRate (q * m) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hle : q * m ≤ (q + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ q)
    have hadd : (q + 1) * m = q * m + m := by ring
    have hsup := B.branchingRate_superadditive (j := q * m) (k := m) (by omega)
    rw [hadd]
    push_cast
    linarith [ih (by omega)]

/-- Finite-depth Fekete inequality bounding the intensive branching rate `B.branchingRate k / k`
from below by `(1 - m / k) * (B.branchingRate m / m)` for active steps `0 < k < B.causalDepth`. -/
theorem branchingRate_div_ge_of_pos {m k : ℕ} (hm : 0 < m) (hk0 : 0 < k)
    (hk : k < B.causalDepth) :
    (1 - (m : ℝ) / (k : ℝ)) * (B.branchingRate m / (m : ℝ)) ≤
      B.branchingRate k / (k : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hdiv : (k / m) * m + k % m = k := by
    rw [mul_comm]
    exact Nat.div_add_mod k m
  have hqm_lt : (k / m) * m < B.causalDepth := by omega
  have hsup := B.branchingRate_superadditive (j := (k / m) * m) (k := k % m) (by omega)
  rw [hdiv] at hsup
  have hq_le : ((k / m : ℕ) : ℝ) * B.branchingRate m ≤ B.branchingRate k := by
    linarith [B.mul_branchingRate_le hqm_lt, B.branchingRate_nonneg (k % m)]
  have hmod_lt : k % m < m := Nat.mod_lt k hm
  have hkm_nat : k < (k / m) * m + m := by omega
  have hkm_real : (k : ℝ) - (m : ℝ) ≤ ((k / m : ℕ) : ℝ) * (m : ℝ) := by
    have hcast : (k : ℝ) < (((k / m) * m + m : ℕ) : ℝ) := Nat.cast_lt.mpr hkm_nat
    push_cast at hcast
    linarith
  have hrate_nn : 0 ≤ B.branchingRate m := B.branchingRate_nonneg m
  have hmul_le : ((k : ℝ) - (m : ℝ)) * B.branchingRate m ≤
      (((k / m : ℕ) : ℝ) * (m : ℝ)) * B.branchingRate m :=
    mul_le_mul_of_nonneg_right hkm_real hrate_nn
  have hlhs : (1 - (m : ℝ) / (k : ℝ)) * (B.branchingRate m / (m : ℝ)) =
      ((k : ℝ) - (m : ℝ)) * B.branchingRate m / ((k : ℝ) * (m : ℝ)) := by
    field_simp [hm_pos.ne', hk_pos.ne']
  have hmid : (((k / m : ℕ) : ℝ) * (m : ℝ)) * B.branchingRate m / ((k : ℝ) * (m : ℝ)) =
      ((k / m : ℕ) : ℝ) * B.branchingRate m / (k : ℝ) := by
    field_simp [hm_pos.ne', hk_pos.ne']
  calc
    (1 - (m : ℝ) / (k : ℝ)) * (B.branchingRate m / (m : ℝ))
      = ((k : ℝ) - (m : ℝ)) * B.branchingRate m / ((k : ℝ) * (m : ℝ)) := hlhs
    _ ≤ (((k / m : ℕ) : ℝ) * (m : ℝ)) * B.branchingRate m / ((k : ℝ) * (m : ℝ)) :=
        div_le_div_of_nonneg_right hmul_le (mul_pos hk_pos hm_pos).le
    _ = ((k / m : ℕ) : ℝ) * B.branchingRate m / (k : ℝ) := hmid
    _ ≤ B.branchingRate k / (k : ℝ) := div_le_div_of_nonneg_right hq_le hk_pos.le

/-- Every bounded system has a finite non-negative upper bound on its active intensive branching
rates `B.branchingRate k / k`. -/
theorem exists_branchingRate_div_le :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ k : ℕ, 0 < k → k < B.causalDepth → B.branchingRate k / (k : ℝ) ≤ M := by
  refine ⟨∑ j ∈ Finset.range B.causalDepth, B.branchingRate j,
    Finset.sum_nonneg fun j _ ↦ B.branchingRate_nonneg j, fun k hk0 hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have hdiv : B.branchingRate k / (k : ℝ) ≤ B.branchingRate k :=
    div_le_self (B.branchingRate_nonneg k) hk1
  have hle : B.branchingRate k ≤ ∑ j ∈ Finset.range B.causalDepth, B.branchingRate j :=
    Finset.single_le_sum (fun j _ ↦ B.branchingRate_nonneg j) (Finset.mem_range.mpr hk)
  exact hdiv.trans hle

/-- Exponential identity expressing `‖B.fwd ^ m‖` via `‖B.fwd‖ ^ m` and `B.branchingRate m` on all
active causal steps `m < B.causalDepth`. -/
theorem norm_fwd_pow_eq_mul_exp_branchingRate {m : ℕ} (hmd : m < B.causalDepth) :
    ‖B.fwd ^ m‖ = ‖B.fwd‖ ^ m * Real.exp (-B.branchingRate m / 2) := by
  cases m with
  | zero => simp
  | succ m =>
    have hpos : 0 < B.survivalRatio (m + 1) := B.survivalRatio_pos_of_lt_causalDepth hmd
    have hne : B.fwd ^ (m + 1) ≠ 0 := B.fwd_pow_ne_zero_of_lt_causalDepth hmd
    have hf : B.fwd ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_pow (Nat.succ_ne_zero m)])
    have hfn : 0 < ‖B.fwd‖ ^ (2 * (m + 1)) := pow_pos (norm_pos_iff.mpr hf) _
    have hexp : Real.exp (-B.branchingRate (m + 1)) = B.survivalRatio (m + 1) := by
      rw [branchingRate, neg_neg, Real.exp_log hpos]
    have hsq :
        ‖B.fwd ^ (m + 1)‖ ^ 2 =
          (‖B.fwd‖ ^ (m + 1) * Real.exp (-B.branchingRate (m + 1) / 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℝ) * (-B.branchingRate (m + 1) / 2) = -B.branchingRate (m + 1) := by
        push_cast; ring
      rw [h2, hexp, survivalRatio]
      have hpow : (‖B.fwd‖ ^ (m + 1)) ^ 2 = ‖B.fwd‖ ^ (2 * (m + 1)) := by
        rw [← pow_mul, mul_comm]
      rw [hpow, mul_div_cancel₀ _ hfn.ne']
    have hnn1 : 0 ≤ ‖B.fwd ^ (m + 1)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖B.fwd‖ ^ (m + 1) * Real.exp (-B.branchingRate (m + 1) / 2) :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
    nlinarith

/-- Whenever `‖z‖ * ‖B.fwd‖ < Real.exp (B.branchingRate m / (2 * m))` at an active step
`0 < m < B.causalDepth`, the `m`-step block contraction `‖z‖ ^ m * ‖B.fwd ^ m‖ < 1` holds. -/
theorem mul_norm_pow_lt_one_of_lt_exp_branchingRate {m : ℕ} (hm : 0 < m)
    (hmd : m < B.causalDepth) {z : ℂ}
    (hz : ‖z‖ * ‖B.fwd‖ < Real.exp (B.branchingRate m / (2 * (m : ℝ)))) :
    ‖z‖ ^ m * ‖B.fwd ^ m‖ < 1 := by
  rw [B.norm_fwd_pow_eq_mul_exp_branchingRate hmd, ← mul_assoc, ← mul_pow]
  have hpow : (‖z‖ * ‖B.fwd‖) ^ m < (Real.exp (B.branchingRate m / (2 * (m : ℝ)))) ^ m :=
    pow_lt_pow_left₀ hz (mul_nonneg (norm_nonneg z) (norm_nonneg _)) hm.ne'
  rw [← Real.exp_nat_mul] at hpow
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : (m : ℝ) * (B.branchingRate m / (2 * (m : ℝ))) = B.branchingRate m / 2 := by
    field_simp [hm_ne]
  rw [harg] at hpow
  have hmul := mul_lt_mul_of_pos_right hpow (Real.exp_pos (-B.branchingRate m / 2))
  rw [← Real.exp_add] at hmul
  have hzero : B.branchingRate m / 2 + -B.branchingRate m / 2 = 0 := by ring
  simpa [hzero] using hmul

/-- Propagator mass-gap bound in terms of the branching rate `B.branchingRate m` at any active step
`0 < m < B.causalDepth`, independent of `B.causalDepth`. -/
theorem norm_fwdPropagator_le_of_branchingRate {m : ℕ} (hm : 0 < m)
    (hmd : m < B.causalDepth) {z : ℂ}
    (hz : ‖z‖ * ‖B.fwd‖ < Real.exp (B.branchingRate m / (2 * (m : ℝ)))) :
    ‖B.fwdPropagator z‖ ≤
      (∑ r ∈ Finset.range m, (‖z‖ * ‖B.fwd‖) ^ r) *
        (1 - (‖z‖ * ‖B.fwd‖) ^ m * Real.exp (-B.branchingRate m / 2))⁻¹ := by
  have hlt := B.mul_norm_pow_lt_one_of_lt_exp_branchingRate hm hmd hz
  have hle := B.norm_fwdPropagator_le_of_mul_norm_pow_lt_one hm hlt
  have heq : ‖z‖ ^ m * ‖B.fwd ^ m‖ = (‖z‖ * ‖B.fwd‖) ^ m * Real.exp (-B.branchingRate m / 2) := by
    rw [B.norm_fwd_pow_eq_mul_exp_branchingRate hmd, ← mul_assoc, ← mul_pow]
  rw [heq] at hle hlt
  have hsum : ∑ r ∈ Finset.range m, ‖z‖ ^ r * ‖B.fwd ^ r‖ ≤
      ∑ r ∈ Finset.range m, (‖z‖ * ‖B.fwd‖) ^ r := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (B.norm_fwd_pow_le r) (pow_nonneg (norm_nonneg z) r)
  exact hle.trans (mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr (sub_pos.mpr hlt).le))

/-- Any strictly positive branching rate `0 < B.branchingRate m` at an active step `0 < m` bounds
`B.fwdPropagator z` at the critical coupling `‖z‖ * ‖B.fwd‖ = 1` independently of causal depth. -/
theorem norm_fwdPropagator_critical_le_of_branchingRate_pos {m : ℕ} (hm : 0 < m)
    (hmd : m < B.causalDepth) (hpos : 0 < B.branchingRate m) {z : ℂ}
    (hz : ‖z‖ * ‖B.fwd‖ = 1) :
    ‖B.fwdPropagator z‖ ≤ (m : ℝ) * (1 - Real.exp (-B.branchingRate m / 2))⁻¹ := by
  have hlt : ‖z‖ * ‖B.fwd‖ < Real.exp (B.branchingRate m / (2 * (m : ℝ))) := by
    rw [hz]
    exact Real.one_lt_exp_iff.mpr (div_pos hpos (mul_pos two_pos (Nat.cast_pos.mpr hm)))
  have h := B.norm_fwdPropagator_le_of_branchingRate hm hmd hlt
  simpa [hz] using h

end BoundedSystem
