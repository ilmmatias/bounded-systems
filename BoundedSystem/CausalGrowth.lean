module

public import BoundedSystem.Foliation
public import BoundedSystem.LocalNet
public import BoundedSystem.ChainModels
public import BoundedSystem.BranchMixingModels
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module formalizes the intrinsic, single-system causal growth and branching mechanism forced
by Axioms 1–5 without any external growth law, oracle, or cross-system comparison:

- Mandatory boundary: every non-trivial `B : BoundedSystem` (`B.fwd ≠ 0`) has non-vanishing
  initial sink and source layers (`B.pastLayerProj 0 ≠ 0`, `B.futureLayerProj 0 ≠ 0`), together
  with the two-sided exponential amplitude envelope `c ^ k ≤ ‖B.fwd ^ k‖ ≤ ‖B.fwd‖ ^ k` for
  `k < B.causalDepth`.
- Intrinsic causal-horizon growth inside `B`: `B.pastHorizon k := B.pastLayerNet.region (range k)`
  forms a monotone filtration from `B.pastHorizon 0 = ⊥` to `B.pastHorizon B.causalDepth = ⊤`,
  with strict initial growth `B.pastHorizon 0 < B.pastHorizon 1` whenever `B.fwd ≠ 0`.
- Orthogonal step-splitting (`fwd_step_orthogonal_split`) and 2-step branching fraction
  `B.branchingFraction = 1 - ‖B.fwd ^ 2‖ ^ 2 / ‖B.fwd‖ ^ 4 ∈ [0, 1]`.
- Multi-step survival ratio `B.survivalRatio k = ‖B.fwd ^ k‖ ^ 2 / ‖B.fwd‖ ^ (2 * k) ∈ [0, 1]`
  (submultiplicative: `σ_{j+k} ≤ σ_j * σ_k`) and intrinsic branching-rate functional
  `B.branchingRate k = -Real.log (B.survivalRatio k)` (non-negative and superadditive for
  `j + k < B.causalDepth`), evaluated explicitly on `chainModel` (`σ_k = 1`, rate `0`) and
  `branchingMixingModel` (`σ_{k+1} = (sin θ)^(2k)`, constant rate `-2 * k * log (sin θ)`).
-/

@[expose] public section

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- No non-trivial bounded system can have `B.sourceProj 1 = 1` (otherwise `B.fwd` would be a
scaled isometry, contradicting nilpotency at `B.causalDepth`). -/
theorem sourceProj_one_ne_one_of_fwd_ne_zero (hf : B.fwd ≠ 0) : B.sourceProj 1 ≠ 1 := by
  intro h1
  have hnorm : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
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

/-- Every non-trivial bounded system has a non-empty past boundary slice `B.pastLayerProj 0 ≠ 0`. -/
theorem pastLayerProj_zero_ne_zero (hf : B.fwd ≠ 0) : B.pastLayerProj 0 ≠ 0 := by
  intro h0
  rw [pastLayerProj, B.sourceProj_zero, sub_eq_zero] at h0
  exact B.sourceProj_one_ne_one_of_fwd_ne_zero hf h0.symm

/-- Every non-trivial bounded system has a non-empty future boundary slice
`B.futureLayerProj 0 ≠ 0`. -/
theorem futureLayerProj_zero_ne_zero (hf : B.fwd ≠ 0) : B.futureLayerProj 0 ≠ 0 := by
  intro h0
  have h1 := congrArg B.flipAut h0
  rw [B.flipAut_futureLayerProj 0, map_zero] at h1
  exact B.pastLayerProj_zero_ne_zero hf h1

/-- Submultiplicative upper bound `‖B.fwd ^ k‖ ≤ ‖B.fwd‖ ^ k` for every `k : ℕ`. -/
theorem norm_fwd_pow_le (k : ℕ) : ‖B.fwd ^ k‖ ≤ ‖B.fwd‖ ^ k := by
  cases k with
  | zero => simp
  | succ k => exact norm_pow_le' B.fwd (Nat.succ_pos k)

/-- Exact two-sided exponential amplitude envelope on all active causal steps
`k < B.causalDepth`. -/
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

/-- In any non-trivial bounded system (`B.fwd ≠ 0`), the initial causal horizon grows strictly
beyond the scalar algebra: `B.pastHorizon 0 < B.pastHorizon 1`. -/
theorem pastHorizon_zero_lt_one (hf : B.fwd ≠ 0) : B.pastHorizon 0 < B.pastHorizon 1 := by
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
    exact B.pastLayerProj_zero_ne_zero hf hc
  · rw [one_smul, pastLayerProj, B.sourceProj_zero] at hc
    have hs0 : B.sourceProj 1 = 0 := sub_eq_self.mp hc
    have hmul := B.fwd_pow_mul_sourceProj 1
    rw [pow_one, hs0, mul_zero] at hmul
    exact hf hmul.symm

/-- Orthogonal step-splitting identity: `B.fwd` acting on the active subspace `P_{k+1}` splits
orthogonally into its continuing piece inside `P_k` and its branching-off piece in `1 - P_k`. -/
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

theorem branchingFraction_eq_one_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) :
    B.branchingFraction = 1 := by
  unfold branchingFraction
  rw [h2, norm_zero, zero_pow (by norm_num), zero_div, sub_zero]

theorem branchingFraction_lt_one_iff (hf : B.fwd ≠ 0) :
    B.branchingFraction < 1 ↔ B.fwd ^ 2 ≠ 0 := by
  unfold branchingFraction
  have hpos : 0 < ‖B.fwd‖ ^ 4 := pow_pos (norm_pos_iff.mpr hf) 4
  constructor
  · intro hlt h2
    rw [h2, norm_zero, zero_pow (by norm_num), zero_div, sub_zero] at hlt
    exact lt_irrefl 1 hlt
  · intro h2
    have hnum : 0 < ‖B.fwd ^ 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
    have hdiv : 0 < ‖B.fwd ^ 2‖ ^ 2 / ‖B.fwd‖ ^ 4 := div_pos hnum hpos
    linarith

/-- Unconditional commuting/mixing branching dichotomy: every bounded system satisfies either
`B.fwd ^ 2 = 0`, zero branching (`B.branchingFraction = 0`), or genuine quantum mixing
(`¬ Commute (B.sourceProj 1) (B.targetProj 1)`). -/
theorem branchingFraction_dichotomy :
    B.fwd ^ 2 = 0 ∨ B.branchingFraction = 0 ∨ ¬ Commute (B.sourceProj 1) (B.targetProj 1) := by
  by_cases hcomm : Commute (B.sourceProj 1) (B.targetProj 1)
  · rcases B.fwd_sq_eq_zero_or_norm_fwd_sq_eq_of_commute_proj hcomm with h2 | hnorm
    · exact Or.inl h2
    · by_cases hf : B.fwd = 0
      · exact Or.inl (by rw [hf, zero_pow (by norm_num)])
      · refine Or.inr (Or.inl ?_)
        unfold branchingFraction
        rw [hnorm]
        have hpos : ‖B.fwd‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hf)
        have h4 : (‖B.fwd‖ ^ 2) ^ 2 = ‖B.fwd‖ ^ 4 := by ring
        rw [h4, div_self hpos, sub_self]
  · exact Or.inr (Or.inr hcomm)

/-- `k`-step survival ratio `σ_k(B) = ‖B.fwd ^ k‖ ^ 2 / ‖B.fwd‖ ^ (2 * k) ∈ [0, 1]`. -/
noncomputable def survivalRatio (k : ℕ) : ℝ :=
  ‖B.fwd ^ k‖ ^ 2 / ‖B.fwd‖ ^ (2 * k)

@[simp]
theorem survivalRatio_zero : B.survivalRatio 0 = 1 := by
  simp [survivalRatio]

theorem survivalRatio_one_of_fwd_ne_zero (hf : B.fwd ≠ 0) : B.survivalRatio 1 = 1 := by
  unfold survivalRatio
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

/-- Exact submultiplicativity of the multi-step survival ratio:
`σ_{j+k}(B) ≤ σ_j(B) * σ_k(B)` for all `j, k : ℕ`. -/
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

/-- Whenever `B.sourceProj j` and `B.targetProj k` commute on an active step `j + k < d`,
the survival ratio is strictly multiplicative: `σ_{j+k} = σ_j * σ_k`. -/
theorem survivalRatio_add_eq_of_commute_proj {j k : ℕ} (hjk : j + k < B.causalDepth)
    (hcomm : Commute (B.sourceProj j) (B.targetProj k)) :
    B.survivalRatio (j + k) = B.survivalRatio j * B.survivalRatio k := by
  have hne : B.fwd ^ (j + k) ≠ 0 := B.fwd_pow_ne_zero_of_lt_causalDepth hjk
  have hnorm : ‖B.fwd ^ (j + k)‖ = ‖B.fwd ^ j‖ * ‖B.fwd ^ k‖ :=
    (B.fwd_pow_add_eq_zero_or_norm_eq_of_commute_proj hcomm).resolve_left hne
  unfold survivalRatio
  rw [hnorm, mul_pow, mul_add, pow_add, mul_div_mul_comm]

/-- Whenever `B.sourceProj j` and `B.targetProj k` commute on an active step `j + k < d`,
the intrinsic branching rate is strictly additive. -/
theorem branchingRate_add_eq_of_commute_proj {j k : ℕ} (hjk : j + k < B.causalDepth)
    (hcomm : Commute (B.sourceProj j) (B.targetProj k)) :
    B.branchingRate (j + k) = B.branchingRate j + B.branchingRate k := by
  unfold branchingRate
  have hj : 0 < B.survivalRatio j := B.survivalRatio_pos_of_lt_causalDepth (by omega)
  have hk : 0 < B.survivalRatio k := B.survivalRatio_pos_of_lt_causalDepth (by omega)
  rw [B.survivalRatio_add_eq_of_commute_proj hjk hcomm, Real.log_mul hj.ne' hk.ne']
  ring

/-- Strict superadditivity of `B.branchingRate` at `(j, k)` unconditionally forces
non-commutativity of `B.sourceProj j` and `B.targetProj k`. -/
theorem not_commute_proj_of_branchingRate_lt {j k : ℕ} (hjk : j + k < B.causalDepth)
    (hlt : B.branchingRate j + B.branchingRate k < B.branchingRate (j + k)) :
    ¬ Commute (B.sourceProj j) (B.targetProj k) := by
  intro hcomm
  exact hlt.ne (B.branchingRate_add_eq_of_commute_proj hjk hcomm).symm

theorem causalDepth_eq_of_starAlgEquiv {B₁ B₂ : BoundedSystem.{u}}
    (e : B₁.Alg ≃⋆ₐ[ℂ] B₂.Alg) (he : e B₁.fwd = B₂.fwd) :
    B₁.causalDepth = B₂.causalDepth := by
  have hpow : ∀ k : ℕ, B₁.fwd ^ k = 0 ↔ B₂.fwd ^ k = 0 := by
    intro k
    have hmap : e (B₁.fwd ^ k) = B₂.fwd ^ k := by rw [map_pow, he]
    constructor
    · intro h1; rw [← hmap, h1, map_zero]
    · intro h2; rw [← hmap] at h2; exact e.injective (h2.trans (map_zero e).symm)
  apply le_antisymm
  · by_contra hgt
    have hlt : B₂.causalDepth < B₁.causalDepth := not_le.mp hgt
    exact B₁.fwd_pow_ne_zero_of_lt_causalDepth hlt
      ((hpow B₂.causalDepth).mpr B₂.fwd_pow_causalDepth)
  · by_contra hgt
    have hlt : B₁.causalDepth < B₂.causalDepth := not_le.mp hgt
    exact B₂.fwd_pow_ne_zero_of_lt_causalDepth hlt
      ((hpow B₁.causalDepth).mp B₁.fwd_pow_causalDepth)

theorem branchingFraction_eq_of_starAlgEquiv {B₁ B₂ : BoundedSystem.{u}}
    (e : B₁.Alg ≃⋆ₐ[ℂ] B₂.Alg) (he : e B₁.fwd = B₂.fwd) :
    B₁.branchingFraction = B₂.branchingFraction := by
  have hn1 : ‖B₂.fwd‖ = ‖B₁.fwd‖ := by
    rw [← he, StarAlgEquiv.norm_map]
  have hn2 : ‖B₂.fwd ^ 2‖ = ‖B₁.fwd ^ 2‖ := by
    have h2 : e (B₁.fwd ^ 2) = B₂.fwd ^ 2 := by rw [map_pow, he]
    rw [← h2, StarAlgEquiv.norm_map]
  unfold branchingFraction
  rw [hn1, hn2]

theorem survivalRatio_eq_of_starAlgEquiv {B₁ B₂ : BoundedSystem.{u}}
    (e : B₁.Alg ≃⋆ₐ[ℂ] B₂.Alg) (he : e B₁.fwd = B₂.fwd) (k : ℕ) :
    B₁.survivalRatio k = B₂.survivalRatio k := by
  have hn1 : ‖B₂.fwd‖ = ‖B₁.fwd‖ := by rw [← he, StarAlgEquiv.norm_map]
  have hnk : ‖B₂.fwd ^ k‖ = ‖B₁.fwd ^ k‖ := by
    have hk : e (B₁.fwd ^ k) = B₂.fwd ^ k := by rw [map_pow, he]
    rw [← hk, StarAlgEquiv.norm_map]
  unfold survivalRatio
  rw [hn1, hnk]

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

theorem branchingMixingModel_branchingFraction (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (branchingMixingModel m hm θ hθ).branchingFraction = Real.cos θ ^ 2 := by
  unfold branchingFraction
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  have hn1 : ‖(branchingMixingModel m hm θ hθ).fwd‖ = 1 :=
    (by simpa [pow_one] using norm_branchingOp_pow_succ hm hs (Nat.zero_le m) :
      ‖branchingOp m hm θ‖ = 1)
  have hn2 : ‖(branchingMixingModel m hm θ hθ).fwd ^ 2‖ = Real.sin θ :=
    (by simpa [pow_one] using norm_branchingOp_pow_succ hm hs hm :
      ‖branchingOp m hm θ ^ 2‖ = Real.sin θ)
  rw [hn1, hn2]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linarith

theorem branchingMixingModel_survivalRatio (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) {k : ℕ} (hk : k ≤ m) :
    (branchingMixingModel m hm θ hθ).survivalRatio (k + 1) = Real.sin θ ^ (2 * k) := by
  unfold survivalRatio
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  have hn1 : ‖(branchingMixingModel m hm θ hθ).fwd‖ = 1 :=
    (by simpa [pow_one] using norm_branchingOp_pow_succ hm hs (Nat.zero_le m) :
      ‖branchingOp m hm θ‖ = 1)
  have hnk : ‖(branchingMixingModel m hm θ hθ).fwd ^ (k + 1)‖ = Real.sin θ ^ k :=
    (norm_branchingOp_pow_succ hm hs hk : ‖branchingOp m hm θ ^ (k + 1)‖ = Real.sin θ ^ k)
  rw [hn1, hnk, one_pow, div_one, ← pow_mul, mul_comm]

theorem branchingMixingModel_branchingRate (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi / 2) {k : ℕ} (hk : k ≤ m) :
    (branchingMixingModel m hm θ hθ).branchingRate (k + 1) =
      -(2 * (k : ℝ) * Real.log (Real.sin θ)) := by
  rw [branchingRate, branchingMixingModel_survivalRatio m hm θ hθ hk, Real.log_pow]
  push_cast
  ring

end BoundedSystem
