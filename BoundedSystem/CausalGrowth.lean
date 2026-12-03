module

public import BoundedSystem.Foliation
public import BoundedSystem.LocalNet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module derives `k`-ary causal horizon growth, survival ratios, branching rates, finite-depth
Fekete inequalities, and propagator mass-gap bounds:

- Level-`m` `k`-ary causal-horizon filtration `kAryHorizon ht m j := (kAryNet ht m).region
  (range j)`, monotone from `⊥` to `⊤`, with strict initial growth
  `kAryHorizon ht m 0 < kAryHorizon ht m 1` when `k ≥ 2` and `m ≥ 1`.
- 2-step branching fraction `branchingFraction f = 1 - ‖f ^ 2‖ ^ 2 / ‖f‖ ^ 4 ∈ [0, 1]`, multi-step
  survival ratio `survivalRatio f m = ‖f ^ m‖ ^ 2 / ‖f‖ ^ (2 * m) ∈ [0, 1]` (submultiplicative),
  and cumulative branching rate `branchingRate f m = -log (σ_m(f)) ≥ 0` (superadditive whenever
  `f ^ (j + m) ≠ 0`).
- Finite-depth Fekete lower bound and truncation-independent propagator mass-gap bounds whenever
  `0 < branchingRate f m`.
- Zero-branching evaluation on `kAryChain k t m` (`σ_r = 1`, rate `0` for `r < k ^ m`) alongside an
  explicit strictly branching directed operator inside `BoundedSystem`.
-/

@[expose] public section

universe u

section GeneralCausalGrowth

variable {A : Type*} [CStarAlgebra A]

/-- Submultiplicative upper bound `‖f ^ m‖ ≤ ‖f‖ ^ m` for every `f : A` and `m : ℕ`. -/
theorem norm_pow_le_pow_norm [Nontrivial A] (f : A) (m : ℕ) : ‖f ^ m‖ ≤ ‖f‖ ^ m := by
  cases m with
  | zero => simp
  | succ m => exact norm_pow_le' f (Nat.succ_pos m)

/-- Level-`m` `k`-ary causal horizon algebra accessible within the first `j` cells. -/
noncomputable def kAryHorizon {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m j : ℕ) :
    StarSubalgebra ℂ A :=
  (kAryNet ht m).region (Finset.range j)

theorem kAryHorizon_mono {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    Monotone (kAryHorizon ht m) :=
  fun _ _ hle ↦ (kAryNet ht m).isotone (Finset.range_mono hle)

@[simp]
theorem kAryHorizon_zero {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    kAryHorizon ht m 0 = ⊥ := by
  rw [kAryHorizon, Finset.range_zero, kAryNet_empty]

@[simp]
theorem kAryHorizon_top {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    kAryHorizon ht m (k ^ m) = ⊤ :=
  kAryNet_range ht m

/-- For `k ≥ 2` and `m ≥ 1`, the first `k`-ary horizon cell strictly enlarges the scalar algebra. -/
theorem kAryHorizon_zero_lt_one [Nontrivial A] {k : ℕ} (hk2 : 2 ≤ k) {t : ℕ → A}
    (ht : IsCuntzTuple k t) {m : ℕ} (hm : 1 ≤ m) :
    kAryHorizon ht m 0 < kAryHorizon ht m 1 := by
  refine lt_of_le_of_ne (kAryHorizon_mono ht m (Nat.zero_le 1)) ?_
  intro heq
  have hkm : 2 ≤ k ^ m := by
    calc
      2 ≤ k := hk2
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ m := Nat.pow_le_pow_right (by omega) hm
  have hmem : kAryProj k t m 0 ∈ kAryHorizon ht m 1 := by
    have hr : Finset.range 1 = {0} := by decide
    rw [kAryHorizon, hr]
    exact kAryProj_mem_kAryNet ht (by omega)
  rw [← heq, kAryHorizon_zero] at hmem
  rcases Algebra.mem_bot.mp hmem with ⟨c, hc⟩
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have h0 := congrArg (fun u : A ↦ star (kAryIsom k t m 0) * u * kAryIsom k t m 0) hc
  have h1 := congrArg (fun u : A ↦ star (kAryIsom k t m 1) * u * kAryIsom k t m 1) hc
  have h0l : star (kAryIsom k t m 0) * (c • (1 : A)) * kAryIsom k t m 0 = c • (1 : A) := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, kAryIsom_star_mul ht m 0 (by omega)]
  have h0r : star (kAryIsom k t m 0) * kAryProj k t m 0 * kAryIsom k t m 0 = 1 := by
    rw [kAryProj]
    calc
      star (kAryIsom k t m 0) * (kAryIsom k t m 0 * star (kAryIsom k t m 0)) * kAryIsom k t m 0
        = (star (kAryIsom k t m 0) * kAryIsom k t m 0) *
            (star (kAryIsom k t m 0) * kAryIsom k t m 0) := by simp only [mul_assoc]
      _ = 1 := by rw [kAryIsom_star_mul ht m 0 (by omega), mul_one]
  have h1l : star (kAryIsom k t m 1) * (c • (1 : A)) * kAryIsom k t m 1 = c • (1 : A) := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, kAryIsom_star_mul ht m 1 (by omega)]
  have h1r : star (kAryIsom k t m 1) * kAryProj k t m 0 * kAryIsom k t m 1 = 0 := by
    rw [kAryProj]
    calc
      star (kAryIsom k t m 1) * (kAryIsom k t m 0 * star (kAryIsom k t m 0)) * kAryIsom k t m 1
        = (star (kAryIsom k t m 1) * kAryIsom k t m 0) *
            (star (kAryIsom k t m 0) * kAryIsom k t m 1) := by simp only [mul_assoc]
      _ = 0 := by rw [kAryIsom_star_mul_of_ne ht m 1 0 (by omega) (by omega) (by omega), zero_mul]
  rw [h0l, h0r] at h0
  rw [h1l, h1r] at h1
  exact one_ne_zero (h0.symm.trans h1)

/-- 2-step branching fraction `1 - ‖f ^ 2‖ ^ 2 / ‖f‖ ^ 4 ∈ [0, 1]` of `f : A`. -/
noncomputable def branchingFraction (f : A) : ℝ :=
  1 - ‖f ^ 2‖ ^ 2 / ‖f‖ ^ 4

theorem branchingFraction_nonneg [Nontrivial A] (f : A) : 0 ≤ branchingFraction f := by
  unfold branchingFraction
  by_cases hf : f = 0
  · simp [hf]
  · have hpos : 0 < ‖f‖ ^ 4 := pow_pos (norm_pos_iff.mpr hf) 4
    have hle : ‖f ^ 2‖ ^ 2 ≤ ‖f‖ ^ 4 := by
      have h1 : ‖f ^ 2‖ ≤ ‖f‖ ^ 2 := norm_pow_le_pow_norm f 2
      have h2 : ‖f ^ 2‖ ^ 2 ≤ (‖f‖ ^ 2) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (f ^ 2), sq_nonneg ‖f‖]) h1
      simpa [← pow_mul] using h2
    have hdiv : ‖f ^ 2‖ ^ 2 / ‖f‖ ^ 4 ≤ 1 := (div_le_one hpos).mpr hle
    linarith

theorem branchingFraction_le_one (f : A) : branchingFraction f ≤ 1 := by
  unfold branchingFraction
  have hnn : 0 ≤ ‖f ^ 2‖ ^ 2 / ‖f‖ ^ 4 := by positivity
  linarith

/-- `m`-step survival ratio `σ_m(f) = ‖f ^ m‖ ^ 2 / ‖f‖ ^ (2 * m) ∈ [0, 1]`. -/
noncomputable def survivalRatio (f : A) (m : ℕ) : ℝ :=
  ‖f ^ m‖ ^ 2 / ‖f‖ ^ (2 * m)

@[simp]
theorem survivalRatio_zero [Nontrivial A] (f : A) : survivalRatio f 0 = 1 := by
  simp [survivalRatio]

theorem survivalRatio_one {f : A} (hf : f ≠ 0) : survivalRatio f 1 = 1 := by
  unfold survivalRatio
  have hpos : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  simpa [pow_one] using div_self hpos

theorem survivalRatio_two (f : A) : survivalRatio f 2 = 1 - branchingFraction f := by
  unfold survivalRatio branchingFraction
  ring

theorem survivalRatio_nonneg (f : A) (m : ℕ) : 0 ≤ survivalRatio f m := by
  unfold survivalRatio
  positivity

theorem survivalRatio_le_one [Nontrivial A] (f : A) (m : ℕ) : survivalRatio f m ≤ 1 := by
  cases m with
  | zero => rw [survivalRatio_zero]
  | succ m =>
    unfold survivalRatio
    by_cases hf : f = 0
    · rw [hf, zero_pow (Nat.succ_ne_zero m), norm_zero, zero_pow (by norm_num), zero_div]
      exact zero_le_one
    · have hpos : 0 < ‖f‖ ^ (2 * (m + 1)) := pow_pos (norm_pos_iff.mpr hf) _
      have h1 : ‖f ^ (m + 1)‖ ≤ ‖f‖ ^ (m + 1) := norm_pow_le_pow_norm f (m + 1)
      have h2 : ‖f ^ (m + 1)‖ ^ 2 ≤ (‖f‖ ^ (m + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖f‖ ^ (m + 1)) ^ 2 = ‖f‖ ^ (2 * (m + 1)) := by
        rw [← pow_mul, mul_comm]
      rw [h3] at h2
      exact (div_le_one hpos).mpr h2

theorem survivalRatio_pos_of_pow_ne_zero [Nontrivial A] {f : A} {m : ℕ} (hne : f ^ m ≠ 0) :
    0 < survivalRatio f m := by
  cases m with
  | zero => rw [survivalRatio_zero]; exact zero_lt_one
  | succ m =>
    unfold survivalRatio
    have hf : f ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_pow (Nat.succ_ne_zero m)])
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (pow_pos (norm_pos_iff.mpr hf) _)

/-- Submultiplicativity of the multi-step survival ratio `σ_{j+m}(f) ≤ σ_j(f) * σ_m(f)`. -/
theorem survivalRatio_add_le [Nontrivial A] (f : A) (j m : ℕ) :
    survivalRatio f (j + m) ≤ survivalRatio f j * survivalRatio f m := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_add, survivalRatio_zero, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [add_zero, survivalRatio_zero, mul_one]
  by_cases hf : f = 0
  · have hjm : f ^ (j + m) = 0 := by rw [hf, zero_pow (by omega)]
    unfold survivalRatio
    rw [hjm, norm_zero, zero_pow (by norm_num), zero_div]
    positivity
  · unfold survivalRatio
    have hpos : 0 < ‖f‖ ^ (2 * j) * ‖f‖ ^ (2 * m) :=
      mul_pos (pow_pos (norm_pos_iff.mpr hf) _) (pow_pos (norm_pos_iff.mpr hf) _)
    have hden : ‖f‖ ^ (2 * (j + m)) = ‖f‖ ^ (2 * j) * ‖f‖ ^ (2 * m) := by
      rw [mul_add, pow_add]
    rw [hden, ← mul_div_mul_comm]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have hmul : ‖f ^ (j + m)‖ ≤ ‖f ^ j‖ * ‖f ^ m‖ := by
      rw [pow_add]
      exact norm_mul_le _ _
    have hsq : ‖f ^ (j + m)‖ ^ 2 ≤ (‖f ^ j‖ * ‖f ^ m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmul 2
    simpa [mul_pow] using hsq

/-- Cumulative branching-rate functional `-log (σ_m(f)) ≥ 0`. -/
noncomputable def branchingRate (f : A) (m : ℕ) : ℝ :=
  -Real.log (survivalRatio f m)

@[simp]
theorem branchingRate_zero [Nontrivial A] (f : A) : branchingRate f 0 = 0 := by
  simp [branchingRate]

theorem branchingRate_nonneg [Nontrivial A] (f : A) (m : ℕ) : 0 ≤ branchingRate f m := by
  unfold branchingRate
  have hle := Real.log_nonpos (survivalRatio_nonneg f m) (survivalRatio_le_one f m)
  linarith

/-- Superadditivity of `branchingRate f` whenever `f ^ (j + m) ≠ 0`. -/
theorem branchingRate_superadditive [Nontrivial A] {f : A} {j m : ℕ} (hne : f ^ (j + m) ≠ 0) :
    branchingRate f j + branchingRate f m ≤ branchingRate f (j + m) := by
  unfold branchingRate
  have hjne : f ^ j ≠ 0 := fun h0 ↦ hne (by rw [pow_add, h0, zero_mul])
  have hmne : f ^ m ≠ 0 := fun h0 ↦ hne (by rw [pow_add, h0, mul_zero])
  have hj : 0 < survivalRatio f j := survivalRatio_pos_of_pow_ne_zero hjne
  have hm : 0 < survivalRatio f m := survivalRatio_pos_of_pow_ne_zero hmne
  have hpos : 0 < survivalRatio f (j + m) := survivalRatio_pos_of_pow_ne_zero hne
  have hlog : Real.log (survivalRatio f (j + m)) ≤
      Real.log (survivalRatio f j * survivalRatio f m) :=
    Real.log_le_log hpos (survivalRatio_add_le f j m)
  rw [Real.log_mul hj.ne' hm.ne'] at hlog
  linarith

/-- Repeated superadditivity on multiples `q * m` whenever `f ^ (q * m) ≠ 0`. -/
theorem mul_branchingRate_le [Nontrivial A] {f : A} {q m : ℕ} (hne : f ^ (q * m) ≠ 0) :
    (q : ℝ) * branchingRate f m ≤ branchingRate f (q * m) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hadd : (q + 1) * m = q * m + m := by ring
    have hne' : f ^ (q * m + m) ≠ 0 := by rwa [← hadd]
    have hqne : f ^ (q * m) ≠ 0 := fun h0 ↦ hne' (by rw [pow_add, h0, zero_mul])
    have hsup := branchingRate_superadditive hne'
    rw [hadd]
    push_cast
    linarith [ih hqne]

/-- Fekete lower bound bounding the intensive branching rate `branchingRate f k / k` from below by
`(1 - m / k) * (branchingRate f m / m)` whenever `f ^ k ≠ 0`. -/
theorem branchingRate_div_ge_of_pos [Nontrivial A] {f : A} {m k : ℕ} (hm : 0 < m) (hk0 : 0 < k)
    (hne : f ^ k ≠ 0) :
    (1 - (m : ℝ) / (k : ℝ)) * (branchingRate f m / (m : ℝ)) ≤
      branchingRate f k / (k : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hdiv : (k / m) * m + k % m = k := by
    rw [mul_comm]
    exact Nat.div_add_mod k m
  have hne' : f ^ ((k / m) * m + k % m) ≠ 0 := by rwa [hdiv]
  have hqne : f ^ ((k / m) * m) ≠ 0 := fun h0 ↦ hne' (by rw [pow_add, h0, zero_mul])
  have hsup := branchingRate_superadditive hne'
  rw [hdiv] at hsup
  have hq_le : ((k / m : ℕ) : ℝ) * branchingRate f m ≤ branchingRate f k := by
    linarith [mul_branchingRate_le hqne, branchingRate_nonneg f (k % m)]
  have hmod_lt : k % m < m := Nat.mod_lt k hm
  have hkm_nat : k < (k / m) * m + m := by omega
  have hkm_real : (k : ℝ) - (m : ℝ) ≤ ((k / m : ℕ) : ℝ) * (m : ℝ) := by
    have hcast : (k : ℝ) < (((k / m) * m + m : ℕ) : ℝ) := Nat.cast_lt.mpr hkm_nat
    push_cast at hcast
    linarith
  have hrate_nn : 0 ≤ branchingRate f m := branchingRate_nonneg f m
  have hmul_le : ((k : ℝ) - (m : ℝ)) * branchingRate f m ≤
      (((k / m : ℕ) : ℝ) * (m : ℝ)) * branchingRate f m :=
    mul_le_mul_of_nonneg_right hkm_real hrate_nn
  have hlhs : (1 - (m : ℝ) / (k : ℝ)) * (branchingRate f m / (m : ℝ)) =
      ((k : ℝ) - (m : ℝ)) * branchingRate f m / ((k : ℝ) * (m : ℝ)) := by
    field_simp [hm_pos.ne', hk_pos.ne']
  have hmid : (((k / m : ℕ) : ℝ) * (m : ℝ)) * branchingRate f m / ((k : ℝ) * (m : ℝ)) =
      ((k / m : ℕ) : ℝ) * branchingRate f m / (k : ℝ) := by
    field_simp [hm_pos.ne', hk_pos.ne']
  calc
    (1 - (m : ℝ) / (k : ℝ)) * (branchingRate f m / (m : ℝ))
      = ((k : ℝ) - (m : ℝ)) * branchingRate f m / ((k : ℝ) * (m : ℝ)) := hlhs
    _ ≤ (((k / m : ℕ) : ℝ) * (m : ℝ)) * branchingRate f m / ((k : ℝ) * (m : ℝ)) :=
        div_le_div_of_nonneg_right hmul_le (mul_pos hk_pos hm_pos).le
    _ = ((k / m : ℕ) : ℝ) * branchingRate f m / (k : ℝ) := hmid
    _ ≤ branchingRate f k / (k : ℝ) := div_le_div_of_nonneg_right hq_le hk_pos.le

/-- Exponential identity expressing `‖f ^ m‖` via `‖f‖ ^ m` and `branchingRate f m`. -/
theorem norm_pow_eq_mul_exp_branchingRate [Nontrivial A] {f : A} {m : ℕ} (hne : f ^ m ≠ 0) :
    ‖f ^ m‖ = ‖f‖ ^ m * Real.exp (-branchingRate f m / 2) := by
  cases m with
  | zero => simp
  | succ m =>
    have hpos : 0 < survivalRatio f (m + 1) := survivalRatio_pos_of_pow_ne_zero hne
    have hf : f ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_pow (Nat.succ_ne_zero m)])
    have hfn : 0 < ‖f‖ ^ (2 * (m + 1)) := pow_pos (norm_pos_iff.mpr hf) _
    have hexp : Real.exp (-branchingRate f (m + 1)) = survivalRatio f (m + 1) := by
      rw [branchingRate, neg_neg, Real.exp_log hpos]
    have hsq :
        ‖f ^ (m + 1)‖ ^ 2 =
          (‖f‖ ^ (m + 1) * Real.exp (-branchingRate f (m + 1) / 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℝ) * (-branchingRate f (m + 1) / 2) = -branchingRate f (m + 1) := by
        push_cast; ring
      rw [h2, hexp, survivalRatio]
      have hpow : (‖f‖ ^ (m + 1)) ^ 2 = ‖f‖ ^ (2 * (m + 1)) := by
        rw [← pow_mul, mul_comm]
      rw [hpow, mul_div_cancel₀ _ hfn.ne']
    have hnn1 : 0 ≤ ‖f ^ (m + 1)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖f‖ ^ (m + 1) * Real.exp (-branchingRate f (m + 1) / 2) :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
    nlinarith

/-- Whenever `‖z‖ * ‖f‖ < Real.exp (branchingRate f m / (2 * m))`, the block contraction
`‖z‖ ^ m * ‖f ^ m‖ < 1` holds. -/
theorem mul_norm_pow_lt_one_of_lt_exp_branchingRate [Nontrivial A] {f : A} {m : ℕ} (hm : 0 < m)
    (hne : f ^ m ≠ 0) {z : ℂ}
    (hz : ‖z‖ * ‖f‖ < Real.exp (branchingRate f m / (2 * (m : ℝ)))) :
    ‖z‖ ^ m * ‖f ^ m‖ < 1 := by
  rw [norm_pow_eq_mul_exp_branchingRate hne, ← mul_assoc, ← mul_pow]
  have hpow : (‖z‖ * ‖f‖) ^ m < (Real.exp (branchingRate f m / (2 * (m : ℝ)))) ^ m :=
    pow_lt_pow_left₀ hz (mul_nonneg (norm_nonneg z) (norm_nonneg _)) hm.ne'
  rw [← Real.exp_nat_mul] at hpow
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : (m : ℝ) * (branchingRate f m / (2 * (m : ℝ))) = branchingRate f m / 2 := by
    field_simp [hm_ne]
  rw [harg] at hpow
  have hmul := mul_lt_mul_of_pos_right hpow (Real.exp_pos (-branchingRate f m / 2))
  rw [← Real.exp_add] at hmul
  have hzero : branchingRate f m / 2 + -branchingRate f m / 2 = 0 := by ring
  simpa [hzero] using hmul

/-- `k`-ary chains have unit survival ratio and zero branching rate on all active steps
`r < k ^ m`. -/
theorem kAryChain_survivalRatio [Nontrivial A] {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    {m r : ℕ} (hrm : r < k ^ m) :
    survivalRatio (kAryChain k t m) r = 1 := by
  cases r with
  | zero => exact survivalRatio_zero _
  | succ r =>
    unfold survivalRatio
    have h1 : ‖kAryChain k t m‖ = 1 := by
      simpa [pow_one] using norm_kAryChain_pow ht (m := m) (r := 1) (by omega)
    have hr' : ‖kAryChain k t m ^ (r + 1)‖ = 1 := norm_kAryChain_pow ht hrm
    rw [h1, hr']
    norm_num

theorem kAryChain_branchingRate [Nontrivial A] {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    {m r : ℕ} (hrm : r < k ^ m) :
    branchingRate (kAryChain k t m) r = 0 := by
  rw [branchingRate, kAryChain_survivalRatio ht hrm, Real.log_one, neg_zero]

end GeneralCausalGrowth

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Propagator mass-gap bound in terms of `branchingRate f m`, uniform over all truncation block
counts `Q`. -/
theorem norm_dirPropagator_le_of_branchingRate {f : B.Alg} {m : ℕ} (hm : 0 < m)
    (hne : f ^ m ≠ 0) (Q : ℕ) {z : ℂ}
    (hz : ‖z‖ * ‖f‖ < Real.exp (branchingRate f m / (2 * (m : ℝ)))) :
    ‖B.dirPropagator f (Q * m) z‖ ≤
      (∑ r ∈ Finset.range m, (‖z‖ * ‖f‖) ^ r) *
        (1 - (‖z‖ * ‖f‖) ^ m * Real.exp (-branchingRate f m / 2))⁻¹ := by
  have hlt := mul_norm_pow_lt_one_of_lt_exp_branchingRate hm hne hz
  have hle := B.norm_dirPropagator_le_of_mul_norm_pow_lt_one f m Q hlt
  have heq : ‖z‖ ^ m * ‖f ^ m‖ = (‖z‖ * ‖f‖) ^ m * Real.exp (-branchingRate f m / 2) := by
    rw [norm_pow_eq_mul_exp_branchingRate hne, ← mul_assoc, ← mul_pow]
  rw [heq] at hle hlt
  have hsum : ∑ r ∈ Finset.range m, ‖z‖ ^ r * ‖f ^ r‖ ≤
      ∑ r ∈ Finset.range m, (‖z‖ * ‖f‖) ^ r := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (norm_pow_le_pow_norm f r) (pow_nonneg (norm_nonneg z) r)
  exact hle.trans (mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr (sub_pos.mpr hlt).le))

/-- Positive branching rate `0 < branchingRate f m` yields a finite uniform propagator bound at
the critical coupling `‖z‖ * ‖f‖ = 1`. -/
theorem norm_dirPropagator_critical_le_of_branchingRate_pos {f : B.Alg} {m : ℕ} (hm : 0 < m)
    (hne : f ^ m ≠ 0) (hpos : 0 < branchingRate f m) (Q : ℕ) {z : ℂ}
    (hz : ‖z‖ * ‖f‖ = 1) :
    ‖B.dirPropagator f (Q * m) z‖ ≤ (m : ℝ) * (1 - Real.exp (-branchingRate f m / 2))⁻¹ := by
  have hlt : ‖z‖ * ‖f‖ < Real.exp (branchingRate f m / (2 * (m : ℝ))) := by
    rw [hz]
    exact Real.one_lt_exp_iff.mpr (div_pos hpos (mul_pos two_pos (Nat.cast_pos.mpr hm)))
  have h := B.norm_dirPropagator_le_of_branchingRate hm hne Q hlt
  simpa [hz] using h

/-- Every `BoundedSystem` contains a directed element `f ∈ B.Dir` with `f ^ 2 ≠ 0` and strictly
positive 2-step branching rate `0 < branchingRate f 2`. -/
theorem exists_pos_branchingRate_in_dir :
    ∃ f : B.Alg, f ∈ B.Dir ∧ f ^ 2 ≠ 0 ∧ 0 < branchingRate f 2 := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  let t := pairTuple s₁ s₂
  have ht : IsDirKSplitting B.Dir 2 t := isRecursiveKSplitting_pairTuple hs
  let e01 : B.Alg := kAryIsom 2 t 2 0 * star (kAryIsom 2 t 2 1)
  let e12 : B.Alg := kAryIsom 2 t 2 1 * star (kAryIsom 2 t 2 2)
  let e02 : B.Alg := kAryIsom 2 t 2 0 * star (kAryIsom 2 t 2 2)
  let f : B.Alg := e01 + ((2 : ℂ)⁻¹) • e12
  have hf_dir : f ∈ B.Dir :=
    B.Dir.add_mem (ht.kAryUnit_mem 2 0 1 (by omega) (by norm_num))
      (B.Dir.smul_mem _ (ht.kAryUnit_mem 2 1 2 (by omega) (by norm_num)))
  have hf2 : f ^ 2 = ((2 : ℂ)⁻¹) • e02 := by
    have h01_01 : e01 * e01 = 0 := by
      calc
        e01 * e01 = kAryIsom 2 t 2 0 * (star (kAryIsom 2 t 2 1) * kAryIsom 2 t 2 0) *
            star (kAryIsom 2 t 2 1) := by simp only [e01, mul_assoc]
        _ = 0 := by
              rw [kAryIsom_star_mul_of_ne ht.1 2 1 0 (by norm_num) (by norm_num) (by norm_num),
                mul_zero, zero_mul]
    have h12_12 : e12 * e12 = 0 := by
      calc
        e12 * e12 = kAryIsom 2 t 2 1 * (star (kAryIsom 2 t 2 2) * kAryIsom 2 t 2 1) *
            star (kAryIsom 2 t 2 2) := by simp only [e12, mul_assoc]
        _ = 0 := by
              rw [kAryIsom_star_mul_of_ne ht.1 2 2 1 (by norm_num) (by norm_num) (by norm_num),
                mul_zero, zero_mul]
    have h12_01 : e12 * e01 = 0 := by
      calc
        e12 * e01 = kAryIsom 2 t 2 1 * (star (kAryIsom 2 t 2 2) * kAryIsom 2 t 2 0) *
            star (kAryIsom 2 t 2 1) := by simp only [e12, e01, mul_assoc]
        _ = 0 := by
              rw [kAryIsom_star_mul_of_ne ht.1 2 2 0 (by norm_num) (by norm_num) (by norm_num),
                mul_zero, zero_mul]
    have h01_12 : e01 * e12 = e02 := by
      calc
        e01 * e12 = kAryIsom 2 t 2 0 * (star (kAryIsom 2 t 2 1) * kAryIsom 2 t 2 1) *
            star (kAryIsom 2 t 2 2) := by simp only [e01, e12, mul_assoc]
        _ = e02 := by rw [kAryIsom_star_mul ht.1 2 1 (by norm_num), mul_one]
    rw [sq, add_mul, mul_add, mul_add, h01_01, mul_smul_comm, h01_12, smul_mul_assoc, h12_01,
      smul_mul_smul_comm, h12_12, smul_zero, smul_zero, zero_add, add_zero, add_zero]
  have he02_norm : ‖e02‖ = 1 := by
    have hsq : ‖e02‖ * ‖e02‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self]
      have hs' : star e02 * e02 = kAryProj 2 t 2 2 := by
        calc
          star e02 * e02 = kAryIsom 2 t 2 2 * (star (kAryIsom 2 t 2 0) * kAryIsom 2 t 2 0) *
              star (kAryIsom 2 t 2 2) := by simp only [e02, star_mul, star_star, mul_assoc]
          _ = kAryProj 2 t 2 2 := by
                rw [kAryIsom_star_mul ht.1 2 0 (by norm_num), mul_one, kAryProj]
      rw [hs']
      have hP := isProjection_kAryProj ht.1 2 2 (by norm_num)
      have hne : kAryProj 2 t 2 2 ≠ 0 := by
        intro h0
        have h1 := congrArg (fun u : B.Alg ↦ star (kAryIsom 2 t 2 2) * u * kAryIsom 2 t 2 2) h0
        simp only [mul_zero, zero_mul] at h1
        have hl : star (kAryIsom 2 t 2 2) * kAryProj 2 t 2 2 * kAryIsom 2 t 2 2 = 1 := by
          calc
            star (kAryIsom 2 t 2 2) * (kAryIsom 2 t 2 2 * star (kAryIsom 2 t 2 2)) *
                kAryIsom 2 t 2 2
              = (star (kAryIsom 2 t 2 2) * kAryIsom 2 t 2 2) *
                  (star (kAryIsom 2 t 2 2) * kAryIsom 2 t 2 2) := by simp only [mul_assoc]
            _ = 1 := by rw [kAryIsom_star_mul ht.1 2 2 (by norm_num), mul_one]
        rw [hl] at h1
        exact one_ne_zero h1
      have hnp : ‖kAryProj 2 t 2 2‖ * ‖kAryProj 2 t 2 2‖ = ‖kAryProj 2 t 2 2‖ := by
        calc
          ‖kAryProj 2 t 2 2‖ * ‖kAryProj 2 t 2 2‖ = ‖star (kAryProj 2 t 2 2) * kAryProj 2 t 2 2‖ :=
            (CStarRing.norm_star_mul_self).symm
          _ = ‖kAryProj 2 t 2 2‖ := by rw [hP.2.star_eq, hP.1]
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hne) (by simpa [mul_one] using hnp)
    nlinarith [norm_nonneg e02]
  have hf2_norm : ‖f ^ 2‖ = 1 / 2 := by
    rw [hf2, norm_smul, he02_norm, mul_one]
    norm_num
  have hf2_ne : f ^ 2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hf2_norm
    norm_num at hf2_norm
  have hf_norm_ge : 1 ≤ ‖f‖ := by
    have hproj : star (kAryIsom 2 t 2 0) * f * kAryIsom 2 t 2 1 = 1 := by
      have h1 : star (kAryIsom 2 t 2 0) * e01 * kAryIsom 2 t 2 1 = 1 := by
        calc
          star (kAryIsom 2 t 2 0) * (kAryIsom 2 t 2 0 * star (kAryIsom 2 t 2 1)) *
              kAryIsom 2 t 2 1
            = (star (kAryIsom 2 t 2 0) * kAryIsom 2 t 2 0) *
                (star (kAryIsom 2 t 2 1) * kAryIsom 2 t 2 1) := by simp only [mul_assoc]
          _ = 1 := by
                rw [kAryIsom_star_mul ht.1 2 0 (by norm_num),
                  kAryIsom_star_mul ht.1 2 1 (by norm_num), mul_one]
      have h2 : star (kAryIsom 2 t 2 0) * e12 * kAryIsom 2 t 2 1 = 0 := by
        calc
          star (kAryIsom 2 t 2 0) * (kAryIsom 2 t 2 1 * star (kAryIsom 2 t 2 2)) *
              kAryIsom 2 t 2 1
            = (star (kAryIsom 2 t 2 0) * kAryIsom 2 t 2 1) *
                (star (kAryIsom 2 t 2 2) * kAryIsom 2 t 2 1) := by simp only [mul_assoc]
          _ = 0 := by
                rw [kAryIsom_star_mul_of_ne ht.1 2 0 1 (by norm_num) (by norm_num) (by norm_num),
                  zero_mul]
      rw [show f = e01 + ((2 : ℂ)⁻¹) • e12 from rfl, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, h1, h2, smul_zero, add_zero]
    have hnorm0 : ‖kAryIsom 2 t 2 0‖ = 1 := by
      have hsq : ‖kAryIsom 2 t 2 0‖ * ‖kAryIsom 2 t 2 0‖ = 1 := by
        rw [← CStarRing.norm_star_mul_self, kAryIsom_star_mul ht.1 2 0 (by norm_num), norm_one]
      nlinarith [norm_nonneg (kAryIsom 2 t 2 0)]
    have hnorm1 : ‖kAryIsom 2 t 2 1‖ = 1 := by
      have hsq : ‖kAryIsom 2 t 2 1‖ * ‖kAryIsom 2 t 2 1‖ = 1 := by
        rw [← CStarRing.norm_star_mul_self, kAryIsom_star_mul ht.1 2 1 (by norm_num), norm_one]
      nlinarith [norm_nonneg (kAryIsom 2 t 2 1)]
    calc
      (1 : ℝ) = ‖(1 : B.Alg)‖ := norm_one.symm
      _ = ‖star (kAryIsom 2 t 2 0) * f * kAryIsom 2 t 2 1‖ := by rw [hproj]
      _ ≤ ‖star (kAryIsom 2 t 2 0) * f‖ * ‖kAryIsom 2 t 2 1‖ := norm_mul_le _ _
      _ ≤ (‖star (kAryIsom 2 t 2 0)‖ * ‖f‖) * ‖kAryIsom 2 t 2 1‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖f‖ := by rw [norm_star, hnorm0, hnorm1, one_mul, mul_one]
  refine ⟨f, hf_dir, hf2_ne, ?_⟩
  unfold branchingRate
  have hpos : 0 < survivalRatio f 2 := survivalRatio_pos_of_pow_ne_zero hf2_ne
  have hlt1 : survivalRatio f 2 < 1 := by
    unfold survivalRatio
    rw [hf2_norm]
    have hden : (1 : ℝ) ≤ ‖f‖ ^ (2 * 2) := one_le_pow₀ hf_norm_ge
    have hnum : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
    exact (div_lt_one (by linarith)).mpr (lt_of_lt_of_le hnum hden)
  have hlog : Real.log (survivalRatio f 2) < 0 := Real.log_neg hpos hlt1
  linarith

end BoundedSystem
