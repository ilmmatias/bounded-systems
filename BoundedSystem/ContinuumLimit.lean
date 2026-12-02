module

public import BoundedSystem.TracialUniqueness
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central

/-!
This module proves the continuum limit convergence theorems for arbitrary sequences of
`BoundedSystem` instances, together with concrete evaluations on `chainModel n`:

- Normalized symmetric generator `B.normSymGen`, normalized propagator `B.normFwdPropagator z`, and
  real spectral moments `B.symMoment k` with `|B.symMoment k| ≤ 2 ^ k`, vanishing odd moments, and
  Hankel positivity.
- Fekete's superadditive lemma (`tendsto_superadditive_div`) and Cantor diagonal extraction
  (`exists_strictMono_tendsto_of_bdd`) for uniformly bounded countable families of real sequences.
- Arbitrary-sequence continuum limits for any `S : ℕ → BoundedSystem`, including horizon-volume
  convergence `(S n).horizonVolume ((S n).horizonCut x) → x` under vanishing layer mesh, Fekete
  subsequential branching-rate density under a uniform intensive bound, subsequential symmetric
  Hankel-positive spectral moments, and uniform `normFwdPropagator` bounds up to `Real.exp (ρ / 2)`.
- Explicit evaluations on `chainModel n` (`tracial = finOpTracePosMap n`, linear horizon volume
  `k / n` converging to `x ∈ [0, 1]`, zero intensive branching rate, and even `symGen` moments
  converging to `Nat.centralBinom k`).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open Filter

universe u

namespace BoundedSystem

/-- Scale-normalized symmetric generator `‖B.fwd‖⁻¹ • B.symGen` (zero when `B.fwd = 0`). -/
noncomputable def normSymGen (B : BoundedSystem.{u}) : B.Alg :=
  ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.symGen

/-- Scale-normalized forward propagator `B.fwdPropagator (‖B.fwd‖⁻¹ * z)` (`1` when
`B.fwd = 0`). -/
noncomputable def normFwdPropagator (B : BoundedSystem.{u}) (z : ℂ) : B.Alg :=
  B.fwdPropagator (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * z)

/-- `k`-th real tracial spectral moment `(B.tracial (B.normSymGen ^ k)).re`. -/
noncomputable def symMoment (B : BoundedSystem.{u}) (k : ℕ) : ℝ :=
  (B.tracial (B.normSymGen ^ k)).re

theorem isSelfAdjoint_normSymGen (B : BoundedSystem.{u}) :
    IsSelfAdjoint B.normSymGen := by
  change star (((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.symGen) = ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.symGen
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, B.isSelfAdjoint_symGen.star_eq]

/-- The scale-normalized symmetric generator satisfies `‖B.normSymGen‖ ≤ 2`. -/
theorem norm_normSymGen_le_two (B : BoundedSystem.{u}) :
    ‖B.normSymGen‖ ≤ 2 := by
  by_cases hf : B.fwd = 0
  · have hs : B.symGen = 0 := by rw [symGen, bwd, hf, star_zero, add_zero]
    rw [normSymGen, hs, smul_zero, norm_zero]
    norm_num
  · have hpos : 0 < ‖B.fwd‖ := norm_pos_iff.mpr hf
    have hsym : ‖B.symGen‖ ≤ 2 * ‖B.fwd‖ := by
      calc
        ‖B.symGen‖ = ‖B.fwd + B.bwd‖ := rfl
        _ ≤ ‖B.fwd‖ + ‖B.bwd‖ := norm_add_le _ _
        _ = ‖B.fwd‖ + ‖B.fwd‖ := by rw [bwd, norm_star]
        _ = 2 * ‖B.fwd‖ := by ring
    rw [normSymGen, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc
      ‖B.fwd‖⁻¹ * ‖B.symGen‖ ≤ ‖B.fwd‖⁻¹ * (2 * ‖B.fwd‖) :=
        mul_le_mul_of_nonneg_left hsym (inv_nonneg.mpr hpos.le)
      _ = 2 := by
        rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]

@[simp]
theorem symMoment_zero (B : BoundedSystem.{u}) :
    B.symMoment 0 = 1 := by
  simp [symMoment]

/-- All odd normalized spectral moments vanish by `B.signAut` reflection symmetry. -/
theorem symMoment_odd (B : BoundedSystem.{u}) (k : ℕ) :
    B.symMoment (2 * k + 1) = 0 := by
  unfold symMoment normSymGen
  rw [smul_pow, map_smul, B.odd_pow_symGen_eq_zero k, smul_zero, Complex.zero_re]

theorem symMoment_even_nonneg (B : BoundedSystem.{u}) (k : ℕ) :
    0 ≤ B.symMoment (2 * k) := by
  unfold symMoment
  have hpow : B.normSymGen ^ (2 * k) = star (B.normSymGen ^ k) * B.normSymGen ^ k := by
    rw [star_pow, B.isSelfAdjoint_normSymGen.star_eq, ← pow_add, two_mul]
  rw [hpow]
  have hpos : (0 : ℂ) ≤ B.tracial (star (B.normSymGen ^ k) * B.normSymGen ^ k) := by
    simpa using B.tracial.monotone' (star_mul_self_nonneg (B.normSymGen ^ k))
  exact (Complex.le_def.mp hpos).1

/-- Moment envelope `|B.symMoment k| ≤ 2 ^ k` for every `k : ℕ`. -/
theorem abs_symMoment_le (B : BoundedSystem.{u}) (k : ℕ) :
    |B.symMoment k| ≤ (2 : ℝ) ^ k := by
  calc
    |B.symMoment k| = |(B.tracial (B.normSymGen ^ k)).re| := rfl
    _ ≤ ‖B.tracial (B.normSymGen ^ k)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖B.normSymGen ^ k‖ := B.norm_tracial_le (B.normSymGen ^ k)
    _ ≤ ‖B.normSymGen‖ ^ k := norm_pow_le _ _
    _ ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) B.norm_normSymGen_le_two k

/-- Hankel quadratic-form positivity of the normalized spectral moment sequence `B.symMoment`. -/
theorem symMoment_hankel_nonneg (B : BoundedSystem.{u}) (m : ℕ) (c : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i * c j * B.symMoment (i + j) := by
  let p : B.Alg := ∑ i ∈ Finset.range m, (c i : ℂ) • B.normSymGen ^ i
  have hp_sa : star p = p := by
    change star (∑ i ∈ Finset.range m, (c i : ℂ) • B.normSymGen ^ i) =
      ∑ i ∈ Finset.range m, (c i : ℂ) • B.normSymGen ^ i
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_pow,
      B.isSelfAdjoint_normSymGen.star_eq]
  have hpos : (0 : ℂ) ≤ B.tracial (star p * p) := by
    simpa using B.tracial.monotone' (star_mul_self_nonneg p)
  have hre_nn : 0 ≤ (B.tracial (star p * p)).re := (Complex.le_def.mp hpos).1
  have hexpand : (B.tracial (star p * p)).re =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i * c j * B.symMoment (i + j) := by
    rw [hp_sa]
    change (B.tracial
      ((∑ i ∈ Finset.range m, (c i : ℂ) • B.normSymGen ^ i) *
        (∑ j ∈ Finset.range m, (c j : ℂ) • B.normSymGen ^ j))).re = _
    rw [Finset.sum_mul, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm, ← pow_add, map_smul, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    rfl
  rwa [hexpand] at hre_nn

/-- Fekete's superadditive lemma for a non-negative superadditive sequence `β : ℕ → ℝ` with bounded
intensive quotients `β k / k ≤ M` (`k > 0`), proving convergence to
`⨆ k : ℕ, β (k + 1) / ((k + 1 : ℕ) : ℝ)`. -/
theorem tendsto_superadditive_div {β : ℕ → ℝ} {M : ℝ} (hnn : ∀ k, 0 ≤ β k)
    (hsup : ∀ j k, β j + β k ≤ β (j + k)) (hbdd : ∀ k, 0 < k → β k / (k : ℝ) ≤ M) :
    Tendsto (fun k : ℕ ↦ β k / (k : ℝ)) atTop
      (nhds (⨆ k : ℕ, β (k + 1) / ((k + 1 : ℕ) : ℝ))) := by
  let L : ℝ := ⨆ k : ℕ, β (k + 1) / ((k + 1 : ℕ) : ℝ)
  have hbddAbove : BddAbove (Set.range fun k : ℕ ↦ β (k + 1) / ((k + 1 : ℕ) : ℝ)) :=
    ⟨M, by rintro _ ⟨k, rfl⟩; exact hbdd (k + 1) (Nat.succ_pos k)⟩
  have hle_L : ∀ k : ℕ, 0 < k → β k / (k : ℝ) ≤ L := by
    intro k hk
    cases k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ m => exact le_ciSup hbddAbove m
  have hmul : ∀ q m : ℕ, (q : ℝ) * β m ≤ β (q * m) := by
    intro q m
    induction q with
    | zero => simpa using hnn 0
    | succ q ih =>
      have hadd : (q + 1) * m = q * m + m := by ring
      rw [hadd]
      push_cast
      linarith [hsup (q * m) m]
  have hfekete : ∀ m k : ℕ, 0 < m → 0 < k →
      (1 - (m : ℝ) / (k : ℝ)) * (β m / (m : ℝ)) ≤ β k / (k : ℝ) := by
    intro m k hm hk
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hdiv : (k / m) * m + k % m = k := by
      rw [mul_comm]
      exact Nat.div_add_mod k m
    have hq_le : ((k / m : ℕ) : ℝ) * β m ≤ β k := by
      have hs := hsup ((k / m) * m) (k % m)
      rw [hdiv] at hs
      linarith [hmul (k / m) m, hnn (k % m)]
    have hmod_lt : k % m < m := Nat.mod_lt k hm
    have hkm_nat : k < (k / m) * m + m := by omega
    have hkm_real : (k : ℝ) - (m : ℝ) ≤ ((k / m : ℕ) : ℝ) * (m : ℝ) := by
      have hcast : (k : ℝ) < (((k / m) * m + m : ℕ) : ℝ) := Nat.cast_lt.mpr hkm_nat
      push_cast at hcast
      linarith
    have hmul_le : ((k : ℝ) - (m : ℝ)) * β m ≤ (((k / m : ℕ) : ℝ) * (m : ℝ)) * β m :=
      mul_le_mul_of_nonneg_right hkm_real (hnn m)
    have hlhs : (1 - (m : ℝ) / (k : ℝ)) * (β m / (m : ℝ)) =
        ((k : ℝ) - (m : ℝ)) * β m / ((k : ℝ) * (m : ℝ)) := by
      field_simp [hm_pos.ne', hk_pos.ne']
    have hmid : (((k / m : ℕ) : ℝ) * (m : ℝ)) * β m / ((k : ℝ) * (m : ℝ)) =
        ((k / m : ℕ) : ℝ) * β m / (k : ℝ) := by
      field_simp [hm_pos.ne', hk_pos.ne']
    calc
      (1 - (m : ℝ) / (k : ℝ)) * (β m / (m : ℝ))
        = ((k : ℝ) - (m : ℝ)) * β m / ((k : ℝ) * (m : ℝ)) := hlhs
      _ ≤ (((k / m : ℕ) : ℝ) * (m : ℝ)) * β m / ((k : ℝ) * (m : ℝ)) :=
          div_le_div_of_nonneg_right hmul_le (mul_pos hk_pos hm_pos).le
      _ = ((k / m : ℕ) : ℝ) * β m / (k : ℝ) := hmid
      _ ≤ β k / (k : ℝ) := div_le_div_of_nonneg_right hq_le hk_pos.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt_L : L - ε / 2 < L := by linarith
  rcases exists_lt_of_lt_ciSup hlt_L with ⟨m0, hm0⟩
  let m : ℕ := m0 + 1
  let r : ℝ := β m / (m : ℝ)
  have hm_pos : 0 < m := Nat.succ_pos m0
  have hr_nn : 0 ≤ r := div_nonneg (hnn m) (Nat.cast_nonneg m)
  rcases exists_nat_gt (2 * (m : ℝ) * r / ε) with ⟨N0, hN0⟩
  refine ⟨max 1 N0, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N0).trans hk)
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hN0_le : (N0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_right 1 N0).trans hk)
  have hratio : 2 * (m : ℝ) * r / ε < (k : ℝ) := hN0.trans_le hN0_le
  have hrem : (m : ℝ) / (k : ℝ) * r < ε / 2 := by
    have hmul1 : 2 * (m : ℝ) * r < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hratio
    have h2k : (0 : ℝ) < 2 * (k : ℝ) := mul_pos two_pos hk_real
    have hmul2 : (m : ℝ) / (k : ℝ) * r * (2 * (k : ℝ)) < (ε / 2) * (2 * (k : ℝ)) := by
      have h1 : (m : ℝ) / (k : ℝ) * r * (2 * (k : ℝ)) = 2 * (m : ℝ) * r := by
        field_simp [hk_real.ne']
      have h2 : (ε / 2) * (2 * (k : ℝ)) = (k : ℝ) * ε := by ring
      rw [h1, h2]
      exact hmul1
    exact lt_of_mul_lt_mul_right hmul2 h2k.le
  have hlow : L - ε < β k / (k : ℝ) := by
    have hf := hfekete m k hm_pos hk_pos
    have hexp : (1 - (m : ℝ) / (k : ℝ)) * r = r - (m : ℝ) / (k : ℝ) * r := by ring
    change (1 - (m : ℝ) / (k : ℝ)) * r ≤ β k / (k : ℝ) at hf
    change L - ε / 2 < r at hm0
    linarith
  have hhigh : β k / (k : ℝ) ≤ L := hle_L k hk_pos
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Cantor diagonal extraction for a countable family of uniformly bounded real sequences
`f : ℕ → ℕ → ℝ` (`a k ≤ f k n ≤ b k`). -/
theorem exists_strictMono_tendsto_of_bdd (f : ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (hbdd : ∀ k n, a k ≤ f k n ∧ f k n ≤ b k) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ k, Tendsto (fun n ↦ f k (φ n)) atTop (nhds (L k)) := by
  have hstep : ∀ (k : ℕ) (g : ℕ → ℕ),
      ∃ ℓ ∈ Set.Icc (a k) (b k),
        ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto ((fun n ↦ f k (g n)) ∘ s) atTop (nhds ℓ) :=
    fun k g ↦ (isCompact_Icc (a := a k) (b := b k)).tendsto_subseq fun n ↦ hbdd k (g n)
  let pickStep : ℕ → (ℕ → ℕ) → (ℕ → ℕ) :=
    fun k g ↦ Classical.choose (Classical.choose_spec (hstep k g)).2
  let pickLim : ℕ → (ℕ → ℕ) → ℝ := fun k g ↦ Classical.choose (hstep k g)
  have hpick_mono : ∀ k g, StrictMono (pickStep k g) :=
    fun k g ↦ (Classical.choose_spec (Classical.choose_spec (hstep k g)).2).1
  have hpick_lim : ∀ k g,
      Tendsto (fun n ↦ f k (g (pickStep k g n))) atTop (nhds (pickLim k g)) :=
    fun k g ↦ (Classical.choose_spec (Classical.choose_spec (hstep k g)).2).2
  let sub : ℕ → ℕ → ℕ := Nat.rec (pickStep 0 id) fun k prev ↦ prev ∘ pickStep (k + 1) prev
  have hsub_zero : sub 0 = pickStep 0 id := rfl
  have hsub_succ : ∀ k, sub (k + 1) = sub k ∘ pickStep (k + 1) (sub k) := fun _ ↦ rfl
  have hsub_mono : ∀ k, StrictMono (sub k) := by
    intro k
    induction k with
    | zero => exact hpick_mono 0 id
    | succ k ih => exact ih.comp (hpick_mono (k + 1) (sub k))
  let L : ℕ → ℝ := fun k ↦
    match k with
    | 0 => pickLim 0 id
    | k + 1 => pickLim (k + 1) (sub k)
  have hsub_lim : ∀ k, Tendsto (fun n ↦ f k (sub k n)) atTop (nhds (L k)) := by
    intro k
    cases k with
    | zero => exact hpick_lim 0 id
    | succ k => exact hpick_lim (k + 1) (sub k)
  have hfactor : ∀ k j, ∃ τ : ℕ → ℕ, StrictMono τ ∧ sub (k + j) = sub k ∘ τ := by
    intro k j
    induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      rcases ih with ⟨τ, hτ, hEq⟩
      refine ⟨τ ∘ pickStep (k + j + 1) (sub (k + j)),
        hτ.comp (hpick_mono (k + j + 1) (sub (k + j))), ?_⟩
      change sub (k + j + 1) = _
      rw [hsub_succ (k + j), hEq]
      rfl
  let φ : ℕ → ℕ := fun n ↦ sub n n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change sub n n < sub (n + 1) (n + 1)
    rw [hsub_succ n, Function.comp_apply]
    have hlt : n < pickStep (n + 1) (sub n) (n + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self n) ((hpick_mono (n + 1) (sub n)).id_le (n + 1))
    exact hsub_mono n hlt
  refine ⟨φ, L, hφ_mono, fun k ↦ ?_⟩
  let idx : ℕ → ℕ := fun j ↦ (Classical.choose (hfactor k j)) (k + j)
  have hidx_eq : ∀ j, φ (k + j) = sub k (idx j) := by
    intro j
    exact congrFun (Classical.choose_spec (hfactor k j)).2 (k + j)
  have hidx_ge : ∀ j, j ≤ idx j := by
    intro j
    have hm := (Classical.choose_spec (hfactor k j)).1
    exact (Nat.le_add_left j k).trans (hm.id_le (k + j))
  have hidx_atTop : Tendsto idx atTop atTop :=
    tendsto_atTop_mono hidx_ge tendsto_id
  have hshift : Tendsto (fun j ↦ f k (φ (k + j))) atTop (nhds (L k)) :=
    ((hsub_lim k).comp hidx_atTop).congr fun j ↦ by simp [hidx_eq]
  exact (tendsto_add_atTop_iff_nat k).mp (by simpa only [add_comm] using hshift)

/-- Vanishing maximum layer weight forces the causal depth of any sequence of bounded systems to
diverge. -/
theorem causalDepth_tendsto_of_maxLayerWeight_tendsto (S : ℕ → BoundedSystem.{u})
    (hmesh : Tendsto (fun n ↦ (S n).maxLayerWeight) atTop (nhds 0)) :
    Tendsto (fun n ↦ (S n).causalDepth) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos M))
  have hev : ∀ᶠ n in atTop, (S n).maxLayerWeight < ((M + 1 : ℕ) : ℝ)⁻¹ :=
    hmesh.eventually (gt_mem_nhds hpos)
  filter_upwards [hev] with n hn
  have hinv : (((S n).causalDepth : ℝ)⁻¹) < ((M + 1 : ℕ) : ℝ)⁻¹ :=
    lt_of_le_of_lt (S n).inv_causalDepth_le_maxLayerWeight hn
  have hd_pos : (0 : ℝ) < ((S n).causalDepth : ℝ) := Nat.cast_pos.mpr (S n).one_le_causalDepth
  have hlt_real : ((M + 1 : ℕ) : ℝ) < ((S n).causalDepth : ℝ) :=
    (inv_lt_inv₀ hd_pos (Nat.cast_pos.mpr (Nat.succ_pos M))).mp hinv
  have hlt_nat : M + 1 < (S n).causalDepth := Nat.cast_lt.mp hlt_real
  omega

/-- For any sequence of bounded systems whose maximum layer weight vanishes, the discrete horizon
volume at `horizonCut x` converges to `x` for every `x ∈ [0, 1]`. -/
theorem horizonVolume_horizonCut_tendsto (S : ℕ → BoundedSystem.{u})
    (hmesh : Tendsto (fun n ↦ (S n).maxLayerWeight) atTop (nhds 0))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun n ↦ (S n).horizonVolume ((S n).horizonCut x)) atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmesh
  simpa [Real.norm_eq_abs] using (S n).abs_horizonVolume_horizonCut_sub_le hx0 hx1

/-- For any sequence of bounded systems with diverging causal depth and a uniform intensive
branching-rate bound `(S n).branchingRate k / k ≤ M` on active steps (`0 < k < (S n).causalDepth`),
there exists a subsequence along which every `k`-step branching rate converges to a superadditive
limit `β k` whose intensive density `β k / k` converges to a non-negative Fekete limit `ρ`. -/
theorem exists_subseq_branchingRate_fekete_tendsto (S : ℕ → BoundedSystem.{u})
    (hdepth : Tendsto (fun n ↦ (S n).causalDepth) atTop atTop)
    {M : ℝ}
    (hM : ∀ n k, 0 < k → k < (S n).causalDepth → (S n).branchingRate k / (k : ℝ) ≤ M) :
    ∃ (φ : ℕ → ℕ) (β : ℕ → ℝ) (ρ : ℝ),
      StrictMono φ ∧ 0 ≤ ρ ∧
      (∀ k, 0 ≤ β k) ∧
      (∀ j k, β j + β k ≤ β (j + k)) ∧
      (∀ k, Tendsto (fun n ↦ (S (φ n)).branchingRate k) atTop (nhds (β k))) ∧
      Tendsto (fun k : ℕ ↦ β k / (k : ℝ)) atTop (nhds ρ) := by
  let M' : ℝ := max 0 M
  have hM0 : 0 ≤ M' := le_max_left 0 M
  have hM_le : M ≤ M' := le_max_right 0 M
  have hupper : ∀ k n, (S n).branchingRate k ≤ (k : ℝ) * M' := by
    intro k n
    by_cases hk : k < (S n).causalDepth
    · cases k with
      | zero => simp
      | succ k =>
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hdiv : (S n).branchingRate (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ M' :=
          (hM n (k + 1) (Nat.succ_pos k) hk).trans hM_le
        have hmul := (div_le_iff₀ hk_pos).mp hdiv
        simpa [mul_comm] using hmul
    · have h0 : (S n).survivalRatio k = 0 :=
        (S n).survivalRatio_eq_zero_of_causalDepth_le (by omega)
      rw [branchingRate, h0, Real.log_zero, neg_zero]
      exact mul_nonneg (Nat.cast_nonneg k) hM0
  rcases exists_strictMono_tendsto_of_bdd (fun k n ↦ (S n).branchingRate k) (fun _ ↦ 0)
      (fun k ↦ (k : ℝ) * M') (fun k n ↦ ⟨(S n).branchingRate_nonneg k, hupper k n⟩) with
    ⟨φ, β, hφ, hlim⟩
  have hβ_nn : ∀ k, 0 ≤ β k := fun k ↦
    ge_of_tendsto (hlim k) (Eventually.of_forall fun n ↦ (S (φ n)).branchingRate_nonneg k)
  have hβ_bdd : ∀ k, 0 < k → β k / (k : ℝ) ≤ M' := by
    intro k hk
    have hle : β k ≤ (k : ℝ) * M' :=
      le_of_tendsto (hlim k) (Eventually.of_forall fun n ↦ hupper k (φ n))
    exact (div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr (by simpa [mul_comm] using hle)
  have hβ_sup : ∀ j k, β j + β k ≤ β (j + k) := by
    intro j k
    have hdepth_sub : Tendsto (fun n ↦ (S (φ n)).causalDepth) atTop atTop :=
      hdepth.comp hφ.tendsto_atTop
    have hev : ∀ᶠ n in atTop, j + k + 1 ≤ (S (φ n)).causalDepth :=
      hdepth_sub.eventually (eventually_ge_atTop (j + k + 1))
    have hineq : ∀ᶠ n in atTop,
        (S (φ n)).branchingRate j + (S (φ n)).branchingRate k ≤
          (S (φ n)).branchingRate (j + k) := by
      filter_upwards [hev] with n hn
      exact (S (φ n)).branchingRate_superadditive (by omega)
    exact le_of_tendsto_of_tendsto ((hlim j).add (hlim k)) (hlim (j + k)) hineq
  let ρ : ℝ := ⨆ k : ℕ, β (k + 1) / ((k + 1 : ℕ) : ℝ)
  have hρ_lim : Tendsto (fun k : ℕ ↦ β k / (k : ℝ)) atTop (nhds ρ) :=
    tendsto_superadditive_div hβ_nn hβ_sup hβ_bdd
  have hρ_nn : 0 ≤ ρ :=
    ge_of_tendsto hρ_lim (Eventually.of_forall fun k ↦ div_nonneg (hβ_nn k) (Nat.cast_nonneg k))
  exact ⟨φ, β, ρ, hφ, hρ_nn, hβ_nn, hβ_sup, hlim, hρ_lim⟩

/-- For any sequence of bounded systems, there exists a subsequence along which every normalized
spectral moment `(S n).symMoment k` converges to a symmetric moment sequence `μ : ℕ → ℝ` preserving
normalization, odd vanishing, the bound `|μ k| ≤ 2 ^ k`, and Hankel positivity. -/
theorem exists_subseq_symMoment_tendsto (S : ℕ → BoundedSystem.{u}) :
    ∃ (φ : ℕ → ℕ) (μ : ℕ → ℝ),
      StrictMono φ ∧
      μ 0 = 1 ∧
      (∀ k, μ (2 * k + 1) = 0) ∧
      (∀ k, 0 ≤ μ (2 * k)) ∧
      (∀ k, |μ k| ≤ (2 : ℝ) ^ k) ∧
      (∀ (m : ℕ) (c : ℕ → ℝ),
        0 ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i * c j * μ (i + j)) ∧
      (∀ k, Tendsto (fun n ↦ (S (φ n)).symMoment k) atTop (nhds (μ k))) := by
  rcases exists_strictMono_tendsto_of_bdd (fun k n ↦ (S n).symMoment k) (fun k ↦ -((2 : ℝ) ^ k))
      (fun k ↦ (2 : ℝ) ^ k) (fun k n ↦ abs_le.mp ((S n).abs_symMoment_le k)) with
    ⟨φ, μ, hφ, hlim⟩
  have h0 : μ 0 = 1 := by
    have hconst : Tendsto (fun n ↦ (S (φ n)).symMoment 0) atTop (nhds 1) := by
      simpa only [symMoment_zero] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
    exact tendsto_nhds_unique (hlim 0) hconst
  have hodd : ∀ k, μ (2 * k + 1) = 0 := by
    intro k
    have hconst : Tendsto (fun n ↦ (S (φ n)).symMoment (2 * k + 1)) atTop (nhds 0) := by
      simpa only [symMoment_odd] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
    exact tendsto_nhds_unique (hlim (2 * k + 1)) hconst
  have heven : ∀ k, 0 ≤ μ (2 * k) := fun k ↦
    ge_of_tendsto (hlim (2 * k)) (Eventually.of_forall fun n ↦ (S (φ n)).symMoment_even_nonneg k)
  have habs : ∀ k, |μ k| ≤ (2 : ℝ) ^ k := fun k ↦
    abs_le.mpr
      ⟨ge_of_tendsto (hlim k)
          (Eventually.of_forall fun n ↦ (abs_le.mp ((S (φ n)).abs_symMoment_le k)).1),
        le_of_tendsto (hlim k)
          (Eventually.of_forall fun n ↦ (abs_le.mp ((S (φ n)).abs_symMoment_le k)).2)⟩
  have hhankel : ∀ (m : ℕ) (c : ℕ → ℝ),
      0 ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i * c j * μ (i + j) := by
    intro m c
    have hsum_range : ∀ (p : ℕ) (g : ℕ → ℕ → ℝ) (ℓ : ℕ → ℝ),
        (∀ i, Tendsto (g i) atTop (nhds (ℓ i))) →
        Tendsto (fun n ↦ ∑ i ∈ Finset.range p, g i n) atTop (nhds (∑ i ∈ Finset.range p, ℓ i)) := by
      intro p g ℓ hg
      induction p with
      | zero => simp
      | succ p ih =>
        simpa [Finset.sum_range_succ] using ih.add (hg p)
    have hsum_lim :
        Tendsto
          (fun n ↦ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            c i * c j * (S (φ n)).symMoment (i + j))
          atTop
          (nhds (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i * c j * μ (i + j))) := by
      refine hsum_range m _ _ fun i ↦ ?_
      refine hsum_range m _ _ fun j ↦ ?_
      exact (hlim (i + j)).const_mul (c i * c j)
    exact ge_of_tendsto hsum_lim
      (Eventually.of_forall fun n ↦ (S (φ n)).symMoment_hankel_nonneg m c)
  exact ⟨φ, μ, hφ, h0, hodd, heven, habs, hhankel, hlim⟩

/-- Whenever a sequence of bounded systems has diverging causal depth and branching-rate limits
`β k` with intensive density `β k / k → ρ`, the scale-normalized propagator stays eventually
uniformly bounded on every disk `‖z‖ < Real.exp (ρ / 2)`. -/
theorem exists_eventually_norm_fwdPropagator_le_of_fekete (S : ℕ → BoundedSystem.{u})
    {β : ℕ → ℝ} {ρ : ℝ}
    (hdepth : Tendsto (fun n ↦ (S n).causalDepth) atTop atTop)
    (hβ : ∀ k, Tendsto (fun n ↦ (S n).branchingRate k) atTop (nhds (β k)))
    (hρ : Tendsto (fun k : ℕ ↦ β k / (k : ℝ)) atTop (nhds ρ))
    {z : ℂ} (hz : ‖z‖ < Real.exp (ρ / 2)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖(S n).normFwdPropagator z‖ ≤ C := by
  have hexp_lim : Tendsto (fun k : ℕ ↦ Real.exp (β k / (2 * (k : ℝ)))) atTop
      (nhds (Real.exp (ρ / 2))) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (β k / (k : ℝ)) / 2) atTop (nhds (ρ / 2)) :=
      hρ.div_const 2
    have heq : (fun k : ℕ ↦ Real.exp (β k / (2 * (k : ℝ)))) =
        fun k : ℕ ↦ Real.exp ((β k / (k : ℝ)) / 2) := by
      ext k
      congr 1
      ring
    rw [heq]
    exact (Real.continuous_exp.tendsto (ρ / 2)).comp hdiv
  have hev_m : ∀ᶠ k in atTop, 0 < k ∧ ‖z‖ < Real.exp (β k / (2 * (k : ℝ))) :=
    (eventually_gt_atTop 0).and (hexp_lim.eventually (lt_mem_nhds hz))
  rcases hev_m.exists with ⟨m, hm_pos, hm_lt⟩
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hcontract_lim : ‖z‖ ^ m * Real.exp (-β m / 2) < 1 := by
    have hpow : ‖z‖ ^ m < (Real.exp (β m / (2 * (m : ℝ)))) ^ m :=
      pow_lt_pow_left₀ hm_lt (norm_nonneg z) hm_pos.ne'
    rw [← Real.exp_nat_mul] at hpow
    have harg : (m : ℝ) * (β m / (2 * (m : ℝ))) = β m / 2 := by
      field_simp [hm_real_pos.ne']
    rw [harg] at hpow
    have hmul := mul_lt_mul_of_pos_right hpow (Real.exp_pos (-β m / 2))
    rw [← Real.exp_add] at hmul
    have hzero : β m / 2 + -β m / 2 = 0 := by ring
    simpa [hzero] using hmul
  let η : ℝ := (1 + ‖z‖ ^ m * Real.exp (-β m / 2)) / 2
  have hη_gt : ‖z‖ ^ m * Real.exp (-β m / 2) < η := by dsimp only [η]; linarith
  have hη_lt : η < 1 := by dsimp only [η]; linarith
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη_lt
  have hev_depth : ∀ᶠ n in atTop, m < (S n).causalDepth :=
    hdepth.eventually (eventually_gt_atTop m)
  have hlim_rad : Tendsto (fun n ↦ Real.exp ((S n).branchingRate m / (2 * (m : ℝ)))) atTop
      (nhds (Real.exp (β m / (2 * (m : ℝ))))) :=
    (Real.continuous_exp.tendsto _).comp ((hβ m).div_const (2 * (m : ℝ)))
  have hev_rad : ∀ᶠ n in atTop, ‖z‖ < Real.exp ((S n).branchingRate m / (2 * (m : ℝ))) :=
    hlim_rad.eventually (lt_mem_nhds hm_lt)
  have hlim_fac : Tendsto (fun n ↦ ‖z‖ ^ m * Real.exp (-(S n).branchingRate m / 2)) atTop
      (nhds (‖z‖ ^ m * Real.exp (-β m / 2))) :=
    ((Real.continuous_exp.tendsto _).comp (((hβ m).neg).div_const 2)).const_mul (‖z‖ ^ m)
  have hev_fac : ∀ᶠ n in atTop, ‖z‖ ^ m * Real.exp (-(S n).branchingRate m / 2) < η :=
    hlim_fac.eventually (gt_mem_nhds hη_gt)
  refine ⟨(∑ r ∈ Finset.range m, ‖z‖ ^ r) * (1 - η)⁻¹, ?_⟩
  filter_upwards [hev_depth, hev_rad, hev_fac] with n hmd hrad hfac
  have hne : (S n).fwd ^ m ≠ 0 := (S n).fwd_pow_ne_zero_of_lt_causalDepth hmd
  have hf : (S n).fwd ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_pow hm_pos.ne'])
  have hfn_pos : 0 < ‖(S n).fwd‖ := norm_pos_iff.mpr hf
  have hnorm_z : ‖(((‖(S n).fwd‖⁻¹ : ℝ) : ℂ) * z)‖ * ‖(S n).fwd‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hfn_pos.le),
      mul_right_comm, inv_mul_cancel₀ hfn_pos.ne', one_mul]
  have hrad' : ‖(((‖(S n).fwd‖⁻¹ : ℝ) : ℂ) * z)‖ * ‖(S n).fwd‖ <
      Real.exp ((S n).branchingRate m / (2 * (m : ℝ))) := by
    rwa [hnorm_z]
  have hbound := (S n).norm_fwdPropagator_le_of_branchingRate hm_pos hmd hrad'
  rw [hnorm_z] at hbound
  have hinv_le : (1 - ‖z‖ ^ m * Real.exp (-(S n).branchingRate m / 2))⁻¹ ≤ (1 - η)⁻¹ :=
    inv_anti₀ h1mη_pos (by linarith)
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range m, ‖z‖ ^ r :=
    Finset.sum_nonneg fun r _ ↦ pow_nonneg (norm_nonneg z) r
  exact hbound.trans (mul_le_mul_of_nonneg_left hinv_le hsum_nn)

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
