module

public import BoundedSystem.Dynamics
public import BoundedSystem.Information
public import BoundedSystem.CausalCutoff
public import BoundedSystem.CausalGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module develops binary Shannon entropy, Hilbert–Schmidt purity, continuum-dense dyadic horizon
volume, half-system `log 2` entropy, and measurement purity decrease on a `BoundedSystem`:

- Binary Shannon entropy `binaryShannonEntropy`, projection entropy `B.projectionEntropy`,
  Hilbert–Schmidt distance `B.hsDistSq`, and purity `B.purity ρ ≥ 1` evaluated in `B.vacuum`.
- Cumulative dyadic horizon volume `B.horizonVolume k j = j / 2 ^ k` (`j ≤ 2 ^ k`), dense in
  `[0, 1]` inside a single `BoundedSystem` (`exists_horizonVolume_approx`).
- `flipAut`-complementary half-weight and `Real.log 2` entropy laws, realized on the splitting
  projection `B.splitLeft * star B.splitLeft`.
- Pythagorean purity-drop identity under `B.dyadicPinch k`, showing scale-`k` measurement never
  increases purity and strictly lowers purity on `B.symGenOf (B.dyadicChain k)` and
  `B.fluxGenOf (B.dyadicChain k)` for every `k ≥ 1`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section BinaryShannonEntropy

/-- Binary Shannon entropy `H(p) = -p log p - (1 - p) log (1 - p)` with `0 log 0 = 0`. -/
noncomputable def binaryShannonEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p) - (1 - p) * Real.log (1 - p)

@[simp]
theorem binaryShannonEntropy_zero : binaryShannonEntropy 0 = 0 := by
  simp [binaryShannonEntropy]

@[simp]
theorem binaryShannonEntropy_one : binaryShannonEntropy 1 = 0 := by
  simp [binaryShannonEntropy]

theorem binaryShannonEntropy_symm (p : ℝ) :
    binaryShannonEntropy (1 - p) = binaryShannonEntropy p := by
  unfold binaryShannonEntropy
  have h : 1 - (1 - p) = p := by ring
  rw [h]
  ring

theorem binaryShannonEntropy_half : binaryShannonEntropy (1 / 2 : ℝ) = Real.log 2 := by
  unfold binaryShannonEntropy
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

theorem binaryShannonEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryShannonEntropy p := by
  unfold binaryShannonEntropy
  have h1 : p * Real.log p ≤ 0 := by
    by_cases h0 : p = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)
  have h2 : (1 - p) * Real.log (1 - p) ≤ 0 := by
    have hq0 : 0 ≤ 1 - p := by linarith
    have hq1 : 1 - p ≤ 1 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hq0 (Real.log_nonpos hq0 hq1)
  linarith

theorem binaryShannonEntropy_le_log_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryShannonEntropy p ≤ Real.log 2 := by
  by_cases h0 : p = 0
  · rw [h0, binaryShannonEntropy_zero]
    exact Real.log_nonneg (by norm_num)
  by_cases h1 : p = 1
  · rw [h1, binaryShannonEntropy_one]
    exact Real.log_nonneg (by norm_num)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have hq_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (by intro h; exact h1 (by linarith))
  have hlog1 : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm1 : p * Real.log (1 / (2 * p)) ≤ p * (1 / (2 * p) - 1) :=
    mul_le_mul_of_nonneg_left hlog1 hp0
  have hm2 : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) :=
    mul_le_mul_of_nonneg_left hlog2 (by linarith)
  have hr1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
  have hr2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp
  have hl1 : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp_pos)]
    ring
  have hl2 : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hq_pos)]
    ring
  rw [hl1, hr1] at hm1
  rw [hl2, hr2] at hm2
  unfold binaryShannonEntropy
  linarith

end BinaryShannonEntropy

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Hilbert–Schmidt purity `B.vacuum (star ρ * ρ).re` relative to the vacuum state. -/
noncomputable def purity (ρ : B.Alg) : ℝ :=
  (B.vacuum (star ρ * ρ)).re

/-- Squared Hilbert–Schmidt distance `B.vacuum (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂)).re`. -/
noncomputable def hsDistSq (ρ₁ ρ₂ : B.Alg) : ℝ :=
  (B.vacuum (star (ρ₁ - ρ₂) * (ρ₁ - ρ₂))).re

theorem purity_nonneg (ρ : B.Alg) : 0 ≤ B.purity ρ := by
  have h := B.vacuum_nonneg (star_mul_self_nonneg ρ)
  exact (Complex.le_def.mp h).1

theorem purity_le_norm_sq (ρ : B.Alg) : B.purity ρ ≤ ‖ρ‖ ^ 2 := by
  unfold purity
  calc
    (B.vacuum (star ρ * ρ)).re ≤ ‖B.vacuum (star ρ * ρ)‖ := Complex.re_le_norm _
    _ ≤ ‖star ρ * ρ‖ := B.norm_vacuum_le _
    _ = ‖ρ‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]

theorem hsDistSq_nonneg (ρ₁ ρ₂ : B.Alg) : 0 ≤ B.hsDistSq ρ₁ ρ₂ := by
  have h := B.vacuum_nonneg (star_mul_self_nonneg (ρ₁ - ρ₂))
  exact (Complex.le_def.mp h).1

theorem purity_sub_one_eq_hsDistSq {ρ : B.Alg}
    (hsa : IsSelfAdjoint ρ) (hvac : B.vacuum ρ = 1) :
    B.purity ρ - 1 = B.hsDistSq ρ 1 := by
  unfold purity hsDistSq
  have hexp : star (ρ - 1) * (ρ - 1) = star ρ * ρ - (2 : ℂ) • ρ + 1 := by
    rw [star_sub, star_one, hsa.star_eq]
    have h2 : (2 : ℂ) • ρ = ρ + ρ := two_smul ℂ ρ
    rw [h2]
    noncomm_ring
  rw [hexp, map_add, map_sub, map_smul, hvac, B.vacuum_one]
  simp
  ring

theorem one_le_purity {ρ : B.Alg} (hsa : IsSelfAdjoint ρ) (hvac : B.vacuum ρ = 1) :
    1 ≤ B.purity ρ := by
  have h := B.purity_sub_one_eq_hsDistSq hsa hvac
  linarith [B.hsDistSq_nonneg ρ 1]

theorem purity_heisenbergEvol_of_mem_dyadicCore {H : B.Alg} (hH_core : H ∈ B.dyadicCore)
    (hH : IsSelfAdjoint H) (t : ℝ) (ρ : B.Alg) :
    B.purity (B.heisenbergEvol H hH t ρ) = B.purity ρ := by
  unfold purity
  rw [← map_star, ← map_mul, B.vacuum_heisenbergEvol_of_mem_dyadicCore hH_core]

@[simp]
theorem purity_flipAut (ρ : B.Alg) : B.purity (B.flipAut ρ) = B.purity ρ := by
  unfold purity
  rw [← map_star, ← map_mul, B.vacuum_flipAut]

@[simp]
theorem purity_signAut (ρ : B.Alg) : B.purity (B.signAut ρ) = B.purity ρ := by
  unfold purity
  rw [← map_star, ← map_mul, B.vacuum_signAut]

/-- Binary projection entropy `H(Re (B.vacuum P))` of an observable `P : B.Alg`. -/
noncomputable def projectionEntropy (P : B.Alg) : ℝ :=
  binaryShannonEntropy (B.vacuum P).re

theorem projectionEntropy_heisenbergEvol_of_commute
    {H P : B.Alg} (hH : IsSelfAdjoint H) (hcomm : Commute H P) (t : ℝ) :
    B.projectionEntropy (B.heisenbergEvol H hH t P) = B.projectionEntropy P := by
  unfold projectionEntropy
  rw [B.heisenbergEvol_eq_of_commute hH hcomm t]

theorem vacuum_proj_re_nonneg {P : B.Alg} (hP : IsProjection P) :
    0 ≤ (B.vacuum P).re := by
  have hmul : star P * P = P := by rw [hP.2.star_eq, hP.1]
  have hpos : (0 : ℂ) ≤ B.vacuum P := by
    simpa [hmul] using B.vacuum_nonneg (star_mul_self_nonneg P)
  exact (Complex.le_def.mp hpos).1

theorem vacuum_proj_re_le_one {P : B.Alg} (hP : IsProjection P) :
    (B.vacuum P).re ≤ 1 := by
  have hc := B.vacuum_proj_re_nonneg hP.complement
  rw [map_sub, B.vacuum_one, Complex.sub_re, Complex.one_re] at hc
  linarith

/-- Cumulative vacuum volume of the first `j` dyadic cells at resolution scale `k`. -/
noncomputable def horizonVolume (k j : ℕ) : ℝ :=
  (B.vacuum (B.dyadicRegionProj k (Finset.range j))).re

@[simp]
theorem horizonVolume_zero (k : ℕ) : B.horizonVolume k 0 = 0 := by
  simp [horizonVolume]

@[simp]
theorem horizonVolume_top (k : ℕ) : B.horizonVolume k (2 ^ k) = 1 := by
  rw [horizonVolume, B.dyadicRegionProj_range, B.vacuum_one, Complex.one_re]

theorem horizonVolume_eq {k j : ℕ} (hj : j ≤ 2 ^ k) :
    B.horizonVolume k j = (j : ℝ) / ((2 : ℝ) ^ k) := by
  unfold horizonVolume
  rw [B.vacuum_dyadicRegionProj, Finset.inter_eq_left.mpr (Finset.range_mono hj), Finset.card_range]
  have hcast : ((j : ℂ) * ((2 : ℂ) ^ k)⁻¹) = (((j : ℝ) / ((2 : ℝ) ^ k) : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv]
  rw [hcast, Complex.ofReal_re]

theorem horizonVolume_mono (k : ℕ) : Monotone (B.horizonVolume k) := by
  intro j₁ j₂ hle
  by_cases h2 : j₂ ≤ 2 ^ k
  · rw [B.horizonVolume_eq (hle.trans h2), B.horizonVolume_eq h2]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
  · have hmax : ∀ j, 2 ^ k ≤ j → B.horizonVolume k j = 1 := fun j hj ↦ by
      unfold horizonVolume
      rw [B.vacuum_dyadicRegionProj, Finset.inter_eq_right.mpr (Finset.range_mono hj),
        Finset.card_range, Nat.cast_pow, Nat.cast_ofNat,
        mul_inv_cancel₀ (pow_ne_zero k (by norm_num)), Complex.one_re]
    rw [hmax j₂ (by omega)]
    exact B.vacuum_proj_re_le_one (B.isProjection_dyadicRegionProj k _)

/-- Every target volume `x ∈ [0, 1]` is approximated within any `ε > 0` by `B.horizonVolume k j` at
a finite scale `k` inside a single `BoundedSystem`. -/
theorem exists_horizonVolume_approx {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε : 0 < ε) :
    ∃ k j : ℕ, j ≤ 2 ^ k ∧ |B.horizonVolume k j - x| < ε := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℝ) / ((2 : ℝ) ^ k) < ε := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨n, ?_⟩
    have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 / ε < (2 : ℝ) ^ n := hn.trans hpow
    rwa [div_lt_iff₀ hε, mul_comm] at h1
  let j : ℕ := Nat.floor (x * (2 : ℝ) ^ k)
  have hj_le : j ≤ 2 ^ k := by
    refine Nat.floor_le_of_le ?_
    have hmul : x * (2 : ℝ) ^ k ≤ 1 * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hx1 (by positivity)
    simpa using hmul
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hj1 : (j : ℝ) ≤ x * (2 : ℝ) ^ k := Nat.floor_le (mul_nonneg hx0 h2pos.le)
  have hj2 : x * (2 : ℝ) ^ k < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨k, j, hj_le, ?_⟩
  rw [B.horizonVolume_eq hj_le]
  have hsub1 : (j : ℝ) / (2 : ℝ) ^ k ≤ x := (div_le_iff₀ h2pos).mpr hj1
  have hsub2 : x - (j : ℝ) / (2 : ℝ) ^ k < 1 / (2 : ℝ) ^ k := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2pos]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hsub1), neg_sub]
  exact hsub2.trans hk

theorem projectionEntropy_dyadicRegionProj_nonneg (k : ℕ) (I : Finset ℕ) :
    0 ≤ B.projectionEntropy (B.dyadicRegionProj k I) :=
  binaryShannonEntropy_nonneg
    (B.vacuum_proj_re_nonneg (B.isProjection_dyadicRegionProj k I))
    (B.vacuum_proj_re_le_one (B.isProjection_dyadicRegionProj k I))

theorem projectionEntropy_dyadicRegionProj_le_log_two (k : ℕ) (I : Finset ℕ) :
    B.projectionEntropy (B.dyadicRegionProj k I) ≤ Real.log 2 :=
  binaryShannonEntropy_le_log_two
    (B.vacuum_proj_re_nonneg (B.isProjection_dyadicRegionProj k I))
    (B.vacuum_proj_re_le_one (B.isProjection_dyadicRegionProj k I))

/-- Any observable `P : B.Alg` summing with its causal reversal to `1` (`P + B.flipAut P = 1`)
carries vacuum weight `1 / 2`. -/
theorem vacuum_eq_half_of_add_flipAut_eq_one {P : B.Alg} (hsum : P + B.flipAut P = 1) :
    B.vacuum P = (2 : ℂ)⁻¹ := by
  have hvac : B.vacuum P + B.vacuum (B.flipAut P) = 1 := by
    rw [← map_add, hsum, B.vacuum_one]
  rw [B.vacuum_flipAut, ← two_mul] at hvac
  have hmul := congrArg ((2 : ℂ)⁻¹ * ·) hvac
  rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, mul_one] at hmul
  exact hmul

/-- Any observable `P : B.Alg` summing with its causal reversal to `1` carries projection entropy
`Real.log 2`. -/
theorem projectionEntropy_eq_log_two_of_add_flipAut_eq_one {P : B.Alg}
    (hsum : P + B.flipAut P = 1) :
    B.projectionEntropy P = Real.log 2 := by
  unfold projectionEntropy
  rw [B.vacuum_eq_half_of_add_flipAut_eq_one hsum]
  have hre : ((2 : ℂ)⁻¹).re = (1 / 2 : ℝ) := by norm_num
  rw [hre, binaryShannonEntropy_half]

/-- The half-system splitting projection `B.splitLeft * star B.splitLeft` carries entropy
`Real.log 2`. -/
theorem projectionEntropy_splitLeft_proj :
    B.projectionEntropy (B.splitLeft * star B.splitLeft) = Real.log 2 := by
  have hs := B.isRecursiveSplitting_split
  apply B.projectionEntropy_eq_log_two_of_add_flipAut_eq_one
  rw [hs.flipAut_left_proj, hs.range_add]

/-- Pythagorean purity-drop identity under scale-`k` dyadic pinching. -/
theorem purity_dyadicPinch_add_hsDistSq {ρ : B.Alg} (hρ : IsSelfAdjoint ρ) (k : ℕ) :
    B.purity (B.dyadicPinch k ρ) + B.hsDistSq ρ (B.dyadicPinch k ρ) = B.purity ρ := by
  have hEρ : IsSelfAdjoint (B.dyadicPinch k ρ) := B.isSelfAdjoint_dyadicPinch hρ
  have hcross1 : B.vacuum (ρ * B.dyadicPinch k ρ) =
      B.vacuum (B.dyadicPinch k ρ * B.dyadicPinch k ρ) := by
    have h2 := B.vacuum_star_mul_dyadicPinch k ρ (B.dyadicPinch k ρ)
    rw [hρ.star_eq, hEρ.star_eq, B.dyadicPinch_idem] at h2
    exact h2
  have hcross2 : B.vacuum (B.dyadicPinch k ρ * ρ) =
      B.vacuum (B.dyadicPinch k ρ * B.dyadicPinch k ρ) := by
    have h2 := congrArg star hcross1
    rw [← B.vacuum_star, ← B.vacuum_star, star_mul, star_mul, hρ.star_eq, hEρ.star_eq] at h2
    exact h2
  have hdiff : B.vacuum (star (ρ - B.dyadicPinch k ρ) * (ρ - B.dyadicPinch k ρ)) =
      B.vacuum (ρ * ρ) - B.vacuum (B.dyadicPinch k ρ * B.dyadicPinch k ρ) := by
    rw [star_sub, hρ.star_eq, hEρ.star_eq, sub_mul, mul_sub, mul_sub,
      map_sub, map_sub, map_sub, hcross1, hcross2]
    ring
  unfold purity hsDistSq
  rw [hdiff, hρ.star_eq, hEρ.star_eq, Complex.sub_re]
  ring

/-- Scale-`k` projective measurement never increases Hilbert–Schmidt purity. -/
theorem purity_dyadicPinch_le {ρ : B.Alg} (hρ : IsSelfAdjoint ρ) (k : ℕ) :
    B.purity (B.dyadicPinch k ρ) ≤ B.purity ρ := by
  linarith [B.purity_dyadicPinch_add_hsDistSq hρ k, B.hsDistSq_nonneg ρ (B.dyadicPinch k ρ)]

/-- Measuring at scale `k ≥ 1` strictly lowers the purity of `B.symGenOf (B.dyadicChain k)`. -/
theorem purity_dyadicPinch_symGenOf_dyadicChain_lt {k : ℕ} (hk : 1 ≤ k) :
    B.purity (B.dyadicPinch k (B.symGenOf (B.dyadicChain k))) <
      B.purity (B.symGenOf (B.dyadicChain k)) := by
  rw [B.dyadicPinch_symGenOf_dyadicChain, show B.purity 0 = 0 by simp [purity]]
  have h2k : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simpa using this
  let c : B.Alg := B.dyadicChain k
  have hc_dir : c ∈ B.Dir := B.dyadicChain_mem_dir k
  have hc2_vac : B.vacuum (c * c) = 0 := B.vacuum_eq_zero_of_mem_dir (B.dir_mul_mem hc_dir hc_dir)
  have hcs2_vac : B.vacuum (star c * star c) = 0 := by
    have h : star (star c * star c) = c * c := by rw [star_mul, star_star]
    exact B.vacuum_eq_zero_of_star_mem_dir (h ▸ B.dir_mul_mem hc_dir hc_dir)
  have hsc : star c * c = ∑ i ∈ Finset.range (2 ^ k - 1), B.dyadicProj k (i + 1) := by
    have h1 := B.dyadicChain_pow k 1 le_rfl (by omega)
    rw [pow_one] at h1
    change star c * c = _
    rw [show c = ∑ i ∈ Finset.range (2 ^ k - 1),
        B.dyadicIsom k i * star (B.dyadicIsom k (i + 1)) from rfl, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [star_mul, star_star, Finset.mul_sum, Finset.sum_eq_single i]
    · calc
        B.dyadicIsom k (i + 1) * star (B.dyadicIsom k i) *
            (B.dyadicIsom k i * star (B.dyadicIsom k (i + 1)))
          = B.dyadicIsom k (i + 1) * (star (B.dyadicIsom k i) * B.dyadicIsom k i) *
              star (B.dyadicIsom k (i + 1)) := by simp only [mul_assoc]
        _ = B.dyadicProj k (i + 1) := by rw [B.dyadicIsom_star_mul, mul_one, dyadicProj]
    · intro j hj hne
      have hj' := Finset.mem_range.mp hj
      calc
        B.dyadicIsom k (i + 1) * star (B.dyadicIsom k i) *
            (B.dyadicIsom k j * star (B.dyadicIsom k (j + 1)))
          = B.dyadicIsom k (i + 1) * (star (B.dyadicIsom k i) * B.dyadicIsom k j) *
              star (B.dyadicIsom k (j + 1)) := by simp only [mul_assoc]
        _ = 0 := by
              rw [B.dyadicIsom_star_mul_of_ne k i j (by omega) (by omega) hne.symm,
                mul_zero, zero_mul]
    · intro hnot
      exact absurd hi hnot
  have hvac_sc : (B.vacuum (star c * c)).re = ((2 ^ k - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ k) := by
    rw [hsc, map_sum]
    have hterm : ∀ i ∈ Finset.range (2 ^ k - 1),
        B.vacuum (B.dyadicProj k (i + 1)) = ((2 : ℂ) ^ k)⁻¹ := fun i hi ↦
      B.vacuum_dyadicProj k (i + 1) (by have := Finset.mem_range.mp hi; omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcast : ((2 ^ k - 1 : ℕ) : ℂ) * ((2 : ℂ) ^ k)⁻¹ =
        ((((2 ^ k - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ k) : ℝ) : ℂ) := by
      push_cast; rw [div_eq_mul_inv]
    rw [hcast, Complex.ofReal_re]
  have hvac_cs : B.vacuum (c * star c) = B.vacuum (star c * c) :=
    B.vacuum_mul_comm_of_mem_dyadicCore (B.dyadicChain_mem_dyadicCore k) (star c)
  unfold purity
  rw [(B.isSelfAdjoint_symGenOf c).star_eq, symGenOf, add_mul, mul_add, mul_add,
    map_add, map_add, map_add, hc2_vac, hcs2_vac, hvac_cs, zero_add, add_zero, Complex.add_re,
    hvac_sc]
  have hnum_pos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hq : 0 < ((2 ^ k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := div_pos hnum_pos hden_pos
  linarith

end BoundedSystem
