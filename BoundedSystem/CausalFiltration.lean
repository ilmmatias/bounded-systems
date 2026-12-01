module

public import BoundedSystem.States

/-!
This module develops the projection calculus, rank-layer foliations, and intrinsic causal time
operator of a `BoundedSystem` `B`:

- Normalized `k`-step source and target projections `B.sourceProj k` and `B.targetProj k`,
  self-adjoint and idempotent for every `k : ℕ`, swapped by `B.flipAut`, and fixed by `B.signAut`.
- If `B.sourceProj 1` and `B.targetProj 1` commute, then either `B.fwd ^ 2 = 0` or
  `‖B.fwd ^ 2‖ = ‖B.fwd‖ ^ 2`; contrapositively, any system with `0 < ‖B.fwd ^ 2‖ < ‖B.fwd‖ ^ 2` has
  non-commuting source and target projections.
- Nested past and future filtrations `1 = P₀ ≥ P₁ ≥ ⋯ ≥ P_d = 0` and `1 = Q₀ ≥ Q₁ ≥ ⋯ ≥ Q_d = 0`
  (commuting within each family unconditionally), yielding two orthogonal resolutions of the
  identity `B.pastLayerProj k = P_k - P_{k+1}` and `B.futureLayerProj k = Q_k - Q_{k+1}`.
- Intrinsic causal time operator `B.causalTimeOp = ∑ k ∈ Finset.range B.causalDepth, (Q_k - P_k)`,
  self-adjoint, `flipAut`-odd, `signAut`-even, and traceless in every `B.FaithfulTracialState`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Normalized `k`-step source projection `P_k = ‖B.fwd ^ k‖⁻² • (B.bwd ^ k * B.fwd ^ k)`; vanishes
when `B.fwd ^ k = 0`. -/
noncomputable def sourceProj (k : ℕ) : B.Alg :=
  (((‖B.fwd ^ k‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B.bwd ^ k * B.fwd ^ k)

/-- Normalized `k`-step target projection `Q_k = ‖B.fwd ^ k‖⁻² • (B.fwd ^ k * B.bwd ^ k)`; vanishes
when `B.fwd ^ k = 0`. -/
noncomputable def targetProj (k : ℕ) : B.Alg :=
  (((‖B.fwd ^ k‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B.fwd ^ k * B.bwd ^ k)

@[simp]
theorem star_sourceProj (k : ℕ) : star (B.sourceProj k) = B.sourceProj k := by
  rw [sourceProj, star_smul, star_mul, star_pow, star_pow, star_fwd, star_bwd,
    Complex.star_def, Complex.conj_ofReal]

@[simp]
theorem star_targetProj (k : ℕ) : star (B.targetProj k) = B.targetProj k := by
  rw [targetProj, star_smul, star_mul, star_pow, star_pow, star_fwd, star_bwd,
    Complex.star_def, Complex.conj_ofReal]

theorem isSelfAdjoint_sourceProj (k : ℕ) : IsSelfAdjoint (B.sourceProj k) :=
  B.star_sourceProj k

theorem isSelfAdjoint_targetProj (k : ℕ) : IsSelfAdjoint (B.targetProj k) :=
  B.star_targetProj k

@[simp]
theorem sourceProj_zero : B.sourceProj 0 = 1 := by
  simp [sourceProj]

@[simp]
theorem targetProj_zero : B.targetProj 0 = 1 := by
  simp [targetProj]

/-- Powers at or above `B.causalDepth` vanish unconditionally. -/
theorem fwd_pow_eq_zero_of_causalDepth_le {k : ℕ} (hk : B.causalDepth ≤ k) :
    B.fwd ^ k = 0 := by
  have hadd : B.causalDepth + (k - B.causalDepth) = k := Nat.add_sub_of_le hk
  rw [← hadd, pow_add, B.fwd_pow_causalDepth, zero_mul]

theorem sourceProj_eq_zero_of_causalDepth_le {k : ℕ} (hk : B.causalDepth ≤ k) :
    B.sourceProj k = 0 := by
  simp [sourceProj, B.fwd_pow_eq_zero_of_causalDepth_le hk]

theorem targetProj_eq_zero_of_causalDepth_le {k : ℕ} (hk : B.causalDepth ≤ k) :
    B.targetProj k = 0 := by
  simp [targetProj, B.fwd_pow_eq_zero_of_causalDepth_le hk]

/-- Idempotence of `B.sourceProj k` for every `k : ℕ`. -/
theorem sourceProj_mul_self (k : ℕ) : B.sourceProj k * B.sourceProj k = B.sourceProj k := by
  by_cases hk : B.fwd ^ k = 0
  · simp [sourceProj, hk]
  · have hnorm : (‖B.fwd ^ k‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    have hnormC : ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
    rw [sourceProj, smul_mul_smul_comm, B.bwd_pow_mul_fwd_pow_sq k, smul_smul]
    congr 1
    rw [Complex.ofReal_inv, mul_assoc, inv_mul_cancel₀ hnormC, mul_one]

/-- Idempotence of `B.targetProj k` for every `k : ℕ`. -/
theorem targetProj_mul_self (k : ℕ) : B.targetProj k * B.targetProj k = B.targetProj k := by
  by_cases hk : B.fwd ^ k = 0
  · simp [targetProj, hk]
  · have hnorm : (‖B.fwd ^ k‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    have hnormC : ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
    rw [targetProj, smul_mul_smul_comm, B.fwd_pow_mul_bwd_pow_sq k, smul_smul]
    congr 1
    rw [Complex.ofReal_inv, mul_assoc, inv_mul_cancel₀ hnormC, mul_one]

/-- `B.fwd ^ k * B.sourceProj k = B.fwd ^ k`. -/
theorem fwd_pow_mul_sourceProj (k : ℕ) : B.fwd ^ k * B.sourceProj k = B.fwd ^ k := by
  by_cases hk : B.fwd ^ k = 0
  · simp [sourceProj, hk]
  · have hnorm : (‖B.fwd ^ k‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    have hnormC : ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
    have hpi : B.fwd ^ k * B.bwd ^ k * B.fwd ^ k =
        ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.fwd ^ k := by
      have h := B.power_scaled_partial_isometry k
      rw [star_pow, star_fwd] at h
      exact h
    rw [sourceProj, mul_smul_comm, ← mul_assoc, hpi, smul_smul,
      Complex.ofReal_inv, inv_mul_cancel₀ hnormC, one_smul]

/-- `B.targetProj k * B.fwd ^ k = B.fwd ^ k`. -/
theorem targetProj_mul_fwd_pow (k : ℕ) : B.targetProj k * B.fwd ^ k = B.fwd ^ k := by
  by_cases hk : B.fwd ^ k = 0
  · simp [targetProj, hk]
  · have hnorm : (‖B.fwd ^ k‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    have hnormC : ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
    have hpi : B.fwd ^ k * B.bwd ^ k * B.fwd ^ k =
        ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.fwd ^ k := by
      have h := B.power_scaled_partial_isometry k
      rw [star_pow, star_fwd] at h
      exact h
    rw [targetProj, smul_mul_assoc, hpi, smul_smul,
      Complex.ofReal_inv, inv_mul_cancel₀ hnormC, one_smul]

/-- `B.sourceProj k * B.bwd ^ k = B.bwd ^ k`. -/
theorem sourceProj_mul_bwd_pow (k : ℕ) : B.sourceProj k * B.bwd ^ k = B.bwd ^ k := by
  have h := congrArg star (B.fwd_pow_mul_sourceProj k)
  simpa [star_mul, star_pow] using h

/-- `B.bwd ^ k * B.targetProj k = B.bwd ^ k`. -/
theorem bwd_pow_mul_targetProj (k : ℕ) : B.bwd ^ k * B.targetProj k = B.bwd ^ k := by
  have h := congrArg star (B.targetProj_mul_fwd_pow k)
  simpa [star_mul, star_pow] using h

@[simp]
theorem flipAut_sourceProj (k : ℕ) : B.flipAut (B.sourceProj k) = B.targetProj k := by
  rw [sourceProj, targetProj, map_smul, map_mul, map_pow, map_pow, B.flipAut_bwd,
    B.flipAut_fwd, star_fwd]

@[simp]
theorem flipAut_targetProj (k : ℕ) : B.flipAut (B.targetProj k) = B.sourceProj k := by
  rw [← B.flipAut_sourceProj k, B.flipAut_flipAut]

@[simp]
theorem signAut_sourceProj (k : ℕ) : B.signAut (B.sourceProj k) = B.sourceProj k := by
  rw [sourceProj, map_smul, map_mul, map_pow, map_pow, B.signAut_bwd, B.signAut_fwd,
    neg_pow B.bwd k, neg_pow B.fwd k]
  congr 1
  calc
    (-1 : B.Alg) ^ k * B.bwd ^ k * ((-1 : B.Alg) ^ k * B.fwd ^ k)
      = (-1 : B.Alg) ^ k * ((-1 : B.Alg) ^ k * B.bwd ^ k) * B.fwd ^ k := by
          rw [← mul_assoc, mul_assoc ((-1 : B.Alg) ^ k) (B.bwd ^ k),
            ((Commute.neg_one_right (B.bwd ^ k)).pow_right k).eq]
    _ = (-1 : B.Alg) ^ (2 * k) * (B.bwd ^ k * B.fwd ^ k) := by
          rw [← mul_assoc ((-1 : B.Alg) ^ k), ← pow_add, ← two_mul, mul_assoc]
    _ = B.bwd ^ k * B.fwd ^ k := by
          rw [pow_mul]
          simp

@[simp]
theorem signAut_targetProj (k : ℕ) : B.signAut (B.targetProj k) = B.targetProj k := by
  rw [targetProj, map_smul, map_mul, map_pow, map_pow, B.signAut_fwd, B.signAut_bwd,
    neg_pow B.fwd k, neg_pow B.bwd k]
  congr 1
  calc
    (-1 : B.Alg) ^ k * B.fwd ^ k * ((-1 : B.Alg) ^ k * B.bwd ^ k)
      = (-1 : B.Alg) ^ k * ((-1 : B.Alg) ^ k * B.fwd ^ k) * B.bwd ^ k := by
          rw [← mul_assoc, mul_assoc ((-1 : B.Alg) ^ k) (B.fwd ^ k),
            ((Commute.neg_one_right (B.fwd ^ k)).pow_right k).eq]
    _ = (-1 : B.Alg) ^ (2 * k) * (B.fwd ^ k * B.bwd ^ k) := by
          rw [← mul_assoc ((-1 : B.Alg) ^ k), ← pow_add, ← two_mul, mul_assoc]
    _ = B.fwd ^ k * B.bwd ^ k := by
          rw [pow_mul]
          simp

/-- If the 1-step source and target projections `B.sourceProj 1` and `B.targetProj 1` commute, then
either `B.fwd ^ 2 = 0` or `‖B.fwd ^ 2‖ = ‖B.fwd‖ ^ 2`. -/
theorem fwd_sq_eq_zero_or_norm_fwd_sq_eq_of_commute_proj
    (hcomm : Commute (B.sourceProj 1) (B.targetProj 1)) :
    B.fwd ^ 2 = 0 ∨ ‖B.fwd ^ 2‖ = ‖B.fwd‖ ^ 2 := by
  by_cases h2 : B.fwd ^ 2 = 0
  · exact Or.inl h2
  · right
    have hf : B.fwd ≠ 0 := by
      intro h0
      exact h2 (by simp [h0])
    have hr_pos : 0 < ‖B.fwd‖ := norm_pos_iff.mpr hf
    have hr_ne : ‖B.fwd‖ ≠ 0 := hr_pos.ne'
    let V : B.Alg := ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.fwd
    have hVstarV : star V * V = B.sourceProj 1 := by
      rw [sourceProj, pow_one, pow_one, star_smul, Complex.star_def, Complex.conj_ofReal,
        star_fwd, smul_mul_smul_comm]
      congr 1
      rw [← Complex.ofReal_mul, ← sq, inv_pow]
    have hVVstar : V * star V = B.targetProj 1 := by
      rw [targetProj, pow_one, pow_one, star_smul, Complex.star_def, Complex.conj_ofReal,
        star_fwd, smul_mul_smul_comm]
      congr 1
      rw [← Complex.ofReal_mul, ← sq, inv_pow]
    have hQV : B.targetProj 1 * V = V := by
      have h1 := B.targetProj_mul_fwd_pow 1
      rw [pow_one] at h1
      rw [mul_smul_comm, h1]
    let X : B.Alg := star (V ^ 2) * V ^ 2
    have hX_eq : X = star V * B.sourceProj 1 * V := by
      change star (V ^ 2) * V ^ 2 = star V * B.sourceProj 1 * V
      rw [sq, star_mul, ← hVstarV]
      simp only [mul_assoc]
    have hX_idem : X * X = X := by
      calc
        X * X
          = (star V * B.sourceProj 1 * V) * (star V * B.sourceProj 1 * V) := by rw [hX_eq]
        _ = star V * B.sourceProj 1 * (V * star V) * B.sourceProj 1 * V := by
            simp only [mul_assoc]
        _ = star V * (B.sourceProj 1 * B.targetProj 1) * B.sourceProj 1 * V := by
            rw [hVVstar]
            simp only [mul_assoc]
        _ = star V * B.targetProj 1 * (B.sourceProj 1 * B.sourceProj 1) * V := by
            rw [hcomm.eq]
            simp only [mul_assoc]
        _ = star V * (B.targetProj 1 * B.sourceProj 1) * V := by
            rw [B.sourceProj_mul_self 1]
            simp only [mul_assoc]
        _ = star V * B.sourceProj 1 * (B.targetProj 1 * V) := by
            rw [← hcomm.eq]
            simp only [mul_assoc]
        _ = star V * B.sourceProj 1 * V := by rw [hQV]
        _ = X := hX_eq.symm
    have hX_star : star X = X := by
      change star (star (V ^ 2) * V ^ 2) = star (V ^ 2) * V ^ 2
      rw [star_mul, star_star]
    have hX_norm : ‖X‖ = ‖V ^ 2‖ * ‖V ^ 2‖ := CStarRing.norm_star_mul_self
    have hX_sq : ‖X‖ * ‖X‖ = ‖X‖ := by
      calc
        ‖X‖ * ‖X‖ = ‖star X * X‖ := (CStarRing.norm_star_mul_self).symm
        _ = ‖X * X‖ := by rw [hX_star]
        _ = ‖X‖ := by rw [hX_idem]
    have hV2_eq : V ^ 2 = (((‖B.fwd‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • B.fwd ^ 2 := by
      rw [smul_pow]
      congr 1
      rw [← Complex.ofReal_pow, inv_pow]
    have hV2_ne : V ^ 2 ≠ 0 := by
      rw [hV2_eq]
      exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hr_ne))) h2
    have hX_ne : ‖X‖ ≠ 0 := by
      rw [hX_norm]
      exact mul_ne_zero (norm_ne_zero_iff.mpr hV2_ne) (norm_ne_zero_iff.mpr hV2_ne)
    have hX_one : ‖X‖ = 1 := mul_left_cancel₀ hX_ne (by simpa [mul_one] using hX_sq)
    have hV2_norm : ‖V ^ 2‖ = 1 := by
      have hsq1 : ‖V ^ 2‖ * ‖V ^ 2‖ = 1 := by rw [← hX_norm, hX_one]
      nlinarith [norm_nonneg (V ^ 2)]
    have hV2_norm_eq : ‖V ^ 2‖ = (‖B.fwd‖ ^ 2)⁻¹ * ‖B.fwd ^ 2‖ := by
      rw [hV2_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hinv : (‖B.fwd‖ ^ 2)⁻¹ * ‖B.fwd ^ 2‖ = 1 := by rw [← hV2_norm_eq, hV2_norm]
    have hr2_ne : ‖B.fwd‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
    calc
      ‖B.fwd ^ 2‖ = ‖B.fwd‖ ^ 2 * ((‖B.fwd‖ ^ 2)⁻¹ * ‖B.fwd ^ 2‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hr2_ne, one_mul]
      _ = ‖B.fwd‖ ^ 2 := by rw [hinv, mul_one]

/-- If `B.sourceProj j` and `B.targetProj k` commute, then either `B.fwd ^ (j + k) = 0` or
`‖B.fwd ^ (j + k)‖ = ‖B.fwd ^ j‖ * ‖B.fwd ^ k‖`. -/
theorem fwd_pow_add_eq_zero_or_norm_eq_of_commute_proj {j k : ℕ}
    (hcomm : Commute (B.sourceProj j) (B.targetProj k)) :
    B.fwd ^ (j + k) = 0 ∨ ‖B.fwd ^ (j + k)‖ = ‖B.fwd ^ j‖ * ‖B.fwd ^ k‖ := by
  by_cases hjk : B.fwd ^ (j + k) = 0
  · exact Or.inl hjk
  · right
    have hj : B.fwd ^ j ≠ 0 := by
      intro h0
      exact hjk (by rw [pow_add, h0, zero_mul])
    have hk : B.fwd ^ k ≠ 0 := by
      intro h0
      exact hjk (by rw [pow_add, h0, mul_zero])
    have hrj_pos : 0 < ‖B.fwd ^ j‖ := norm_pos_iff.mpr hj
    have hrk_pos : 0 < ‖B.fwd ^ k‖ := norm_pos_iff.mpr hk
    have hrj_ne : ‖B.fwd ^ j‖ ≠ 0 := hrj_pos.ne'
    have hrk_ne : ‖B.fwd ^ k‖ ≠ 0 := hrk_pos.ne'
    let V : B.Alg := ((‖B.fwd ^ j‖⁻¹ : ℝ) : ℂ) • B.fwd ^ j
    let W : B.Alg := ((‖B.fwd ^ k‖⁻¹ : ℝ) : ℂ) • B.fwd ^ k
    have hVstarV : star V * V = B.sourceProj j := by
      rw [sourceProj, star_smul, Complex.star_def, Complex.conj_ofReal, star_pow, star_fwd,
        smul_mul_smul_comm]
      congr 1
      rw [← Complex.ofReal_mul, ← sq, inv_pow]
    have hWWstar : W * star W = B.targetProj k := by
      rw [targetProj, star_smul, Complex.star_def, Complex.conj_ofReal, star_pow, star_fwd,
        smul_mul_smul_comm]
      congr 1
      rw [← Complex.ofReal_mul, ← sq, inv_pow]
    have hQW : B.targetProj k * W = W := by
      rw [mul_smul_comm, B.targetProj_mul_fwd_pow k]
    let X : B.Alg := star (V * W) * (V * W)
    have hX_eq : X = star W * B.sourceProj j * W := by
      change star (V * W) * (V * W) = star W * B.sourceProj j * W
      rw [star_mul, ← hVstarV]
      simp only [mul_assoc]
    have hX_idem : X * X = X := by
      calc
        X * X
          = (star W * B.sourceProj j * W) * (star W * B.sourceProj j * W) := by rw [hX_eq]
        _ = star W * B.sourceProj j * (W * star W) * B.sourceProj j * W := by
            simp only [mul_assoc]
        _ = star W * (B.sourceProj j * B.targetProj k) * B.sourceProj j * W := by
            rw [hWWstar]
            simp only [mul_assoc]
        _ = star W * B.targetProj k * (B.sourceProj j * B.sourceProj j) * W := by
            rw [hcomm.eq]
            simp only [mul_assoc]
        _ = star W * (B.targetProj k * B.sourceProj j) * W := by
            rw [B.sourceProj_mul_self j]
            simp only [mul_assoc]
        _ = star W * B.sourceProj j * (B.targetProj k * W) := by
            rw [← hcomm.eq]
            simp only [mul_assoc]
        _ = star W * B.sourceProj j * W := by rw [hQW]
        _ = X := hX_eq.symm
    have hX_star : star X = X := by
      change star (star (V * W) * (V * W)) = star (V * W) * (V * W)
      rw [star_mul, star_star]
    have hX_norm : ‖X‖ = ‖V * W‖ * ‖V * W‖ := CStarRing.norm_star_mul_self
    have hX_sq : ‖X‖ * ‖X‖ = ‖X‖ := by
      calc
        ‖X‖ * ‖X‖ = ‖star X * X‖ := (CStarRing.norm_star_mul_self).symm
        _ = ‖X * X‖ := by rw [hX_star]
        _ = ‖X‖ := by rw [hX_idem]
    have hVW_eq : V * W = (((‖B.fwd ^ j‖ * ‖B.fwd ^ k‖ : ℝ)⁻¹ : ℝ) : ℂ) • B.fwd ^ (j + k) := by
      rw [smul_mul_smul_comm, ← pow_add]
      congr 1
      rw [← Complex.ofReal_mul, mul_inv_rev, mul_comm]
    have hVW_ne : V * W ≠ 0 := by
      rw [hVW_eq]
      exact smul_ne_zero
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (mul_ne_zero hrj_ne hrk_ne))) hjk
    have hX_ne : ‖X‖ ≠ 0 := by
      rw [hX_norm]
      exact mul_ne_zero (norm_ne_zero_iff.mpr hVW_ne) (norm_ne_zero_iff.mpr hVW_ne)
    have hX_one : ‖X‖ = 1 := mul_left_cancel₀ hX_ne (by simpa [mul_one] using hX_sq)
    have hVW_norm : ‖V * W‖ = 1 := by
      have hsq1 : ‖V * W‖ * ‖V * W‖ = 1 := by rw [← hX_norm, hX_one]
      nlinarith [norm_nonneg (V * W)]
    have hVW_norm_eq : ‖V * W‖ = (‖B.fwd ^ j‖ * ‖B.fwd ^ k‖)⁻¹ * ‖B.fwd ^ (j + k)‖ := by
      rw [hVW_eq, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hrj_pos.le hrk_pos.le))]
    have hinv : (‖B.fwd ^ j‖ * ‖B.fwd ^ k‖)⁻¹ * ‖B.fwd ^ (j + k)‖ = 1 := by
      rw [← hVW_norm_eq, hVW_norm]
    have hprod_ne : ‖B.fwd ^ j‖ * ‖B.fwd ^ k‖ ≠ 0 := mul_ne_zero hrj_ne hrk_ne
    calc
      ‖B.fwd ^ (j + k)‖ = (‖B.fwd ^ j‖ * ‖B.fwd ^ k‖) *
          ((‖B.fwd ^ j‖ * ‖B.fwd ^ k‖)⁻¹ * ‖B.fwd ^ (j + k)‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]
      _ = ‖B.fwd ^ j‖ * ‖B.fwd ^ k‖ := by rw [hinv, mul_one]

/-- Any system with `B.fwd ^ 2 ≠ 0` and strict sub-multiplicativity `‖B.fwd ^ 2‖ < ‖B.fwd‖ ^ 2` has
non-commuting source and target projections. -/
theorem not_commute_proj_of_norm_fwd_sq_lt (h2 : B.fwd ^ 2 ≠ 0)
    (hlt : ‖B.fwd ^ 2‖ < ‖B.fwd‖ ^ 2) :
    ¬ Commute (B.sourceProj 1) (B.targetProj 1) := by
  intro hcomm
  rcases B.fwd_sq_eq_zero_or_norm_fwd_sq_eq_of_commute_proj hcomm with h0 | heq
  · exact h2 h0
  · exact hlt.ne heq

/-- One-step past filtration nesting `P_k * P_{k+1} = P_{k+1}`. -/
theorem sourceProj_mul_succ (k : ℕ) :
    B.sourceProj k * B.sourceProj (k + 1) = B.sourceProj (k + 1) := by
  have hdef : B.sourceProj (k + 1) =
      (((‖B.fwd ^ (k + 1)‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B.bwd ^ (k + 1) * B.fwd ^ (k + 1)) := rfl
  rw [hdef, mul_smul_comm, pow_succ B.bwd k, ← mul_assoc (B.sourceProj k),
    ← mul_assoc (B.sourceProj k), B.sourceProj_mul_bwd_pow k, ← pow_succ B.bwd k]

/-- Past filtration nesting `P_j * P_k = P_k` whenever `j ≤ k`. -/
theorem sourceProj_mul_of_le {j k : ℕ} (h : j ≤ k) :
    B.sourceProj j * B.sourceProj k = B.sourceProj k := by
  induction h with
  | refl => exact B.sourceProj_mul_self j
  | @step m _ ih =>
      calc
        B.sourceProj j * B.sourceProj (m + 1)
          = B.sourceProj j * (B.sourceProj m * B.sourceProj (m + 1)) := by
              rw [B.sourceProj_mul_succ m]
        _ = (B.sourceProj j * B.sourceProj m) * B.sourceProj (m + 1) := by rw [mul_assoc]
        _ = B.sourceProj m * B.sourceProj (m + 1) := by rw [ih]
        _ = B.sourceProj (m + 1) := B.sourceProj_mul_succ m

/-- Reversed past filtration nesting `P_j * P_k = P_j` whenever `k ≤ j`. -/
theorem sourceProj_mul_of_ge {j k : ℕ} (h : k ≤ j) :
    B.sourceProj j * B.sourceProj k = B.sourceProj j := by
  have hs := congrArg star (B.sourceProj_mul_of_le h)
  simpa [star_mul] using hs

/-- Source projections commute pairwise unconditionally. -/
theorem commute_sourceProj (j k : ℕ) : Commute (B.sourceProj j) (B.sourceProj k) := by
  rcases le_total j k with h | h
  · change B.sourceProj j * B.sourceProj k = B.sourceProj k * B.sourceProj j
    rw [B.sourceProj_mul_of_le h, B.sourceProj_mul_of_ge h]
  · change B.sourceProj j * B.sourceProj k = B.sourceProj k * B.sourceProj j
    rw [B.sourceProj_mul_of_ge h, B.sourceProj_mul_of_le h]

/-- Future filtration nesting `Q_j * Q_k = Q_k` whenever `j ≤ k`. -/
theorem targetProj_mul_of_le {j k : ℕ} (h : j ≤ k) :
    B.targetProj j * B.targetProj k = B.targetProj k := by
  have hf := congrArg B.flipAut (B.sourceProj_mul_of_le h)
  simpa [map_mul] using hf

/-- Reversed future filtration nesting `Q_j * Q_k = Q_j` whenever `k ≤ j`. -/
theorem targetProj_mul_of_ge {j k : ℕ} (h : k ≤ j) :
    B.targetProj j * B.targetProj k = B.targetProj j := by
  have hf := congrArg B.flipAut (B.sourceProj_mul_of_ge h)
  simpa [map_mul] using hf

/-- Target projections commute pairwise unconditionally. -/
theorem commute_targetProj (j k : ℕ) : Commute (B.targetProj j) (B.targetProj k) := by
  have hf := congrArg B.flipAut (B.commute_sourceProj j k).eq
  change B.targetProj j * B.targetProj k = B.targetProj k * B.targetProj j
  simpa [map_mul] using hf

/-- `k`-th past rank-layer projection `Π^past_k = P_k - P_{k+1}`. -/
noncomputable def pastLayerProj (k : ℕ) : B.Alg :=
  B.sourceProj k - B.sourceProj (k + 1)

/-- `k`-th future rank-layer projection `Π^fut_k = Q_k - Q_{k+1}`. -/
noncomputable def futureLayerProj (k : ℕ) : B.Alg :=
  B.targetProj k - B.targetProj (k + 1)

@[simp]
theorem star_pastLayerProj (k : ℕ) : star (B.pastLayerProj k) = B.pastLayerProj k := by
  rw [pastLayerProj, star_sub, star_sourceProj, star_sourceProj]

@[simp]
theorem star_futureLayerProj (k : ℕ) : star (B.futureLayerProj k) = B.futureLayerProj k := by
  rw [futureLayerProj, star_sub, star_targetProj, star_targetProj]

@[simp]
theorem flipAut_pastLayerProj (k : ℕ) : B.flipAut (B.pastLayerProj k) = B.futureLayerProj k := by
  rw [pastLayerProj, futureLayerProj, map_sub, flipAut_sourceProj, flipAut_sourceProj]

@[simp]
theorem flipAut_futureLayerProj (k : ℕ) : B.flipAut (B.futureLayerProj k) = B.pastLayerProj k := by
  rw [← B.flipAut_pastLayerProj k, B.flipAut_flipAut]

@[simp]
theorem signAut_pastLayerProj (k : ℕ) : B.signAut (B.pastLayerProj k) = B.pastLayerProj k := by
  rw [pastLayerProj, map_sub, signAut_sourceProj, signAut_sourceProj]

@[simp]
theorem signAut_futureLayerProj (k : ℕ) :
    B.signAut (B.futureLayerProj k) = B.futureLayerProj k := by
  rw [futureLayerProj, map_sub, signAut_targetProj, signAut_targetProj]

/-- Idempotence of each past rank-layer projection. -/
theorem pastLayerProj_mul_self (k : ℕ) :
    B.pastLayerProj k * B.pastLayerProj k = B.pastLayerProj k := by
  rw [pastLayerProj, sub_mul, mul_sub, mul_sub, B.sourceProj_mul_self k,
    B.sourceProj_mul_self (k + 1), B.sourceProj_mul_of_le (Nat.le_succ k),
    B.sourceProj_mul_of_ge (Nat.le_succ k)]
  abel

/-- Idempotence of each future rank-layer projection. -/
theorem futureLayerProj_mul_self (k : ℕ) :
    B.futureLayerProj k * B.futureLayerProj k = B.futureLayerProj k := by
  have hf := congrArg B.flipAut (B.pastLayerProj_mul_self k)
  simpa [map_mul] using hf

/-- Pairwise orthogonality of past rank-layer projections for `j < k`. -/
theorem pastLayerProj_mul_of_lt {j k : ℕ} (h : j < k) :
    B.pastLayerProj j * B.pastLayerProj k = 0 := by
  have h1 : j ≤ k := h.le
  have h2 : j ≤ k + 1 := Nat.le_succ_of_le h.le
  have h3 : j + 1 ≤ k := h
  have h4 : j + 1 ≤ k + 1 := Nat.succ_le_succ h.le
  rw [pastLayerProj, pastLayerProj, sub_mul, mul_sub, mul_sub,
    B.sourceProj_mul_of_le h1, B.sourceProj_mul_of_le h2,
    B.sourceProj_mul_of_le h3, B.sourceProj_mul_of_le h4]
  abel

/-- Pairwise orthogonality of distinct past rank-layer projections. -/
theorem pastLayerProj_mul_of_ne {j k : ℕ} (h : j ≠ k) :
    B.pastLayerProj j * B.pastLayerProj k = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact B.pastLayerProj_mul_of_lt hlt
  · have hs := congrArg star (B.pastLayerProj_mul_of_lt hgt)
    simpa [star_mul] using hs

/-- Pairwise orthogonality of distinct future rank-layer projections. -/
theorem futureLayerProj_mul_of_ne {j k : ℕ} (h : j ≠ k) :
    B.futureLayerProj j * B.futureLayerProj k = 0 := by
  have hf := congrArg B.flipAut (B.pastLayerProj_mul_of_ne h)
  simpa [map_mul] using hf

private theorem sum_range_sub_succ {A : Type*} [AddCommGroup A] (f : ℕ → A) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-- Completeness of the past rank-layer resolution of the identity. -/
theorem sum_pastLayerProj :
    ∑ k ∈ Finset.range B.causalDepth, B.pastLayerProj k = 1 := by
  have h := sum_range_sub_succ B.sourceProj B.causalDepth
  simpa [pastLayerProj, B.sourceProj_eq_zero_of_causalDepth_le le_rfl] using h

/-- Completeness of the future rank-layer resolution of the identity. -/
theorem sum_futureLayerProj :
    ∑ k ∈ Finset.range B.causalDepth, B.futureLayerProj k = 1 := by
  have h := sum_range_sub_succ B.targetProj B.causalDepth
  simpa [futureLayerProj, B.targetProj_eq_zero_of_causalDepth_le le_rfl] using h

/-- Intrinsic causal time operator `T_causal = ∑ k ∈ Finset.range B.causalDepth, (Q_k - P_k)`. -/
noncomputable def causalTimeOp : B.Alg :=
  ∑ k ∈ Finset.range B.causalDepth, (B.targetProj k - B.sourceProj k)

@[simp]
theorem star_causalTimeOp : star B.causalTimeOp = B.causalTimeOp := by
  rw [causalTimeOp, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_sub, star_targetProj, star_sourceProj]

theorem isSelfAdjoint_causalTimeOp : IsSelfAdjoint B.causalTimeOp :=
  B.star_causalTimeOp

/-- `T_causal` is strictly `flipAut`-odd (reverses sign under causal reversal). -/
@[simp]
theorem flipAut_causalTimeOp : B.flipAut B.causalTimeOp = -B.causalTimeOp := by
  rw [causalTimeOp, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sub, flipAut_targetProj, flipAut_sourceProj, neg_sub]

/-- `T_causal` is strictly `signAut`-even (invariant under parity/charge flip). -/
@[simp]
theorem signAut_causalTimeOp : B.signAut B.causalTimeOp = B.causalTimeOp := by
  rw [causalTimeOp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sub, signAut_targetProj, signAut_sourceProj]

/-- Every `B.FaithfulTracialState` assigns mean causal time `0`. -/
theorem tracial_causalTimeOp (τ : B.FaithfulTracialState) :
    τ.toPosMap B.causalTimeOp = 0 := by
  have h1 : τ.toPosMap (B.flipAut B.causalTimeOp) = τ.toPosMap B.causalTimeOp :=
    τ.flipAut_inv B.causalTimeOp
  rw [B.flipAut_causalTimeOp, map_neg] at h1
  have h2 : τ.toPosMap B.causalTimeOp + τ.toPosMap B.causalTimeOp = 0 := by
    calc
      τ.toPosMap B.causalTimeOp + τ.toPosMap B.causalTimeOp
        = -τ.toPosMap B.causalTimeOp + τ.toPosMap B.causalTimeOp := by rw [h1]
      _ = 0 := neg_add_cancel _
  have h3 : (2 : ℂ) * τ.toPosMap B.causalTimeOp = 0 := by
    rwa [two_mul]
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

/-- Whenever `B.fwd ≠ 0`, `B.causalTimeOp` alone generates a strictly proper subalgebra. -/
theorem elemental_causalTimeOp_ne_top (hf : B.fwd ≠ 0) :
    StarAlgebra.elemental ℂ B.causalTimeOp ≠ ⊤ := by
  have hmem : B.causalTimeOp ∈ B.signFixedSubalgebra := B.signAut_causalTimeOp
  have hle_adjoin : StarAlgebra.adjoin ℂ ({B.causalTimeOp} : Set B.Alg) ≤
      B.signFixedSubalgebra := by
    rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hmem
  have hle := StarSubalgebra.topologicalClosure_minimal hle_adjoin B.isClosed_signFixedSubalgebra
  intro htop
  have hfwd : B.fwd ∈ StarAlgebra.elemental ℂ B.causalTimeOp := by rw [htop]; trivial
  exact B.fwd_not_mem_signFixedSubalgebra hf (hle hfwd)

end BoundedSystem
