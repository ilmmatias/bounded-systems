module

public import BoundedSystem.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
This module develops the Pauli/Clifford algebra and closed-form involution dynamics of a
`BoundedSystem` `B`:

- Commutator `[B.symGen, B.fluxGen] = (2 * i) • (B.bwd * B.fwd - B.fwd * B.bwd)` and internal
  quadratic-commutator equivalences for `B.symGen ^ 2 = ‖B.fwd‖² • 1`,
  `B.fluxGen ^ 2 = ‖B.fwd‖² • 1`, and `{B.symGen, B.fluxGen} = 0`.
- Internal quadratic-commutator characterizations of linear propagators `G_fwd(z) = 1 + z • B.fwd`,
  `G_sym(z) = 2 + z • B.symGen`, and `H_causal(z) = z • B.fluxGen`.
- Euler formula `B.unitaryEvol S θ = cos θ • 1 + (i * sin θ) • S` for any involution `S * S = 1`,
  Heisenberg Rabi oscillation for arbitrary anticommuting scaled involutions, and internal
  characterizations of closed-form unitary evolution for `B.symGen` and `B.fluxGen`.
-/

@[expose] public section

open scoped ComplexOrder
open NormedSpace

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

private noncomputable local instance instModuleRat : Module ℚ B.Alg :=
  Module.compHom B.Alg (algebraMap ℚ ℂ)

private local instance instIsScalarTowerRatComplex : IsScalarTower ℚ ℂ B.Alg :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private noncomputable local instance instNormedAlgebraRat : NormedAlgebra ℚ B.Alg :=
  NormedAlgebra.restrictScalars ℚ ℂ B.Alg

private theorem fwd_sq_eq_zero_of_signed_sq_eq (ε : ℂ)
    (h : ε • (B.fwd ^ 2 + B.bwd ^ 2) + (B.bwd * B.fwd + B.fwd * B.bwd) =
      ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) :
    B.fwd ^ 2 = 0 := by
  by_cases hf : B.fwd = 0
  · simp [hf]
  · have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
    have hr2_ne : (‖B.fwd‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hr_ne
    let invr : ℂ := (((‖B.fwd‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)
    let P : B.Alg := invr • (B.bwd * B.fwd)
    let Q : B.Alg := invr • (B.fwd * B.bwd)
    let P0 : B.Alg := 1 - P
    have hinvr_mul : invr * ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) = 1 := by
      simp only [invr, ← Complex.ofReal_mul, inv_mul_cancel₀ hr2_ne, Complex.ofReal_one]
    have hP_sq : P * P = P := by
      simp only [P, smul_mul_smul_comm, B.bwd_mul_fwd_sq, smul_smul, mul_assoc, hinvr_mul, mul_one]
    have hQ_sq : Q * Q = Q := by
      simp only [Q, smul_mul_smul_comm, B.fwd_mul_bwd_sq, smul_smul, mul_assoc, hinvr_mul, mul_one]
    have hP_star : star P = P := by
      simp only [P, invr, star_smul, star_mul, star_fwd, star_bwd, Complex.star_def,
        Complex.conj_ofReal]
    have hQ_star : star Q = Q := by
      simp only [Q, invr, star_smul, star_mul, star_fwd, star_bwd, Complex.star_def,
        Complex.conj_ofReal]
    have hP0_sq : P0 * P0 = P0 := by
      simp only [P0, sub_mul, mul_sub, one_mul, mul_one, hP_sq]
      abel
    have hP0_star : star P0 = P0 := by simp only [P0, star_sub, star_one, hP_star]
    have hfwd_P0 : B.fwd * P0 = 0 := by
      have hfwd_P : B.fwd * P = B.fwd := by
        simp only [P, mul_smul_comm, ← mul_assoc, B.scaled_partial_isometry, smul_smul,
          hinvr_mul, one_smul]
      simp only [P0, mul_sub, mul_one, hfwd_P, sub_self]
    have hP0_bwd : P0 * B.bwd = 0 := by
      have hst := congrArg star hfwd_P0
      simpa only [star_mul, hP0_star, star_fwd, star_zero] using hst
    have htr_f2 : B.tracial (B.fwd ^ 2) = 0 := by
      refine B.tracial_eq_zero_of_pow_eq_zero (m := B.causalDepth) ?_
      rw [← pow_mul, mul_comm, pow_mul, B.fwd_pow_causalDepth, zero_pow (by norm_num)]
    have htr_b2 : B.tracial (B.bwd ^ 2) = 0 := by
      refine B.tracial_eq_zero_of_pow_eq_zero (m := B.causalDepth) ?_
      rw [← pow_mul, mul_comm, pow_mul, B.bwd_pow_causalDepth, zero_pow (by norm_num)]
    have htr_eq : B.tracial P = B.tracial Q := by
      have hflip : B.flipAut P = Q := by
        simp only [P, Q, map_smul, map_mul, B.flipAut_bwd, B.flipAut_fwd, star_fwd]
      rw [← hflip, B.tracial_flipAut]
    have htr_h := congrArg B.tracial h
    rw [map_add, map_smul, map_add, htr_f2, htr_b2, add_zero, smul_zero, zero_add, map_add,
      B.tracial_mul_comm B.fwd B.bwd, map_smul, B.tracial_one, smul_eq_mul, mul_one] at htr_h
    have htr_P : B.tracial P = (2 : ℂ)⁻¹ := by
      have h2 : (2 : ℂ) * B.tracial P = 1 := by
        calc
          (2 : ℂ) * B.tracial P
            = invr * (B.tracial (B.bwd * B.fwd) + B.tracial (B.bwd * B.fwd)) := by
                simp only [P, map_smul, smul_eq_mul]
                ring
          _ = invr * ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) := by rw [htr_h]
          _ = 1 := hinvr_mul
      have hmul := congrArg ((2 : ℂ)⁻¹ * ·) h2
      rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, mul_one] at hmul
      exact hmul
    have htr_Q : B.tracial Q = (2 : ℂ)⁻¹ := htr_eq.symm.trans htr_P
    have htr_P0 : B.tracial P0 = (2 : ℂ)⁻¹ := by
      simp only [P0, map_sub, B.tracial_one, htr_P]
      norm_num
    have hcomp := congrArg (fun x ↦ P0 * x * P0) h
    have hf2_comp : P0 * B.fwd ^ 2 * P0 = 0 := by
      rw [sq, mul_assoc P0, mul_assoc B.fwd, hfwd_P0, mul_zero, mul_zero]
    have hb2_comp : P0 * B.bwd ^ 2 * P0 = 0 := by
      rw [sq, ← mul_assoc P0 B.bwd, hP0_bwd, zero_mul, zero_mul]
    have hbf_comp : P0 * (B.bwd * B.fwd) * P0 = 0 := by
      rw [← mul_assoc P0 B.bwd, hP0_bwd, zero_mul, zero_mul]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hf2_comp, hb2_comp,
      add_zero, smul_zero, zero_add, mul_add, add_mul, hbf_comp, zero_add, mul_smul_comm,
      smul_mul_assoc, mul_one, hP0_sq] at hcomp
    have hP0QP0 : P0 * Q * P0 = P0 := by
      have hsc := congrArg (invr • ·) hcomp
      simp only [Q, mul_smul_comm, smul_mul_assoc, smul_smul] at hsc ⊢
      rwa [hinvr_mul, one_smul] at hsc
    have h1Q_P0 : (1 - Q) * P0 = 0 := by
      have hst : star ((1 - Q) * P0) * ((1 - Q) * P0) = 0 := by
        have h1Q_sq : (1 - Q) * (1 - Q) = 1 - Q := by
          rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hQ_sq]
          abel
        have h1Q_star : star (1 - Q) = 1 - Q := by simp [hQ_star]
        calc
          star ((1 - Q) * P0) * ((1 - Q) * P0)
            = P0 * ((1 - Q) * (1 - Q)) * P0 := by
                rw [star_mul, hP0_star, h1Q_star]
                simp only [mul_assoc]
          _ = P0 * (1 - Q) * P0 := by rw [h1Q_sq]
          _ = P0 - P0 * Q * P0 := by rw [mul_sub P0 1 Q, sub_mul, mul_one, hP0_sq]
          _ = 0 := by rw [hP0QP0, sub_self]
      have hn : ‖(1 - Q) * P0‖ * ‖(1 - Q) * P0‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self, hst, norm_zero]
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    have hQP0 : Q * P0 = P0 := by
      rw [sub_mul, one_mul] at h1Q_P0
      exact (sub_eq_zero.mp h1Q_P0).symm
    have hP0Q : P0 * Q = P0 := by
      have hst := congrArg star hQP0
      simpa only [star_mul, hP0_star, hQ_star] using hst
    have hQP0_eq : Q = P0 := by
      have hdiff0 : Q - P0 = 0 := by
        apply B.tracial_faithful (Q - P0)
        have hsq : star (Q - P0) * (Q - P0) = Q - P0 := by
          rw [star_sub, hQ_star, hP0_star, sub_mul, mul_sub Q Q P0, mul_sub P0 Q P0,
            hQ_sq, hQP0, hP0Q, hP0_sq]
          abel
        rw [hsq, map_sub, htr_Q, htr_P0, sub_self]
      exact sub_eq_zero.mp hdiff0
    have hsum1 : P + Q = 1 := by
      rw [hQP0_eq]
      simp only [P0, add_sub_cancel]
    have hcar : B.bwd * B.fwd + B.fwd * B.bwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
      have hsc := congrArg (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • ·) hsum1
      simp only [P, Q, ← smul_add, smul_smul] at hsc
      rwa [mul_comm ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) invr, hinvr_mul, one_smul] at hsc
    exact B.bwd_mul_fwd_add_fwd_mul_bwd_iff_fwd_sq_eq_zero.mp hcar

private theorem coeff_eq_zero_of_finSum_pow_smul_eq_zero (B : BoundedSystem.{u}) :
    ∀ (n : ℕ) (a : ℕ → B.Alg),
      (∀ z : ℂ, ∑ k ∈ Finset.range n, z ^ k • a k = 0) →
      ∀ k < n, a k = 0
  | 0, _, _, _, hk => nomatch hk
  | n + 1, a, hsum, k, hk => by
    have ha0 : a 0 = 0 := by
      have h0 := hsum 0
      rw [Finset.sum_range_succ'] at h0
      have htail : ∑ i ∈ Finset.range n, (0 : ℂ) ^ (i + 1) • a (i + 1) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [zero_pow (Nat.succ_ne_zero i), zero_smul]
      rw [htail, zero_add, pow_zero, one_smul] at h0
      exact h0
    have htail_ne : ∀ z : ℂ, z ≠ 0 → ∑ i ∈ Finset.range n, z ^ i • a (i + 1) = 0 := by
      intro z hz
      have h0 := hsum z
      rw [Finset.sum_range_succ', ha0, smul_zero, add_zero] at h0
      have hsc := congrArg (z⁻¹ • ·) h0
      rw [Finset.smul_sum, smul_zero] at hsc
      rw [← hsc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    have htail_all : ∀ z : ℂ, ∑ i ∈ Finset.range n, z ^ i • a (i + 1) = 0 := by
      intro z
      by_cases hz : z = 0
      · subst hz
        cases n with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_succ']
          have hsub0 : ∑ i ∈ Finset.range m, (0 : ℂ) ^ (i + 1) • a (i + 1 + 1) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by rw [zero_pow (Nat.succ_ne_zero i), zero_smul]
          rw [hsub0, zero_add, pow_zero, one_smul]
          by_contra ha1
          have hpos : 0 < ‖a 1‖ := norm_pos_iff.mpr ha1
          let C : ℝ := ∑ i ∈ Finset.range m, ‖a (i + 2)‖
          have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
          let t : ℝ := min 1 (‖a 1‖ / (2 * (C + 1)))
          have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
          have ht_le1 : t ≤ 1 := min_le_left _ _
          have ht_le2 : t ≤ ‖a 1‖ / (2 * (C + 1)) := min_le_right _ _
          have hzt := htail_ne (t : ℂ) (Complex.ofReal_ne_zero.mpr ht_pos.ne')
          rw [Finset.sum_range_succ', pow_zero, one_smul] at hzt
          have ha1_eq : a 1 = -(∑ i ∈ Finset.range m, (t : ℂ) ^ (i + 1) • a (i + 1 + 1)) :=
            eq_neg_of_add_eq_zero_right hzt
          have hnorm_le : ‖a 1‖ ≤ t * C := by
            rw [ha1_eq, norm_neg]
            calc
              ‖∑ i ∈ Finset.range m, (t : ℂ) ^ (i + 1) • a (i + 1 + 1)‖
                ≤ ∑ i ∈ Finset.range m, ‖(t : ℂ) ^ (i + 1) • a (i + 1 + 1)‖ := norm_sum_le _ _
              _ ≤ ∑ i ∈ Finset.range m, t * ‖a (i + 2)‖ := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
                  exact mul_le_mul_of_nonneg_right
                    (pow_le_of_le_one ht_pos.le ht_le1 (Nat.succ_ne_zero i)) (norm_nonneg _)
              _ = t * C := by rw [← Finset.mul_sum]
          have hlt : t * C < ‖a 1‖ := by
            have h1 : t * (C + 1) ≤ ‖a 1‖ / 2 := by
              have hC1 : 0 < 2 * (C + 1) := by linarith
              have hmul := mul_le_mul_of_nonneg_right ht_le2 (by linarith : 0 ≤ C + 1)
              have hsimp : ‖a 1‖ / (2 * (C + 1)) * (C + 1) = ‖a 1‖ / 2 := by field_simp
              linarith
            linarith
          linarith
      · exact htail_ne z hz
    cases k with
    | zero => exact ha0
    | succ j =>
      exact B.coeff_eq_zero_of_finSum_pow_smul_eq_zero n (fun i ↦ a (i + 1)) htail_all j
        (Nat.lt_of_succ_lt_succ hk)

/-- `B.symGen ^ 2 = ‖B.fwd‖² • 1` holds if and only if `B.Alg` satisfies Wagner's quadratic
commutator identity. -/
theorem symGen_sq_iff :
    B.symGen ^ 2 = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [B.commute_sq_commutator_iff_fwd_sq_eq_zero]
  constructor
  · intro h
    refine B.fwd_sq_eq_zero_of_signed_sq_eq 1 ?_
    rw [one_smul]
    calc
      (B.fwd ^ 2 + B.bwd ^ 2) + (B.bwd * B.fwd + B.fwd * B.bwd)
        = (B.fwd + B.bwd) * (B.fwd + B.bwd) := by
            rw [sq, sq, add_mul, mul_add, mul_add]
            abel
      _ = B.symGen ^ 2 := by rw [sq, symGen]
      _ = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := h
  · intro h2
    have hsq : B.fwd * B.fwd = 0 := by rwa [sq] at h2
    have hb2 : B.bwd * B.bwd = 0 := by
      have h := congrArg star hsq
      simpa [star_mul] using h
    calc
      B.symGen ^ 2 = (B.fwd + B.bwd) * (B.fwd + B.bwd) := by rw [sq, symGen]
      _ = B.fwd * B.fwd + B.fwd * B.bwd + (B.bwd * B.fwd + B.bwd * B.bwd) := by
          rw [add_mul, mul_add, mul_add]
      _ = B.bwd * B.fwd + B.fwd * B.bwd := by
          rw [hsq, hb2, zero_add, add_zero, add_comm]
      _ = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) :=
          B.bwd_mul_fwd_add_fwd_mul_bwd_iff_fwd_sq_eq_zero.mpr h2

/-- `B.fluxGen ^ 2 = ‖B.fwd‖² • 1` holds if and only if `B.Alg` satisfies Wagner's quadratic
commutator identity. -/
theorem fluxGen_sq_iff :
    B.fluxGen ^ 2 = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [B.commute_sq_commutator_iff_fwd_sq_eq_zero]
  constructor
  · intro h
    refine B.fwd_sq_eq_zero_of_signed_sq_eq (-1) ?_
    rw [neg_one_smul]
    calc
      -(B.fwd ^ 2 + B.bwd ^ 2) + (B.bwd * B.fwd + B.fwd * B.bwd)
        = -((B.fwd * B.fwd - B.fwd * B.bwd) - (B.bwd * B.fwd - B.bwd * B.bwd)) := by
            rw [sq, sq]
            abel
      _ = (Complex.I * Complex.I) • ((B.fwd - B.bwd) * (B.fwd - B.bwd)) := by
            rw [Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub]
      _ = B.fluxGen ^ 2 := by rw [sq, fluxGen, smul_mul_smul_comm]
      _ = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := h
  · intro h2
    have hsq : B.fwd * B.fwd = 0 := by rwa [sq] at h2
    have hb2 : B.bwd * B.bwd = 0 := by
      have h := congrArg star hsq
      simpa [star_mul] using h
    calc
      B.fluxGen ^ 2 = (Complex.I • (B.fwd - B.bwd)) * (Complex.I • (B.fwd - B.bwd)) := by
          rw [sq, fluxGen]
      _ = (Complex.I * Complex.I) • ((B.fwd - B.bwd) * (B.fwd - B.bwd)) := by
          rw [smul_mul_smul_comm]
      _ = -((B.fwd * B.fwd - B.fwd * B.bwd) - (B.bwd * B.fwd - B.bwd * B.bwd)) := by
          rw [Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub]
      _ = B.bwd * B.fwd + B.fwd * B.bwd := by
          rw [hsq, hb2, zero_sub, sub_zero]
          abel
      _ = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) :=
          B.bwd_mul_fwd_add_fwd_mul_bwd_iff_fwd_sq_eq_zero.mpr h2

/-- `B.symGen` and `B.fluxGen` anticommute if and only if `B.Alg` satisfies Wagner's quadratic
commutator identity. -/
theorem symGen_mul_fluxGen_add_fluxGen_mul_symGen_iff :
    B.symGen * B.fluxGen + B.fluxGen * B.symGen = 0 ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [B.commute_sq_commutator_iff_fwd_sq_eq_zero]
  have hexp : B.symGen * B.fluxGen + B.fluxGen * B.symGen =
      ((2 : ℂ) * Complex.I) • (B.fwd ^ 2 - B.bwd ^ 2) := by
    rw [symGen, fluxGen, mul_smul_comm, smul_mul_assoc, ← smul_add, sq, sq]
    have h : (B.fwd + B.bwd) * (B.fwd - B.bwd) + (B.fwd - B.bwd) * (B.fwd + B.bwd) =
        (2 : ℂ) • (B.fwd * B.fwd - B.bwd * B.bwd) := by
      rw [add_mul, sub_mul, mul_sub, mul_sub, mul_add, mul_add, two_smul]
      abel
    rw [h, smul_smul, mul_comm Complex.I (2 : ℂ)]
  constructor
  · intro hanti
    rw [hexp] at hanti
    have hc : ((2 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hdiff : B.fwd ^ 2 - B.bwd ^ 2 = 0 := (smul_eq_zero.mp hanti).resolve_left hc
    have hsa : IsSelfAdjoint (B.fwd ^ 2) := by
      change star (B.fwd ^ 2) = B.fwd ^ 2
      rw [star_pow, star_fwd]
      exact (sub_eq_zero.mp hdiff).symm
    refine B.eq_zero_of_isSelfAdjoint_of_pow_eq_zero hsa (m := B.causalDepth) ?_
    rw [← pow_mul, mul_comm, pow_mul, B.fwd_pow_causalDepth, zero_pow (by norm_num)]
  · intro h2
    have hb2 : B.bwd ^ 2 = 0 := by
      have h := congrArg star h2
      simpa [star_pow, star_fwd] using h
    rw [hexp, h2, hb2, sub_self, smul_zero]

/-- `G_fwd(z) = 1 + z • B.fwd` for all `z : ℂ` if and only if `B.Alg` satisfies Wagner's quadratic
commutator identity. -/
theorem fwdPropagator_linear_iff :
    (∀ z : ℂ, B.fwdPropagator z = 1 + z • B.fwd) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [B.commute_sq_commutator_iff_fwd_sq_eq_zero]
  constructor
  · intro h
    have h1 := B.one_sub_mul_fwdPropagator 1
    rw [h 1, one_smul, sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, ← sq] at h1
    have hsub : (1 : B.Alg) - B.fwd ^ 2 = 1 := by
      calc
        (1 : B.Alg) - B.fwd ^ 2 = (1 + B.fwd) - (B.fwd + B.fwd ^ 2) := by abel
        _ = 1 := h1
    exact sub_eq_self.mp hsub
  · intro h2 z
    rw [B.fwdPropagator_eq_sum_of_pow_eq_zero h2 z, Finset.sum_range_succ, Finset.sum_range_one]
    simp

/-- `G_sym(z) = 2 + z • B.symGen` for all `z : ℂ` if and only if `B.Alg` satisfies Wagner's
quadratic commutator identity. -/
theorem symPropagator_linear_iff :
    (∀ z : ℂ, B.symPropagator z = 2 + z • B.symGen) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [B.commute_sq_commutator_iff_fwd_sq_eq_zero]
  constructor
  · intro h
    by_cases hd : B.causalDepth ≤ 2
    · have hadd : B.causalDepth + (2 - B.causalDepth) = 2 := Nat.add_sub_of_le hd
      rw [← hadd, pow_add, B.fwd_pow_causalDepth, zero_mul]
    · have h2lt : 2 < B.causalDepth := by omega
      let a : ℕ → B.Alg := fun k ↦
        if k < 2 then 0 else B.fwd ^ k + B.bwd ^ k
      have hzero : ∀ z : ℂ, ∑ k ∈ Finset.range B.causalDepth, z ^ k • a k = 0 := by
        intro z
        have hsum : B.symPropagator z =
            ∑ k ∈ Finset.range B.causalDepth, z ^ k • (B.fwd ^ k + B.bwd ^ k) := by
          rw [symPropagator, B.fwdPropagator_eq_sum z, B.bwdPropagator_eq_sum z,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_add]
        have hsplit : ∑ k ∈ Finset.range B.causalDepth, z ^ k • (B.fwd ^ k + B.bwd ^ k) =
            (2 + z • B.symGen) + ∑ k ∈ Finset.range B.causalDepth, z ^ k • a k := by
          have h01 : ∑ k ∈ Finset.range B.causalDepth,
              z ^ k • (if k < 2 then B.fwd ^ k + B.bwd ^ k else 0) = 2 + z • B.symGen := by
            have hsub : Finset.range 2 ⊆ Finset.range B.causalDepth :=
              Finset.range_mono (le_of_lt h2lt)
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_range_succ, Finset.sum_range_one]
              simp only [Nat.zero_lt_two, Nat.one_lt_two, ↓reduceIte, pow_zero, one_smul, pow_one,
                one_add_one_eq_two, symGen]
            · intro k _ hk2
              have hge : ¬ k < 2 := by simpa [Finset.mem_range] using hk2
              simp [hge]
          rw [← h01, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k < 2
          · simp only [a, ite_eq_left hk, smul_zero, add_zero]
          · simp only [a, ite_eq_right hk, smul_zero, zero_add]
        have heq := (h z).symm.trans (hsum.trans hsplit)
        exact add_eq_left.mp heq.symm
      have ha2 : a 2 = 0 := B.coeff_eq_zero_of_finSum_pow_smul_eq_zero B.causalDepth a hzero 2 h2lt
      have hf2b2 : B.fwd ^ 2 + B.bwd ^ 2 = 0 := by simpa [a] using ha2
      have hsa : IsSelfAdjoint (Complex.I • B.fwd ^ 2) := by
        change star (Complex.I • B.fwd ^ 2) = Complex.I • B.fwd ^ 2
        rw [star_smul, star_pow, star_fwd, Complex.star_def, Complex.conj_I, neg_smul,
          ← smul_neg, eq_neg_of_add_eq_zero_right hf2b2, neg_neg]
      have hif2 : Complex.I • B.fwd ^ 2 = 0 := by
        refine B.eq_zero_of_isSelfAdjoint_of_pow_eq_zero hsa (m := B.causalDepth) ?_
        rw [smul_pow, ← pow_mul, mul_comm, pow_mul, B.fwd_pow_causalDepth,
          zero_pow (by norm_num), smul_zero]
      exact (smul_eq_zero.mp hif2).resolve_left Complex.I_ne_zero
  · intro h2 z
    have h1 := (B.fwdPropagator_linear_iff.mpr
      (B.commute_sq_commutator_iff_fwd_sq_eq_zero.mpr h2)) z
    have h2' : B.bwdPropagator z = 1 + z • B.bwd := by
      rw [bwdPropagator, h1, map_add, map_one, map_smul, B.flipAut_fwd, star_fwd]
    rw [symPropagator, h1, h2', symGen, smul_add]
    have htwo : (1 : B.Alg) + 1 = 2 := one_add_one_eq_two
    calc
      (1 + z • B.fwd) + (1 + z • B.bwd) = (1 + 1) + (z • B.fwd + z • B.bwd) := by abel
      _ = 2 + (z • B.fwd + z • B.bwd) := by rw [htwo]

/-- `H_causal(z) = z • B.fluxGen` for all `z : ℂ` if and only if `B.Alg` satisfies Wagner's
quadratic commutator identity. -/
theorem hermitianCausalOp_linear_iff :
    (∀ z : ℂ, B.hermitianCausalOp z = z • B.fluxGen) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [B.commute_sq_commutator_iff_fwd_sq_eq_zero]
  constructor
  · intro h
    by_cases hd : B.causalDepth ≤ 2
    · have hadd : B.causalDepth + (2 - B.causalDepth) = 2 := Nat.add_sub_of_le hd
      rw [← hadd, pow_add, B.fwd_pow_causalDepth, zero_mul]
    · have h2lt : 2 < B.causalDepth := by omega
      let a : ℕ → B.Alg := fun k ↦
        if k < 2 then 0 else B.fwd ^ k - B.bwd ^ k
      have hzero : ∀ z : ℂ, ∑ k ∈ Finset.range B.causalDepth, z ^ k • a k = 0 := by
        intro z
        have hcz : B.causalPropagator z = z • (B.fwd - B.bwd) := by
          have hz := h z
          rw [hermitianCausalOp, fluxGen, smul_comm z Complex.I] at hz
          have hsub : Complex.I • (B.causalPropagator z - z • (B.fwd - B.bwd)) = 0 := by
            rw [smul_sub, hz, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left Complex.I_ne_zero)
        have hsum : B.causalPropagator z =
            ∑ k ∈ Finset.range B.causalDepth, z ^ k • (B.fwd ^ k - B.bwd ^ k) := by
          rw [causalPropagator, B.fwdPropagator_eq_sum z, B.bwdPropagator_eq_sum z,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_sub]
        have hsplit : ∑ k ∈ Finset.range B.causalDepth, z ^ k • (B.fwd ^ k - B.bwd ^ k) =
            z • (B.fwd - B.bwd) + ∑ k ∈ Finset.range B.causalDepth, z ^ k • a k := by
          have h01 : ∑ k ∈ Finset.range B.causalDepth,
              z ^ k • (if k < 2 then B.fwd ^ k - B.bwd ^ k else 0) = z • (B.fwd - B.bwd) := by
            have hsub : Finset.range 2 ⊆ Finset.range B.causalDepth :=
              Finset.range_mono (le_of_lt h2lt)
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_range_succ, Finset.sum_range_one]
              simp only [Nat.zero_lt_two, Nat.one_lt_two, ↓reduceIte, pow_zero, sub_self,
                smul_zero, zero_add, pow_one]
            · intro k _ hk2
              have hge : ¬ k < 2 := by simpa [Finset.mem_range] using hk2
              simp [hge]
          rw [← h01, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k < 2
          · simp only [a, ite_eq_left hk, smul_zero, add_zero]
          · simp only [a, ite_eq_right hk, smul_zero, zero_add]
        have heq := hcz.symm.trans (hsum.trans hsplit)
        exact add_eq_left.mp heq.symm
      have ha2 : a 2 = 0 := B.coeff_eq_zero_of_finSum_pow_smul_eq_zero B.causalDepth a hzero 2 h2lt
      have hf2b2 : B.fwd ^ 2 - B.bwd ^ 2 = 0 := by simpa [a] using ha2
      have hsa : IsSelfAdjoint (B.fwd ^ 2) := by
        change star (B.fwd ^ 2) = B.fwd ^ 2
        rw [star_pow, star_fwd]
        exact (sub_eq_zero.mp hf2b2).symm
      refine B.eq_zero_of_isSelfAdjoint_of_pow_eq_zero hsa (m := B.causalDepth) ?_
      rw [← pow_mul, mul_comm, pow_mul, B.fwd_pow_causalDepth, zero_pow (by norm_num)]
  · intro h2 z
    have h1 := (B.fwdPropagator_linear_iff.mpr
      (B.commute_sq_commutator_iff_fwd_sq_eq_zero.mpr h2)) z
    have h2' : B.bwdPropagator z = 1 + z • B.bwd := by
      rw [bwdPropagator, h1, map_add, map_one, map_smul, B.flipAut_fwd, star_fwd]
    rw [hermitianCausalOp, causalPropagator, h1, h2', fluxGen]
    have hsub : (1 + z • B.fwd) - (1 + z • B.bwd) = z • (B.fwd - B.bwd) := by
      rw [smul_sub]
      abel
    rw [hsub, smul_comm Complex.I z]

/-- Euler formula for any involution `S * S = 1`,
`unitaryEvol S θ = cos θ • 1 + (i * sin θ) • S`. -/
theorem unitaryEvol_of_mul_self_eq_one {S : B.Alg} (hS : S * S = 1) (θ : ℝ) :
    B.unitaryEvol S θ =
      ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
  let Ep : B.Alg := ((2 : ℂ)⁻¹) • ((1 : B.Alg) + S)
  let Em : B.Alg := ((2 : ℂ)⁻¹) • ((1 : B.Alg) - S)
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hEpEm_add : Ep + Em = 1 := by
    rw [← smul_add]
    have h : ((1 : B.Alg) + S) + ((1 : B.Alg) - S) = (2 : ℂ) • (1 : B.Alg) := by
      rw [two_smul]
      abel
    rw [h, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hEpEm_sub : Ep - Em = S := by
    rw [← smul_sub]
    have h : ((1 : B.Alg) + S) - ((1 : B.Alg) - S) = (2 : ℂ) • S := by
      rw [two_smul]
      abel
    rw [h, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hEp_sq : Ep * Ep = Ep := by
    rw [smul_mul_smul_comm]
    have h : ((1 : B.Alg) + S) * ((1 : B.Alg) + S) = (2 : ℂ) • ((1 : B.Alg) + S) := by
      simp only [add_mul, mul_add, mul_one, one_mul, hS, two_smul]
      abel
    rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hEm_sq : Em * Em = Em := by
    rw [smul_mul_smul_comm]
    have h : ((1 : B.Alg) - S) * ((1 : B.Alg) - S) = (2 : ℂ) • ((1 : B.Alg) - S) := by
      simp only [sub_mul, mul_sub, mul_one, one_mul, hS, two_smul]
      abel
    rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hEpEm : Ep * Em = 0 := by
    rw [smul_mul_smul_comm]
    have h : ((1 : B.Alg) + S) * ((1 : B.Alg) - S) = 0 := by
      simp only [add_mul, mul_sub, mul_one, one_mul, hS]
      abel
    rw [h, smul_zero]
  have hEmEp : Em * Ep = 0 := by
    rw [smul_mul_smul_comm]
    have h : ((1 : B.Alg) - S) * ((1 : B.Alg) + S) = 0 := by
      simp only [sub_mul, mul_add, mul_one, one_mul, hS]
      abel
    rw [h, smul_zero]
  let φ : ℂ × ℂ →+* B.Alg :=
    { toFun := fun p ↦ p.1 • Ep + p.2 • Em
      map_one' := by
        change (1 : ℂ) • Ep + (1 : ℂ) • Em = 1
        rw [one_smul, one_smul, hEpEm_add]
      map_mul' := fun p q ↦ by
        change (p.1 * q.1) • Ep + (p.2 * q.2) • Em =
          (p.1 • Ep + p.2 • Em) * (q.1 • Ep + q.2 • Em)
        rw [add_mul, mul_add, mul_add, smul_mul_smul_comm p.1 Ep q.1 Ep,
          smul_mul_smul_comm p.1 Ep q.2 Em, smul_mul_smul_comm p.2 Em q.1 Ep,
          smul_mul_smul_comm p.2 Em q.2 Em, hEp_sq, hEm_sq, hEpEm, hEmEp,
          smul_zero, smul_zero, add_zero, zero_add]
      map_zero' := by
        change (0 : ℂ) • Ep + (0 : ℂ) • Em = 0
        rw [zero_smul, zero_smul, add_zero]
      map_add' := fun p q ↦ by
        change (p.1 + q.1) • Ep + (p.2 + q.2) • Em =
          (p.1 • Ep + p.2 • Em) + (q.1 • Ep + q.2 • Em)
        rw [add_smul, add_smul]
        abel }
  have hcont : Continuous φ :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  let z : ℂ := (θ : ℂ) * Complex.I
  have hφz : φ (z, -z) = z • S := by
    change z • Ep + (-z) • Em = z • S
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, hEpEm_sub]
  have hexp_pair :
      NormedSpace.exp (z, -z) = (Complex.exp z, Complex.exp (-z)) := by
    ext
    · have h1 := map_exp (RingHom.fst ℂ ℂ) continuous_fst (z, -z)
      change (NormedSpace.exp (z, -z)).1 = NormedSpace.exp z at h1
      rw [h1, Complex.exp_eq_exp_ℂ]
    · have h2 := map_exp (RingHom.snd ℂ ℂ) continuous_snd (z, -z)
      change (NormedSpace.exp (z, -z)).2 = NormedSpace.exp (-z) at h2
      rw [h2, Complex.exp_eq_exp_ℂ]
  have hmap := map_exp φ hcont (z, -z)
  rw [hφz, hexp_pair] at hmap
  have hcos : (Complex.exp z + Complex.exp (-z)) * (2 : ℂ)⁻¹ = ((Real.cos θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, div_eq_mul_inv, neg_mul]
  have hsin :
      (Complex.exp z - Complex.exp (-z)) * (2 : ℂ)⁻¹ =
        Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, div_eq_mul_inv, neg_mul]
    have hi : Complex.I * ((Complex.exp (-z) - Complex.exp z) * Complex.I * (2 : ℂ)⁻¹) =
        (Complex.exp z - Complex.exp (-z)) * (2 : ℂ)⁻¹ := by
      have hcommI : (Complex.exp (-z) - Complex.exp z) * Complex.I * (2 : ℂ)⁻¹ =
          Complex.I * ((Complex.exp (-z) - Complex.exp z) * (2 : ℂ)⁻¹) := by ring
      rw [hcommI, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
      ring
    exact hi.symm
  calc
    B.unitaryEvol S θ = NormedSpace.exp (z • S) := rfl
    _ = Complex.exp z • Ep + Complex.exp (-z) • Em := hmap.symm
    _ = ((Complex.exp z + Complex.exp (-z)) * (2 : ℂ)⁻¹) • (1 : B.Alg) +
          ((Complex.exp z - Complex.exp (-z)) * (2 : ℂ)⁻¹) • S := by
        simp only [Ep, Em, smul_add, smul_sub, smul_smul, add_mul, sub_mul, add_smul, sub_smul]
        abel
    _ = ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) +
          (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
        rw [hcos, hsin]

/-- Closed-form Euler unitary evolution for `B.symGen` holds for all `t : ℝ` if and only if `B.Alg`
satisfies Wagner's quadratic commutator identity. -/
theorem unitaryEvol_symGen_iff :
    (∀ t : ℝ, B.unitaryEvol B.symGen t =
      ((Real.cos (t * ‖B.fwd‖) : ℝ) : ℂ) • (1 : B.Alg) +
        (Complex.I * ((Real.sin (t * ‖B.fwd‖) : ℝ) : ℂ)) •
          (((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.symGen)) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  constructor
  · intro h
    by_cases hf : B.fwd = 0
    · exact B.commute_sq_commutator_iff_fwd_sq_eq_zero.mpr (by simp [hf])
    · have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
      have hhalf := h (Real.pi / (2 * ‖B.fwd‖))
      have hfull := h (Real.pi / ‖B.fwd‖)
      have ha1 : Real.pi / (2 * ‖B.fwd‖) * ‖B.fwd‖ = Real.pi / 2 := by field_simp
      have ha2 : Real.pi / ‖B.fwd‖ * ‖B.fwd‖ = Real.pi := by field_simp
      rw [ha1, Real.cos_pi_div_two, Real.sin_pi_div_two] at hhalf
      rw [ha2, Real.cos_pi, Real.sin_pi] at hfull
      simp only [Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, mul_one,
        Complex.ofReal_neg, neg_one_smul, mul_zero, add_zero] at hhalf hfull
      have hsum_t : Real.pi / (2 * ‖B.fwd‖) + Real.pi / (2 * ‖B.fwd‖) = Real.pi / ‖B.fwd‖ := by
        ring
      have hmul : B.unitaryEvol B.symGen (Real.pi / (2 * ‖B.fwd‖)) *
          B.unitaryEvol B.symGen (Real.pi / (2 * ‖B.fwd‖)) =
          B.unitaryEvol B.symGen (Real.pi / ‖B.fwd‖) := by
        rw [← B.unitaryEvol_add, hsum_t]
      rw [hhalf, hfull, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, smul_mul_smul_comm,
        ← sq B.symGen] at hmul
      have hneg := congrArg (- ·) hmul
      rw [neg_neg, neg_neg] at hneg
      have hsq : B.symGen ^ 2 = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
        have hsc := congrArg (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • ·) hneg
        rw [smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one, one_smul] at hsc
        exact hsc
      exact B.symGen_sq_iff.mp hsq
  · intro hwag t
    by_cases hf : B.fwd = 0
    · have hs0 : B.symGen = 0 := by rw [symGen, bwd, hf, star_zero, add_zero]
      simp [unitaryEvol, hs0, hf]
    · have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
      have hrC_ne : (‖B.fwd‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
      let S : B.Alg := ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.symGen
      have hS : S * S = 1 := by
        rw [smul_mul_smul_comm, ← sq B.symGen, B.symGen_sq_iff.mpr hwag, smul_smul]
        have hc : (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * ((‖B.fwd‖⁻¹ : ℝ) : ℂ)) *
            ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one]
        rw [hc, one_smul]
      have harg : B.unitaryEvol B.symGen t = B.unitaryEvol S (t * ‖B.fwd‖) := by
        unfold unitaryEvol
        congr 1
        rw [Complex.ofReal_mul, smul_smul]
        congr 1
        rw [Complex.ofReal_inv]
        symm
        rw [mul_right_comm ((t : ℂ) * (‖B.fwd‖ : ℂ)), mul_assoc (t : ℂ),
          mul_inv_cancel₀ hrC_ne, mul_one]
      rw [harg, B.unitaryEvol_of_mul_self_eq_one hS (t * ‖B.fwd‖)]

/-- Closed-form Euler unitary evolution for `B.fluxGen` holds for all `t : ℝ` if and only if `B.Alg`
satisfies Wagner's quadratic commutator identity. -/
theorem unitaryEvol_fluxGen_iff :
    (∀ t : ℝ, B.unitaryEvol B.fluxGen t =
      ((Real.cos (t * ‖B.fwd‖) : ℝ) : ℂ) • (1 : B.Alg) +
        (Complex.I * ((Real.sin (t * ‖B.fwd‖) : ℝ) : ℂ)) •
          (((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.fluxGen)) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  constructor
  · intro h
    by_cases hf : B.fwd = 0
    · exact B.commute_sq_commutator_iff_fwd_sq_eq_zero.mpr (by simp [hf])
    · have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
      have hhalf := h (Real.pi / (2 * ‖B.fwd‖))
      have hfull := h (Real.pi / ‖B.fwd‖)
      have ha1 : Real.pi / (2 * ‖B.fwd‖) * ‖B.fwd‖ = Real.pi / 2 := by field_simp
      have ha2 : Real.pi / ‖B.fwd‖ * ‖B.fwd‖ = Real.pi := by field_simp
      rw [ha1, Real.cos_pi_div_two, Real.sin_pi_div_two] at hhalf
      rw [ha2, Real.cos_pi, Real.sin_pi] at hfull
      simp only [Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, mul_one,
        Complex.ofReal_neg, neg_one_smul, mul_zero, add_zero] at hhalf hfull
      have hsum_t : Real.pi / (2 * ‖B.fwd‖) + Real.pi / (2 * ‖B.fwd‖) = Real.pi / ‖B.fwd‖ := by
        ring
      have hmul : B.unitaryEvol B.fluxGen (Real.pi / (2 * ‖B.fwd‖)) *
          B.unitaryEvol B.fluxGen (Real.pi / (2 * ‖B.fwd‖)) =
          B.unitaryEvol B.fluxGen (Real.pi / ‖B.fwd‖) := by
        rw [← B.unitaryEvol_add, hsum_t]
      rw [hhalf, hfull, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, smul_mul_smul_comm,
        ← sq B.fluxGen] at hmul
      have hneg := congrArg (- ·) hmul
      rw [neg_neg, neg_neg] at hneg
      have hsq : B.fluxGen ^ 2 = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
        have hsc := congrArg (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • ·) hneg
        rw [smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one, one_smul] at hsc
        exact hsc
      exact B.fluxGen_sq_iff.mp hsq
  · intro hwag t
    by_cases hf : B.fwd = 0
    · have hfl0 : B.fluxGen = 0 := by rw [fluxGen, bwd, hf, star_zero, sub_self, smul_zero]
      simp [unitaryEvol, hfl0, hf]
    · have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
      have hrC_ne : (‖B.fwd‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
      let S : B.Alg := ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.fluxGen
      have hS : S * S = 1 := by
        rw [smul_mul_smul_comm, ← sq B.fluxGen, B.fluxGen_sq_iff.mpr hwag, smul_smul]
        have hc : (((‖B.fwd‖⁻¹ : ℝ) : ℂ) * ((‖B.fwd‖⁻¹ : ℝ) : ℂ)) *
            ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one]
        rw [hc, one_smul]
      have harg : B.unitaryEvol B.fluxGen t = B.unitaryEvol S (t * ‖B.fwd‖) := by
        unfold unitaryEvol
        congr 1
        rw [Complex.ofReal_mul, smul_smul]
        congr 1
        rw [Complex.ofReal_inv]
        symm
        rw [mul_right_comm ((t : ℂ) * (‖B.fwd‖ : ℂ)), mul_assoc (t : ℂ),
          mul_inv_cancel₀ hrC_ne, mul_one]
      rw [harg, B.unitaryEvol_of_mul_self_eq_one hS (t * ‖B.fwd‖)]

/-- Heisenberg Rabi oscillation for any self-adjoint involution `S * S = 1` anticommuting with `T`
(`S * T + T * S = 0`),
`heisenbergEvol S hS θ T = cos(2θ) • T + (i * sin(2θ)) • (S * T)`. -/
theorem heisenbergEvol_of_anticommute {S T : B.Alg} (hS_sa : IsSelfAdjoint S) (hS : S * S = 1)
    (hanti : S * T + T * S = 0) (θ : ℝ) :
    B.heisenbergEvol S hS_sa θ T =
      ((Real.cos (2 * θ) : ℝ) : ℂ) • T +
        (Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ)) • (S * T) := by
  have hTS : T * S = -(S * T) := eq_neg_of_add_eq_zero_right hanti
  have hU := B.unitaryEvol_of_mul_self_eq_one hS θ
  have hUneg : B.unitaryEvol S (-θ) =
      ((Real.cos θ : ℝ) : ℂ) • (1 : B.Alg) -
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • S := by
    rw [B.unitaryEvol_of_mul_self_eq_one hS (-θ), Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, mul_neg, neg_smul, sub_eq_add_neg]
  have hTU : T * B.unitaryEvol S (-θ) =
      ((Real.cos θ : ℝ) : ℂ) • T +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • (S * T) := by
    rw [hUneg, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, hTS, smul_neg, sub_neg_eq_add]
  have hcos2 :
      ((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) =
      ((Real.cos (2 * θ) : ℝ) : ℂ) := by
    have hI : (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) =
        -(((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) := by
      calc
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))
          = (Complex.I * Complex.I) * (((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) := by
              ring
        _ = -(((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) := by
              rw [Complex.I_mul_I, neg_one_mul]
    rw [hI, ← sub_eq_add_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      ← sq, ← sq, Real.cos_two_mul]
    congr 1
    linarith [Real.cos_sq_add_sin_sq θ]
  have hsin2 :
      ((Real.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * ((Real.cos θ : ℝ) : ℂ) =
      Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ) := by
    rw [Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [B.heisenbergEvol_apply, mul_assoc, hTU, hU, add_mul, mul_add, mul_add,
    smul_mul_smul_comm, one_mul, smul_mul_smul_comm, one_mul,
    smul_mul_smul_comm, smul_mul_smul_comm, ← mul_assoc S S T, hS, one_mul]
  calc
    ((((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) • T +
        (((Real.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) • (S * T)) +
      (((Complex.I * ((Real.sin θ : ℝ) : ℂ)) * ((Real.cos θ : ℝ) : ℂ)) • (S * T) +
        ((Complex.I * ((Real.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) • T)
      = (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) +
          (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) • T +
        (((Real.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) +
          (Complex.I * ((Real.sin θ : ℝ) : ℂ)) * ((Real.cos θ : ℝ) : ℂ)) • (S * T) := by
          rw [add_smul, add_smul]
          abel
    _ = ((Real.cos (2 * θ) : ℝ) : ℂ) • T +
          (Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ)) • (S * T) := by
          rw [hcos2, hsin2]

/-- Commutator `B.symGen * B.fluxGen - B.fluxGen * B.symGen`. -/
theorem symGen_comm_fluxGen :
    B.symGen * B.fluxGen - B.fluxGen * B.symGen =
      ((2 : ℂ) * Complex.I) • (B.bwd * B.fwd - B.fwd * B.bwd) := by
  rw [symGen, fluxGen, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  have h : (B.fwd + B.bwd) * (B.fwd - B.bwd) - (B.fwd - B.bwd) * (B.fwd + B.bwd) =
      (2 : ℂ) • (B.bwd * B.fwd - B.fwd * B.bwd) := by
    rw [add_mul, sub_mul, mul_sub, mul_sub, mul_add, mul_add, two_smul]
    abel
  rw [h, smul_smul, mul_comm Complex.I (2 : ℂ)]

/-- `B.symGen * B.fluxGen = i • (B.bwd * B.fwd - B.fwd * B.bwd)` holds if and only if `B.Alg`
satisfies Wagner's quadratic commutator identity. -/
theorem symGen_mul_fluxGen_iff :
    B.symGen * B.fluxGen = Complex.I • (B.bwd * B.fwd - B.fwd * B.bwd) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [← B.symGen_mul_fluxGen_add_fluxGen_mul_symGen_iff]
  have h2 : (2 : ℂ) • (B.symGen * B.fluxGen - Complex.I • (B.bwd * B.fwd - B.fwd * B.bwd)) =
      B.symGen * B.fluxGen + B.fluxGen * B.symGen := by
    rw [smul_sub, smul_smul, ← B.symGen_comm_fluxGen, two_smul]
    abel
  constructor
  · intro h
    rw [← h2, h, sub_self, smul_zero]
  · intro hanti
    rw [hanti] at h2
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- Closed-form Heisenberg Rabi oscillation for any scaled self-adjoint involution
`H ^ 2 = r ^ 2 • 1` (`r ≠ 0`) anticommuting with `T`. -/
theorem heisenbergEvol_of_sq_eq_smul_one_of_anticommute {H T : B.Alg} {r : ℝ}
    (hH : IsSelfAdjoint H) (hr : r ≠ 0) (hHsq : H ^ 2 = ((r ^ 2 : ℝ) : ℂ) • (1 : B.Alg))
    (hanti : H * T + T * H = 0) (t : ℝ) :
    B.heisenbergEvol H hH t T =
      ((Real.cos (2 * (t * r)) : ℝ) : ℂ) • T +
        (Complex.I * ((Real.sin (2 * (t * r)) * r⁻¹ : ℝ) : ℂ)) • (H * T) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let S : B.Alg := ((r⁻¹ : ℝ) : ℂ) • H
  have hS_sa : IsSelfAdjoint S := by
    change star S = S
    simp only [S, star_smul, Complex.star_def, Complex.conj_ofReal, hH.star_eq]
  have hS : S * S = 1 := by
    rw [smul_mul_smul_comm, ← sq H, hHsq, smul_smul]
    have hc : (((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * ((r ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hr), Complex.ofReal_one]
    rw [hc, one_smul]
  have hSanti : S * T + T * S = 0 := by
    simp only [S, smul_mul_assoc, mul_smul_comm, ← smul_add, hanti, smul_zero]
  have harg : ∀ s : ℝ, B.unitaryEvol H s = B.unitaryEvol S (s * r) := by
    intro s
    unfold unitaryEvol
    congr 1
    rw [Complex.ofReal_mul, smul_smul]
    congr 1
    rw [Complex.ofReal_inv]
    symm
    rw [mul_right_comm ((s : ℂ) * (r : ℂ)), mul_assoc (s : ℂ), mul_inv_cancel₀ hrC, mul_one]
  have hheis : B.heisenbergEvol H hH t T = B.heisenbergEvol S hS_sa (t * r) T := by
    rw [B.heisenbergEvol_apply, B.heisenbergEvol_apply, harg t, harg (-t), neg_mul]
  rw [hheis, B.heisenbergEvol_of_anticommute hS_sa hS hSanti (t * r)]
  simp only [S, smul_mul_assoc, smul_smul, Complex.ofReal_mul, mul_assoc]

end BoundedSystem
