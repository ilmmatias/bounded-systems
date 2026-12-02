module

public import BoundedSystem.System
public import Mathlib.Algebra.Ring.GeomSum

/-!
This module develops finite Neumann Green kernels for nilpotent operators and directed propagators
on a `BoundedSystem` `B`:

- Finite Neumann expansion `nilpotentPropagator x n = ∑ k ∈ Finset.range n, x ^ k` when `x ^ n = 0`,
  together with its two-sided inverse, Dyson equations, and resolvent difference identity.
- Directed propagators `B.dirPropagator f N z = nilpotentPropagator (z • f) N`, backward propagator
  `B.bwdDirPropagator f N z`, symmetric propagator `B.symDirPropagator f N z`, causal propagator
  `B.causalDirPropagator f N z`, and Hermitian operator `B.hermitianCausalOp f N z`.
- `flipAut` and `signAut` covariance, `B.dirPropagator f N z - 1 ∈ B.Dir` for `f ∈ B.Dir`, and
  geometric tail and norm bounds whenever `‖z‖ ^ m * ‖f ^ m‖ < 1` at some positive block length `m`.
-/

@[expose] public section

universe u

section NilpotentPropagator

variable {A : Type*} [Ring A]

/-- Finite Neumann partial sum `∑ k ∈ Finset.range n, x ^ k`. -/
def nilpotentPropagator (x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range n, x ^ k

theorem nilpotentPropagator_mul_one_sub {x : A} {n : ℕ} (hnil : x ^ n = 0) :
    nilpotentPropagator x n * (1 - x) = 1 := by
  unfold nilpotentPropagator
  have h := geom_sum_mul_neg x n
  rw [hnil, sub_zero] at h
  exact h

theorem one_sub_mul_nilpotentPropagator {x : A} {n : ℕ} (hnil : x ^ n = 0) :
    (1 - x) * nilpotentPropagator x n = 1 := by
  unfold nilpotentPropagator
  have h := mul_neg_geom_sum x n
  rw [hnil, sub_zero] at h
  exact h

theorem nilpotentPropagator_dyson_left {x : A} {n : ℕ} (hnil : x ^ n = 0) :
    nilpotentPropagator x n = 1 + x * nilpotentPropagator x n := by
  have h := one_sub_mul_nilpotentPropagator hnil
  rw [sub_mul, one_mul] at h
  exact eq_add_of_sub_eq h

theorem nilpotentPropagator_dyson_right {x : A} {n : ℕ} (hnil : x ^ n = 0) :
    nilpotentPropagator x n = 1 + nilpotentPropagator x n * x := by
  have h := nilpotentPropagator_mul_one_sub hnil
  rw [mul_sub, mul_one] at h
  exact eq_add_of_sub_eq h

theorem nilpotentPropagator_sub {x y : A} {n m : ℕ} (hx : x ^ n = 0) (hy : y ^ m = 0) :
    nilpotentPropagator x n - nilpotentPropagator y m =
      nilpotentPropagator x n * (x - y) * nilpotentPropagator y m := by
  have h1 := nilpotentPropagator_mul_one_sub hx
  have h2 := one_sub_mul_nilpotentPropagator hy
  calc
    nilpotentPropagator x n - nilpotentPropagator y m
      = nilpotentPropagator x n * ((1 - y) * nilpotentPropagator y m) -
          (nilpotentPropagator x n * (1 - x)) * nilpotentPropagator y m := by
        rw [h2, mul_one, h1, one_mul]
    _ = nilpotentPropagator x n * ((1 - y) - (1 - x)) * nilpotentPropagator y m := by
        simp only [mul_assoc, mul_sub, sub_mul]
    _ = nilpotentPropagator x n * (x - y) * nilpotentPropagator y m := by
        have hsub : (1 - y) - (1 - x) = x - y := by abel
        rw [hsub]

end NilpotentPropagator

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `N`-term directed Neumann propagator `G_f(N, z) = ∑ k < N, z ^ k • f ^ k`. -/
def dirPropagator (f : B.Alg) (N : ℕ) (z : ℂ) : B.Alg :=
  nilpotentPropagator (z • f) N

/-- Backward propagator `B.flipAut (B.dirPropagator f N z)`. -/
def bwdDirPropagator (f : B.Alg) (N : ℕ) (z : ℂ) : B.Alg :=
  B.flipAut (B.dirPropagator f N z)

/-- `flipAut`-even symmetric propagator `G_f(N, z) + B.flipAut (G_f(N, z))`. -/
def symDirPropagator (f : B.Alg) (N : ℕ) (z : ℂ) : B.Alg :=
  B.dirPropagator f N z + B.bwdDirPropagator f N z

/-- `flipAut`-odd causal propagator `G_f(N, z) - B.flipAut (G_f(N, z))`. -/
def causalDirPropagator (f : B.Alg) (N : ℕ) (z : ℂ) : B.Alg :=
  B.dirPropagator f N z - B.bwdDirPropagator f N z

/-- Hermitian causal operator `i • (G_f(N, z) - B.flipAut (G_f(N, z)))`. -/
def hermitianCausalOp (f : B.Alg) (N : ℕ) (z : ℂ) : B.Alg :=
  Complex.I • B.causalDirPropagator f N z

theorem dirPropagator_eq_sum (f : B.Alg) (N : ℕ) (z : ℂ) :
    B.dirPropagator f N z = ∑ k ∈ Finset.range N, z ^ k • f ^ k := by
  simp [dirPropagator, nilpotentPropagator, smul_pow]

@[simp]
theorem dirPropagator_zero_len (f : B.Alg) (z : ℂ) :
    B.dirPropagator f 0 z = 0 := by
  simp [dirPropagator, nilpotentPropagator]

theorem dirPropagator_zero_coupling (f : B.Alg) {N : ℕ} (hN : 1 ≤ N) :
    B.dirPropagator f N 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [B.dirPropagator_eq_sum, Finset.sum_range_succ']
  simp

theorem bwdDirPropagator_zero_coupling (f : B.Alg) {N : ℕ} (hN : 1 ≤ N) :
    B.bwdDirPropagator f N 0 = 1 := by
  rw [bwdDirPropagator, B.dirPropagator_zero_coupling f hN, map_one]

theorem symDirPropagator_zero_coupling (f : B.Alg) {N : ℕ} (hN : 1 ≤ N) :
    B.symDirPropagator f N 0 = 2 := by
  rw [symDirPropagator, B.dirPropagator_zero_coupling f hN, B.bwdDirPropagator_zero_coupling f hN,
    one_add_one_eq_two]

theorem causalDirPropagator_zero_coupling (f : B.Alg) {N : ℕ} (hN : 1 ≤ N) :
    B.causalDirPropagator f N 0 = 0 := by
  rw [causalDirPropagator, B.dirPropagator_zero_coupling f hN,
    B.bwdDirPropagator_zero_coupling f hN, sub_self]

theorem hermitianCausalOp_zero_coupling (f : B.Alg) {N : ℕ} (hN : 1 ≤ N) :
    B.hermitianCausalOp f N 0 = 0 := by
  rw [hermitianCausalOp, B.causalDirPropagator_zero_coupling f hN, smul_zero]

/-- For `f ∈ B.Dir` and `N ≥ 1`, `B.dirPropagator f N z - 1` lies in `B.Dir`. -/
theorem dirPropagator_sub_one_mem_dir {f : B.Alg} (hf : f ∈ B.Dir) {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    B.dirPropagator f N z - 1 ∈ B.Dir := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [B.dirPropagator_eq_sum, Finset.sum_range_succ']
  simp only [pow_zero, one_smul, add_sub_cancel_right]
  refine B.Dir.sum_mem fun k _ ↦ B.Dir.smul_mem _ (B.dir_pow_mem hf (Nat.succ_pos k))

theorem dirPropagator_mul_one_sub {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z : ℂ) :
    B.dirPropagator f N z * (1 - z • f) = 1 :=
  nilpotentPropagator_mul_one_sub (by rw [smul_pow, hnil, smul_zero])

theorem one_sub_mul_dirPropagator {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z : ℂ) :
    (1 - z • f) * B.dirPropagator f N z = 1 :=
  one_sub_mul_nilpotentPropagator (by rw [smul_pow, hnil, smul_zero])

theorem dirPropagator_dyson_left {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z : ℂ) :
    B.dirPropagator f N z = 1 + z • (f * B.dirPropagator f N z) := by
  have h := nilpotentPropagator_dyson_left (x := z • f) (by rw [smul_pow, hnil, smul_zero])
  simpa [dirPropagator, smul_mul_assoc] using h

theorem dirPropagator_dyson_right {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z : ℂ) :
    B.dirPropagator f N z = 1 + z • (B.dirPropagator f N z * f) := by
  have h := nilpotentPropagator_dyson_right (x := z • f) (by rw [smul_pow, hnil, smul_zero])
  simpa [dirPropagator, mul_smul_comm] using h

theorem dirPropagator_sub_dirPropagator {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z₁ z₂ : ℂ) :
    B.dirPropagator f N z₁ - B.dirPropagator f N z₂ =
      (z₁ - z₂) • (B.dirPropagator f N z₁ * f * B.dirPropagator f N z₂) := by
  have h := nilpotentPropagator_sub (x := z₁ • f) (y := z₂ • f)
    (by rw [smul_pow, hnil, smul_zero]) (by rw [smul_pow, hnil, smul_zero])
  rw [← sub_smul, mul_smul_comm, smul_mul_assoc] at h
  exact h

theorem dirPropagator_eq_of_le {f : B.Alg} {N M : ℕ} (hnil : f ^ N = 0) (hNM : N ≤ M) (z : ℂ) :
    B.dirPropagator f M z = B.dirPropagator f N z := by
  rw [B.dirPropagator_eq_sum, B.dirPropagator_eq_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono hNM) fun k _ hnot ↦ ?_
  have hge : N ≤ k := by
    rw [Finset.mem_range] at hnot
    omega
  have hpow : f ^ k = 0 := by
    rw [← Nat.add_sub_of_le hge, pow_add, hnil, zero_mul]
  rw [hpow, smul_zero]

theorem bwdDirPropagator_eq_dirPropagator (f : B.Alg) (N : ℕ) (z : ℂ) :
    B.bwdDirPropagator f N z = B.dirPropagator (B.flipAut f) N z := by
  rw [bwdDirPropagator, B.dirPropagator_eq_sum, B.dirPropagator_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_pow]

theorem bwdDirPropagator_mul_one_sub {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z : ℂ) :
    B.bwdDirPropagator f N z * (1 - z • B.flipAut f) = 1 := by
  have h := congrArg B.flipAut (B.dirPropagator_mul_one_sub hnil z)
  simpa [bwdDirPropagator, map_mul, map_sub, map_one, map_smul] using h

theorem one_sub_mul_bwdDirPropagator {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z : ℂ) :
    (1 - z • B.flipAut f) * B.bwdDirPropagator f N z = 1 := by
  have h := congrArg B.flipAut (B.one_sub_mul_dirPropagator hnil z)
  simpa [bwdDirPropagator, map_mul, map_sub, map_one, map_smul] using h

@[simp]
theorem flipAut_dirPropagator (f : B.Alg) (N : ℕ) (z : ℂ) :
    B.flipAut (B.dirPropagator f N z) = B.bwdDirPropagator f N z :=
  rfl

@[simp]
theorem flipAut_bwdDirPropagator (f : B.Alg) (N : ℕ) (z : ℂ) :
    B.flipAut (B.bwdDirPropagator f N z) = B.dirPropagator f N z :=
  B.flipAut_flipAut _

@[simp]
theorem flipAut_symDirPropagator (f : B.Alg) (N : ℕ) (z : ℂ) :
    B.flipAut (B.symDirPropagator f N z) = B.symDirPropagator f N z := by
  rw [symDirPropagator, map_add, B.flipAut_dirPropagator, B.flipAut_bwdDirPropagator, add_comm]

@[simp]
theorem flipAut_causalDirPropagator (f : B.Alg) (N : ℕ) (z : ℂ) :
    B.flipAut (B.causalDirPropagator f N z) = -B.causalDirPropagator f N z := by
  rw [causalDirPropagator, map_sub, B.flipAut_dirPropagator, B.flipAut_bwdDirPropagator, neg_sub]

@[simp]
theorem flipAut_hermitianCausalOp (f : B.Alg) (N : ℕ) (z : ℂ) :
    B.flipAut (B.hermitianCausalOp f N z) = -B.hermitianCausalOp f N z := by
  rw [hermitianCausalOp, map_smul, B.flipAut_causalDirPropagator, smul_neg]

theorem star_dirPropagator_of_flipAut_eq_star {f : B.Alg} (hf : B.flipAut f = star f)
    (N : ℕ) (z : ℂ) :
    star (B.dirPropagator f N z) = B.bwdDirPropagator f N (star z) := by
  rw [B.dirPropagator_eq_sum, B.bwdDirPropagator_eq_dirPropagator, B.dirPropagator_eq_sum,
    hf, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_smul, star_pow, star_pow]

theorem star_bwdDirPropagator_of_flipAut_eq_star {f : B.Alg} (hf : B.flipAut f = star f)
    (N : ℕ) (z : ℂ) :
    star (B.bwdDirPropagator f N z) = B.dirPropagator f N (star z) := by
  have h := congrArg star (B.star_dirPropagator_of_flipAut_eq_star hf N (star z))
  rw [star_star, star_star] at h
  exact h.symm

theorem isSelfAdjoint_symDirPropagator {f : B.Alg} (hf : B.flipAut f = star f) (N : ℕ) {z : ℂ}
    (hz : IsSelfAdjoint z) :
    IsSelfAdjoint (B.symDirPropagator f N z) := by
  change star (B.symDirPropagator f N z) = B.symDirPropagator f N z
  rw [symDirPropagator, star_add, B.star_dirPropagator_of_flipAut_eq_star hf,
    B.star_bwdDirPropagator_of_flipAut_eq_star hf, hz.star_eq, add_comm]

theorem isSelfAdjoint_hermitianCausalOp {f : B.Alg} (hf : B.flipAut f = star f) (N : ℕ) {z : ℂ}
    (hz : IsSelfAdjoint z) :
    IsSelfAdjoint (B.hermitianCausalOp f N z) := by
  change star (B.hermitianCausalOp f N z) = B.hermitianCausalOp f N z
  rw [hermitianCausalOp, causalDirPropagator, star_smul, star_sub,
    B.star_dirPropagator_of_flipAut_eq_star hf, B.star_bwdDirPropagator_of_flipAut_eq_star hf,
    hz.star_eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

theorem signAut_dirPropagator_of_odd {f : B.Alg} (hf : B.signAut f = -f) (N : ℕ) (z : ℂ) :
    B.signAut (B.dirPropagator f N z) = B.dirPropagator f N (-z) := by
  rw [B.dirPropagator_eq_sum, B.dirPropagator_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_pow, hf, ← neg_one_smul ℂ f, smul_pow, smul_smul, ← mul_pow, mul_neg_one]

theorem signAut_dirPropagator_of_even {f : B.Alg} (hf : B.signAut f = f) (N : ℕ) (z : ℂ) :
    B.signAut (B.dirPropagator f N z) = B.dirPropagator f N z := by
  rw [B.dirPropagator_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_pow, hf]

/-- Submultiplicative block bound `‖f ^ k‖ ≤ ‖f ^ m‖ ^ (k / m) * ‖f ^ (k % m)‖`. -/
theorem norm_pow_div_mod (f : B.Alg) (k m : ℕ) :
    ‖f ^ k‖ ≤ ‖f ^ m‖ ^ (k / m) * ‖f ^ (k % m)‖ := by
  have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _))

/-- Norm upper bound for the `N`-term directed propagator via the triangle inequality. -/
theorem norm_dirPropagator_le (f : B.Alg) (N : ℕ) (z : ℂ) :
    ‖B.dirPropagator f N z‖ ≤ ∑ k ∈ Finset.range N, ‖z‖ ^ k * ‖f ^ k‖ := by
  rw [B.dirPropagator_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [norm_smul, norm_pow]

/-- Geometric tail bound for the Neumann partial sums of `f` whenever `‖z‖ ^ m * ‖f ^ m‖ < 1` at
block length `m`, independent of the upper truncation block count `Q`. -/
theorem norm_dirPropagator_sub_le (f : B.Alg) (m q Q : ℕ) {z : ℂ}
    (hz : ‖z‖ ^ m * ‖f ^ m‖ < 1) :
    ‖B.dirPropagator f ((q + Q) * m) z - B.dirPropagator f (q * m) z‖ ≤
      (∑ r ∈ Finset.range m, ‖z‖ ^ r * ‖f ^ r‖) * (‖z‖ ^ m * ‖f ^ m‖) ^ q *
        (1 - ‖z‖ ^ m * ‖f ^ m‖)⁻¹ := by
  have hblock : ∀ K : ℕ,
      B.dirPropagator f ((q + K) * m) z - B.dirPropagator f (q * m) z =
        ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range m,
          z ^ ((q + j) * m + r) • f ^ ((q + j) * m + r) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hidx : (q + (K + 1)) * m = (q + K) * m + m := by ring
      rw [Finset.sum_range_succ, ← ih, B.dirPropagator_eq_sum, hidx, Finset.sum_range_add,
        ← B.dirPropagator_eq_sum]
      abel
  rw [hblock Q]
  let ρ : ℝ := ‖z‖ ^ m * ‖f ^ m‖
  let C : ℝ := ∑ r ∈ Finset.range m, ‖z‖ ^ r * ‖f ^ r‖
  have hρ0 : 0 ≤ ρ := mul_nonneg (pow_nonneg (norm_nonneg z) m) (norm_nonneg _)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun r _ ↦
    mul_nonneg (pow_nonneg (norm_nonneg z) r) (norm_nonneg _)
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hz
  have hterm : ∀ j r : ℕ,
      ‖z ^ ((q + j) * m + r) • f ^ ((q + j) * m + r)‖ ≤
        ρ ^ (q + j) * (‖z‖ ^ r * ‖f ^ r‖) := by
    intro j r
    rw [norm_smul, norm_pow, pow_add, pow_add, mul_comm (q + j) m, pow_mul, pow_mul]
    have hf : ‖(f ^ m) ^ (q + j) * f ^ r‖ ≤ ‖f ^ m‖ ^ (q + j) * ‖f ^ r‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hf
      (mul_nonneg (pow_nonneg (pow_nonneg (norm_nonneg z) m) (q + j))
        (pow_nonneg (norm_nonneg z) r))
    calc
      (‖z‖ ^ m) ^ (q + j) * ‖z‖ ^ r * ‖(f ^ m) ^ (q + j) * f ^ r‖
        ≤ (‖z‖ ^ m) ^ (q + j) * ‖z‖ ^ r * (‖f ^ m‖ ^ (q + j) * ‖f ^ r‖) := hmul
      _ = (‖z‖ ^ m * ‖f ^ m‖) ^ (q + j) * (‖z‖ ^ r * ‖f ^ r‖) := by
          rw [mul_pow]; ring
  have hsum_le :
      ‖∑ j ∈ Finset.range Q, ∑ r ∈ Finset.range m,
          z ^ ((q + j) * m + r) • f ^ ((q + j) * m + r)‖ ≤
        C * ρ ^ q * ∑ j ∈ Finset.range Q, ρ ^ j := by
    calc
      ‖∑ j ∈ Finset.range Q, ∑ r ∈ Finset.range m,
          z ^ ((q + j) * m + r) • f ^ ((q + j) * m + r)‖
        ≤ ∑ j ∈ Finset.range Q, ‖∑ r ∈ Finset.range m,
            z ^ ((q + j) * m + r) • f ^ ((q + j) * m + r)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range Q, ∑ r ∈ Finset.range m,
            ‖z ^ ((q + j) * m + r) • f ^ ((q + j) * m + r)‖ :=
          Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range Q, ∑ r ∈ Finset.range m,
            ρ ^ (q + j) * (‖z‖ ^ r * ‖f ^ r‖) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ hterm j r
      _ = ∑ j ∈ Finset.range Q, ρ ^ (q + j) * C := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = C * ρ ^ q * ∑ j ∈ Finset.range Q, ρ ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]; ring
  have hgeom : ∑ j ∈ Finset.range Q, ρ ^ j ≤ (1 - ρ)⁻¹ := by
    have hg : (1 - ρ) * ∑ j ∈ Finset.range Q, ρ ^ j = 1 - ρ ^ Q := by
      have h := mul_neg_geom_sum ρ Q
      linarith
    have hle1 : (1 - ρ) * ∑ j ∈ Finset.range Q, ρ ^ j ≤ 1 := by
      linarith [pow_nonneg hρ0 Q]
    have hmul := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr h1mρ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ h1mρ.ne', one_mul, mul_one] at hmul
  exact hsum_le.trans (mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC0 (pow_nonneg hρ0 q)))

/-- Uniform norm bound for `B.dirPropagator f (Q * m) z` whenever `‖z‖ ^ m * ‖f ^ m‖ < 1` at block
length `m`. -/
theorem norm_dirPropagator_le_of_mul_norm_pow_lt_one (f : B.Alg) (m Q : ℕ)
    {z : ℂ} (hz : ‖z‖ ^ m * ‖f ^ m‖ < 1) :
    ‖B.dirPropagator f (Q * m) z‖ ≤
      (∑ r ∈ Finset.range m, ‖z‖ ^ r * ‖f ^ r‖) * (1 - ‖z‖ ^ m * ‖f ^ m‖)⁻¹ := by
  have h := B.norm_dirPropagator_sub_le f m 0 Q hz
  simpa using h

/-- Resolvent norm bound `‖B.dirPropagator f N z‖ ≤ (1 - ‖z‖ * ‖f‖)⁻¹` inside the disk
`‖z‖ * ‖f‖ < 1`, independent of the truncation length `N`. -/
theorem norm_dirPropagator_le_of_mul_norm_lt_one (f : B.Alg) (N : ℕ) {z : ℂ}
    (hz : ‖z‖ * ‖f‖ < 1) :
    ‖B.dirPropagator f N z‖ ≤ (1 - ‖z‖ * ‖f‖)⁻¹ := by
  have hz1 : ‖z‖ ^ 1 * ‖f ^ 1‖ < 1 := by simpa using hz
  have h := B.norm_dirPropagator_le_of_mul_norm_pow_lt_one f 1 N hz1
  simpa using h

end BoundedSystem
