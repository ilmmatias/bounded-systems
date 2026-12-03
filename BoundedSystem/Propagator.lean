module

public import BoundedSystem.System
public import Mathlib.Algebra.Ring.GeomSum

/-!
This module develops finite Neumann Green kernels for nilpotent operators and automorphism-covariant
propagators on unital C⋆-algebras:

- Finite Neumann expansion `nilpotentPropagator x n = ∑ k ∈ Finset.range n, x ^ k` when `x ^ n = 0`,
  together with its two-sided inverse, Dyson equations, and resolvent difference identity.
- Directed propagator `dirPropagator f N z = nilpotentPropagator (z • f) N`, backward propagator
  `bwdPropagator Φ f N z = Φ (dirPropagator f N z)`, symmetric propagator `symPropagator`, causal
  propagator `causalPropagator`, and Hermitian causal operator `hermitianCausalOp` for any
  `Φ : A ≃⋆ₐ[ℂ] A`.
- Automorphism parity/adjoint covariance and geometric tail and norm bounds whenever
  `‖z‖ ^ m * ‖f ^ m‖ < 1` at some positive block length `m`.
-/

@[expose] public section

universe u

section NilpotentPropagator

variable {B : BoundedSystem.{u}}

/-- Finite Neumann partial sum `∑ k ∈ Finset.range n, x ^ k`. -/
def nilpotentPropagator (x : B.Alg) (n : ℕ) : B.Alg :=
  ∑ k ∈ Finset.range n, x ^ k

theorem nilpotentPropagator_mul_one_sub {x : B.Alg} {n : ℕ} (hnil : x ^ n = 0) :
    nilpotentPropagator x n * (1 - x) = 1 := by
  unfold nilpotentPropagator
  have h := geom_sum_mul_neg x n
  rw [hnil, sub_zero] at h
  exact h

theorem one_sub_mul_nilpotentPropagator {x : B.Alg} {n : ℕ} (hnil : x ^ n = 0) :
    (1 - x) * nilpotentPropagator x n = 1 := by
  unfold nilpotentPropagator
  have h := mul_neg_geom_sum x n
  rw [hnil, sub_zero] at h
  exact h

theorem nilpotentPropagator_dyson_left {x : B.Alg} {n : ℕ} (hnil : x ^ n = 0) :
    nilpotentPropagator x n = 1 + x * nilpotentPropagator x n := by
  have h := one_sub_mul_nilpotentPropagator hnil
  rw [sub_mul, one_mul] at h
  exact eq_add_of_sub_eq h

theorem nilpotentPropagator_dyson_right {x : B.Alg} {n : ℕ} (hnil : x ^ n = 0) :
    nilpotentPropagator x n = 1 + nilpotentPropagator x n * x := by
  have h := nilpotentPropagator_mul_one_sub hnil
  rw [mul_sub, mul_one] at h
  exact eq_add_of_sub_eq h

theorem nilpotentPropagator_sub {x y : B.Alg} {n m : ℕ} (hx : x ^ n = 0) (hy : y ^ m = 0) :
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

section DirPropagator

variable {B : BoundedSystem.{u}}

/-- `N`-term directed Neumann propagator `∑ k < N, z ^ k • f ^ k`. -/
def dirPropagator (f : B.Alg) (N : ℕ) (z : ℂ) : B.Alg :=
  nilpotentPropagator (z • f) N

theorem dirPropagator_eq_sum (f : B.Alg) (N : ℕ) (z : ℂ) :
    dirPropagator f N z = ∑ k ∈ Finset.range N, z ^ k • f ^ k := by
  simp [dirPropagator, nilpotentPropagator, smul_pow]

@[simp]
theorem dirPropagator_zero_len (f : B.Alg) (z : ℂ) :
    dirPropagator f 0 z = 0 := by
  simp [dirPropagator, nilpotentPropagator]

theorem dirPropagator_zero_coupling (f : B.Alg) {N : ℕ} (hN : 1 ≤ N) :
    dirPropagator f N 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [dirPropagator_eq_sum, Finset.sum_range_succ']
  simp

theorem dirPropagator_mul_one_sub {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z : ℂ) :
    dirPropagator f N z * (1 - z • f) = 1 :=
  nilpotentPropagator_mul_one_sub (by rw [smul_pow, hnil, smul_zero])

theorem one_sub_mul_dirPropagator {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z : ℂ) :
    (1 - z • f) * dirPropagator f N z = 1 :=
  one_sub_mul_nilpotentPropagator (by rw [smul_pow, hnil, smul_zero])

theorem dirPropagator_dyson_left {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z : ℂ) :
    dirPropagator f N z = 1 + z • (f * dirPropagator f N z) := by
  have h := nilpotentPropagator_dyson_left (x := z • f) (by rw [smul_pow, hnil, smul_zero])
  simpa [dirPropagator, smul_mul_assoc] using h

theorem dirPropagator_dyson_right {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z : ℂ) :
    dirPropagator f N z = 1 + z • (dirPropagator f N z * f) := by
  have h := nilpotentPropagator_dyson_right (x := z • f) (by rw [smul_pow, hnil, smul_zero])
  simpa [dirPropagator, mul_smul_comm] using h

theorem dirPropagator_sub_dirPropagator {f : B.Alg} {N : ℕ} (hnil : f ^ N = 0) (z₁ z₂ : ℂ) :
    dirPropagator f N z₁ - dirPropagator f N z₂ =
      (z₁ - z₂) • (dirPropagator f N z₁ * f * dirPropagator f N z₂) := by
  have h := nilpotentPropagator_sub (x := z₁ • f) (y := z₂ • f)
    (by rw [smul_pow, hnil, smul_zero]) (by rw [smul_pow, hnil, smul_zero])
  rw [← sub_smul, mul_smul_comm, smul_mul_assoc] at h
  exact h

theorem dirPropagator_eq_of_le {f : B.Alg} {N M : ℕ} (hnil : f ^ N = 0) (hNM : N ≤ M) (z : ℂ) :
    dirPropagator f M z = dirPropagator f N z := by
  rw [dirPropagator_eq_sum, dirPropagator_eq_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono hNM) fun k _ hnot ↦ ?_
  have hge : N ≤ k := by rw [Finset.mem_range] at hnot; omega
  have hpow : f ^ k = 0 := by rw [← Nat.add_sub_of_le hge, pow_add, hnil, zero_mul]
  rw [hpow, smul_zero]

end DirPropagator

section StarPropagators

variable {B : BoundedSystem.{u}}

/-- Reversed propagator `Φ (dirPropagator f N z)` under a `*-algebra` automorphism `Φ`. -/
def bwdPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) (N : ℕ) (z : ℂ) : B.Alg :=
  Φ (dirPropagator f N z)

/-- `Φ`-symmetric propagator `dirPropagator f N z + bwdPropagator Φ f N z`. -/
def symPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) (N : ℕ) (z : ℂ) : B.Alg :=
  dirPropagator f N z + bwdPropagator Φ f N z

/-- `Φ`-antisymmetric causal propagator `dirPropagator f N z - bwdPropagator Φ f N z`. -/
def causalPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) (N : ℕ) (z : ℂ) : B.Alg :=
  dirPropagator f N z - bwdPropagator Φ f N z

/-- Hermitian causal operator `Complex.I • causalPropagator Φ f N z`. -/
def hermitianCausalOp (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) (N : ℕ) (z : ℂ) : B.Alg :=
  Complex.I • causalPropagator Φ f N z

theorem bwdPropagator_zero_coupling (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) {N : ℕ} (hN : 1 ≤ N) :
    bwdPropagator Φ f N 0 = 1 := by
  rw [bwdPropagator, dirPropagator_zero_coupling f hN, map_one]

theorem symPropagator_zero_coupling (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) {N : ℕ} (hN : 1 ≤ N) :
    symPropagator Φ f N 0 = 2 := by
  rw [symPropagator, dirPropagator_zero_coupling f hN, bwdPropagator_zero_coupling Φ f hN,
    one_add_one_eq_two]

theorem causalPropagator_zero_coupling (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) {N : ℕ} (hN : 1 ≤ N) :
    causalPropagator Φ f N 0 = 0 := by
  rw [causalPropagator, dirPropagator_zero_coupling f hN, bwdPropagator_zero_coupling Φ f hN,
    sub_self]

theorem hermitianCausalOp_zero_coupling (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) {N : ℕ} (hN : 1 ≤ N) :
    hermitianCausalOp Φ f N 0 = 0 := by
  rw [hermitianCausalOp, causalPropagator_zero_coupling Φ f hN, smul_zero]

theorem bwdPropagator_eq_dirPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) (N : ℕ) (z : ℂ) :
    bwdPropagator Φ f N z = dirPropagator (Φ f) N z := by
  rw [bwdPropagator, dirPropagator_eq_sum, dirPropagator_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_pow]

theorem bwdPropagator_mul_one_sub (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {f : B.Alg} {N : ℕ} (hnil :
    f ^ N = 0) (z : ℂ) :
    bwdPropagator Φ f N z * (1 - z • Φ f) = 1 := by
  have h := congrArg Φ (dirPropagator_mul_one_sub hnil z)
  simpa [bwdPropagator, map_mul, map_sub, map_one, map_smul] using h

theorem one_sub_mul_bwdPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {f : B.Alg} {N : ℕ} (hnil :
    f ^ N = 0) (z : ℂ) :
    (1 - z • Φ f) * bwdPropagator Φ f N z = 1 := by
  have h := congrArg Φ (one_sub_mul_dirPropagator hnil z)
  simpa [bwdPropagator, map_mul, map_sub, map_one, map_smul] using h

theorem aut_symPropagator {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : ∀ x, Φ (Φ x) = x) (f : B.Alg) (N :
    ℕ) (z : ℂ) :
    Φ (symPropagator Φ f N z) = symPropagator Φ f N z := by
  rw [symPropagator, map_add, bwdPropagator, hinv, add_comm]

theorem aut_causalPropagator {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : ∀ x, Φ (Φ x) = x)
    (f : B.Alg) (N : ℕ) (z : ℂ) :
    Φ (causalPropagator Φ f N z) = -causalPropagator Φ f N z := by
  rw [causalPropagator, map_sub, bwdPropagator, hinv, neg_sub]

theorem aut_hermitianCausalOp {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : ∀ x, Φ (Φ x) = x)
    (f : B.Alg) (N : ℕ) (z : ℂ) :
    Φ (hermitianCausalOp Φ f N z) = -hermitianCausalOp Φ f N z := by
  rw [hermitianCausalOp, map_smul, aut_causalPropagator hinv, smul_neg]

theorem aut_dirPropagator_of_odd {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = -f) (N : ℕ) (z :
    ℂ) :
    Φ (dirPropagator f N z) = dirPropagator f N (-z) := by
  rw [dirPropagator_eq_sum, dirPropagator_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_pow, hf, ← neg_one_smul ℂ f, smul_pow, smul_smul, ← mul_pow, mul_neg_one]

theorem aut_dirPropagator_of_even {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = f) (N : ℕ) (z :
    ℂ) :
    Φ (dirPropagator f N z) = dirPropagator f N z := by
  rw [dirPropagator_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_pow, hf]

theorem comp_aut_dirPropagator_of_odd {Φ₁ Φ₂ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg}
    (hcomm : ∀ x, Φ₁ (Φ₂ x) = Φ₂ (Φ₁ x)) (hf : Φ₂ f = -f) (N : ℕ) (z : ℂ) :
    (Φ₁.trans Φ₂) (dirPropagator f N z) = bwdPropagator Φ₁ f N (-z) := by
  change Φ₂ (Φ₁ (dirPropagator f N z)) = Φ₁ (dirPropagator f N (-z))
  rw [← hcomm, aut_dirPropagator_of_odd hf N z]

end StarPropagators

section StarModulePropagators

variable {B : BoundedSystem.{u}}

theorem star_dirPropagator_of_aut_eq_star {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = star f)
    (N : ℕ) (z : ℂ) :
    star (dirPropagator f N z) = bwdPropagator Φ f N (star z) := by
  rw [dirPropagator_eq_sum, bwdPropagator_eq_dirPropagator, dirPropagator_eq_sum, hf, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_smul, star_pow, star_pow]

theorem star_bwdPropagator_of_aut_eq_star {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = star f)
    (N : ℕ) (z : ℂ) :
    star (bwdPropagator Φ f N z) = dirPropagator f N (star z) := by
  have h := congrArg star (star_dirPropagator_of_aut_eq_star hf N (star z))
  rw [star_star, star_star] at h
  exact h.symm

theorem isSelfAdjoint_symPropagator {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = star f) (N :
    ℕ) {z : ℂ}
    (hz : IsSelfAdjoint z) : IsSelfAdjoint (symPropagator Φ f N z) := by
  change star (symPropagator Φ f N z) = symPropagator Φ f N z
  rw [symPropagator, star_add, star_dirPropagator_of_aut_eq_star hf,
    star_bwdPropagator_of_aut_eq_star hf, hz.star_eq, add_comm]

theorem isSelfAdjoint_hermitianCausalOp {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf :
    Φ f = star f) (N : ℕ)
    {z : ℂ} (hz : IsSelfAdjoint z) : IsSelfAdjoint (hermitianCausalOp Φ f N z) := by
  change star (hermitianCausalOp Φ f N z) = hermitianCausalOp Φ f N z
  rw [hermitianCausalOp, causalPropagator, star_smul, star_sub,
    star_dirPropagator_of_aut_eq_star hf, star_bwdPropagator_of_aut_eq_star hf,
    hz.star_eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

end StarModulePropagators

section NormedPropagators

variable {B : BoundedSystem.{u}}

/-- Submultiplicative block bound `‖f ^ k‖ ≤ ‖f ^ m‖ ^ (k / m) * ‖f ^ (k % m)‖`. -/
theorem norm_pow_div_mod (f : B.Alg) (k m : ℕ) :
    ‖f ^ k‖ ≤ ‖f ^ m‖ ^ (k / m) * ‖f ^ (k % m)‖ := by
  have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _))

/-- Norm upper bound for the `N`-term directed propagator via the triangle inequality. -/
theorem norm_dirPropagator_le (f : B.Alg) (N : ℕ) (z : ℂ) :
    ‖dirPropagator f N z‖ ≤ ∑ k ∈ Finset.range N, ‖z‖ ^ k * ‖f ^ k‖ := by
  rw [dirPropagator_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [norm_smul, norm_pow]

/-- Geometric tail bound for the Neumann partial sums of `f` whenever `‖z‖ ^ m * ‖f ^ m‖ < 1` at
block length `m`, independent of the upper truncation block count `Q`. -/
theorem norm_dirPropagator_sub_le (f : B.Alg) (m q Q : ℕ) {z : ℂ} (hz : ‖z‖ ^ m * ‖f ^ m‖ < 1) :
    ‖dirPropagator f ((q + Q) * m) z - dirPropagator f (q * m) z‖ ≤
      (∑ r ∈ Finset.range m, ‖z‖ ^ r * ‖f ^ r‖) * (‖z‖ ^ m * ‖f ^ m‖) ^ q *
        (1 - ‖z‖ ^ m * ‖f ^ m‖)⁻¹ := by
  have hblock : ∀ K : ℕ,
      dirPropagator f ((q + K) * m) z - dirPropagator f (q * m) z =
        ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range m,
          z ^ ((q + j) * m + r) • f ^ ((q + j) * m + r) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hidx : (q + (K + 1)) * m = (q + K) * m + m := by ring
      rw [Finset.sum_range_succ, ← ih, dirPropagator_eq_sum, hidx, Finset.sum_range_add,
        ← dirPropagator_eq_sum]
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
      _ = (‖z‖ ^ m * ‖f ^ m‖) ^ (q + j) * (‖z‖ ^ r * ‖f ^ r‖) := by rw [mul_pow]; ring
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
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range Q, ∑ r ∈ Finset.range m,
            ρ ^ (q + j) * (‖z‖ ^ r * ‖f ^ r‖) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ hterm j r
      _ = ∑ j ∈ Finset.range Q, ρ ^ (q + j) * C :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]
      _ = C * ρ ^ q * ∑ j ∈ Finset.range Q, ρ ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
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

/-- Uniform norm bound for `dirPropagator f (Q * m) z` whenever `‖z‖ ^ m * ‖f ^ m‖ < 1` at block
length `m`. -/
theorem norm_dirPropagator_le_of_mul_norm_pow_lt_one (f : B.Alg) (m Q : ℕ)
    {z : ℂ} (hz : ‖z‖ ^ m * ‖f ^ m‖ < 1) :
    ‖dirPropagator f (Q * m) z‖ ≤
      (∑ r ∈ Finset.range m, ‖z‖ ^ r * ‖f ^ r‖) * (1 - ‖z‖ ^ m * ‖f ^ m‖)⁻¹ := by
  simpa using norm_dirPropagator_sub_le f m 0 Q hz

/-- Resolvent norm bound `‖dirPropagator f N z‖ ≤ (1 - ‖z‖ * ‖f‖)⁻¹` inside `‖z‖ * ‖f‖ < 1`. -/
theorem norm_dirPropagator_le_of_mul_norm_lt_one (f : B.Alg) (N : ℕ) {z : ℂ}
    (hz : ‖z‖ * ‖f‖ < 1) :
    ‖dirPropagator f N z‖ ≤ (1 - ‖z‖ * ‖f‖)⁻¹ := by
  have hz1 : ‖z‖ ^ 1 * ‖f ^ 1‖ < 1 := by simpa using hz
  simpa using norm_dirPropagator_le_of_mul_norm_pow_lt_one f 1 N hz1

end NormedPropagators
