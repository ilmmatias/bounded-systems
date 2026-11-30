module

public import BoundedSystem.Propagator

/-!
This module derives finite Neumann Green kernels and resolvent identities for nilpotent operators
in any unital ring, specialized to `BoundedSystem`:

- `nilpotentPropagator x n = ∑ k ∈ Finset.range n, x ^ k` for `x ^ n = 0`.
- Two-sided inverse identities, left and right Dyson equations, and the two-operator resolvent
  identity `G_x - G_y = G_x * (x - y) * G_y`.
- Identification of both `B.fwdPropagator z` and `B.bwdPropagator z` with
  `nilpotentPropagator` at `B.causalDepth`, and norm upper bounds.
-/

@[expose] public section

universe u

section UniversalNilpotentPropagator

variable {A : Type*} [Ring A]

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

end UniversalNilpotentPropagator

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem fwdPropagator_eq_nilpotentPropagator {d : ℕ} (hd : B.fwd ^ d = 0) (z : ℂ) :
    B.fwdPropagator z = nilpotentPropagator (z • B.fwd) d := by
  rw [B.fwdPropagator_eq_sum_of_pow_eq_zero hd z, nilpotentPropagator]
  simp only [smul_pow]

/-- Identification of `B.fwdPropagator z` with `nilpotentPropagator` at `B.causalDepth`. -/
theorem fwdPropagator_eq_nilpotentPropagator_causalDepth (z : ℂ) :
    B.fwdPropagator z = nilpotentPropagator (z • B.fwd) B.causalDepth :=
  B.fwdPropagator_eq_nilpotentPropagator B.fwd_pow_causalDepth z

/-- Identification of `B.bwdPropagator z` with `nilpotentPropagator` at `B.causalDepth`. -/
theorem bwdPropagator_eq_nilpotentPropagator_causalDepth (z : ℂ) :
    B.bwdPropagator z = nilpotentPropagator (z • B.bwd) B.causalDepth := by
  rw [B.bwdPropagator_eq_sum z, nilpotentPropagator]
  simp only [smul_pow]

/-- Norm upper bound for the forward propagator via the finite Neumann series at `B.causalDepth`. -/
theorem norm_fwdPropagator_le (z : ℂ) :
    ‖B.fwdPropagator z‖ ≤ ∑ k ∈ Finset.range B.causalDepth, ‖z‖ ^ k * ‖B.fwd ^ k‖ := by
  rw [B.fwdPropagator_eq_sum z]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [norm_smul, norm_pow]

end BoundedSystem
