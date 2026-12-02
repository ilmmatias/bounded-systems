module

public import BoundedSystem.System
public import Mathlib.Algebra.Ring.GeomSum

/-!
This module develops the intrinsic forward, backward, symmetric, and causal propagators of a
`BoundedSystem` `B`, together with general finite Neumann Green kernels for nilpotent operators:

- Entire-resolvent propagators `fwdPropagator z = (1 - z • fwd)⁻¹`, `bwdPropagator z`,
  `symPropagator z`, and `hermitianCausalOp z`, along with their Dyson and resolvent identities.
- Finite Neumann expansion `nilpotentPropagator x n = ∑ k ∈ Finset.range n, x ^ k` when `x ^ n = 0`,
  its two-sided inverse and Dyson equations, and identification of `B.fwdPropagator z` and
  `B.bwdPropagator z` with `nilpotentPropagator` at `B.causalDepth`.
-/

@[expose] public section

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Forward propagator `G_fwd(z) = (1 - z • B.fwd)⁻¹`. -/
noncomputable def fwdPropagator (z : ℂ) : B.Alg :=
  ↑((B.acyclic z).unit⁻¹)

/-- Backward propagator `G_bwd(z) = B.flipAut (B.fwdPropagator z)`. -/
noncomputable def bwdPropagator (z : ℂ) : B.Alg :=
  B.flipAut (B.fwdPropagator z)

/-- Strictly `ℤ₂`-even symmetric propagator `G_sym(z) = G_fwd(z) + G_bwd(z)`. -/
noncomputable def symPropagator (z : ℂ) : B.Alg :=
  B.fwdPropagator z + B.bwdPropagator z

/-- Strictly `ℤ₂`-odd causal propagator `Δ(z) = G_fwd(z) - G_bwd(z)`. -/
noncomputable def causalPropagator (z : ℂ) : B.Alg :=
  B.fwdPropagator z - B.bwdPropagator z

/-- Hermitian causal operator `H_causal(z) = i • Δ(z)`. -/
noncomputable def hermitianCausalOp (z : ℂ) : B.Alg :=
  Complex.I • B.causalPropagator z

/-- `G_fwd(z) * (1 - z • B.fwd) = 1`. -/
theorem fwdPropagator_mul_one_sub (z : ℂ) :
    B.fwdPropagator z * (1 - z • B.fwd) = 1 := by
  have hu := (B.acyclic z).unit_spec
  calc
    B.fwdPropagator z * (1 - z • B.fwd)
      = ↑((B.acyclic z).unit⁻¹) * ↑((B.acyclic z).unit) := by rw [fwdPropagator, hu]
    _ = 1 := Units.inv_mul _

/-- `(1 - z • B.fwd) * G_fwd(z) = 1`. -/
theorem one_sub_mul_fwdPropagator (z : ℂ) :
    (1 - z • B.fwd) * B.fwdPropagator z = 1 := by
  have hu := (B.acyclic z).unit_spec
  calc
    (1 - z • B.fwd) * B.fwdPropagator z
      = ↑((B.acyclic z).unit) * ↑((B.acyclic z).unit⁻¹) := by rw [fwdPropagator, hu]
    _ = 1 := Units.mul_inv _

/-- `G_bwd(z) * (1 - z • B.bwd) = 1`. -/
theorem bwdPropagator_mul_one_sub (z : ℂ) :
    B.bwdPropagator z * (1 - z • B.bwd) = 1 := by
  have h := congrArg B.flipAut (B.fwdPropagator_mul_one_sub z)
  rw [map_mul, map_sub, map_one, map_smul, B.flipAut_fwd] at h
  exact h

/-- `(1 - z • B.bwd) * G_bwd(z) = 1`. -/
theorem one_sub_mul_bwdPropagator (z : ℂ) :
    (1 - z • B.bwd) * B.bwdPropagator z = 1 := by
  have h := congrArg B.flipAut (B.one_sub_mul_fwdPropagator z)
  rw [map_mul, map_sub, map_one, map_smul, B.flipAut_fwd] at h
  exact h

@[simp]
theorem fwdPropagator_zero : B.fwdPropagator 0 = 1 := by
  have h := B.fwdPropagator_mul_one_sub 0
  simpa using h

@[simp]
theorem bwdPropagator_zero : B.bwdPropagator 0 = 1 := by
  rw [bwdPropagator, B.fwdPropagator_zero, map_one]

@[simp]
theorem symPropagator_zero : B.symPropagator 0 = 2 := by
  rw [symPropagator, B.fwdPropagator_zero, B.bwdPropagator_zero, one_add_one_eq_two]

@[simp]
theorem causalPropagator_zero : B.causalPropagator 0 = 0 := by
  rw [causalPropagator, B.fwdPropagator_zero, B.bwdPropagator_zero, sub_self]

@[simp]
theorem hermitianCausalOp_zero : B.hermitianCausalOp 0 = 0 := by
  rw [hermitianCausalOp, B.causalPropagator_zero, smul_zero]

/-- `G_fwd(z) = 1 + z • (B.fwd * G_fwd(z))`. -/
theorem fwdPropagator_dyson_left (z : ℂ) :
    B.fwdPropagator z = 1 + z • (B.fwd * B.fwdPropagator z) := by
  have h := B.one_sub_mul_fwdPropagator z
  rw [sub_mul, one_mul, smul_mul_assoc] at h
  exact eq_add_of_sub_eq h

/-- `G_fwd(z) = 1 + z • (G_fwd(z) * B.fwd)`. -/
theorem fwdPropagator_dyson_right (z : ℂ) :
    B.fwdPropagator z = 1 + z • (B.fwdPropagator z * B.fwd) := by
  have h := B.fwdPropagator_mul_one_sub z
  rw [mul_sub, mul_one, mul_smul_comm] at h
  exact eq_add_of_sub_eq h

/-- `G_fwd(z₁) - G_fwd(z₂) = (z₁ - z₂) • (G_fwd(z₁) * B.fwd * G_fwd(z₂))`. -/
theorem fwdPropagator_sub_fwdPropagator (z₁ z₂ : ℂ) :
    B.fwdPropagator z₁ - B.fwdPropagator z₂ =
      (z₁ - z₂) • (B.fwdPropagator z₁ * B.fwd * B.fwdPropagator z₂) := by
  have h1 := B.fwdPropagator_mul_one_sub z₁
  have h2 := B.one_sub_mul_fwdPropagator z₂
  calc
    B.fwdPropagator z₁ - B.fwdPropagator z₂
      = B.fwdPropagator z₁ * ((1 - z₂ • B.fwd) * B.fwdPropagator z₂) -
          (B.fwdPropagator z₁ * (1 - z₁ • B.fwd)) * B.fwdPropagator z₂ := by
        rw [h2, mul_one, h1, one_mul]
    _ = B.fwdPropagator z₁ * ((1 - z₂ • B.fwd) - (1 - z₁ • B.fwd)) * B.fwdPropagator z₂ := by
        simp only [mul_assoc, mul_sub, sub_mul]
    _ = B.fwdPropagator z₁ * ((z₁ - z₂) • B.fwd) * B.fwdPropagator z₂ := by
        have hsub : (1 - z₂ • B.fwd) - (1 - z₁ • B.fwd) = (z₁ - z₂) • B.fwd := by
          rw [sub_smul]
          abel
        rw [hsub]
    _ = (z₁ - z₂) • (B.fwdPropagator z₁ * B.fwd * B.fwdPropagator z₂) := by
        rw [mul_smul_comm, smul_mul_assoc]

/-- `star (G_fwd(z)) = G_bwd(star z)`. -/
@[simp]
theorem star_fwdPropagator (z : ℂ) :
    star (B.fwdPropagator z) = B.bwdPropagator (star z) := by
  have h1 : (1 - star z • B.bwd) * star (B.fwdPropagator z) = 1 := by
    have h := congrArg star (B.fwdPropagator_mul_one_sub z)
    rw [star_mul, star_sub, star_one, star_smul, star_fwd] at h
    exact h
  calc
    star (B.fwdPropagator z)
      = (B.bwdPropagator (star z) * (1 - star z • B.bwd)) * star (B.fwdPropagator z) := by
        rw [B.bwdPropagator_mul_one_sub, one_mul]
    _ = B.bwdPropagator (star z) * ((1 - star z • B.bwd) * star (B.fwdPropagator z)) := by
        rw [mul_assoc]
    _ = B.bwdPropagator (star z) := by rw [h1, mul_one]

@[simp]
theorem star_bwdPropagator (z : ℂ) :
    star (B.bwdPropagator z) = B.fwdPropagator (star z) := by
  have h := congrArg star (B.star_fwdPropagator (star z))
  rw [star_star, star_star] at h
  exact h.symm

@[simp]
theorem flipAut_fwdPropagator (z : ℂ) :
    B.flipAut (B.fwdPropagator z) = B.bwdPropagator z :=
  rfl

@[simp]
theorem flipAut_bwdPropagator (z : ℂ) :
    B.flipAut (B.bwdPropagator z) = B.fwdPropagator z :=
  B.flipAut_flipAut _

@[simp]
theorem flipAut_symPropagator (z : ℂ) :
    B.flipAut (B.symPropagator z) = B.symPropagator z := by
  rw [symPropagator, map_add, B.flipAut_fwdPropagator, B.flipAut_bwdPropagator, add_comm]

@[simp]
theorem flipAut_causalPropagator (z : ℂ) :
    B.flipAut (B.causalPropagator z) = -B.causalPropagator z := by
  rw [causalPropagator, map_sub, B.flipAut_fwdPropagator, B.flipAut_bwdPropagator, neg_sub]

@[simp]
theorem flipAut_hermitianCausalOp (z : ℂ) :
    B.flipAut (B.hermitianCausalOp z) = -B.hermitianCausalOp z := by
  rw [hermitianCausalOp, map_smul, B.flipAut_causalPropagator, smul_neg]

theorem isSelfAdjoint_symPropagator {z : ℂ} (hz : IsSelfAdjoint z) :
    IsSelfAdjoint (B.symPropagator z) := by
  change star (B.symPropagator z) = B.symPropagator z
  rw [symPropagator, star_add, B.star_fwdPropagator, B.star_bwdPropagator, hz.star_eq, add_comm]

theorem star_causalPropagator_of_isSelfAdjoint {z : ℂ} (hz : IsSelfAdjoint z) :
    star (B.causalPropagator z) = -B.causalPropagator z := by
  rw [causalPropagator, star_sub, B.star_fwdPropagator, B.star_bwdPropagator, hz.star_eq, neg_sub]

theorem isSelfAdjoint_hermitianCausalOp {z : ℂ} (hz : IsSelfAdjoint z) :
    IsSelfAdjoint (B.hermitianCausalOp z) := by
  change star (B.hermitianCausalOp z) = B.hermitianCausalOp z
  rw [hermitianCausalOp, star_smul, B.star_causalPropagator_of_isSelfAdjoint hz,
    Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]

/-- `B.fwdPropagator z = 1` for every coupling `z` if and only if `B.Alg` is commutative. -/
theorem fwdPropagator_eq_one_iff :
    (∀ z : ℂ, B.fwdPropagator z = 1) ↔ ∀ x y : B.Alg, Commute x y := by
  rw [B.commute_all_iff_fwd_eq_zero]
  constructor
  · intro hall
    have h := B.one_sub_mul_fwdPropagator 1
    rw [hall 1, mul_one, one_smul] at h
    exact sub_eq_self.mp h
  · intro hf z
    have h := B.fwdPropagator_mul_one_sub z
    rw [hf, smul_zero, sub_zero, mul_one] at h
    exact h

/-- The causal propagator vanishes identically if and only if `B.Alg` is commutative. -/
theorem causalPropagator_eq_zero_iff :
    (∀ z : ℂ, B.causalPropagator z = 0) ↔ ∀ x y : B.Alg, Commute x y := by
  constructor
  · intro hall
    have h1 : B.fwdPropagator 1 = B.bwdPropagator 1 := sub_eq_zero.mp (hall 1)
    have hfb : (1 - B.fwd) * B.fwdPropagator 1 * (1 - B.bwd) = 1 - B.bwd := by
      have h := B.one_sub_mul_fwdPropagator 1
      rw [one_smul] at h
      rw [h, one_mul]
    have hbf : (1 - B.fwd) * B.bwdPropagator 1 * (1 - B.bwd) = 1 - B.fwd := by
      have h := B.bwdPropagator_mul_one_sub 1
      rw [one_smul] at h
      rw [mul_assoc, h, mul_one]
    have heq : (1 : B.Alg) - B.bwd = 1 - B.fwd := by rw [← hfb, h1, hbf]
    have hbf_eq : B.bwd = B.fwd := by
      have hsub : B.fwd - B.bwd = 0 := by
        have h := congrArg (fun x : B.Alg ↦ x - (1 - B.fwd)) heq
        simpa [sub_sub_cancel] using h
      exact (sub_eq_zero.mp hsub).symm
    have hcomm : Commute B.bwd B.fwd := by rw [hbf_eq]
    exact B.commute_all_iff_fwd_eq_zero.mpr (B.commute_bwd_fwd_iff_fwd_eq_zero.mp hcomm)
  · intro hcomm z
    have h1 := B.fwdPropagator_eq_one_iff.mpr hcomm z
    have h2 : B.bwdPropagator z = 1 := by rw [bwdPropagator, h1, map_one]
    rw [causalPropagator, h1, h2, sub_self]

/-- Whenever `B.fwd ^ d = 0`, `B.fwdPropagator z` equals the finite sum
`∑ k ∈ Finset.range d, z ^ k • B.fwd ^ k`. -/
theorem fwdPropagator_eq_sum_of_pow_eq_zero {d : ℕ} (hd : B.fwd ^ d = 0) (z : ℂ) :
    B.fwdPropagator z = ∑ k ∈ Finset.range d, z ^ k • B.fwd ^ k := by
  have hnil : (z • B.fwd) ^ d = 0 := by rw [smul_pow, hd, smul_zero]
  have hgeom : (∑ k ∈ Finset.range d, (z • B.fwd) ^ k) * (1 - z • B.fwd) = 1 := by
    have h := geom_sum_mul_neg (z • B.fwd) d
    rwa [hnil, sub_zero] at h
  calc
    B.fwdPropagator z
      = ((∑ k ∈ Finset.range d, (z • B.fwd) ^ k) * (1 - z • B.fwd)) * B.fwdPropagator z := by
        rw [hgeom, one_mul]
    _ = (∑ k ∈ Finset.range d, (z • B.fwd) ^ k) * ((1 - z • B.fwd) * B.fwdPropagator z) := by
        rw [mul_assoc]
    _ = ∑ k ∈ Finset.range d, z ^ k • B.fwd ^ k := by
        rw [B.one_sub_mul_fwdPropagator z, mul_one]
        simp only [smul_pow]

/-- Finite Neumann series for `B.fwdPropagator z`. -/
theorem fwdPropagator_eq_sum (z : ℂ) :
    B.fwdPropagator z = ∑ k ∈ Finset.range B.causalDepth, z ^ k • B.fwd ^ k :=
  B.fwdPropagator_eq_sum_of_pow_eq_zero B.fwd_pow_causalDepth z

/-- Finite Neumann series for `B.bwdPropagator z`. -/
theorem bwdPropagator_eq_sum (z : ℂ) :
    B.bwdPropagator z = ∑ k ∈ Finset.range B.causalDepth, z ^ k • B.bwd ^ k := by
  rw [bwdPropagator, B.fwdPropagator_eq_sum z, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_pow, B.flipAut_fwd, star_fwd]

end BoundedSystem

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
