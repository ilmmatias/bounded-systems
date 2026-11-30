module

public import BoundedSystem.LocalNet

/-!
This module develops commutator derivations `adOp H` and iterated norm bounds on a normed algebra
and on `B.Alg`:

- `adOp H X = H * X - X * H` with `‖adOp H X‖ ≤ 2 * ‖H‖ * ‖X‖` and
  `‖(adOp H ^ k) X‖ ≤ (2 * ‖H‖) ^ k * ‖X‖`.
- Vanishing of `(adOp H ^ (k + 1)) X` whenever `Commute H X`, and in particular whenever
  `H ∈ B.pastLayerNet.region I` and `X ∈ B.pastLayerNet.region J` for `Disjoint I J`.
- Nilpotency of `adOp x` when `x ^ d = 0`: `(adOp x ^ (2 * d - 1)) y = 0`, specialized to
  `(adOp B.fwd ^ (2 * B.causalDepth - 1)) X = 0`.
- Covariance of `adOp` under `B.flipAut` and `B.signAut` on `B.symGen` and `B.fluxGen`.
-/

@[expose] public section

universe u

section AdjointDerivationBounds

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def adOp (H : A) : A →ₗ[ℂ] A where
  toFun X := H * X - X * H
  map_add' X Y := by
    rw [mul_add, add_mul]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

@[simp]
theorem adOp_apply (H X : A) : adOp H X = H * X - X * H :=
  rfl

theorem norm_adOp_le (H X : A) : ‖adOp H X‖ ≤ 2 * ‖H‖ * ‖X‖ := by
  calc
    ‖H * X - X * H‖ ≤ ‖H * X‖ + ‖X * H‖ := norm_sub_le _ _
    _ ≤ ‖H‖ * ‖X‖ + ‖X‖ * ‖H‖ := add_le_add (norm_mul_le H X) (norm_mul_le X H)
    _ = 2 * ‖H‖ * ‖X‖ := by ring

theorem norm_adOp_pow_le (H X : A) (k : ℕ) :
    ‖(adOp H ^ k) X‖ ≤ (2 * ‖H‖) ^ k * ‖X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc
      ‖adOp H ((adOp H ^ k) X)‖ ≤ 2 * ‖H‖ * ‖(adOp H ^ k) X‖ := norm_adOp_le H _
      _ ≤ 2 * ‖H‖ * ((2 * ‖H‖) ^ k * ‖X‖) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * ‖H‖) ^ (k + 1) * ‖X‖ := by rw [pow_succ']; ring

theorem adOp_pow_eq_zero_of_commute {H X : A} (hcomm : Commute H X) (k : ℕ) :
    (adOp H ^ (k + 1)) X = 0 := by
  induction k with
  | zero =>
    rw [pow_one, adOp_apply, hcomm.eq, sub_self]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_zero]

private theorem adOp_pow_mem_span (x y : A) (k : ℕ) :
    (adOp x ^ k) y ∈ Submodule.span ℂ { z : A | ∃ i j : ℕ, i + j = k ∧ z = x ^ i * y * x ^ j } := by
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact Submodule.subset_span ⟨0, 0, rfl, by simp⟩
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine Submodule.span_induction (p := fun w _ ↦
      adOp x w ∈ Submodule.span ℂ { z : A | ∃ i j : ℕ, i + j = k + 1 ∧ z = x ^ i * y * x ^ j })
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) ih
    rintro z ⟨i, j, hij, rfl⟩
    rw [adOp_apply]
    refine Submodule.sub_mem _ ?_ ?_
    · refine Submodule.subset_span ⟨i + 1, j, by omega, ?_⟩
      rw [pow_succ']; simp only [mul_assoc]
    · refine Submodule.subset_span ⟨i, j + 1, by omega, ?_⟩
      rw [pow_succ, mul_assoc]

theorem adOp_pow_eq_zero_of_pow_eq_zero {x : A} {d : ℕ} (hd : x ^ d = 0) (y : A) :
    (adOp x ^ (2 * d - 1)) y = 0 := by
  have hmem := adOp_pow_mem_span x y (2 * d - 1)
  have hbot : Submodule.span ℂ
      { z : A | ∃ i j : ℕ, i + j = 2 * d - 1 ∧ z = x ^ i * y * x ^ j } = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro z ⟨i, j, hij, rfl⟩
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp only [pow_zero] at hd
      have h0 : y = 0 := by rw [← one_mul y, hd, zero_mul]
      simp [h0]
    · by_cases hi : d ≤ i
      · have hxi : x ^ i = 0 := by
          rw [← Nat.add_sub_of_le hi, pow_add, hd, zero_mul]
        rw [hxi, zero_mul, zero_mul]
      · have hj : d ≤ j := by omega
        have hxj : x ^ j = 0 := by
          rw [← Nat.add_sub_of_le hj, pow_add, hd, zero_mul]
        rw [hxj, mul_zero]
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

end AdjointDerivationBounds

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem flipAut_adOp (H X : B.Alg) :
    B.flipAut (adOp H X) = adOp (B.flipAut H) (B.flipAut X) := by
  simp only [adOp_apply, map_sub, map_mul]

theorem signAut_adOp (H X : B.Alg) :
    B.signAut (adOp H X) = adOp (B.signAut H) (B.signAut X) := by
  simp only [adOp_apply, map_sub, map_mul]

theorem flipAut_adOp_symGen (X : B.Alg) :
    B.flipAut (adOp B.symGen X) = adOp B.symGen (B.flipAut X) := by
  rw [B.flipAut_adOp, B.flipAut_symGen]

theorem flipAut_adOp_fluxGen (X : B.Alg) :
    B.flipAut (adOp B.fluxGen X) = -(adOp B.fluxGen (B.flipAut X)) := by
  rw [B.flipAut_adOp, B.flipAut_fluxGen, adOp_apply, adOp_apply, neg_mul, mul_neg]
  abel

theorem signAut_adOp_symGen (X : B.Alg) :
    B.signAut (adOp B.symGen X) = -(adOp B.symGen (B.signAut X)) := by
  rw [B.signAut_adOp, B.signAut_symGen, adOp_apply, adOp_apply, neg_mul, mul_neg]
  abel

theorem signAut_adOp_fluxGen (X : B.Alg) :
    B.signAut (adOp B.fluxGen X) = -(adOp B.fluxGen (B.signAut X)) := by
  rw [B.signAut_adOp, B.signAut_fluxGen, adOp_apply, adOp_apply, neg_mul, mul_neg]
  abel

/-- Any observable `H` and `X` localized on disjoint causal-layer sets in `B.pastLayerNet`
have vanishing `adOp H X` and vanishing higher commutators `(adOp H ^ (k + 1)) X`. -/
theorem adOp_pow_eq_zero_of_disjoint_pastLayerNet {I J : Finset ℕ} (hdisj : Disjoint I J)
    {H X : B.Alg} (hH : H ∈ B.pastLayerNet.region I) (hX : X ∈ B.pastLayerNet.region J)
    (k : ℕ) : (adOp H ^ (k + 1)) X = 0 :=
  adOp_pow_eq_zero_of_commute (B.pastLayerNet_isEinsteinLocal hdisj hH X hX).symm k

/-- Nilpotency of the forward commutator derivation `adOp B.fwd`: `(adOp B.fwd)^(2d - 1) = 0`. -/
theorem adOp_fwd_pow_causalDepth (X : B.Alg) :
    (adOp B.fwd ^ (2 * B.causalDepth - 1)) X = 0 :=
  adOp_pow_eq_zero_of_pow_eq_zero B.fwd_pow_causalDepth X

/-- Nilpotency of the backward commutator derivation `adOp B.bwd`: `(adOp B.bwd)^(2d - 1) = 0`. -/
theorem adOp_bwd_pow_causalDepth (X : B.Alg) :
    (adOp B.bwd ^ (2 * B.causalDepth - 1)) X = 0 :=
  adOp_pow_eq_zero_of_pow_eq_zero B.bwd_pow_causalDepth X

end BoundedSystem
