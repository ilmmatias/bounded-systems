module

public import BoundedSystem.Dynamics

/-!
This module develops commutator derivations `adOp H` and iterated norm bounds on a normed algebra
and on `B.Alg`:

- `adOp H X = H * X - X * H` with `‖adOp H X‖ ≤ 2 * ‖H‖ * ‖X‖` and
  `‖(adOp H ^ k) X‖ ≤ (2 * ‖H‖) ^ k * ‖X‖`.
- Vanishing of `(adOp H ^ (k + 1)) X` whenever `Commute H X`.
- Covariance of `adOp` under `B.flipAut` on `B.symGen` and `B.fluxGen`.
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

end AdjointDerivationBounds

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem flipAut_adOp (H X : B.Alg) :
    B.flipAut (adOp H X) = adOp (B.flipAut H) (B.flipAut X) := by
  simp only [adOp_apply, map_sub, map_mul]

theorem flipAut_adOp_symGen (X : B.Alg) :
    B.flipAut (adOp B.symGen X) = adOp B.symGen (B.flipAut X) := by
  rw [B.flipAut_adOp, B.flipAut_symGen]

theorem flipAut_adOp_fluxGen (X : B.Alg) :
    B.flipAut (adOp B.fluxGen X) = -(adOp B.fluxGen (B.flipAut X)) := by
  rw [B.flipAut_adOp, B.flipAut_fluxGen, adOp_apply, adOp_apply, neg_mul, mul_neg]
  abel

end BoundedSystem
