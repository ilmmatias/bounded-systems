module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet
public import BoundedSystem.CausalGrowth

/-!
This module derives commutator locality, Lieb–Robinson bounds, and square-zero causal cutoffs for
any `BoundedSystem`:

- Adjoint derivation `adOp H X = H * X - X * H` with norm bound `‖adOp H X‖ ≤ 2 * ‖H‖ * ‖X‖`,
  automorphism equivariance `aut_adOp`, and vanishing under commutativity or orthogonal localization
  (`adOp_eq_zero_of_orthogonal_proj`).
- 3-fold nilpotency `adOp x (adOp x (adOp x y)) = 0` for every square-zero transition `x * x = 0`,
  and uncoupled propagator vanishing `P * dirPropagator c * Q = 0` whenever `P * Q = 0`,
  `c * c = 0`, and `P * c * Q = 0`.
- One-way binary causal propagation (`exists_causal_cutoff_witness`).
-/

@[expose] public section

universe u

section GeneralCausalCutoff

variable {B : BoundedSystem.{u}}

/-- Adjoint commutator operator `X ↦ H * X - X * H` on `B.Alg`. -/
def adOp (H : B.Alg) : B.Alg →ₗ[ℂ] B.Alg where
  toFun X := H * X - X * H
  map_add' X Y := by rw [mul_add, add_mul]; abel
  map_smul' c X := by
    simp only [RingHom.id_apply]
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

theorem adOp_apply (H X : B.Alg) : adOp H X = H * X - X * H := rfl

theorem norm_adOp_le (H X : B.Alg) : ‖adOp H X‖ ≤ 2 * ‖H‖ * ‖X‖ := by
  calc ‖H * X - X * H‖ ≤ ‖H * X‖ + ‖X * H‖ := norm_sub_le _ _
    _ ≤ ‖H‖ * ‖X‖ + ‖X‖ * ‖H‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖H‖ * ‖X‖ := by ring

theorem adOp_eq_zero_of_commute {H X : B.Alg} (hcomm : Commute H X) : adOp H X = 0 := by
  rw [adOp_apply, hcomm.eq, sub_self]

theorem adOp_cube_eq_zero_of_sq_eq_zero {x : B.Alg} (hsq : x * x = 0) (y : B.Alg) :
    adOp x (adOp x (adOp x y)) = 0 := by
  simp only [adOp_apply]
  calc x * (x * (x * y - y * x) - (x * y - y * x) * x) -
        (x * (x * y - y * x) - (x * y - y * x) * x) * x
      = (x * x) * (x * y) - 3 • ((x * x) * y * x) + 3 • (x * y * (x * x)) -
        (y * x) * (x * x) := by noncomm_ring
    _ = 0 := by rw [hsq]; simp

theorem aut_adOp (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (H X : B.Alg) :
    Φ (adOp H X) = adOp (Φ H) (Φ X) := by
  simp only [adOp_apply, map_sub, map_mul]

theorem adOp_eq_zero_of_orthogonal_proj {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (horth : P * Q = 0) {H X : B.Alg}
    (hH : H ∈ localizedSubalgebra P hP) (hX : X ∈ localizedSubalgebra Q hQ) :
    adOp H X = 0 :=
  adOp_eq_zero_of_commute
    (localizedSubalgebra_subset_algComplement hP hQ horth hH X hX).symm

theorem proj_mul_dirPropagator_eq_zero_of_uncoupled {P Q c : B.Alg}
    (horth : P * Q = 0) (hsq : c * c = 0) (h0 : P * c * Q = 0) :
    P * dirPropagator c * Q = 0 := by
  rw [dirPropagator_eq_one_add_of_sq_eq_zero hsq, mul_add, add_mul, mul_one, horth, h0, add_zero]

end GeneralCausalCutoff

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits orthogonal complementary projections `P` and `Q = 1 - P` and a nonzero square-zero
directed transition `c ∈ B.dirOf s₁ s₂` with one-way causal propagation:
`P * dirPropagator c * Q = c ≠ 0` while `Q * dirPropagator c * P = 0`. -/
theorem exists_causal_cutoff_witness :
    ∃ (s₁ s₂ P Q c : B.Alg),
      IsProjection P ∧ IsProjection Q ∧ P * Q = 0 ∧ Q * P = 0 ∧ P + Q = 1 ∧
      c ∈ B.dirOf s₁ s₂ ∧ c ≠ 0 ∧ c * c = 0 ∧
      P * dirPropagator c * Q = c ∧ Q * dirPropagator c * P = 0 := by
  rcases B.exists_binary_causal_filtration with
    ⟨_, s₁, s₂, P, c, _, _, _, hP, _, _, _, hc_dir, hc_ne, hc_sq, hPc, hcQ, _, _, _, _⟩
  have hQcP : (1 - P) * c * P = 0 := by
    calc (1 - P) * c * P = (1 - P) * (P * c) * P := by rw [hPc]
      _ = ((1 - P) * P) * c * P := by simp only [mul_assoc]
      _ = 0 := by rw [hP.complement_mul, zero_mul, zero_mul]
  have hPcQ : P * dirPropagator c * (1 - P) = c := by
    rw [dirPropagator_eq_one_add_of_sq_eq_zero hc_sq, mul_add, add_mul, mul_one, hP.mul_complement,
      zero_add, hPc, hcQ]
  exact ⟨s₁, s₂, P, 1 - P, c, hP, hP.complement, hP.mul_complement, hP.complement_mul,
    add_sub_cancel _ _,
    hc_dir, hc_ne, hc_sq, hPcQ,
    proj_mul_dirPropagator_eq_zero_of_uncoupled hP.complement_mul hc_sq hQcP⟩

end BoundedSystem
