module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet
public import BoundedSystem.CausalGrowth

/-!
This module derives commutator locality, 3-fold nilpotency, and square-zero causal cutoffs for
any `BoundedSystem`:

- Adjoint derivation `adOp H X = H * X - X * H`, automorphism equivariance `aut_adOp`, and
  vanishing under commutativity or orthogonal localization (`adOp_eq_zero_of_orthogonal_proj`).
- 3-fold nilpotency `adOp x (adOp x (adOp x y)) = 0` for every square-zero transition `x * x = 0`,
  and uncoupled propagator vanishing `P * dirPropagator c * Q = 0` whenever `P * Q = 0`,
  `c * c = 0`, and `P * c * Q = 0`.
- One-way causal propagation (`exists_causal_cutoff_witness`).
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

/-- `B` admits orthogonal complementary projections `P, Q` and a nonzero square-zero directed
transition `c ∈ B.dirOf s₁ s₂` with `P * dirPropagator c * Q = c` and
`Q * dirPropagator c * P = 0`. -/
theorem exists_causal_cutoff_witness :
    ∃ (s₁ s₂ P Q c : B.Alg),
      IsProjection P ∧ IsProjection Q ∧ P * Q = 0 ∧ Q * P = 0 ∧ P + Q = 1 ∧
      c ∈ B.dirOf s₁ s₂ ∧ c ≠ 0 ∧ c * c = 0 ∧
      P * dirPropagator c * Q = c ∧ Q * dirPropagator c * P = 0 := by
  rcases B.exists_binary_causal_filtration with
    ⟨_, s₁, s₂, P, Q, c, _, _, _, hP, hQ, hsum, hPQ, _, _, _, _,
      hc_dir, hc_ne, hc_sq, hPc, hcQ, _, _, _, _⟩
  have hQP : Q * P = 0 := by
    have h := congrArg star hPQ
    simpa [star_mul, hP.2.star_eq, hQ.2.star_eq] using h
  have hQcP : Q * c * P = 0 := by
    calc Q * c * P = Q * (P * c) * P := by rw [hPc]
      _ = (Q * P) * c * P := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, zero_mul, zero_mul]
  have hPcQ : P * dirPropagator c * Q = c := by
    rw [dirPropagator_eq_one_add_of_sq_eq_zero hc_sq, mul_add, add_mul, mul_one, hPQ,
      zero_add, hPc, hcQ]
  exact ⟨s₁, s₂, P, Q, c, hP, hQ, hPQ, hQP, hsum,
    hc_dir, hc_ne, hc_sq, hPcQ,
    proj_mul_dirPropagator_eq_zero_of_uncoupled hQP hc_sq hQcP⟩

end BoundedSystem
