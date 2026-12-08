module

public import BoundedSystem.States

/-!
This module develops the causal time operator `causalTimeOp Φ P = P - Φ P` for an orthogonal
projection `P` and proves that no self-adjoint element generates `B.Alg`:

- `causalTimeOp flipAut P` is a self-adjoint involution (`isSelfAdjoint_causalTimeOp`,
  `causalTimeOp_mul_self`) that flips sign under any swap automorphism `Φ P = 1 - P` and has zero
  expectation in any `Φ`-invariant state (`posMap_causalTimeOp_eq_zero`).
- `elemental_ne_top_of_isSelfAdjoint` shows no self-adjoint element generates `B.Alg`.
- `exists_causal_filtration` constructs a faithful state `ω` and a nontrivial causal time operator
  whose generated subalgebra is proper in `B.Alg`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralFiltration

variable {B : BoundedSystem.{u}}

/-- Causal time operator `P - (1 - P)` associated to a projection `P`. -/
def causalTimeOp (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P : B.Alg) : B.Alg :=
  P - Φ P

/-- `causalTimeOp flipAut P` is self-adjoint for every orthogonal projection `P`. -/
theorem isSelfAdjoint_causalTimeOp (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P : B.Alg} (hP : IsProjection P) :
    IsSelfAdjoint (causalTimeOp Φ P) := by
  change star (P - Φ P) = P - Φ P
  rw [star_sub, ← map_star, hP.2.star_eq]

/-- `causalTimeOp Φ P` is a unitary involution whenever `P + Φ P = 1`. -/
theorem causalTimeOp_mul_self {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {P : B.Alg} (hP : IsProjection P)
    (hsum : P + Φ P = 1) :
    star (causalTimeOp Φ P) * causalTimeOp Φ P = 1 := by
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hΦPsq : Φ P * Φ P = Φ P := by rw [← map_mul, hPsq]
  have hPΦP : P * Φ P = 0 := by
    have h := congrArg (P * ·) hsum
    rw [mul_add, mul_one, hPsq] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hΦPP : Φ P * P = 0 := by
    have h := congrArg (· * P) hsum
    rw [add_mul, one_mul, hPsq] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  rw [(isSelfAdjoint_causalTimeOp Φ hP).star_eq]
  unfold causalTimeOp
  rw [sub_mul, mul_sub, mul_sub, hPsq, hPΦP, hΦPP, hΦPsq, sub_zero, zero_sub, sub_neg_eq_add, hsum]

/-- Any involutive `*-automorphism` `Φ` negates `causalTimeOp Φ P`. -/
theorem aut_causalTimeOp_of_invol {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ)
    (P : B.Alg) : Φ (causalTimeOp Φ P) = -causalTimeOp Φ P := by
  have hΦ2 : Φ (Φ P) = P := by have h := Φ.symm_apply_apply P; rwa [hinv] at h
  unfold causalTimeOp
  rw [map_sub, hΦ2]
  abel

/-- Any `Φ`-invariant state vanishes on `causalTimeOp Φ P` when `Φ` is involutive. -/
theorem posMap_causalTimeOp_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : pullbackPosMap Φ.toStarAlgHom ω = ω) (hΦ2 : Φ.symm = Φ) (P : B.Alg) :
    ω (causalTimeOp Φ P) = 0 :=
  posMap_eq_zero_of_aut_odd hinv (aut_causalTimeOp_of_invol hΦ2 P)

end GeneralFiltration

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- No self-adjoint element `x` generates `B.Alg`. -/
theorem elemental_ne_top_of_isSelfAdjoint {x : B.Alg} (hx : star x = x) :
    StarAlgebra.elemental ℂ x ≠ ⊤ := by
  intro htop
  rcases B.exists_symmetric_splitting_witness with
    ⟨_, _, e, _, _, _, _, _, _, _, _, _, _, _, _, hP, hQ, hsum, _, _, _, hne, _⟩
  have hPsq_e : (e * star e) * (e * star e) = e * star e := by simpa only [hP.2.star_eq] using hP.1
  have hQsq_e : (star e * e) * (star e * e) = star e * e := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq_e : star e * e = 1 - e * star e := eq_sub_of_add_eq' hsum
  have hQP_e : (star e * e) * (e * star e) = 0 := by rw [hQeq_e, sub_mul, one_mul, hPsq_e, sub_self]
  have he_pi : (e * star e) * e = e := by
    have h0 : ((1 - e * star e) * e) * star ((1 - e * star e) * e) = 0 := by
      rw [star_mul, star_sub, star_one, hP.2.star_eq]
      calc (1 - e * star e) * e * (star e * (1 - e * star e))
          = (1 - e * star e) * (e * star e) * (1 - e * star e) := by simp only [mul_assoc]
        _ = 0 := by rw [← hQeq_e, hQP_e, zero_mul]
    have hn : ‖star ((1 - e * star e) * e)‖ * ‖star ((1 - e * star e) * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, star_star, h0, norm_zero]
    rw [norm_star] at hn
    have h1 : (1 - e * star e) * e = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have he_Q : e * (star e * e) = e := by
    have h0 : star (e * (1 - star e * e)) * (e * (1 - star e * e)) = 0 := by
      rw [star_mul, star_sub, star_one, hQ.2.star_eq]
      calc (1 - star e * e) * star e * (e * (1 - star e * e))
          = (1 - star e * e) * (star e * e) * (1 - star e * e) := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hQsq_e, sub_self, zero_mul]
    have hn : ‖e * (1 - star e * e)‖ * ‖e * (1 - star e * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    have h1 : e * (1 - star e * e) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have he_sq : e * e = 0 := by
    calc e * e = (e * (star e * e)) * ((e * star e) * e) := by rw [he_Q, he_pi]
      _ = e * ((star e * e) * (e * star e)) * e := by simp only [mul_assoc]
      _ = 0 := by rw [hQP_e, mul_zero, zero_mul]
  set P := e * star e
  have hcomm : ∀ a b : B.Alg, a * b = b * a := by
    let S : StarSubalgebra ℂ B.Alg :=
      { carrier := { a : B.Alg | ∀ b : B.Alg, a * b = b * a }
        mul_mem' := fun {a c} ha hc b ↦ by rw [mul_assoc, hc b, ← mul_assoc, ha b, mul_assoc]
        one_mem' := fun b ↦ by rw [one_mul, mul_one]
        add_mem' := fun {a c} ha hc b ↦ by rw [add_mul, mul_add, ha b, hc b]
        zero_mem' := fun b ↦ by rw [zero_mul, mul_zero]
        algebraMap_mem' := fun c b ↦ Algebra.commutes c b
        star_mem' := fun {a} ha b ↦ by
          have h := congrArg star (ha (star b))
          simpa only [star_mul, star_star] using h.symm }
    have hcomm_x : ∀ y ∈ StarAlgebra.elemental ℂ x, x * y = y * x := by
      let C : StarSubalgebra ℂ B.Alg :=
        { carrier := { y : B.Alg | x * y = y * x }
          mul_mem' := fun {a c} ha hc ↦ by
            change x * (a * c) = (a * c) * x
            rw [← mul_assoc, ha, mul_assoc, hc, ← mul_assoc]
          one_mem' := by change x * 1 = 1 * x; rw [mul_one, one_mul]
          add_mem' := fun {a c} ha hc ↦ by
            change x * (a + c) = (a + c) * x
            rw [mul_add, add_mul, ha, hc]
          zero_mem' := by change x * 0 = 0 * x; rw [mul_zero, zero_mul]
          algebraMap_mem' := fun c ↦ (Algebra.commutes c x).symm
          star_mem' := fun {a} ha ↦ by
            change x * star a = star a * x
            have h := congrArg star ha
            simpa only [star_mul, hx] using h.symm }
      have hC_closed : IsClosed (C : Set B.Alg) :=
        isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
      have hxC : x ∈ C := rfl
      have hle : StarAlgebra.elemental ℂ x ≤ C :=
        StarSubalgebra.topologicalClosure_minimal
          (StarAlgebra.adjoin_le (by rintro y rfl; exact hxC)) hC_closed
      exact fun y hy ↦ hle hy
    have hS_closed : IsClosed (S : Set B.Alg) := by
      have hEq : (S : Set B.Alg) = ⋂ b : B.Alg, { a : B.Alg | a * b = b * a } := by
        ext a; simp [S]
      rw [hEq]
      exact isClosed_iInter fun b ↦
        isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    have hxS : x ∈ S := fun b ↦ hcomm_x b (by rw [htop]; trivial)
    have hle : StarAlgebra.elemental ℂ x ≤ S :=
      StarSubalgebra.topologicalClosure_minimal
        (StarAlgebra.adjoin_le (by rintro y rfl; exact hxS)) hS_closed
    exact fun a b ↦ hle (by rw [htop]; trivial) b
  have h1 : P * e = e * P := hcomm P e
  have h2 : e * P = 0 := by rw [← mul_assoc, he_sq, zero_mul]
  exact hne (by rw [← he_pi, h1, h2])

/-- Every `BoundedSystem` admits a faithful state `ω` and a nontrivial causal time operator
`causalTimeOp flipAut P` with `ω (causalTimeOp flipAut P) = 0` whose generated `*-subalgebra` is
proper in `B.Alg`. -/
theorem exists_causal_filtration :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (flipAut : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      IsSelfAdjoint (causalTimeOp flipAut P) ∧
      star (causalTimeOp flipAut P) * causalTimeOp flipAut P = 1 ∧
      ω (causalTimeOp flipAut P) = 0 ∧
      StarAlgebra.elemental ℂ (causalTimeOp flipAut P) ≠ ⊤ := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, _, e, flipAut, _, hω1, hfaith, _, hflip_symm, _, _, _, _, hω_flip, _,
      hP, _, hsum, hflipP, _, _, _, _, _, _, _, hωP_ne, _⟩
  set P := e * star e
  have hswap : flipAut P = 1 - P := hflipP.trans (eq_sub_of_add_eq' hsum)
  have hP0 : P ≠ 0 := fun h0 ↦ hωP_ne (by rw [h0, map_zero])
  have hP1 : P ≠ 1 := by
    intro h1
    rw [h1, sub_self] at hswap
    have h0 := congrArg ω hswap
    rw [map_one, hω1, map_zero] at h0
    exact one_ne_zero h0
  exact ⟨ω, flipAut, P, hω1, hfaith, hP, hP0, hP1,
    isSelfAdjoint_causalTimeOp flipAut hP, causalTimeOp_mul_self hP (by rw [hflipP]; exact hsum),
    posMap_causalTimeOp_eq_zero hω_flip hflip_symm P,
    B.elemental_ne_top_of_isSelfAdjoint (isSelfAdjoint_causalTimeOp flipAut hP).star_eq⟩

end BoundedSystem
