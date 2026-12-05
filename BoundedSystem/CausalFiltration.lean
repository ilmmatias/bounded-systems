module

public import BoundedSystem.States

/-!
This module derives binary causal filtrations and properness of single-element C⋆-subalgebras
for any `BoundedSystem`:

- Causal time operator `causalTimeOp P Q = Q - P` for complementary projections `P, Q : B.Alg`,
  which is a self-adjoint involution (`causalTimeOp P Q * causalTimeOp P Q = 1`) odd under any
  automorphism swapping `P` and `Q`, hence of mean zero in every invariant state.
- Any element fixed by an automorphism that flips a nonzero element, or any self-adjoint element in
  a noncommutative C⋆-algebra, generates a proper C⋆-subalgebra (`elemental_ne_top_of_aut_fixed`,
  `elemental_ne_top_of_isSelfAdjoint`).
- A symmetric binary splitting yields a normalized faithful state `ω`, complementary projections
  `P, Q` with `P ∈ stateCentralizer ω`, a nonzero square-zero directed transition
  `e ∈ B.dirOf s₁ s₂` from `Q` to `P`, and a self-adjoint causal time operator `causalTimeOp P Q`
  of zero mean generating a proper C⋆-subalgebra (`exists_binary_causal_filtration`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralCausalFiltrationCStar

variable {B : BoundedSystem.{u}}

/-- Causal time operator `Q - P` associated with complementary projections `P, Q : B.Alg`. -/
def causalTimeOp (P Q : B.Alg) : B.Alg :=
  Q - P

theorem isSelfAdjoint_causalTimeOp {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q) :
    IsSelfAdjoint (causalTimeOp P Q) := by
  change star (Q - P) = Q - P
  rw [star_sub, hQ.2.star_eq, hP.2.star_eq]

theorem causalTimeOp_mul_self {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hsum : P + Q = 1) (horth : P * Q = 0) :
    causalTimeOp P Q * causalTimeOp P Q = 1 := by
  have hQP : Q * P = 0 := by
    have h := congrArg star horth
    simpa [star_mul, hP.2.star_eq, hQ.2.star_eq] using h
  unfold causalTimeOp
  calc (Q - P) * (Q - P)
      = Q * Q - Q * P - P * Q + P * P := by noncomm_ring
    _ = Q - 0 - 0 + P := by rw [hQ.1, hQP, horth, hP.1]
    _ = 1 := by rw [sub_zero, sub_zero, add_comm, hsum]

theorem aut_causalTimeOp_of_swap {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {P Q : B.Alg}
    (hPQ : Φ P = Q) (hQP : Φ Q = P) :
    Φ (causalTimeOp P Q) = -causalTimeOp P Q := by
  unfold causalTimeOp
  rw [map_sub, hQP, hPQ]; abel

theorem posMap_causalTimeOp_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    {P Q : B.Alg} (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (hPQ : Φ P = Q) (hQP : Φ Q = P) :
    ω (causalTimeOp P Q) = 0 :=
  posMap_eq_zero_of_aut_odd hinv (aut_causalTimeOp_of_swap hPQ hQP)

/-- Any element fixed by an automorphism that flips a nonzero element generates a proper
C⋆-subalgebra. -/
theorem elemental_ne_top_of_aut_fixed (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {x y : B.Alg}
    (hx : Φ x = x) (hy : y ≠ 0) (hodd : Φ y = -y) :
    StarAlgebra.elemental ℂ x ≠ ⊤ := by
  intro htop
  let S : StarSubalgebra ℂ B.Alg :=
    { carrier := { u : B.Alg | Φ u = u }
      mul_mem' := fun {a b} ha hb ↦ by change Φ (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one Φ
      add_mem' := fun {a b} ha hb ↦ by change Φ (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero Φ
      algebraMap_mem' := fun c ↦ by
        change Φ (algebraMap ℂ B.Alg c) = algebraMap ℂ B.Alg c
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      star_mem' := fun {a} ha ↦ by change Φ (star a) = star a; rw [map_star, ha] }
  have hS_closed : IsClosed (S : Set B.Alg) :=
    isClosed_eq (StarAlgEquiv.isometry Φ).continuous continuous_id
  have hadj : StarAlgebra.adjoin ℂ ({x} : Set B.Alg) ≤ S := by
    rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hx
  have hle : StarAlgebra.elemental ℂ x ≤ S :=
    StarSubalgebra.topologicalClosure_minimal hadj hS_closed
  have hfix : Φ y = y := hle (by rw [htop]; trivial)
  have h2 : (2 : ℂ) • y = 0 := by
    rw [two_smul]
    calc
      y + y = Φ y + y := by rw [hfix]
      _ = -y + y := by rw [hodd]
      _ = 0 := neg_add_cancel y
  exact hy ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- In any noncommutative C⋆-algebra, a self-adjoint element generates a proper C⋆-subalgebra
because `StarAlgebra.elemental ℂ x` is commutative. -/
theorem elemental_ne_top_of_isSelfAdjoint {x a b : B.Alg} (hx : IsSelfAdjoint x)
    (hnc : ¬ Commute a b) : StarAlgebra.elemental ℂ x ≠ ⊤ := by
  intro htop
  let S₁ : StarSubalgebra ℂ B.Alg :=
    { carrier := { u : B.Alg | Commute u x }
      mul_mem' := fun {u v} hu hv ↦ hu.mul_left hv
      one_mem' := Commute.one_left x
      add_mem' := fun {u v} hu hv ↦ hu.add_left hv
      zero_mem' := Commute.zero_left x
      algebraMap_mem' := fun c ↦ by
        change algebraMap ℂ B.Alg c * x = x * algebraMap ℂ B.Alg c
        rw [Algebra.commutes]
      star_mem' := fun {u} hu ↦ by
        change star u * x = x * star u
        have h := congrArg star hu.eq
        rw [star_mul, star_mul, hx.star_eq] at h
        exact h.symm }
  have hS₁_closed : IsClosed (S₁ : Set B.Alg) :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hle₁ : StarAlgebra.elemental ℂ x ≤ S₁ :=
    StarSubalgebra.topologicalClosure_minimal
      (by rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]; exact Commute.refl x) hS₁_closed
  let S₂ : StarSubalgebra ℂ B.Alg :=
    { carrier := { v : B.Alg | ∀ u ∈ StarAlgebra.elemental ℂ x, Commute v u }
      mul_mem' := fun {v w} hv hw u hu ↦ (hv u hu).mul_left (hw u hu)
      one_mem' := fun u _ ↦ Commute.one_left u
      add_mem' := fun {v w} hv hw u hu ↦ (hv u hu).add_left (hw u hu)
      zero_mem' := fun u _ ↦ Commute.zero_left u
      algebraMap_mem' := fun c u _ ↦ by
        change algebraMap ℂ B.Alg c * u = u * algebraMap ℂ B.Alg c
        rw [Algebra.commutes]
      star_mem' := fun {v} hv u hu ↦ by
        change star v * u = u * star v
        have h := congrArg star (hv (star u) (star_mem hu)).eq
        rw [star_mul, star_mul, star_star] at h
        exact h.symm }
  have hS₂_closed : IsClosed (S₂ : Set B.Alg) := by
    have hcar : (S₂ : Set B.Alg) = ⋂ u ∈ (StarAlgebra.elemental ℂ x : Set B.Alg),
        { v : B.Alg | v * u = u * v } := by
      ext v
      simp [S₂, Commute, SemiconjBy]
    rw [hcar]
    exact isClosed_biInter fun u _ ↦
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hle₂ : StarAlgebra.elemental ℂ x ≤ S₂ :=
    StarSubalgebra.topologicalClosure_minimal
      (by
        rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]
        intro u hu
        exact (hle₁ hu).symm)
      hS₂_closed
  exact hnc (hle₂ (by rw [htop]; trivial) b (by rw [htop]; trivial))

end GeneralCausalFiltrationCStar

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every self-adjoint element in `B.Alg` generates a proper C⋆-subalgebra. -/
theorem elemental_ne_top_of_isSelfAdjoint {x : B.Alg} (hx : star x = x) :
    StarAlgebra.elemental ℂ x ≠ ⊤ := by
  rcases B.exists_not_commute with ⟨a, b, hnc⟩
  exact _root_.elemental_ne_top_of_isSelfAdjoint hx hnc

/-- `B` admits a faithful normalized state `ω`, complementary projections `P, Q` with
`P ∈ stateCentralizer ω`, a flip automorphism swapping `P` and `Q`, a nonzero square-zero directed
transition `e ∈ B.dirOf s₁ s₂` with `P * e = e` and `e * Q = e`, and a self-adjoint causal time
operator `causalTimeOp P Q` of zero mean generating a proper C⋆-subalgebra. -/
theorem exists_binary_causal_filtration :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ P Q e : B.Alg) (flipAut : B.Alg ≃⋆ₐ[ℂ] B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ IsProjection P ∧ IsProjection Q ∧
      P + Q = 1 ∧ P * Q = 0 ∧ P ∈ stateCentralizer ω ∧
      flipAut P = Q ∧ flipAut Q = P ∧ (∀ x : B.Alg, ω (flipAut x) = ω x) ∧
      e ∈ B.dirOf s₁ s₂ ∧ e ≠ 0 ∧ e * e = 0 ∧ P * e = e ∧ e * Q = e ∧
      IsSelfAdjoint (causalTimeOp P Q) ∧
      causalTimeOp P Q * causalTimeOp P Q = 1 ∧
      ω (causalTimeOp P Q) = 0 ∧
      StarAlgebra.elemental ℂ (causalTimeOp P Q) ≠ ⊤ := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, flipAut, _, hω1, hfaith, _, _, _, _, _, hω_flip, _, _,
      h1, h2, _, h21, hsum, hflip, _, _, hdir, hP1_cent, _, _, _, _, _⟩
  let P : B.Alg := s₁ * star s₁
  let Q : B.Alg := s₂ * star s₂
  let e : B.Alg := s₁ * star s₂
  have hP : IsProjection P :=
    ⟨by calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hcompl : 1 - P = Q := by
    change 1 - s₁ * star s₁ = s₂ * star s₂; rw [← hsum]; abel
  have hQ : IsProjection Q := by rw [← hcompl]; exact hP.complement
  have hPQ : P * Q = 0 := by rw [← hcompl]; exact hP.mul_complement
  have hswapP : flipAut P = Q := by
    change flipAut (s₁ * star s₁) = s₂ * star s₂; rw [map_mul, map_star, hflip]
  have hswapQ : flipAut Q = P := by
    rw [← hcompl, map_sub, map_one, hswapP, ← hcompl]; abel
  have he_ne : e ≠ 0 := by
    intro h0
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) h0
    simp only [e, mul_zero, zero_mul] at h
    have heq : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    rw [heq] at h; exact one_ne_zero h
  have he_sq : e * e = 0 := by
    calc (s₁ * star s₂) * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hPe : P * e = e := by
    calc (s₁ * star s₁) * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by
          simp only [mul_assoc]
      _ = s₁ * star s₂ := by rw [h1, mul_one]
  have heQ : e * Q = e := by
    calc (s₁ * star s₂) * (s₂ * star s₂) = s₁ * (star s₂ * s₂) * star s₂ := by
          simp only [mul_assoc]
      _ = s₁ * star s₂ := by rw [h2, mul_one]
  have hTsa := isSelfAdjoint_causalTimeOp hP hQ
  exact ⟨ω, s₁, s₂, P, Q, e, flipAut, hω1, hfaith, hP, hQ, hsum, hPQ, hP1_cent, hswapP, hswapQ,
    hω_flip, hdir, he_ne, he_sq, hPe, heQ, hTsa, causalTimeOp_mul_self hP hQ hsum hPQ,
    posMap_causalTimeOp_eq_zero hω_flip hswapP hswapQ,
    B.elemental_ne_top_of_isSelfAdjoint hTsa.star_eq⟩

end BoundedSystem
