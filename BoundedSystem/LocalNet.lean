module

public import BoundedSystem.CausalDiamonds

/-!
This module establishes the local operator net properties of `localizedSubalgebra P hP` on a
`BoundedSystem`:

- Every nontrivial projection `P ≠ 0, 1` yields a proper nontrivial localized subalgebra
  `⊥ < localizedSubalgebra P hP < ⊤` (`bot_lt_localizedSubalgebra`, `localizedSubalgebra_lt_top`).
- Complementary localized subalgebras obey Einstein locality
  (`localizedSubalgebra_einstein_local_complement`).
- The join of complementary localized subalgebras is proper in `B.Alg`
  (`localizedSubalgebra_sup_complement_ne_top`).
- `local_net_of_nontrivial_proj` and `exists_nontrivial_local_net` package the local net witness.
-/

@[expose] public section

universe u

section GeneralLocalizedNet

variable {B : BoundedSystem.{u}}

/-- Any nontrivial projection `P ≠ 0, 1` generates a proper nontrivial localized subalgebra
`⊥ < localizedSubalgebra P hP`. -/
theorem bot_lt_localizedSubalgebra {P : B.Alg} (hP : IsProjection P)
    (hZero : P ≠ 0) (hOne : P ≠ 1) :
    (⊥ : StarSubalgebra ℂ B.Alg) < localizedSubalgebra P hP := by
  refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
  have hmem : P ∈ (⊥ : StarSubalgebra ℂ B.Alg) := by
    rw [hbot]; exact self_mem_localizedSubalgebra hP
  rcases Algebra.mem_bot.mp hmem with ⟨c, hc⟩
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  rw [← hc, ← map_mul] at hPsq
  have hcc : c * c = c := by
    have h0 : algebraMap ℂ B.Alg (c * c - c) = 0 := by
      rw [map_sub, hPsq, sub_self]
    by_contra hne
    have h1 : algebraMap ℂ B.Alg ((c * c - c)⁻¹ * (c * c - c)) = 0 := by
      rw [map_mul, h0, mul_zero]
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one] at h1
    exact one_ne_zero h1
  have hfac : c * (c - 1) = 0 := by linear_combination hcc
  rcases mul_eq_zero.mp hfac with rfl | hc1
  · exact hZero (by simpa using hc.symm)
  · exact hOne (by rw [← hc, sub_eq_zero.mp hc1, map_one])

/-- Complementary localized subalgebras satisfy algebraic Einstein locality. -/
theorem localizedSubalgebra_einstein_local_complement {P : B.Alg} (hP : IsProjection P) :
    (localizedSubalgebra (1 - P) hP.complement : Set B.Alg) ⊆
      algComplement (localizedSubalgebra P hP : Set B.Alg) :=
  localizedSubalgebra_complement_subset_algComplement hP

end GeneralLocalizedNet

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every nontrivial projection `P ≠ 0, 1` has a proper localized subalgebra
`localizedSubalgebra P hP < ⊤`. -/
theorem localizedSubalgebra_lt_top {P : B.Alg} (hP : star P * P = P) (hsa : star P = P)
    (hZero : P ≠ 0) (hOne : P ≠ 1) :
    localizedSubalgebra P ⟨hP, hsa⟩ < ⊤ := by
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  have hcomm : ∀ x : B.Alg, P * x = x * P := fun x ↦ by
    have hx : x ∈ localizedSubalgebra P ⟨hP, hsa⟩ := by rw [htop]; trivial
    exact hx.1.symm
  rcases B.isProjection_eq_zero_or_one_of_commute ⟨hP, hsa⟩ (by
    ext x; change P * x - x * P = 0; exact sub_eq_zero.mpr (hcomm x)) with rfl | rfl
  · exact hZero rfl
  · exact hOne rfl

/-- The join of complementary localized subalgebras is proper in `B.Alg` for any nontrivial
projection `P ≠ 0, 1`. -/
theorem localizedSubalgebra_sup_complement_ne_top {P : B.Alg} (hP : star P * P = P)
    (hsa : star P = P) (hZero : P ≠ 0) (hOne : P ≠ 1) :
    localizedSubalgebra P ⟨hP, hsa⟩ ⊔
      localizedSubalgebra (1 - P) (IsProjection.complement ⟨hP, hsa⟩) ≠ ⊤ := by
  intro htop
  have hcomm : ∀ y : B.Alg, y * P = P * y := by
    let C : StarSubalgebra ℂ B.Alg :=
      { carrier := { y : B.Alg | y * P = P * y }
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * P = P * (a * b)
          rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
        one_mem' := by change 1 * P = P * 1; rw [one_mul, mul_one]
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) * P = P * (a + b)
          rw [add_mul, mul_add, ha, hb]
        zero_mem' := by change 0 * P = P * 0; rw [zero_mul, mul_zero]
        algebraMap_mem' := fun c ↦ Algebra.commutes c P
        star_mem' := fun {a} ha ↦ by
          change star a * P = P * star a
          have h := congrArg star ha
          simpa only [star_mul, hsa] using h.symm }
    have hle : localizedSubalgebra P ⟨hP, hsa⟩ ⊔
        localizedSubalgebra (1 - P) (IsProjection.complement ⟨hP, hsa⟩) ≤ C := by
      refine sup_le (fun a ha ↦ ha.1) (fun a ha ↦ ?_)
      have h1 : a * (1 - P) = (1 - P) * a := ha.1
      have h2 : a - a * P = a - P * a := by simpa [mul_sub, sub_mul, mul_one, one_mul] using h1
      exact sub_right_inj.mp h2
    exact fun y ↦ hle (by rw [htop]; trivial)
  rcases B.isProjection_eq_zero_or_one_of_commute ⟨hP, hsa⟩ (by
    ext x; change P * x - x * P = 0; exact sub_eq_zero.mpr (hcomm x).symm) with rfl | rfl
  · exact hZero rfl
  · exact hOne rfl

/-- Any nontrivial projection `P` yields a nontrivial Einstein-local complementary net. -/
theorem local_net_of_nontrivial_proj {P : B.Alg} (hP : IsProjection P)
    (hZero : P ≠ 0) (hOne : P ≠ 1) :
    (⊥ : StarSubalgebra ℂ B.Alg) < localizedSubalgebra P hP ∧
    localizedSubalgebra P hP < ⊤ ∧
    (⊥ : StarSubalgebra ℂ B.Alg) < localizedSubalgebra (1 - P) hP.complement ∧
    localizedSubalgebra (1 - P) hP.complement < ⊤ ∧
    (localizedSubalgebra (1 - P) hP.complement : Set B.Alg) ⊆
      algComplement (localizedSubalgebra P hP : Set B.Alg) ∧
    localizedSubalgebra P hP ⊔ localizedSubalgebra (1 - P) hP.complement ≠ ⊤ := by
  have hQ0 : 1 - P ≠ 0 := fun h ↦ hOne (sub_eq_zero.mp h).symm
  have hQ1 : 1 - P ≠ 1 := fun h ↦ hZero (by simpa using h)
  exact ⟨bot_lt_localizedSubalgebra hP hZero hOne,
    B.localizedSubalgebra_lt_top hP.1 hP.2.star_eq hZero hOne,
    bot_lt_localizedSubalgebra hP.complement hQ0 hQ1,
    B.localizedSubalgebra_lt_top hP.complement.1 hP.complement.2.star_eq hQ0 hQ1,
    localizedSubalgebra_einstein_local_complement hP,
    B.localizedSubalgebra_sup_complement_ne_top hP.1 hP.2.star_eq hZero hOne⟩

/-- Every `BoundedSystem` admits a nontrivial Einstein-local complementary operator net. -/
theorem exists_nontrivial_local_net :
    ∃ (P : B.Alg) (hP : IsProjection P),
      (⊥ : StarSubalgebra ℂ B.Alg) < localizedSubalgebra P hP ∧
      localizedSubalgebra P hP < ⊤ ∧
      (⊥ : StarSubalgebra ℂ B.Alg) < localizedSubalgebra (1 - P) hP.complement ∧
      localizedSubalgebra (1 - P) hP.complement < ⊤ ∧
      (localizedSubalgebra (1 - P) hP.complement : Set B.Alg) ⊆
        algComplement (localizedSubalgebra P hP : Set B.Alg) ∧
      localizedSubalgebra P hP ⊔ localizedSubalgebra (1 - P) hP.complement ≠ ⊤ := by
  rcases B.exists_nontrivial_projection with ⟨_, P, _, _, _, hP, hP0, hP1, _⟩
  exact ⟨P, hP, B.local_net_of_nontrivial_proj hP hP0 hP1⟩

end BoundedSystem
