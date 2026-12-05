module

public import BoundedSystem.CausalDiamonds

/-!
This module proves Haag–Kastler locality, nontriviality, and non-additivity for projection-localized
`StarSubalgebra`s on any `BoundedSystem`:

- Any nontrivial projection `P ≠ 0, 1` satisfies `⊥ < localizedSubalgebra P hP`.
- If an element fails to commute with `P`, neither `localizedSubalgebra P hP` nor the supremum
  `localizedSubalgebra P hP ⊔ localizedSubalgebra (1 - P) hP.complement` (nor any orthogonal
  partition supremum containing `P`) equals `⊤`.
- On every `BoundedSystem`, every nontrivial projection `P ≠ 0, 1` satisfies
  `⊥ < localizedSubalgebra P hP < ⊤`, Einstein locality against `1 - P`, and non-additivity
  `localizedSubalgebra P hP ⊔ localizedSubalgebra (1 - P) hP.complement ≠ ⊤`.
- `B` admits a nontrivial complementary local net (`P` and `1 - P`) with nontriviality, Einstein
  locality, and non-additivity (`local_net_of_nontrivial_proj`, `exists_nontrivial_local_net`).
-/

@[expose] public section

universe u

section GeneralLocalizedNet

variable {B : BoundedSystem.{u}}

/-- Any nontrivial projection `P ≠ 0, 1` carries a non-scalar localized subalgebra. -/
theorem bot_lt_localizedSubalgebra {P : B.Alg} (hP : IsProjection P) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    ⊥ < localizedSubalgebra P hP := by
  refine lt_of_le_of_ne bot_le ?_
  intro hbot
  have hmem : P ∈ (⊥ : StarSubalgebra ℂ B.Alg) := hbot ▸ self_mem_localizedSubalgebra hP
  rw [StarSubalgebra.mem_bot, Set.mem_range] at hmem
  rcases hmem with ⟨c, hc⟩
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have hidem : (c * c - c) • (1 : B.Alg) = 0 := by
    have hsq : (c • (1 : B.Alg)) * (c • (1 : B.Alg)) = c • (1 : B.Alg) := by
      rw [hc]; exact hP.1
    rw [smul_mul_smul_comm, mul_one] at hsq
    rw [sub_smul, hsq, sub_self]
  by_cases hc0 : c = 0
  · subst hc0; rw [zero_smul] at hc; exact h0 hc.symm
  · by_cases hc1 : c = 1
    · subst hc1; rw [one_smul] at hc; exact h1 hc.symm
    · have hne : c * c - c ≠ 0 := by
        intro h
        have hmul : c * (c - 1) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hmul with rfl | h'
        · exact hc0 rfl
        · exact hc1 (sub_eq_zero.mp h')
      have h10 : (1 : B.Alg) = 0 := by
        have h := congrArg ((c * c - c)⁻¹ • ·) hidem
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h
      exact h0 (by rw [← mul_one P, h10, mul_zero])

/-- Complementary projections carry mutually commuting localized subalgebras. -/
theorem localizedSubalgebra_einstein_local_complement {P : B.Alg} (hP : IsProjection P) :
    (localizedSubalgebra P hP : Set B.Alg) ⊆
      algComplement (localizedSubalgebra (1 - P) hP.complement : Set B.Alg) :=
  localizedSubalgebra_subset_algComplement hP hP.complement hP.mul_complement

/-- If some element fails to commute with `P`, the supremum of `localizedSubalgebra P hP` and its
complement `localizedSubalgebra (1 - P) hP.complement` is smaller than `⊤`. -/
theorem localizedSubalgebra_sup_ne_top_of_not_commute {P x : B.Alg} (hP : IsProjection P)
    (hnc : ¬ Commute x P) :
    localizedSubalgebra P hP ⊔ localizedSubalgebra (1 - P) hP.complement ≠ ⊤ := by
  let C : StarSubalgebra ℂ B.Alg :=
    { carrier := { a : B.Alg | Commute a P }
      mul_mem' := fun {a b} ha hb ↦ ha.mul_left hb
      one_mem' := Commute.one_left P
      add_mem' := fun {a b} ha hb ↦ ha.add_left hb
      zero_mem' := Commute.zero_left P
      algebraMap_mem' := fun c ↦ by
        change algebraMap ℂ B.Alg c * P = P * algebraMap ℂ B.Alg c
        rw [Algebra.commutes]
      star_mem' := fun {a} ha ↦ by
        change star a * P = P * star a
        have h := congrArg star ha.eq
        rw [star_mul, star_mul, hP.2.star_eq] at h
        exact h.symm }
  have hle₁ : localizedSubalgebra P hP ≤ C := fun _ ha ↦
    commute_of_mem_localizedSubalgebra hP ha
  have hle₂ : localizedSubalgebra (1 - P) hP.complement ≤ C := by
    intro a ha
    have hcomp := commute_of_mem_localizedSubalgebra hP.complement ha
    change a * P = P * a
    have h := hcomp.eq
    rw [mul_sub, mul_one, sub_mul, one_mul] at h
    exact sub_right_inj.mp h
  intro htop
  have hx : x ∈ C := (sup_le hle₁ hle₂) (by rw [htop]; trivial)
  exact hnc hx

end GeneralLocalizedNet

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every nontrivial projection `P ≠ 0, 1` in `B.Alg` generates a proper localized subalgebra
`localizedSubalgebra P ⟨hP, hsa⟩ < ⊤`. -/
theorem localizedSubalgebra_lt_top {P : B.Alg} (hP : P * P = P) (hsa : star P = P)
    (h0 : P ≠ 0) (h1 : P ≠ 1) :
    localizedSubalgebra P ⟨hP, hsa⟩ < ⊤ := by
  refine lt_of_le_of_ne le_top ?_
  intro htop
  have hcomm : ∀ x : B.Alg, P * x = x * P := fun x ↦
    (commute_of_mem_localizedSubalgebra ⟨hP, hsa⟩ (by rw [htop]; trivial)).symm.eq
  rcases B.isProjection_eq_zero_or_one_of_commute hP hcomm with rfl | rfl
  · exact h0 rfl
  · exact h1 rfl

/-- For every nontrivial projection `P ≠ 0, 1`, the localized subalgebras on `P` and `1 - P` do not
jointly generate `B.Alg`. -/
theorem localizedSubalgebra_sup_complement_ne_top {P : B.Alg} (hP : P * P = P) (hsa : star P = P)
    (h0 : P ≠ 0) (h1 : P ≠ 1) :
    localizedSubalgebra P ⟨hP, hsa⟩ ⊔
      localizedSubalgebra (1 - P) (IsProjection.complement ⟨hP, hsa⟩) ≠ ⊤ := by
  have hex : ∃ x : B.Alg, ¬ Commute x P := by
    by_contra hall
    push Not at hall
    rcases B.isProjection_eq_zero_or_one_of_commute hP (fun x ↦ (hall x).symm.eq) with rfl | rfl
    · exact h0 rfl
    · exact h1 rfl
  rcases hex with ⟨x, hnc⟩
  exact localizedSubalgebra_sup_ne_top_of_not_commute ⟨hP, hsa⟩ hnc

/-- Any nontrivial projection `P` generates complementary localized subalgebras between `⊥` and
`⊤` that satisfy Einstein locality and fail additivity. -/
theorem local_net_of_nontrivial_proj {P : B.Alg} (hP : IsProjection P)
    (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    ⊥ < localizedSubalgebra P hP ∧ localizedSubalgebra P hP < ⊤ ∧
    ⊥ < localizedSubalgebra (1 - P) hP.complement ∧
    localizedSubalgebra (1 - P) hP.complement < ⊤ ∧
    (localizedSubalgebra P hP : Set B.Alg) ⊆
      algComplement (localizedSubalgebra (1 - P) hP.complement : Set B.Alg) ∧
    localizedSubalgebra P hP ⊔ localizedSubalgebra (1 - P) hP.complement ≠ ⊤ := by
  have hQ0 : 1 - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hP1)
  have hQ1 : 1 - P ≠ 1 := fun h ↦ hP0 (sub_eq_self.mp h)
  exact ⟨bot_lt_localizedSubalgebra hP hP0 hP1,
    B.localizedSubalgebra_lt_top hP.1 hP.2 hP0 hP1,
    bot_lt_localizedSubalgebra hP.complement hQ0 hQ1,
    B.localizedSubalgebra_lt_top hP.complement.1 hP.complement.2 hQ0 hQ1,
    localizedSubalgebra_einstein_local_complement hP,
    B.localizedSubalgebra_sup_complement_ne_top hP.1 hP.2 hP0 hP1⟩

/-- `B` admits a nontrivial projection `P` whose localized subalgebra and complement lie between
`⊥` and `⊤`, satisfy Einstein locality, and fail additivity. -/
theorem exists_nontrivial_local_net :
    ∃ (P : B.Alg) (hP : IsProjection P),
      ⊥ < localizedSubalgebra P hP ∧ localizedSubalgebra P hP < ⊤ ∧
      ⊥ < localizedSubalgebra (1 - P) hP.complement ∧
      localizedSubalgebra (1 - P) hP.complement < ⊤ ∧
      (localizedSubalgebra P hP : Set B.Alg) ⊆
        algComplement (localizedSubalgebra (1 - P) hP.complement : Set B.Alg) ∧
      localizedSubalgebra P hP ⊔ localizedSubalgebra (1 - P) hP.complement ≠ ⊤ := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, _⟩
  let P : B.Alg := s₁ * star s₁
  have hP : IsProjection P :=
    ⟨by calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h; exact add_eq_left.mp h
  have h21 : star s₂ * s₁ = 0 := by have h := congrArg star h12; simpa [star_mul] using h
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have h : star s₁ * P * s₁ = 1 := by
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    rw [h0, mul_zero, zero_mul] at h
    exact zero_ne_one h
  have hP1 : P ≠ 1 := fun h1' ↦ by
    have h : star s₂ * P * s₂ = 0 := by
      calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [h1', mul_one, h2] at h
    exact one_ne_zero h
  exact ⟨P, hP, B.local_net_of_nontrivial_proj hP hP0 hP1⟩

end BoundedSystem
