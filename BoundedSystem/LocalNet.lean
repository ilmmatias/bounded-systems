module

public import BoundedSystem.CausalDiamonds

/-!
This module proves Haag–Kastler locality, strict nontriviality, and non-additivity for
projection-localized `StarSubalgebra`s:

- Any nontrivial projection `P ≠ 0, 1` satisfies `⊥ < localizedSubalgebra P hP`.
- If an element fails to commute with `P`, neither `localizedSubalgebra P hP` nor the supremum
  `localizedSubalgebra P hP ⊔ localizedSubalgebra (1 - P) hP.complement` (nor any orthogonal
  partition supremum containing `P`) equals `⊤`.
- On every `BoundedSystem`, every nontrivial projection `P ≠ 0, 1` satisfies
  `⊥ < localizedSubalgebra P hP < ⊤`, Einstein locality against `1 - P`, and strict non-additivity
  `localizedSubalgebra P hP ⊔ localizedSubalgebra (1 - P) hP.complement ≠ ⊤`.
- For every `n ≥ 2`, `B` admits an `n`-region orthogonal local net with pairwise Einstein locality
  and strict non-additivity.
-/

@[expose] public section

universe u

section GeneralLocalizedNet

variable {B : BoundedSystem.{u}}

/-- Any nontrivial projection `P ≠ 0, 1` carries a strictly non-scalar localized subalgebra. -/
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

/-- If some observable fails to commute with `P`, the supremum of `localizedSubalgebra P hP` and
its complement `localizedSubalgebra (1 - P) hP.complement` is strictly smaller than `⊤`. -/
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

/-- If an observable fails to commute with one projection `P k` of an orthogonal family, the
supremum of the localized subalgebras `localizedSubalgebra (P i) (hP i hi)` is strictly smaller than
`⊤`. -/
theorem iSup_localizedSubalgebra_ne_top_of_not_commute {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0)
    {k : ℕ} (hk : k < n) {x : B.Alg} (hnc : ¬ Commute x (P k)) :
    (⨆ (i : ℕ) (hi : i < n), localizedSubalgebra (P i) (hP i hi)) ≠ ⊤ := by
  let C : StarSubalgebra ℂ B.Alg :=
    { carrier := { a : B.Alg | Commute a (P k) }
      mul_mem' := fun {a b} ha hb ↦ ha.mul_left hb
      one_mem' := Commute.one_left (P k)
      add_mem' := fun {a b} ha hb ↦ ha.add_left hb
      zero_mem' := Commute.zero_left (P k)
      algebraMap_mem' := fun c ↦ by
        change algebraMap ℂ B.Alg c * P k = P k * algebraMap ℂ B.Alg c
        rw [Algebra.commutes]
      star_mem' := fun {a} ha ↦ by
        change star a * P k = P k * star a
        have h := congrArg star ha.eq
        rw [star_mul, star_mul, (hP k hk).2.star_eq] at h
        exact h.symm }
  have hle : (⨆ (i : ℕ) (hi : i < n), localizedSubalgebra (P i) (hP i hi)) ≤ C := by
    refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
    intro a ha
    by_cases hik : i = k
    · subst hik
      exact commute_of_mem_localizedSubalgebra (hP i hi) ha
    · have hsub := localizedSubalgebra_subset_algComplement (hP i hi) (hP k hk)
        (horth i hi k hk hik)
      exact (hsub ha (P k) (self_mem_localizedSubalgebra (hP k hk))).symm
  intro htop
  exact hnc (hle (by rw [htop]; trivial))

end GeneralLocalizedNet

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every nontrivial projection `P ≠ 0, 1` in `B.Alg` generates a strictly proper localized
subalgebra `localizedSubalgebra P ⟨hP, hsa⟩ < ⊤`. -/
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

/-- Haag–Kastler non-additivity on `B`: for every nontrivial projection `P ≠ 0, 1`, the localized
subalgebras on `P` and `1 - P` do not jointly generate `B.Alg`. -/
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

/-- For every `n ≥ 2`, `B` admits an orthogonal partition of unity into `n` nontrivial projections
whose localized subalgebras are strictly between `⊥` and `⊤`, satisfy pairwise Einstein locality,
and fail additivity. -/
theorem exists_orthogonal_local_net (n : ℕ) (hn : 2 ≤ n) :
    ∃ (P : ℕ → B.Alg) (hP : ∀ i < n, IsProjection (P i)),
      (∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0) ∧
      ∑ i ∈ Finset.range n, P i = 1 ∧
      (∀ i (hi : i < n), ⊥ < localizedSubalgebra (P i) (hP i hi) ∧
        localizedSubalgebra (P i) (hP i hi) < ⊤) ∧
      (∀ i (hi : i < n) j (hj : j < n), i ≠ j →
        (localizedSubalgebra (P i) (hP i hi) : Set B.Alg) ⊆
          algComplement (localizedSubalgebra (P j) (hP j hj) : Set B.Alg)) ∧
      (⨆ (i : ℕ) (hi : i < n), localizedSubalgebra (P i) (hP i hi)) ≠ ⊤ := by
  rcases B.exists_k_fold_hierarchy n (by omega) with ⟨ω, V, hω1, hV1, hV2, hVsum, hunit, _, _⟩
  let P : ℕ → B.Alg := fun i ↦ V 1 i * star (V 1 i)
  have hn1 : n ^ 1 = n := pow_one n
  have hP : ∀ i < n, IsProjection (P i) := fun i hi ↦
    ⟨by
      change (V 1 i * star (V 1 i)) * (V 1 i * star (V 1 i)) = V 1 i * star (V 1 i)
      calc
        (V 1 i * star (V 1 i)) * (V 1 i * star (V 1 i))
          = V 1 i * (star (V 1 i) * V 1 i) * star (V 1 i) := by simp only [mul_assoc]
        _ = V 1 i * star (V 1 i) := by rw [hV1 1 i (by omega), mul_one],
     by change star (V 1 i * star (V 1 i)) = V 1 i * star (V 1 i); rw [star_mul, star_star]⟩
  have horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0 := fun i hi j hj hne ↦ by
    change (V 1 i * star (V 1 i)) * (V 1 j * star (V 1 j)) = 0
    calc
      (V 1 i * star (V 1 i)) * (V 1 j * star (V 1 j))
        = V 1 i * (star (V 1 i) * V 1 j) * star (V 1 j) := by simp only [mul_assoc]
      _ = 0 := by rw [hV2 1 i (by omega) j (by omega) hne, mul_zero, zero_mul]
  have hsum : ∑ i ∈ Finset.range n, P i = 1 := by
    have h := hVsum 1
    rwa [hn1] at h
  have hne0 : ∀ i < n, P i ≠ 0 := by
    intro i hi h0
    have h := congrArg (fun u : B.Alg ↦ star (V 1 i) * u * V 1 i) h0
    simp only [P, mul_zero, zero_mul] at h
    have h1' : star (V 1 i) * (V 1 i * star (V 1 i)) * V 1 i = 1 := by
      calc
        star (V 1 i) * (V 1 i * star (V 1 i)) * V 1 i
          = (star (V 1 i) * V 1 i) * (star (V 1 i) * V 1 i) := by simp only [mul_assoc]
        _ = 1 := by rw [hV1 1 i (by omega), mul_one]
    rw [h1'] at h
    exact one_ne_zero h
  have hne1 : ∀ i < n, P i ≠ 1 := by
    intro i hi h1
    have hωP : ω (P i) = (n : ℂ)⁻¹ := by
      have hu := (hunit 1 i (by omega) i (by omega)).2
      simpa [P] using hu
    rw [h1, hω1] at hωP
    have hn_eq : (n : ℂ) = 1 := by
      have h := congrArg Inv.inv hωP.symm
      simpa using h
    have hnat : n = 1 := by exact_mod_cast hn_eq
    omega
  have h0lt : 0 < n := by omega
  have hex : ∃ x : B.Alg, ¬ Commute x (P 0) := by
    by_contra hall
    push Not at hall
    rcases B.isProjection_eq_zero_or_one_of_commute (hP 0 h0lt).1 (fun x ↦ (hall x).symm.eq) with
        h0 | h1
    · exact hne0 0 h0lt h0
    · exact hne1 0 h0lt h1
  rcases hex with ⟨x, hnc⟩
  exact ⟨P, hP, horth, hsum,
    fun i hi ↦ ⟨bot_lt_localizedSubalgebra (hP i hi) (hne0 i hi) (hne1 i hi),
      B.localizedSubalgebra_lt_top (hP i hi).1 (hP i hi).2 (hne0 i hi) (hne1 i hi)⟩,
    fun i hi j hj hne ↦
      localizedSubalgebra_subset_algComplement (hP i hi) (hP j hj) (horth i hi j hj hne),
    iSup_localizedSubalgebra_ne_top_of_not_commute hP horth h0lt hnc⟩

end BoundedSystem
