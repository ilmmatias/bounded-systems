module

public import BoundedSystem.States

/-!
This module develops causal filtrations, nilpotent shift chains, and causal time operators on
orthogonal projection partitions:

- Past and future filtration projections `pastProj P n j` and `futureProj P n j` built from any
  orthogonal projection partition `P : ℕ → A` of `1` of size `n`, commuting pairwise and recovering
  `P j` as `pastProj P n j - pastProj P n (j + 1)`.
- Nilpotent shift chains `nilpotentChain V n = ∑ i < n - 1, V i * star (V (i + 1))` built from
  orthogonal isometries `V : ℕ → A`, nilpotent of index `n` with unit norm on all powers `r < n`.
- Self-adjoint causal time operator `causalTimeOp P n`, vanishing in reflection-symmetric states and
  generating a strictly proper subalgebra in every noncommutative C⋆-algebra.
- Existence of `k ^ m`-step causal filtrations, directed nilpotent chains, and vanishing-mean causal
  time operators on every `BoundedSystem`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralCausalFiltration

variable {B : BoundedSystem.{u}}

/-- Past filtration projection at threshold `j` for a partition `P` of size `n`, summing `P i` over
`j ≤ i < n`. -/
def pastProj (P : ℕ → B.Alg) (n j : ℕ) : B.Alg :=
  ∑ i ∈ (Finset.range n).filter (fun i ↦ j ≤ i), P i

/-- Future filtration projection at threshold `j` for a partition `P` of size `n`, summing `P i`
over `i + j < n`. -/
def futureProj (P : ℕ → B.Alg) (n j : ℕ) : B.Alg :=
  ∑ i ∈ (Finset.range n).filter (fun i ↦ i + j < n), P i

theorem pastProj_zero {P : ℕ → B.Alg} {n : ℕ} (hsum : ∑ i ∈ Finset.range n, P i = 1) :
    pastProj P n 0 = 1 := by
  unfold pastProj
  have hfilt : (Finset.range n).filter (fun i ↦ 0 ≤ i) = Finset.range n := by
    ext i
    simp
  rw [hfilt, hsum]

theorem futureProj_zero {P : ℕ → B.Alg} {n : ℕ} (hsum : ∑ i ∈ Finset.range n, P i = 1) :
    futureProj P n 0 = 1 := by
  unfold futureProj
  have hfilt : (Finset.range n).filter (fun i ↦ i + 0 < n) = Finset.range n := by
    ext i
    simp
  rw [hfilt, hsum]

theorem pastProj_eq_zero_of_le (P : ℕ → B.Alg) {n j : ℕ} (hj : n ≤ j) :
    pastProj P n j = 0 := by
  unfold pastProj
  have hfilt : (Finset.range n).filter (fun i ↦ j ≤ i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    omega
  rw [hfilt, Finset.sum_empty]

theorem futureProj_eq_zero_of_le (P : ℕ → B.Alg) {n j : ℕ} (hj : n ≤ j) :
    futureProj P n j = 0 := by
  unfold futureProj
  have hfilt : (Finset.range n).filter (fun i ↦ i + j < n) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    omega
  rw [hfilt, Finset.sum_empty]

/-- Successive difference `pastProj P n j - pastProj P n (j + 1)` recovers `P j`. -/
theorem pastProj_sub_succ (P : ℕ → B.Alg) {n j : ℕ} (hj : j < n) :
    pastProj P n j - pastProj P n (j + 1) = P j := by
  unfold pastProj
  have hins : (Finset.range n).filter (fun i ↦ j ≤ i) =
      insert j ((Finset.range n).filter (fun i ↦ j + 1 ≤ i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have hnot : j ∉ (Finset.range n).filter (fun i ↦ j + 1 ≤ i) := by
    simp
  rw [hins, Finset.sum_insert hnot, add_sub_cancel_right]

/-- Causal time operator `∑ j < n, (futureProj P n j - pastProj P n j)` of a size-`n` partition. -/
def causalTimeOp (P : ℕ → B.Alg) (n : ℕ) : B.Alg :=
  ∑ j ∈ Finset.range n, (futureProj P n j - pastProj P n j)

end GeneralCausalFiltration

section GeneralCausalFiltrationStar

variable {B : BoundedSystem.{u}}

theorem star_pastProj {P : ℕ → B.Alg} {n : ℕ} (hP : ∀ i < n, IsProjection (P i)) (j : ℕ) :
    star (pastProj P n j) = pastProj P n j := by
  unfold pastProj
  rw [star_sum]
  exact Finset.sum_congr rfl fun i hi ↦
    (hP i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).2.star_eq

theorem star_futureProj {P : ℕ → B.Alg} {n : ℕ} (hP : ∀ i < n, IsProjection (P i)) (j : ℕ) :
    star (futureProj P n j) = futureProj P n j := by
  unfold futureProj
  rw [star_sum]
  exact Finset.sum_congr rfl fun i hi ↦
    (hP i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).2.star_eq

theorem pastProj_mul {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0) (j l : ℕ) :
    pastProj P n j * pastProj P n l = pastProj P n (max j l) := by
  unfold pastProj
  rw [Finset.sum_mul]
  trans (∑ i ∈ (Finset.range n).filter (fun i ↦ j ≤ i), if l ≤ i then P i else 0)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Finset.mul_sum]
    by_cases hil : l ≤ i
    · rw [ite_eq_left hil, Finset.sum_eq_single i]
      · exact (hP i hi_lt).1
      · intro r hr hne
        exact horth i hi_lt r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) hne.symm
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hil⟩) hnot
    · rw [ite_eq_right hil]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hrl : l ≤ r := (Finset.mem_filter.mp hr).2
      exact horth i hi_lt r hr_lt (by omega)
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, max_le_iff]
    tauto

theorem futureProj_mul {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0) (j l : ℕ) :
    futureProj P n j * futureProj P n l = futureProj P n (max j l) := by
  unfold futureProj
  rw [Finset.sum_mul]
  trans (∑ i ∈ (Finset.range n).filter (fun i ↦ i + j < n), if i + l < n then P i else 0)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Finset.mul_sum]
    by_cases hil : i + l < n
    · rw [ite_eq_left hil, Finset.sum_eq_single i]
      · exact (hP i hi_lt).1
      · intro r hr hne
        exact horth i hi_lt r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) hne.symm
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hil⟩) hnot
    · rw [ite_eq_right hil]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hrl : r + l < n := (Finset.mem_filter.mp hr).2
      exact horth i hi_lt r hr_lt (by omega)
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi1, hi2⟩, hi3⟩
      exact ⟨hi1, by omega⟩
    · rintro ⟨hi1, hi2⟩
      exact ⟨⟨hi1, by omega⟩, by omega⟩

theorem isProjection_pastProj {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0) (j : ℕ) :
    IsProjection (pastProj P n j) :=
  ⟨by rw [pastProj_mul hP horth, max_self], star_pastProj hP j⟩

theorem isProjection_futureProj {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0) (j : ℕ) :
    IsProjection (futureProj P n j) :=
  ⟨by rw [futureProj_mul hP horth, max_self], star_futureProj hP j⟩

theorem commute_pastProj {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0) (j l : ℕ) :
    Commute (pastProj P n j) (pastProj P n l) := by
  change pastProj P n j * pastProj P n l = pastProj P n l * pastProj P n j
  rw [pastProj_mul hP horth, pastProj_mul hP horth, max_comm]

theorem commute_futureProj {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0) (j l : ℕ) :
    Commute (futureProj P n j) (futureProj P n l) := by
  change futureProj P n j * futureProj P n l = futureProj P n l * futureProj P n j
  rw [futureProj_mul hP horth, futureProj_mul hP horth, max_comm]

theorem star_causalTimeOp {P : ℕ → B.Alg} {n : ℕ} (hP : ∀ i < n, IsProjection (P i)) :
    star (causalTimeOp P n) = causalTimeOp P n := by
  rw [causalTimeOp, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_sub, star_futureProj hP, star_pastProj hP]

theorem isSelfAdjoint_causalTimeOp {P : ℕ → B.Alg} {n : ℕ} (hP : ∀ i < n, IsProjection (P i)) :
    IsSelfAdjoint (causalTimeOp P n) :=
  star_causalTimeOp hP

/-- Shift chain `∑ i < n - 1, V i * star (V (i + 1))` built from `n` orthogonal isometries. -/
def nilpotentChain (V : ℕ → B.Alg) (n : ℕ) : B.Alg :=
  ∑ i ∈ Finset.range (n - 1), V i * star (V (i + 1))

@[simp]
theorem nilpotentChain_zero (V : ℕ → B.Alg) : nilpotentChain V 0 = 0 := by
  simp [nilpotentChain]

@[simp]
theorem nilpotentChain_one (V : ℕ → B.Alg) : nilpotentChain V 1 = 0 := by
  simp [nilpotentChain]

/-- Explicit power formula for `nilpotentChain V n ^ r` when `1 ≤ r < n`. -/
theorem nilpotentChain_pow {V : ℕ → B.Alg} {n : ℕ}
    (h1 : ∀ i < n, star (V i) * V i = 1)
    (h2 : ∀ i < n, ∀ j < n, i ≠ j → star (V i) * V j = 0)
    {r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    nilpotentChain V n ^ r =
      ∑ i ∈ Finset.range (n - r), V i * star (V (i + r)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp [nilpotentChain]
    | succ r =>
      have ih' := ih (by omega) (by omega)
      rw [pow_succ, ih', Finset.sum_mul]
      have hstep : ∀ i ∈ Finset.range (n - (r + 1)),
          V i * star (V (i + (r + 1))) * nilpotentChain V n =
            if i < n - (r + 2) then V i * star (V (i + (r + 2))) else 0 := by
        intro i hi
        have hi_lt : i < n - (r + 1) := Finset.mem_range.mp hi
        unfold nilpotentChain
        rw [Finset.mul_sum]
        by_cases hlt : i < n - (r + 2)
        · rw [ite_eq_left hlt, Finset.sum_eq_single (i + (r + 1))]
          · have hidx : i + (r + 1) + 1 = i + (r + 2) := by omega
            calc
              V i * star (V (i + (r + 1))) * (V (i + (r + 1)) * star (V (i + (r + 1) + 1)))
                = V i * (star (V (i + (r + 1))) * V (i + (r + 1))) *
                    star (V (i + (r + 2))) := by rw [hidx]; simp only [mul_assoc]
              _ = V i * star (V (i + (r + 2))) := by
                    rw [h1 (i + (r + 1)) (by omega), mul_one]
          · intro j hj hne
            have hj_lt : j < n - 1 := Finset.mem_range.mp hj
            calc
              V i * star (V (i + (r + 1))) * (V j * star (V (j + 1)))
                = V i * (star (V (i + (r + 1))) * V j) * star (V (j + 1)) := by
                    simp only [mul_assoc]
              _ = 0 := by
                    rw [h2 (i + (r + 1)) (by omega) j (by omega) hne.symm, mul_zero, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [ite_eq_right hlt]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_lt : j < n - 1 := Finset.mem_range.mp hj
          calc
            V i * star (V (i + (r + 1))) * (V j * star (V (j + 1)))
              = V i * (star (V (i + (r + 1))) * V j) * star (V (j + 1)) := by
                  simp only [mul_assoc]
            _ = 0 := by
                  rw [h2 (i + (r + 1)) (by omega) j (by omega) (by omega), mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
      have hfilt : (Finset.range (n - (r + 1))).filter (fun i ↦ i < n - (r + 2)) =
          Finset.range (n - (r + 2)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]

/-- `nilpotentChain V n` is nilpotent of index `n` for every `1 ≤ n`. -/
theorem nilpotentChain_pow_nilpotent {V : ℕ → B.Alg} {n : ℕ} (hn : 1 ≤ n)
    (h1 : ∀ i < n, star (V i) * V i = 1)
    (h2 : ∀ i < n, ∀ j < n, i ≠ j → star (V i) * V j = 0) :
    nilpotentChain V n ^ n = 0 := by
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hpow := nilpotentChain_pow h1 h2 (r := n - 1) (by omega) (by omega)
    have hsub : n - (n - 1) = 1 := by omega
    rw [hsub, Finset.sum_range_one, zero_add] at hpow
    have hsucc : n = (n - 1) + 1 := by omega
    have hstep : nilpotentChain V n ^ n =
        nilpotentChain V n ^ (n - 1) * nilpotentChain V n := by
      rw [← pow_succ, ← hsucc]
    rw [hstep, hpow]
    unfold nilpotentChain
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    calc
      V 0 * star (V (n - 1)) * (V j * star (V (j + 1)))
        = V 0 * (star (V (n - 1)) * V j) * star (V (j + 1)) := by simp only [mul_assoc]
      _ = 0 := by rw [h2 (n - 1) (by omega) j (by omega) (by omega), mul_zero, zero_mul]

/-- The `r`-th power of `nilpotentChain V n` couples cell `i` exclusively to cell `i + r`. -/
theorem proj_mul_nilpotentChain_pow_mul_proj_eq_zero {V : ℕ → B.Alg} {n : ℕ}
    (h1 : ∀ i < n, star (V i) * V i = 1)
    (h2 : ∀ i < n, ∀ j < n, i ≠ j → star (V i) * V j = 0)
    {i j r : ℕ} (hi : i < n) (hj : j < n) (hr : 1 ≤ r) (hne : j ≠ i + r) :
    (V i * star (V i)) * nilpotentChain V n ^ r * (V j * star (V j)) = 0 := by
  by_cases hrn : r < n
  · rw [nilpotentChain_pow h1 h2 hr hrn, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl_lt : l < n - r := Finset.mem_range.mp hl
    by_cases hil : i = l
    · subst hil
      calc
        V i * star (V i) * (V i * star (V (i + r))) * (V j * star (V j))
          = V i * (star (V i) * V i) * (star (V (i + r)) * V j) * star (V j) := by
              simp only [mul_assoc]
        _ = 0 := by
              rw [h2 (i + r) (by omega) j hj (Ne.symm hne), mul_zero, zero_mul]
    · calc
        V i * star (V i) * (V l * star (V (l + r))) * (V j * star (V j))
          = V i * (star (V i) * V l) * star (V (l + r)) * (V j * star (V j)) := by
              simp only [mul_assoc]
        _ = 0 := by
              rw [h2 i hi l (by omega) hil, mul_zero, zero_mul, zero_mul]
  · have hnil : nilpotentChain V n ^ r = 0 := by
      have hdecomp : r = n + (r - n) := by omega
      rw [hdecomp, pow_add, nilpotentChain_pow_nilpotent (by omega) h1 h2, zero_mul]
    rw [hnil, mul_zero, zero_mul]

end GeneralCausalFiltrationStar

section GeneralCausalFiltrationCStar

variable {B : BoundedSystem.{u}}

/-- Every power `nilpotentChain V n ^ r` (`r < n`) is a partial isometry of unit norm. -/
theorem norm_nilpotentChain_pow {V : ℕ → B.Alg} {n : ℕ}
    (h1 : ∀ i < n, star (V i) * V i = 1)
    (h2 : ∀ i < n, ∀ j < n, i ≠ j → star (V i) * V j = 0)
    {r : ℕ} (hrn : r < n) :
    ‖nilpotentChain V n ^ r‖ = 1 := by
  cases r with
  | zero => simp
  | succ r =>
    have hpow := nilpotentChain_pow h1 h2 (Nat.succ_pos r) hrn
    let X : B.Alg := star (nilpotentChain V n ^ (r + 1)) * nilpotentChain V n ^ (r + 1)
    have hX_eq : X = ∑ i ∈ Finset.range (n - (r + 1)),
        V (i + (r + 1)) * star (V (i + (r + 1))) := by
      change star (nilpotentChain V n ^ (r + 1)) * nilpotentChain V n ^ (r + 1) = _
      rw [hpow, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n - (r + 1) := Finset.mem_range.mp hi
      rw [star_mul, star_star, Finset.mul_sum, Finset.sum_eq_single i]
      · calc
          V (i + (r + 1)) * star (V i) * (V i * star (V (i + (r + 1))))
            = V (i + (r + 1)) * (star (V i) * V i) * star (V (i + (r + 1))) := by
                simp only [mul_assoc]
          _ = V (i + (r + 1)) * star (V (i + (r + 1))) := by rw [h1 i (by omega), mul_one]
      · intro j hj hne
        have hj_lt : j < n - (r + 1) := Finset.mem_range.mp hj
        calc
          V (i + (r + 1)) * star (V i) * (V j * star (V (j + (r + 1))))
            = V (i + (r + 1)) * (star (V i) * V j) * star (V (j + (r + 1))) := by
                simp only [mul_assoc]
          _ = 0 := by rw [h2 i (by omega) j (by omega) hne.symm, mul_zero, zero_mul]
      · intro hnot
        exact absurd hi hnot
    have hX_idem : X * X = X := by
      rw [hX_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n - (r + 1) := Finset.mem_range.mp hi
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · calc
          V (i + (r + 1)) * star (V (i + (r + 1))) *
              (V (i + (r + 1)) * star (V (i + (r + 1))))
            = V (i + (r + 1)) * (star (V (i + (r + 1))) * V (i + (r + 1))) *
                star (V (i + (r + 1))) := by simp only [mul_assoc]
          _ = V (i + (r + 1)) * star (V (i + (r + 1))) := by
                rw [h1 (i + (r + 1)) (by omega), mul_one]
      · intro j hj hne
        have hj_lt : j < n - (r + 1) := Finset.mem_range.mp hj
        calc
          V (i + (r + 1)) * star (V (i + (r + 1))) *
              (V (j + (r + 1)) * star (V (j + (r + 1))))
            = V (i + (r + 1)) * (star (V (i + (r + 1))) * V (j + (r + 1))) *
                star (V (j + (r + 1))) := by simp only [mul_assoc]
          _ = 0 := by
                rw [h2 (i + (r + 1)) (by omega) (j + (r + 1)) (by omega) (by omega),
                  mul_zero, zero_mul]
      · intro hnot
        exact absurd hi hnot
    have hX_star : star X = X := by
      change star (star (nilpotentChain V n ^ (r + 1)) * nilpotentChain V n ^ (r + 1)) = _
      rw [star_mul, star_star]
    have hX_ne : X ≠ 0 := by
      intro h0
      have h1' := congrArg (fun u : B.Alg ↦ star (V (r + 1)) * u * V (r + 1)) h0
      simp only [mul_zero, zero_mul] at h1'
      rw [hX_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single 0] at h1'
      · have heq : star (V (r + 1)) * (V (0 + (r + 1)) * star (V (0 + (r + 1)))) *
            V (r + 1) = 1 := by
          rw [zero_add]
          calc
            star (V (r + 1)) * (V (r + 1) * star (V (r + 1))) * V (r + 1)
              = (star (V (r + 1)) * V (r + 1)) * (star (V (r + 1)) * V (r + 1)) := by
                  simp only [mul_assoc]
            _ = 1 := by rw [h1 (r + 1) hrn, mul_one]
        rw [heq] at h1'
        exact one_ne_zero h1'
      · intro j hj hne
        have hj_lt : j < n - (r + 1) := Finset.mem_range.mp hj
        calc
          star (V (r + 1)) * (V (j + (r + 1)) * star (V (j + (r + 1)))) * V (r + 1)
            = (star (V (r + 1)) * V (j + (r + 1))) * star (V (j + (r + 1))) * V (r + 1) := by
                simp only [mul_assoc]
          _ = 0 := by
                rw [h2 (r + 1) hrn (j + (r + 1)) (by omega) (by omega), zero_mul, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hX_norm : ‖X‖ = ‖nilpotentChain V n ^ (r + 1)‖ * ‖nilpotentChain V n ^ (r + 1)‖ :=
      CStarRing.norm_star_mul_self
    have hX_sq : ‖X‖ * ‖X‖ = ‖X‖ := by
      calc
        ‖X‖ * ‖X‖ = ‖star X * X‖ := (CStarRing.norm_star_mul_self).symm
        _ = ‖X * X‖ := by rw [hX_star]
        _ = ‖X‖ := by rw [hX_idem]
    have hX_one : ‖X‖ = 1 :=
      mul_left_cancel₀ (norm_ne_zero_iff.mpr hX_ne) (by simpa [mul_one] using hX_sq)
    have hsq1 : ‖nilpotentChain V n ^ (r + 1)‖ * ‖nilpotentChain V n ^ (r + 1)‖ = 1 := by
      rw [← hX_norm, hX_one]
    nlinarith [norm_nonneg (nilpotentChain V n ^ (r + 1))]

/-- Any observable fixed by an automorphism that flips a nonzero element generates a strictly proper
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

/-- In any noncommutative C⋆-algebra, a self-adjoint element generates a strictly proper
C⋆-subalgebra because `StarAlgebra.elemental ℂ x` is commutative. -/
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

section CausalFiltrationStates

variable {B : BoundedSystem.{u}}

theorem posMap_pastProj_eq_future {P : ℕ → B.Alg} {n : ℕ} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hrev : ∀ i j : ℕ, i + j + 1 = n → ω (P i) = ω (P j)) (j : ℕ) :
    ω (pastProj P n j) = ω (futureProj P n j) := by
  unfold pastProj futureProj
  rw [map_sum, map_sum]
  refine Finset.sum_bij (fun i _ ↦ n - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi1, hi2⟩
    have hi' := Finset.mem_range.mp hi1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1' := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have h2' := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    omega
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr1, hr2⟩
    have hr' := Finset.mem_range.mp hr1
    refine ⟨n - 1 - r,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro i hi
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact hrev i (n - 1 - i) (by omega)

/-- Every reflection-symmetric state assigns mean causal time `0` to `causalTimeOp P n`. -/
theorem posMap_causalTimeOp_eq_zero {P : ℕ → B.Alg} {n : ℕ} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hrev : ∀ i j : ℕ, i + j + 1 = n → ω (P i) = ω (P j)) :
    ω (causalTimeOp P n) = 0 := by
  unfold causalTimeOp
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_sub, posMap_pastProj_eq_future hrev j, sub_self]

end CausalFiltrationStates

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every self-adjoint observable in `B.Alg` generates a strictly proper C⋆-subalgebra. -/
theorem elemental_ne_top_of_isSelfAdjoint {x : B.Alg} (hx : star x = x) :
    StarAlgebra.elemental ℂ x ≠ ⊤ := by
  rcases B.exists_not_commute with ⟨a, b, hnc⟩
  exact _root_.elemental_ne_top_of_isSelfAdjoint hx hnc

/-- For every multiplicity `k ≥ 1` and depth `m`, `B` admits a normalized state `ω`, an orthogonal
projection partition `P` of size `k ^ m` inside `stateCentralizer ω` with equal weights `k⁻ᵐ`, a
directed nilpotent chain `C ∈ B.Dir` of index `k ^ m` with unit-norm powers, and a self-adjoint
causal time operator `T = causalTimeOp P (k ^ m)` of zero mean generating a proper subalgebra. -/
theorem exists_causal_filtration (k m : ℕ) (hk : 1 ≤ k) :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P : ℕ → B.Alg) (C : B.Alg),
      ω 1 = 1 ∧
      (∀ i < k ^ m, IsProjection (P i)) ∧
      (∀ i < k ^ m, ∀ j < k ^ m, i ≠ j → P i * P j = 0) ∧
      ∑ i ∈ Finset.range (k ^ m), P i = 1 ∧
      (∀ i < k ^ m, P i ∈ stateCentralizer ω ∧ ω (P i) = ((k : ℂ) ^ m)⁻¹) ∧
      C ∈ B.Dir ∧ C ∈ stateCentralizer ω ∧
      C ^ (k ^ m) = 0 ∧ (∀ r < k ^ m, ‖C ^ r‖ = 1) ∧
      IsSelfAdjoint (causalTimeOp P (k ^ m)) ∧
      ω (causalTimeOp P (k ^ m)) = 0 ∧
      StarAlgebra.elemental ℂ (causalTimeOp P (k ^ m)) ≠ ⊤ := by
  rcases B.exists_k_fold_hierarchy k hk with ⟨ω, V, hω1, hV1, hV2, hVsum, hunit, hdir, _⟩
  let P : ℕ → B.Alg := fun i ↦ V m i * star (V m i)
  let C : B.Alg := nilpotentChain (V m) (k ^ m)
  have hP : ∀ i < k ^ m, IsProjection (P i) := fun i hi ↦
    ⟨by
      change (V m i * star (V m i)) * (V m i * star (V m i)) = V m i * star (V m i)
      calc
        (V m i * star (V m i)) * (V m i * star (V m i))
          = V m i * (star (V m i) * V m i) * star (V m i) := by simp only [mul_assoc]
        _ = V m i * star (V m i) := by rw [hV1 m i hi, mul_one],
     by change star (V m i * star (V m i)) = V m i * star (V m i); rw [star_mul, star_star]⟩
  have horth : ∀ i < k ^ m, ∀ j < k ^ m, i ≠ j → P i * P j = 0 := fun i hi j hj hne ↦ by
    change (V m i * star (V m i)) * (V m j * star (V m j)) = 0
    calc
      (V m i * star (V m i)) * (V m j * star (V m j))
        = V m i * (star (V m i) * V m j) * star (V m j) := by simp only [mul_assoc]
      _ = 0 := by rw [hV2 m i hi j hj hne, mul_zero, zero_mul]
  have hPω : ∀ i < k ^ m, P i ∈ stateCentralizer ω ∧ ω (P i) = ((k : ℂ) ^ m)⁻¹ := by
    intro i hi
    have hu := hunit m i hi i hi
    simpa [P] using hu
  have hrev : ∀ i j : ℕ, i + j + 1 = k ^ m → ω (P i) = ω (P j) := by
    intro i j hij
    rw [(hPω i (by omega)).2, (hPω j (by omega)).2]
  have hC_dir : C ∈ B.Dir :=
    B.Dir.sum_mem fun i hi ↦
      hdir m i (by have := Finset.mem_range.mp hi; omega) (i + 1)
        (by have := Finset.mem_range.mp hi; omega) (Nat.lt_succ_self i)
  have hC_cent : C ∈ stateCentralizer ω :=
    sum_mem fun i hi ↦
      (hunit m i (by have := Finset.mem_range.mp hi; omega) (i + 1)
        (by have := Finset.mem_range.mp hi; omega)).1
  have hkm_pos : 1 ≤ k ^ m := Nat.one_le_pow m k hk
  refine ⟨ω, P, C, hω1, hP, horth, hVsum m, hPω, hC_dir, hC_cent,
    nilpotentChain_pow_nilpotent hkm_pos (hV1 m) (hV2 m),
    fun r hr ↦ norm_nilpotentChain_pow (hV1 m) (hV2 m) hr,
    isSelfAdjoint_causalTimeOp hP,
    posMap_causalTimeOp_eq_zero hrev,
    B.elemental_ne_top_of_isSelfAdjoint (isSelfAdjoint_causalTimeOp hP).star_eq⟩

end BoundedSystem
