module

public import BoundedSystem.States

/-!
This module develops `k`-ary causal filtrations, directed chains, and causal time operators:

- Nested past and future `k`-ary filtrations `kAryPastProj k t m j` and `kAryFutureProj k t m j` at
  resolution level `m`, commuting pairwise, lying in `kAryCore k t`, and satisfying
  `P_{m,j} - P_{m,j+1} = kAryProj k t m j`.
- Directed chain `kAryChain k t m = ∑ i < k^m - 1, V_{m,i} * V_{m,i+1}*` inside `D ∩ kAryCore k t`,
  nilpotent of index `k ^ m`, with unit norm on all powers `r < k ^ m`.
- Scale-`m` causal time operator `kAryCausalTimeOp k t m`, self-adjoint, vanishing in `k`-fold
  invariant states, and generating a proper subalgebra on `BoundedSystem`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralKAryFiltration

variable {A : Type*} [CStarAlgebra A]

/-- Past `k`-ary filtration projection at level `m` and threshold `j`, summing `kAryProj k t m i`
over `j ≤ i < k ^ m`. -/
def kAryPastProj (k : ℕ) (t : ℕ → A) (m j : ℕ) : A :=
  ∑ i ∈ (Finset.range (k ^ m)).filter (fun i ↦ j ≤ i), kAryProj k t m i

/-- Future `k`-ary filtration projection at level `m` and threshold `j`, summing `kAryProj k t m i`
over `i + j < k ^ m`. -/
def kAryFutureProj (k : ℕ) (t : ℕ → A) (m j : ℕ) : A :=
  ∑ i ∈ (Finset.range (k ^ m)).filter (fun i ↦ i + j < k ^ m), kAryProj k t m i

theorem kAryPastProj_zero {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    kAryPastProj k t m 0 = 1 := by
  unfold kAryPastProj
  have hfilt : (Finset.range (k ^ m)).filter (fun i ↦ 0 ≤ i) = Finset.range (k ^ m) := by
    ext i
    simp
  rw [hfilt, kAryProj_sum ht]

theorem kAryFutureProj_zero {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    kAryFutureProj k t m 0 = 1 := by
  unfold kAryFutureProj
  have hfilt : (Finset.range (k ^ m)).filter (fun i ↦ i + 0 < k ^ m) = Finset.range (k ^ m) := by
    ext i
    simp
  rw [hfilt, kAryProj_sum ht]

theorem kAryPastProj_eq_zero_of_le {k m j : ℕ} (t : ℕ → A) (hj : k ^ m ≤ j) :
    kAryPastProj k t m j = 0 := by
  unfold kAryPastProj
  have hfilt : (Finset.range (k ^ m)).filter (fun i ↦ j ≤ i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    omega
  rw [hfilt, Finset.sum_empty]

theorem kAryFutureProj_eq_zero_of_le {k m j : ℕ} (t : ℕ → A) (hj : k ^ m ≤ j) :
    kAryFutureProj k t m j = 0 := by
  unfold kAryFutureProj
  have hfilt : (Finset.range (k ^ m)).filter (fun i ↦ i + j < k ^ m) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    omega
  rw [hfilt, Finset.sum_empty]

theorem kAryPastProj_mem_kAryCore (k : ℕ) (t : ℕ → A) (m j : ℕ) :
    kAryPastProj k t m j ∈ kAryCore k t :=
  sum_mem fun i hi ↦
    kAryProj_mem_kAryCore k t m i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)

theorem kAryFutureProj_mem_kAryCore (k : ℕ) (t : ℕ → A) (m j : ℕ) :
    kAryFutureProj k t m j ∈ kAryCore k t :=
  sum_mem fun i hi ↦
    kAryProj_mem_kAryCore k t m i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)

theorem star_kAryPastProj {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m j : ℕ) :
    star (kAryPastProj k t m j) = kAryPastProj k t m j := by
  unfold kAryPastProj
  rw [star_sum]
  exact Finset.sum_congr rfl fun i hi ↦
    (isProjection_kAryProj ht m i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).2.star_eq

theorem star_kAryFutureProj {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m j : ℕ) :
    star (kAryFutureProj k t m j) = kAryFutureProj k t m j := by
  unfold kAryFutureProj
  rw [star_sum]
  exact Finset.sum_congr rfl fun i hi ↦
    (isProjection_kAryProj ht m i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).2.star_eq

theorem kAryPastProj_mul {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m j l : ℕ) :
    kAryPastProj k t m j * kAryPastProj k t m l = kAryPastProj k t m (max j l) := by
  unfold kAryPastProj
  rw [Finset.sum_mul]
  trans (∑ i ∈ (Finset.range (k ^ m)).filter (fun i ↦ j ≤ i),
      if l ≤ i then kAryProj k t m i else 0)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < k ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Finset.mul_sum]
    by_cases hil : l ≤ i
    · rw [ite_eq_left hil, Finset.sum_eq_single i]
      · exact (isProjection_kAryProj ht m i hi_lt).1
      · intro r hr hne
        have hr_lt : r < k ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        exact kAryProj_mul_of_ne ht hi_lt hr_lt hne.symm
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hil⟩) hnot
    · rw [ite_eq_right hil]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < k ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hrl : l ≤ r := (Finset.mem_filter.mp hr).2
      exact kAryProj_mul_of_ne ht hi_lt hr_lt (by omega)
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, max_le_iff]
    tauto

theorem kAryFutureProj_mul {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m j l : ℕ) :
    kAryFutureProj k t m j * kAryFutureProj k t m l = kAryFutureProj k t m (max j l) := by
  unfold kAryFutureProj
  rw [Finset.sum_mul]
  trans (∑ i ∈ (Finset.range (k ^ m)).filter (fun i ↦ i + j < k ^ m),
      if i + l < k ^ m then kAryProj k t m i else 0)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < k ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Finset.mul_sum]
    by_cases hil : i + l < k ^ m
    · rw [ite_eq_left hil, Finset.sum_eq_single i]
      · exact (isProjection_kAryProj ht m i hi_lt).1
      · intro r hr hne
        have hr_lt : r < k ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        exact kAryProj_mul_of_ne ht hi_lt hr_lt hne.symm
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hil⟩) hnot
    · rw [ite_eq_right hil]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < k ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hrl : r + l < k ^ m := (Finset.mem_filter.mp hr).2
      exact kAryProj_mul_of_ne ht hi_lt hr_lt (by omega)
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi1, hi2⟩, hi3⟩
      exact ⟨hi1, by omega⟩
    · rintro ⟨hi1, hi2⟩
      exact ⟨⟨hi1, by omega⟩, by omega⟩

theorem isProjection_kAryPastProj {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m j : ℕ) :
    IsProjection (kAryPastProj k t m j) :=
  ⟨by rw [kAryPastProj_mul ht, max_self], star_kAryPastProj ht m j⟩

theorem isProjection_kAryFutureProj {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m j : ℕ) :
    IsProjection (kAryFutureProj k t m j) :=
  ⟨by rw [kAryFutureProj_mul ht, max_self], star_kAryFutureProj ht m j⟩

theorem commute_kAryPastProj {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m j l : ℕ) :
    Commute (kAryPastProj k t m j) (kAryPastProj k t m l) := by
  change kAryPastProj k t m j * kAryPastProj k t m l = kAryPastProj k t m l * kAryPastProj k t m j
  rw [kAryPastProj_mul ht, kAryPastProj_mul ht, max_comm]

theorem commute_kAryFutureProj {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m j l : ℕ) :
    Commute (kAryFutureProj k t m j) (kAryFutureProj k t m l) := by
  change kAryFutureProj k t m j * kAryFutureProj k t m l =
    kAryFutureProj k t m l * kAryFutureProj k t m j
  rw [kAryFutureProj_mul ht, kAryFutureProj_mul ht, max_comm]

/-- Successive difference `P_{m,j} - P_{m,j+1}` recovers the cell projection `kAryProj k t m j`. -/
theorem kAryPastProj_sub_succ {k m j : ℕ} (t : ℕ → A) (hj : j < k ^ m) :
    kAryPastProj k t m j - kAryPastProj k t m (j + 1) = kAryProj k t m j := by
  unfold kAryPastProj
  have hins : (Finset.range (k ^ m)).filter (fun i ↦ j ≤ i) =
      insert j ((Finset.range (k ^ m)).filter (fun i ↦ j + 1 ≤ i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have hnot : j ∉ (Finset.range (k ^ m)).filter (fun i ↦ j + 1 ≤ i) := by
    simp
  rw [hins, Finset.sum_insert hnot, add_sub_cancel_right]

/-- Level-`m` `k`-ary directed chain `∑ i < k^m - 1, V_{m,i} * V_{m,i+1}*`. -/
def kAryChain (k : ℕ) (t : ℕ → A) (m : ℕ) : A :=
  ∑ i ∈ Finset.range (k ^ m - 1), kAryIsom k t m i * star (kAryIsom k t m (i + 1))

theorem kAryChain_mem_dir {D : Submodule ℂ A} {k : ℕ} {t : ℕ → A}
    (ht : IsDirKSplitting D k t) (m : ℕ) :
    kAryChain k t m ∈ D :=
  D.sum_mem fun i hi ↦ ht.kAryUnit_mem m i (i + 1) (Nat.lt_succ_self i) (by
    have := Finset.mem_range.mp hi; omega)

theorem kAryChain_mem_kAryCore (k : ℕ) (t : ℕ → A) (m : ℕ) :
    kAryChain k t m ∈ kAryCore k t :=
  sum_mem fun i hi ↦ kAryUnit_mem_kAryCore k t m i (i + 1)
    (by have := Finset.mem_range.mp hi; omega) (by have := Finset.mem_range.mp hi; omega)

@[simp]
theorem kAryChain_zero (k : ℕ) (t : ℕ → A) : kAryChain k t 0 = 0 := by
  simp [kAryChain]

/-- Explicit power formula for `kAryChain k t m ^ r` when `1 ≤ r < k ^ m`. -/
theorem kAryChain_pow {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m r : ℕ)
    (hr : 1 ≤ r) (hrm : r < k ^ m) :
    kAryChain k t m ^ r =
      ∑ i ∈ Finset.range (k ^ m - r), kAryIsom k t m i * star (kAryIsom k t m (i + r)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp [kAryChain]
    | succ r =>
      have ih' := ih (by omega) (by omega)
      rw [pow_succ, ih', Finset.sum_mul]
      have hstep : ∀ i ∈ Finset.range (k ^ m - (r + 1)),
          kAryIsom k t m i * star (kAryIsom k t m (i + (r + 1))) * kAryChain k t m =
            if i < k ^ m - (r + 2) then
              kAryIsom k t m i * star (kAryIsom k t m (i + (r + 2)))
            else 0 := by
        intro i hi
        have hi_lt : i < k ^ m - (r + 1) := Finset.mem_range.mp hi
        unfold kAryChain
        rw [Finset.mul_sum]
        by_cases hlt : i < k ^ m - (r + 2)
        · rw [ite_eq_left hlt, Finset.sum_eq_single (i + (r + 1))]
          · have hidx : i + (r + 1) + 1 = i + (r + 2) := by omega
            calc
              kAryIsom k t m i * star (kAryIsom k t m (i + (r + 1))) *
                  (kAryIsom k t m (i + (r + 1)) * star (kAryIsom k t m (i + (r + 1) + 1)))
                = kAryIsom k t m i *
                    (star (kAryIsom k t m (i + (r + 1))) * kAryIsom k t m (i + (r + 1))) *
                    star (kAryIsom k t m (i + (r + 2))) := by
                      rw [hidx]; simp only [mul_assoc]
              _ = kAryIsom k t m i * star (kAryIsom k t m (i + (r + 2))) := by
                    rw [kAryIsom_star_mul ht m (i + (r + 1)) (by omega), mul_one]
          · intro j hj hne
            have hj_lt : j < k ^ m - 1 := Finset.mem_range.mp hj
            calc
              kAryIsom k t m i * star (kAryIsom k t m (i + (r + 1))) *
                  (kAryIsom k t m j * star (kAryIsom k t m (j + 1)))
                = kAryIsom k t m i * (star (kAryIsom k t m (i + (r + 1))) * kAryIsom k t m j) *
                    star (kAryIsom k t m (j + 1)) := by simp only [mul_assoc]
              _ = 0 := by
                    rw [kAryIsom_star_mul_of_ne ht m (i + (r + 1)) j (by omega) (by omega)
                      hne.symm, mul_zero, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [ite_eq_right hlt]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_lt : j < k ^ m - 1 := Finset.mem_range.mp hj
          calc
            kAryIsom k t m i * star (kAryIsom k t m (i + (r + 1))) *
                (kAryIsom k t m j * star (kAryIsom k t m (j + 1)))
              = kAryIsom k t m i * (star (kAryIsom k t m (i + (r + 1))) * kAryIsom k t m j) *
                  star (kAryIsom k t m (j + 1)) := by simp only [mul_assoc]
            _ = 0 := by
                  rw [kAryIsom_star_mul_of_ne ht m (i + (r + 1)) j (by omega) (by omega)
                    (by omega), mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
      have hfilt : (Finset.range (k ^ m - (r + 1))).filter (fun i ↦ i < k ^ m - (r + 2)) =
          Finset.range (k ^ m - (r + 2)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]

/-- `kAryChain k t m` is nilpotent of index `k ^ m`. -/
theorem kAryChain_pow_nilpotent {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    kAryChain k t m ^ (k ^ m) = 0 := by
  by_cases hkm0 : k ^ m = 0
  · have hnt : ¬ Nontrivial A := fun _ ↦ by
      have hk1 : 1 ≤ k := ht.one_le
      have hpos : 0 < k ^ m := pow_pos hk1 m
      omega
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _
  · by_cases hkm1 : k ^ m = 1
    · rw [hkm1, pow_one, kAryChain, hkm1]
      simp
    · have hkm2 : 2 ≤ k ^ m := by omega
      have hpow := kAryChain_pow ht m (k ^ m - 1) (by omega) (by omega)
      have hsub : k ^ m - (k ^ m - 1) = 1 := by omega
      rw [hsub, Finset.sum_range_one, zero_add] at hpow
      have hsucc : k ^ m = (k ^ m - 1) + 1 := by omega
      rw [hsucc, pow_succ, hpow]
      unfold kAryChain
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < k ^ m - 1 := Finset.mem_range.mp hj
      calc
        kAryIsom k t m 0 * star (kAryIsom k t m (k ^ m - 1)) *
            (kAryIsom k t m j * star (kAryIsom k t m (j + 1)))
          = kAryIsom k t m 0 *
              (star (kAryIsom k t m (k ^ m - 1)) * kAryIsom k t m j) *
              star (kAryIsom k t m (j + 1)) := by simp only [mul_assoc]
        _ = 0 := by
              rw [kAryIsom_star_mul_of_ne ht m (k ^ m - 1) j (by omega) (by omega)
                (by omega), mul_zero, zero_mul]

/-- Every power `kAryChain k t m ^ r` (`r < k ^ m`) is a partial isometry of unit norm. -/
theorem norm_kAryChain_pow [Nontrivial A] {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    {m r : ℕ} (hrm : r < k ^ m) :
    ‖kAryChain k t m ^ r‖ = 1 := by
  cases r with
  | zero => simp
  | succ r =>
    have hpow := kAryChain_pow ht m (r + 1) (Nat.succ_pos r) hrm
    let X : A := star (kAryChain k t m ^ (r + 1)) * kAryChain k t m ^ (r + 1)
    have hX_eq : X = ∑ i ∈ Finset.range (k ^ m - (r + 1)), kAryProj k t m (i + (r + 1)) := by
      change star (kAryChain k t m ^ (r + 1)) * kAryChain k t m ^ (r + 1) = _
      rw [hpow, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < k ^ m - (r + 1) := Finset.mem_range.mp hi
      rw [star_mul, star_star, Finset.mul_sum, Finset.sum_eq_single i]
      · calc
          kAryIsom k t m (i + (r + 1)) * star (kAryIsom k t m i) *
              (kAryIsom k t m i * star (kAryIsom k t m (i + (r + 1))))
            = kAryIsom k t m (i + (r + 1)) * (star (kAryIsom k t m i) * kAryIsom k t m i) *
                star (kAryIsom k t m (i + (r + 1))) := by simp only [mul_assoc]
          _ = kAryProj k t m (i + (r + 1)) := by
                rw [kAryIsom_star_mul ht m i (by omega), mul_one, kAryProj]
      · intro j hj hne
        have hj_lt : j < k ^ m - (r + 1) := Finset.mem_range.mp hj
        calc
          kAryIsom k t m (i + (r + 1)) * star (kAryIsom k t m i) *
              (kAryIsom k t m j * star (kAryIsom k t m (j + (r + 1))))
            = kAryIsom k t m (i + (r + 1)) * (star (kAryIsom k t m i) * kAryIsom k t m j) *
                star (kAryIsom k t m (j + (r + 1))) := by simp only [mul_assoc]
          _ = 0 := by
                rw [kAryIsom_star_mul_of_ne ht m i j (by omega) (by omega) hne.symm,
                  mul_zero, zero_mul]
      · intro hnot
        exact absurd hi hnot
    have hX_idem : X * X = X := by
      rw [hX_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < k ^ m - (r + 1) := Finset.mem_range.mp hi
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact (isProjection_kAryProj ht m (i + (r + 1)) (by omega)).1
      · intro j hj hne
        have hj_lt : j < k ^ m - (r + 1) := Finset.mem_range.mp hj
        exact kAryProj_mul_of_ne ht (by omega) (by omega) (by omega)
      · intro hnot
        exact absurd hi hnot
    have hX_star : star X = X := by
      change star (star (kAryChain k t m ^ (r + 1)) * kAryChain k t m ^ (r + 1)) = _
      rw [star_mul, star_star]
    have hX_ne : X ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u : A ↦ star (kAryIsom k t m (r + 1)) * u *
          kAryIsom k t m (r + 1)) h0
      simp only [mul_zero, zero_mul] at h1
      rw [hX_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single 0] at h1
      · have heq : star (kAryIsom k t m (r + 1)) * kAryProj k t m (0 + (r + 1)) *
            kAryIsom k t m (r + 1) = 1 := by
          rw [zero_add, kAryProj]
          calc
            star (kAryIsom k t m (r + 1)) * (kAryIsom k t m (r + 1) *
                star (kAryIsom k t m (r + 1))) * kAryIsom k t m (r + 1)
              = (star (kAryIsom k t m (r + 1)) * kAryIsom k t m (r + 1)) *
                  (star (kAryIsom k t m (r + 1)) * kAryIsom k t m (r + 1)) := by
                    simp only [mul_assoc]
            _ = 1 := by rw [kAryIsom_star_mul ht m (r + 1) hrm, mul_one]
        rw [heq] at h1
        exact one_ne_zero h1
      · intro j hj hne
        have hj_lt : j < k ^ m - (r + 1) := Finset.mem_range.mp hj
        rw [kAryProj]
        calc
          star (kAryIsom k t m (r + 1)) * (kAryIsom k t m (j + (r + 1)) *
              star (kAryIsom k t m (j + (r + 1)))) * kAryIsom k t m (r + 1)
            = (star (kAryIsom k t m (r + 1)) * kAryIsom k t m (j + (r + 1))) *
                star (kAryIsom k t m (j + (r + 1))) * kAryIsom k t m (r + 1) := by
                  simp only [mul_assoc]
          _ = 0 := by
                rw [kAryIsom_star_mul_of_ne ht m (r + 1) (j + (r + 1)) hrm (by omega)
                  (by omega), zero_mul, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hX_norm : ‖X‖ = ‖kAryChain k t m ^ (r + 1)‖ * ‖kAryChain k t m ^ (r + 1)‖ :=
      CStarRing.norm_star_mul_self
    have hX_sq : ‖X‖ * ‖X‖ = ‖X‖ := by
      calc
        ‖X‖ * ‖X‖ = ‖star X * X‖ := (CStarRing.norm_star_mul_self).symm
        _ = ‖X * X‖ := by rw [hX_star]
        _ = ‖X‖ := by rw [hX_idem]
    have hX_one : ‖X‖ = 1 :=
      mul_left_cancel₀ (norm_ne_zero_iff.mpr hX_ne) (by simpa [mul_one] using hX_sq)
    have hsq1 : ‖kAryChain k t m ^ (r + 1)‖ * ‖kAryChain k t m ^ (r + 1)‖ = 1 := by
      rw [← hX_norm, hX_one]
    nlinarith [norm_nonneg (kAryChain k t m ^ (r + 1))]

/-- Level-`m` `k`-ary causal time operator
`T_m = ∑ j < k^m, (kAryFutureProj k t m j - kAryPastProj k t m j)`. -/
def kAryCausalTimeOp (k : ℕ) (t : ℕ → A) (m : ℕ) : A :=
  ∑ j ∈ Finset.range (k ^ m), (kAryFutureProj k t m j - kAryPastProj k t m j)

theorem kAryCausalTimeOp_mem_kAryCore (k : ℕ) (t : ℕ → A) (m : ℕ) :
    kAryCausalTimeOp k t m ∈ kAryCore k t :=
  sum_mem fun j _ ↦ sub_mem (kAryFutureProj_mem_kAryCore k t m j)
    (kAryPastProj_mem_kAryCore k t m j)

theorem star_kAryCausalTimeOp {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    star (kAryCausalTimeOp k t m) = kAryCausalTimeOp k t m := by
  rw [kAryCausalTimeOp, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_sub, star_kAryFutureProj ht, star_kAryPastProj ht]

theorem isSelfAdjoint_kAryCausalTimeOp {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    IsSelfAdjoint (kAryCausalTimeOp k t m) :=
  star_kAryCausalTimeOp ht m

end GeneralKAryFiltration

section KAryFiltrationStates

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
theorem kFold_kAryPastProj_eq_future {k : ℕ} {t : ℕ → A} {ω : A →ₚ[ℂ] ℂ}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    (m j : ℕ) :
    ω (kAryPastProj k t m j) = ω (kAryFutureProj k t m j) := by
  unfold kAryPastProj kAryFutureProj
  rw [map_sum, map_sum]
  refine Finset.sum_bij (fun i _ ↦ k ^ m - 1 - i) ?_ ?_ ?_ ?_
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
    refine ⟨k ^ m - 1 - r,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro i hi
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [kFold_kAryProj ht h1 hω m i hi', kFold_kAryProj ht h1 hω m (k ^ m - 1 - i) (by omega)]

omit [StarOrderedRing A] in
/-- Every `k`-fold invariant state assigns mean causal time `0` to `kAryCausalTimeOp k t m`. -/
theorem kFold_kAryCausalTimeOp {k : ℕ} {t : ℕ → A} {ω : A →ₚ[ℂ] ℂ}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    (m : ℕ) :
    ω (kAryCausalTimeOp k t m) = 0 := by
  unfold kAryCausalTimeOp
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_sub, kFold_kAryPastProj_eq_future ht h1 hω m j, sub_self]

end KAryFiltrationStates

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Any `signAut`-even observable generates a strictly proper C⋆-subalgebra of `B.Alg`. -/
theorem elemental_ne_top_of_signAut_eq_self {x : B.Alg} (hx : B.signAut x = x) :
    StarAlgebra.elemental ℂ x ≠ ⊤ := by
  intro htop
  let S : StarSubalgebra ℂ B.Alg :=
    { carrier := { u : B.Alg | B.signAut u = u }
      mul_mem' := fun {a b} ha hb ↦ by change B.signAut (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one B.signAut
      add_mem' := fun {a b} ha hb ↦ by change B.signAut (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero B.signAut
      algebraMap_mem' := fun c ↦ by
        change B.signAut (algebraMap ℂ B.Alg c) = algebraMap ℂ B.Alg c
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      star_mem' := fun {a} ha ↦ by change B.signAut (star a) = star a; rw [map_star, ha] }
  have hS_closed : IsClosed (S : Set B.Alg) :=
    isClosed_eq B.signAut_isometry.continuous continuous_id
  have hadj : StarAlgebra.adjoin ℂ ({x} : Set B.Alg) ≤ S := by
    rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hx
  have hle : StarAlgebra.elemental ℂ x ≤ S :=
    StarSubalgebra.topologicalClosure_minimal hadj hS_closed
  rcases B.exists_signAut_odd_mem_dir with ⟨y, _, hne, hodd⟩
  have hfix : B.signAut y = y := hle (by rw [htop]; trivial)
  have h2 : (2 : ℂ) • y = 0 := by
    rw [two_smul]
    calc
      y + y = B.signAut y + y := by rw [hfix]
      _ = -y + y := by rw [hodd]
      _ = 0 := neg_add_cancel y
  exact hne ((smul_eq_zero.mp h2).resolve_left (by norm_num))

section SplittingFiltration

variable {B} {s₁ s₂ : B.Alg}

theorem kAryChain_pairTuple_one :
    kAryChain 2 (pairTuple s₁ s₂) 1 = s₁ * star s₂ := by
  simp [kAryChain, kAryIsom, pairTuple]

theorem flipAut_kAryPastProj_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) (m j : ℕ) :
    B.flipAut (kAryPastProj 2 (pairTuple s₁ s₂) m j) =
      kAryFutureProj 2 (pairTuple s₁ s₂) m j := by
  unfold kAryPastProj kAryFutureProj
  rw [map_sum]
  refine Finset.sum_bij (fun i _ ↦ 2 ^ m - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi1, hi2⟩
    have hi' := Finset.mem_range.mp hi1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    omega
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr1, hr2⟩
    have hr' := Finset.mem_range.mp hr1
    refine ⟨2 ^ m - 1 - r,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro i hi
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact flipAut_kAryProj_pairTuple hs m i hi'

theorem flipAut_kAryFutureProj_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) (m j : ℕ) :
    B.flipAut (kAryFutureProj 2 (pairTuple s₁ s₂) m j) =
      kAryPastProj 2 (pairTuple s₁ s₂) m j := by
  rw [← flipAut_kAryPastProj_pairTuple hs m j, B.flipAut_flipAut]

theorem flipAut_kAryChain_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) (m : ℕ) :
    B.flipAut (kAryChain 2 (pairTuple s₁ s₂) m) = star (kAryChain 2 (pairTuple s₁ s₂) m) := by
  unfold kAryChain
  rw [map_sum, star_sum]
  refine Finset.sum_bij (fun i _ ↦ 2 ^ m - 2 - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.mp hi₁
    have h2 := Finset.mem_range.mp hi₂
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨2 ^ m - 2 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hidx1 : 2 ^ m - 1 - i = 2 ^ m - 2 - i + 1 := by omega
    have hidx2 : 2 ^ m - 1 - (i + 1) = 2 ^ m - 2 - i := by omega
    rw [map_mul, map_star, flipAut_kAryIsom_pairTuple hs m i (by omega),
      flipAut_kAryIsom_pairTuple hs m (i + 1) (by omega), star_mul, star_star, hidx1, hidx2]

theorem signAut_kAryChain_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) (m : ℕ) :
    B.signAut (kAryChain 2 (pairTuple s₁ s₂) m) = kAryChain 2 (pairTuple s₁ s₂) m :=
  signAut_eq_self_of_mem_kAryCore_pairTuple hs (kAryChain_mem_kAryCore 2 (pairTuple s₁ s₂) m)

theorem flipAut_kAryCausalTimeOp_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) (m : ℕ) :
    B.flipAut (kAryCausalTimeOp 2 (pairTuple s₁ s₂) m) =
      -kAryCausalTimeOp 2 (pairTuple s₁ s₂) m := by
  rw [kAryCausalTimeOp, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sub, flipAut_kAryFutureProj_pairTuple hs, flipAut_kAryPastProj_pairTuple hs, neg_sub]

theorem signAut_kAryCausalTimeOp_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) (m : ℕ) :
    B.signAut (kAryCausalTimeOp 2 (pairTuple s₁ s₂) m) =
      kAryCausalTimeOp 2 (pairTuple s₁ s₂) m :=
  signAut_eq_self_of_mem_kAryCore_pairTuple hs (kAryCausalTimeOp_mem_kAryCore 2 (pairTuple s₁ s₂) m)

theorem elemental_kAryCausalTimeOp_ne_top (hs : B.IsRecursiveSplitting s₁ s₂) (m : ℕ) :
    StarAlgebra.elemental ℂ (kAryCausalTimeOp 2 (pairTuple s₁ s₂) m) ≠ ⊤ :=
  B.elemental_ne_top_of_signAut_eq_self (signAut_kAryCausalTimeOp_pairTuple hs m)

end SplittingFiltration

end BoundedSystem
