module

public import BoundedSystem.States

/-!
This module develops the dyadic causal filtration, directed chains, and causal time operators on any
`BoundedSystem` `B`:

- Nested past and future dyadic filtrations `B.dyadicPastProj k j` and `B.dyadicFutureProj k j` at
  resolution scale `k : ℕ`, satisfying `1 = P_{k,0} ≥ P_{k,1} ≥ ⋯ ≥ P_{k,2^k} = 0`, commuting
  pairwise, swapped by `B.flipAut`, fixed by `B.signAut`, and lying in `B.dyadicCore`.
- Directed chain `B.dyadicChain k = ∑ i < 2^k - 1, V_{k,i} * V_{k,i+1}*` in `B.Dir ∩ B.dyadicCore`,
  nilpotent of index `2 ^ k`, reversed by `B.flipAut`, fixed by `B.signAut`, and having unit norm on
  all powers `m < 2 ^ k`.
- Scale-`k` causal time operator
  `B.causalTimeOp k = ∑ j < 2^k, (B.dyadicFutureProj k j - B.dyadicPastProj k j)`, self-adjoint,
  `flipAut`-odd, `signAut`-even, vanishing in `B.vacuum`, and generating a strictly proper
  subalgebra of `B.Alg`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Past dyadic filtration projection at scale `k` and threshold `j`, summing `B.dyadicProj k i`
over `j ≤ i < 2 ^ k`. -/
noncomputable def dyadicPastProj (k j : ℕ) : B.Alg :=
  ∑ i ∈ (Finset.range (2 ^ k)).filter (fun i ↦ j ≤ i), B.dyadicProj k i

/-- Future dyadic filtration projection at scale `k` and threshold `j`, given by the causal reversal
of `B.dyadicPastProj k j`. -/
noncomputable def dyadicFutureProj (k j : ℕ) : B.Alg :=
  B.flipAut (B.dyadicPastProj k j)

@[simp]
theorem dyadicPastProj_zero (k : ℕ) : B.dyadicPastProj k 0 = 1 := by
  unfold dyadicPastProj
  have hfilt : (Finset.range (2 ^ k)).filter (fun i ↦ 0 ≤ i) = Finset.range (2 ^ k) := by
    ext i
    simp
  rw [hfilt, B.dyadicProj_sum]

@[simp]
theorem dyadicFutureProj_zero (k : ℕ) : B.dyadicFutureProj k 0 = 1 := by
  rw [dyadicFutureProj, B.dyadicPastProj_zero, map_one]

theorem dyadicPastProj_eq_zero_of_le {k j : ℕ} (hj : 2 ^ k ≤ j) :
    B.dyadicPastProj k j = 0 := by
  unfold dyadicPastProj
  have hfilt : (Finset.range (2 ^ k)).filter (fun i ↦ j ≤ i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    omega
  rw [hfilt, Finset.sum_empty]

theorem dyadicFutureProj_eq_zero_of_le {k j : ℕ} (hj : 2 ^ k ≤ j) :
    B.dyadicFutureProj k j = 0 := by
  rw [dyadicFutureProj, B.dyadicPastProj_eq_zero_of_le hj, map_zero]

theorem dyadicPastProj_mem_dyadicCore (k j : ℕ) : B.dyadicPastProj k j ∈ B.dyadicCore :=
  sum_mem fun i hi ↦
    B.dyadicProj_mem_dyadicCore k i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)

theorem dyadicFutureProj_mem_dyadicCore (k j : ℕ) : B.dyadicFutureProj k j ∈ B.dyadicCore :=
  B.flipAut_mem_dyadicCore (B.dyadicPastProj_mem_dyadicCore k j)

@[simp]
theorem star_dyadicPastProj (k j : ℕ) : star (B.dyadicPastProj k j) = B.dyadicPastProj k j := by
  unfold dyadicPastProj
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (B.isProjection_dyadicProj k i).2.star_eq

@[simp]
theorem star_dyadicFutureProj (k j : ℕ) :
    star (B.dyadicFutureProj k j) = B.dyadicFutureProj k j := by
  rw [dyadicFutureProj, ← map_star, B.star_dyadicPastProj]

@[simp]
theorem flipAut_dyadicPastProj (k j : ℕ) :
    B.flipAut (B.dyadicPastProj k j) = B.dyadicFutureProj k j :=
  rfl

@[simp]
theorem flipAut_dyadicFutureProj (k j : ℕ) :
    B.flipAut (B.dyadicFutureProj k j) = B.dyadicPastProj k j :=
  B.flipAut_flipAut _

@[simp]
theorem signAut_dyadicPastProj (k j : ℕ) :
    B.signAut (B.dyadicPastProj k j) = B.dyadicPastProj k j :=
  B.signAut_eq_self_of_mem_dyadicCore (B.dyadicPastProj_mem_dyadicCore k j)

@[simp]
theorem signAut_dyadicFutureProj (k j : ℕ) :
    B.signAut (B.dyadicFutureProj k j) = B.dyadicFutureProj k j :=
  B.signAut_eq_self_of_mem_dyadicCore (B.dyadicFutureProj_mem_dyadicCore k j)

theorem dyadicPastProj_mul (k j l : ℕ) :
    B.dyadicPastProj k j * B.dyadicPastProj k l = B.dyadicPastProj k (max j l) := by
  unfold dyadicPastProj
  rw [Finset.sum_mul]
  trans (∑ i ∈ (Finset.range (2 ^ k)).filter (fun i ↦ j ≤ i),
      if l ≤ i then B.dyadicProj k i else 0)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Finset.mul_sum]
    by_cases hil : l ≤ i
    · rw [ite_eq_left hil, Finset.sum_eq_single i]
      · exact (B.isProjection_dyadicProj k i).1
      · intro r hr hne
        have hr_lt : r < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        exact B.dyadicProj_mul_of_ne hi_lt hr_lt hne.symm
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hil⟩) hnot
    · rw [ite_eq_right hil]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hrl : l ≤ r := (Finset.mem_filter.mp hr).2
      exact B.dyadicProj_mul_of_ne hi_lt hr_lt (by omega)
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, max_le_iff]
    tauto

theorem dyadicPastProj_mul_self (k j : ℕ) :
    B.dyadicPastProj k j * B.dyadicPastProj k j = B.dyadicPastProj k j := by
  rw [B.dyadicPastProj_mul, max_self]

theorem dyadicFutureProj_mul (k j l : ℕ) :
    B.dyadicFutureProj k j * B.dyadicFutureProj k l = B.dyadicFutureProj k (max j l) := by
  rw [dyadicFutureProj, dyadicFutureProj, dyadicFutureProj, ← map_mul, B.dyadicPastProj_mul]

theorem dyadicFutureProj_mul_self (k j : ℕ) :
    B.dyadicFutureProj k j * B.dyadicFutureProj k j = B.dyadicFutureProj k j := by
  rw [B.dyadicFutureProj_mul, max_self]

theorem isProjection_dyadicPastProj (k j : ℕ) : IsProjection (B.dyadicPastProj k j) :=
  ⟨B.dyadicPastProj_mul_self k j, B.star_dyadicPastProj k j⟩

theorem isProjection_dyadicFutureProj (k j : ℕ) : IsProjection (B.dyadicFutureProj k j) :=
  ⟨B.dyadicFutureProj_mul_self k j, B.star_dyadicFutureProj k j⟩

theorem dyadicPastProj_mul_of_le {k j l : ℕ} (h : j ≤ l) :
    B.dyadicPastProj k j * B.dyadicPastProj k l = B.dyadicPastProj k l := by
  rw [B.dyadicPastProj_mul, max_eq_right h]

theorem dyadicFutureProj_mul_of_le {k j l : ℕ} (h : j ≤ l) :
    B.dyadicFutureProj k j * B.dyadicFutureProj k l = B.dyadicFutureProj k l := by
  rw [B.dyadicFutureProj_mul, max_eq_right h]

theorem commute_dyadicPastProj (k j l : ℕ) :
    Commute (B.dyadicPastProj k j) (B.dyadicPastProj k l) := by
  change B.dyadicPastProj k j * B.dyadicPastProj k l = B.dyadicPastProj k l * B.dyadicPastProj k j
  rw [B.dyadicPastProj_mul, B.dyadicPastProj_mul, max_comm]

theorem commute_dyadicFutureProj (k j l : ℕ) :
    Commute (B.dyadicFutureProj k j) (B.dyadicFutureProj k l) := by
  change B.dyadicFutureProj k j * B.dyadicFutureProj k l =
    B.dyadicFutureProj k l * B.dyadicFutureProj k j
  rw [B.dyadicFutureProj_mul, B.dyadicFutureProj_mul, max_comm]

/-- Successive difference `P_{k,j} - P_{k,j+1}` recovers the dyadic slice `B.dyadicProj k j` for
`j < 2 ^ k`. -/
theorem dyadicPastProj_sub_succ {k j : ℕ} (hj : j < 2 ^ k) :
    B.dyadicPastProj k j - B.dyadicPastProj k (j + 1) = B.dyadicProj k j := by
  unfold dyadicPastProj
  have hins : (Finset.range (2 ^ k)).filter (fun i ↦ j ≤ i) =
      insert j ((Finset.range (2 ^ k)).filter (fun i ↦ j + 1 ≤ i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have hnot : j ∉ (Finset.range (2 ^ k)).filter (fun i ↦ j + 1 ≤ i) := by
    simp
  rw [hins, Finset.sum_insert hnot, add_sub_cancel_right]

/-- Scale-`k` directed chain `∑ i < 2^k - 1, V_{k,i} * V_{k,i+1}*` inside `B.Dir`. -/
noncomputable def dyadicChain (k : ℕ) : B.Alg :=
  ∑ i ∈ Finset.range (2 ^ k - 1), B.dyadicIsom k i * star (B.dyadicIsom k (i + 1))

theorem dyadicChain_mem_dir (k : ℕ) : B.dyadicChain k ∈ B.Dir :=
  B.Dir.sum_mem fun i hi ↦ B.dyadicUnit_mem_dir k i (i + 1) (Nat.lt_succ_self i) (by
    have := Finset.mem_range.mp hi; omega)

theorem dyadicChain_mem_dyadicCore (k : ℕ) : B.dyadicChain k ∈ B.dyadicCore :=
  sum_mem fun i hi ↦ B.dyadicUnit_mem_dyadicCore k i (i + 1)
    (by have := Finset.mem_range.mp hi; omega) (by have := Finset.mem_range.mp hi; omega)

@[simp]
theorem dyadicChain_zero : B.dyadicChain 0 = 0 := by
  simp [dyadicChain]

theorem dyadicChain_one : B.dyadicChain 1 = B.splitLeft * star B.splitRight := by
  simp [dyadicChain, dyadicIsom]

/-- Causal reversal `B.flipAut` maps `B.dyadicChain k` onto its adjoint. -/
@[simp]
theorem flipAut_dyadicChain (k : ℕ) :
    B.flipAut (B.dyadicChain k) = star (B.dyadicChain k) := by
  unfold dyadicChain
  rw [map_sum, star_sum]
  refine Finset.sum_bij (fun i _ ↦ 2 ^ k - 2 - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.mp hi₁
    have h2 := Finset.mem_range.mp hi₂
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨2 ^ k - 2 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hidx1 : 2 ^ k - 1 - i = 2 ^ k - 2 - i + 1 := by omega
    have hidx2 : 2 ^ k - 1 - (i + 1) = 2 ^ k - 2 - i := by omega
    rw [map_mul, map_star, B.flipAut_dyadicIsom k i (by omega),
      B.flipAut_dyadicIsom k (i + 1) (by omega), star_mul, star_star, hidx1, hidx2]

/-- `B.signAut` fixes `B.dyadicChain k` at every resolution scale `k`. -/
@[simp]
theorem signAut_dyadicChain (k : ℕ) :
    B.signAut (B.dyadicChain k) = B.dyadicChain k :=
  B.signAut_eq_self_of_mem_dyadicCore (B.dyadicChain_mem_dyadicCore k)

/-- Explicit power formula for `B.dyadicChain k ^ m` when `1 ≤ m < 2 ^ k`. -/
theorem dyadicChain_pow (k m : ℕ) (hm : 1 ≤ m) (hmk : m < 2 ^ k) :
    B.dyadicChain k ^ m =
      ∑ i ∈ Finset.range (2 ^ k - m), B.dyadicIsom k i * star (B.dyadicIsom k (i + m)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [dyadicChain]
    | succ m =>
      have ih' := ih (by omega) (by omega)
      rw [pow_succ, ih', Finset.sum_mul]
      have hstep : ∀ i ∈ Finset.range (2 ^ k - (m + 1)),
          B.dyadicIsom k i * star (B.dyadicIsom k (i + (m + 1))) * B.dyadicChain k =
            if i < 2 ^ k - (m + 2) then
              B.dyadicIsom k i * star (B.dyadicIsom k (i + (m + 2)))
            else 0 := by
        intro i hi
        have hi_lt : i < 2 ^ k - (m + 1) := Finset.mem_range.mp hi
        unfold dyadicChain
        rw [Finset.mul_sum]
        by_cases hlt : i < 2 ^ k - (m + 2)
        · rw [ite_eq_left hlt, Finset.sum_eq_single (i + (m + 1))]
          · have hidx : i + (m + 1) + 1 = i + (m + 2) := by omega
            calc
              B.dyadicIsom k i * star (B.dyadicIsom k (i + (m + 1))) *
                  (B.dyadicIsom k (i + (m + 1)) * star (B.dyadicIsom k (i + (m + 1) + 1)))
                = B.dyadicIsom k i *
                    (star (B.dyadicIsom k (i + (m + 1))) * B.dyadicIsom k (i + (m + 1))) *
                    star (B.dyadicIsom k (i + (m + 2))) := by
                      rw [hidx]; simp only [mul_assoc]
              _ = B.dyadicIsom k i * star (B.dyadicIsom k (i + (m + 2))) := by
                    rw [B.dyadicIsom_star_mul, mul_one]
          · intro j hj hne
            have hj_lt : j < 2 ^ k - 1 := Finset.mem_range.mp hj
            calc
              B.dyadicIsom k i * star (B.dyadicIsom k (i + (m + 1))) *
                  (B.dyadicIsom k j * star (B.dyadicIsom k (j + 1)))
                = B.dyadicIsom k i * (star (B.dyadicIsom k (i + (m + 1))) * B.dyadicIsom k j) *
                    star (B.dyadicIsom k (j + 1)) := by simp only [mul_assoc]
              _ = 0 := by
                    rw [B.dyadicIsom_star_mul_of_ne k (i + (m + 1)) j (by omega) (by omega)
                      hne.symm, mul_zero, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [ite_eq_right hlt]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_lt : j < 2 ^ k - 1 := Finset.mem_range.mp hj
          calc
            B.dyadicIsom k i * star (B.dyadicIsom k (i + (m + 1))) *
                (B.dyadicIsom k j * star (B.dyadicIsom k (j + 1)))
              = B.dyadicIsom k i * (star (B.dyadicIsom k (i + (m + 1))) * B.dyadicIsom k j) *
                  star (B.dyadicIsom k (j + 1)) := by simp only [mul_assoc]
            _ = 0 := by
                  rw [B.dyadicIsom_star_mul_of_ne k (i + (m + 1)) j (by omega) (by omega)
                    (by omega), mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
      have hfilt : (Finset.range (2 ^ k - (m + 1))).filter (fun i ↦ i < 2 ^ k - (m + 2)) =
          Finset.range (2 ^ k - (m + 2)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]

/-- `B.dyadicChain k` is nilpotent of index `2 ^ k`. -/
theorem dyadicChain_pow_nilpotent (k : ℕ) : B.dyadicChain k ^ (2 ^ k) = 0 := by
  cases k with
  | zero => simp [dyadicChain]
  | succ k =>
    have hpos : 1 ≤ 2 ^ (k + 1) - 1 := by
      have : 2 ≤ 2 ^ (k + 1) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      omega
    have hlt : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := by omega
    have hpow := B.dyadicChain_pow (k + 1) (2 ^ (k + 1) - 1) hpos hlt
    have hsub : 2 ^ (k + 1) - (2 ^ (k + 1) - 1) = 1 := by omega
    rw [hsub, Finset.sum_range_one, zero_add] at hpow
    have hsucc : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
    rw [hsucc, pow_succ, hpow]
    unfold dyadicChain
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < 2 ^ (k + 1) - 1 := Finset.mem_range.mp hj
    calc
      B.dyadicIsom (k + 1) 0 * star (B.dyadicIsom (k + 1) (2 ^ (k + 1) - 1)) *
          (B.dyadicIsom (k + 1) j * star (B.dyadicIsom (k + 1) (j + 1)))
        = B.dyadicIsom (k + 1) 0 *
            (star (B.dyadicIsom (k + 1) (2 ^ (k + 1) - 1)) * B.dyadicIsom (k + 1) j) *
            star (B.dyadicIsom (k + 1) (j + 1)) := by simp only [mul_assoc]
      _ = 0 := by
            rw [B.dyadicIsom_star_mul_of_ne (k + 1) (2 ^ (k + 1) - 1) j (by omega) (by omega)
              (by omega), mul_zero, zero_mul]

/-- Every power `B.dyadicChain k ^ m` (`m < 2 ^ k`) is a partial isometry of unit norm. -/
theorem norm_dyadicChain_pow {k m : ℕ} (hmk : m < 2 ^ k) :
    ‖B.dyadicChain k ^ m‖ = 1 := by
  cases m with
  | zero => simp
  | succ m =>
    have hpow := B.dyadicChain_pow k (m + 1) (Nat.succ_pos m) hmk
    let X : B.Alg := star (B.dyadicChain k ^ (m + 1)) * B.dyadicChain k ^ (m + 1)
    have hX_eq : X = ∑ i ∈ Finset.range (2 ^ k - (m + 1)), B.dyadicProj k (i + (m + 1)) := by
      change star (B.dyadicChain k ^ (m + 1)) * B.dyadicChain k ^ (m + 1) = _
      rw [hpow, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < 2 ^ k - (m + 1) := Finset.mem_range.mp hi
      rw [star_mul, star_star, Finset.mul_sum, Finset.sum_eq_single i]
      · calc
          B.dyadicIsom k (i + (m + 1)) * star (B.dyadicIsom k i) *
              (B.dyadicIsom k i * star (B.dyadicIsom k (i + (m + 1))))
            = B.dyadicIsom k (i + (m + 1)) * (star (B.dyadicIsom k i) * B.dyadicIsom k i) *
                star (B.dyadicIsom k (i + (m + 1))) := by simp only [mul_assoc]
          _ = B.dyadicProj k (i + (m + 1)) := by rw [B.dyadicIsom_star_mul, mul_one, dyadicProj]
      · intro j hj hne
        have hj_lt : j < 2 ^ k - (m + 1) := Finset.mem_range.mp hj
        calc
          B.dyadicIsom k (i + (m + 1)) * star (B.dyadicIsom k i) *
              (B.dyadicIsom k j * star (B.dyadicIsom k (j + (m + 1))))
            = B.dyadicIsom k (i + (m + 1)) * (star (B.dyadicIsom k i) * B.dyadicIsom k j) *
                star (B.dyadicIsom k (j + (m + 1))) := by simp only [mul_assoc]
          _ = 0 := by
                rw [B.dyadicIsom_star_mul_of_ne k i j (by omega) (by omega) hne.symm,
                  mul_zero, zero_mul]
      · intro hnot
        exact absurd hi hnot
    have hX_idem : X * X = X := by
      rw [hX_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < 2 ^ k - (m + 1) := Finset.mem_range.mp hi
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact (B.isProjection_dyadicProj k (i + (m + 1))).1
      · intro j hj hne
        have hj_lt : j < 2 ^ k - (m + 1) := Finset.mem_range.mp hj
        exact B.dyadicProj_mul_of_ne (by omega) (by omega) (by omega)
      · intro hnot
        exact absurd hi hnot
    have hX_star : star X = X := by
      change star (star (B.dyadicChain k ^ (m + 1)) * B.dyadicChain k ^ (m + 1)) = _
      rw [star_mul, star_star]
    have hX_ne : X ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u : B.Alg ↦ star (B.dyadicIsom k (m + 1)) * u *
          B.dyadicIsom k (m + 1)) h0
      simp only [mul_zero, zero_mul] at h1
      rw [hX_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single 0] at h1
      · have heq : star (B.dyadicIsom k (m + 1)) * B.dyadicProj k (0 + (m + 1)) *
            B.dyadicIsom k (m + 1) = 1 := by
          rw [zero_add, dyadicProj]
          calc
            star (B.dyadicIsom k (m + 1)) * (B.dyadicIsom k (m + 1) *
                star (B.dyadicIsom k (m + 1))) * B.dyadicIsom k (m + 1)
              = (star (B.dyadicIsom k (m + 1)) * B.dyadicIsom k (m + 1)) *
                  (star (B.dyadicIsom k (m + 1)) * B.dyadicIsom k (m + 1)) := by
                    simp only [mul_assoc]
            _ = 1 := by rw [B.dyadicIsom_star_mul, mul_one]
        rw [heq] at h1
        exact one_ne_zero h1
      · intro j hj hne
        have hj_lt : j < 2 ^ k - (m + 1) := Finset.mem_range.mp hj
        rw [dyadicProj]
        calc
          star (B.dyadicIsom k (m + 1)) * (B.dyadicIsom k (j + (m + 1)) *
              star (B.dyadicIsom k (j + (m + 1)))) * B.dyadicIsom k (m + 1)
            = (star (B.dyadicIsom k (m + 1)) * B.dyadicIsom k (j + (m + 1))) *
                star (B.dyadicIsom k (j + (m + 1))) * B.dyadicIsom k (m + 1) := by
                  simp only [mul_assoc]
          _ = 0 := by
                rw [B.dyadicIsom_star_mul_of_ne k (m + 1) (j + (m + 1)) (by omega) (by omega)
                  (by omega), zero_mul, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hX_norm : ‖X‖ = ‖B.dyadicChain k ^ (m + 1)‖ * ‖B.dyadicChain k ^ (m + 1)‖ :=
      CStarRing.norm_star_mul_self
    have hX_sq : ‖X‖ * ‖X‖ = ‖X‖ := by
      calc
        ‖X‖ * ‖X‖ = ‖star X * X‖ := (CStarRing.norm_star_mul_self).symm
        _ = ‖X * X‖ := by rw [hX_star]
        _ = ‖X‖ := by rw [hX_idem]
    have hX_one : ‖X‖ = 1 :=
      mul_left_cancel₀ (norm_ne_zero_iff.mpr hX_ne) (by simpa [mul_one] using hX_sq)
    have hsq1 : ‖B.dyadicChain k ^ (m + 1)‖ * ‖B.dyadicChain k ^ (m + 1)‖ = 1 := by
      rw [← hX_norm, hX_one]
    nlinarith [norm_nonneg (B.dyadicChain k ^ (m + 1))]

/-- Scale-`k` causal time operator
`T_k = ∑ j < 2^k, (B.dyadicFutureProj k j - B.dyadicPastProj k j)`. -/
noncomputable def causalTimeOp (k : ℕ) : B.Alg :=
  ∑ j ∈ Finset.range (2 ^ k), (B.dyadicFutureProj k j - B.dyadicPastProj k j)

theorem causalTimeOp_mem_dyadicCore (k : ℕ) : B.causalTimeOp k ∈ B.dyadicCore :=
  sum_mem fun j _ ↦ sub_mem (B.dyadicFutureProj_mem_dyadicCore k j)
    (B.dyadicPastProj_mem_dyadicCore k j)

@[simp]
theorem star_causalTimeOp (k : ℕ) : star (B.causalTimeOp k) = B.causalTimeOp k := by
  rw [causalTimeOp, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_sub, B.star_dyadicFutureProj, B.star_dyadicPastProj]

theorem isSelfAdjoint_causalTimeOp (k : ℕ) : IsSelfAdjoint (B.causalTimeOp k) :=
  B.star_causalTimeOp k

/-- `B.causalTimeOp k` reverses sign under `B.flipAut`. -/
@[simp]
theorem flipAut_causalTimeOp (k : ℕ) : B.flipAut (B.causalTimeOp k) = -B.causalTimeOp k := by
  rw [causalTimeOp, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sub, B.flipAut_dyadicFutureProj, B.flipAut_dyadicPastProj, neg_sub]

/-- `B.causalTimeOp k` is invariant under `B.signAut`. -/
@[simp]
theorem signAut_causalTimeOp (k : ℕ) : B.signAut (B.causalTimeOp k) = B.causalTimeOp k :=
  B.signAut_eq_self_of_mem_dyadicCore (B.causalTimeOp_mem_dyadicCore k)

/-- The vacuum assigns mean causal time `0` at every scale `k`. -/
theorem vacuum_causalTimeOp (k : ℕ) : B.vacuum (B.causalTimeOp k) = 0 :=
  B.vacuum_eq_zero_of_flipAut_odd (B.flipAut_causalTimeOp k)

/-- `B.causalTimeOp k` generates a strictly proper subalgebra of `B.Alg` at every scale `k`. -/
theorem elemental_causalTimeOp_ne_top (k : ℕ) :
    StarAlgebra.elemental ℂ (B.causalTimeOp k) ≠ ⊤ := by
  intro htop
  have hadj : StarAlgebra.adjoin ℂ ({B.causalTimeOp k} : Set B.Alg) ≤ B.dyadicCore := by
    rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact B.causalTimeOp_mem_dyadicCore k
  have hle : StarAlgebra.elemental ℂ (B.causalTimeOp k) ≤ B.dyadicCore :=
    StarSubalgebra.topologicalClosure_minimal hadj B.dyadicCore_closed
  rcases B.exists_signAut_odd_mem_dir with ⟨x, _, hne, hodd⟩
  have hx_core : x ∈ B.dyadicCore := hle (by rw [htop]; trivial)
  have hfix : B.signAut x = x := B.signAut_eq_self_of_mem_dyadicCore hx_core
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    calc
      x + x = B.signAut x + x := by rw [hfix]
      _ = -x + x := by rw [hodd]
      _ = 0 := neg_add_cancel x
  exact hne ((smul_eq_zero.mp h2).resolve_left (by norm_num))

end BoundedSystem
