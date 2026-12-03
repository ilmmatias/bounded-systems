module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet
public import BoundedSystem.CausalGrowth

/-!
This module proves algebraic causal cutoffs, orthogonal-projection locality, and `k`-ary chart
step-distance:

- Adjoint commutator operator `adOp H X = H * X - X * H`, iterated norm bounds, Klein-4 symmetry of
  `adOp`, nilpotent commutator cutoff `(adOp x ^ (2 * d - 1)) y = 0`, and its `kAryChain k t m`
  specialization.
- Observables localized on orthogonal projections (`P * Q = 0`), and in particular disjoint regions
  of `kAryNet ht m`, commute and remain invariant under localized Heisenberg dynamics.
- Level-`m` `k`-ary chart coupling `kAryCausallyCoupled k t m r I J`, minimal step-distance
  `kAryCausalDist ht m I J ≤ k ^ m` via `uniqueChoose`, and signal-cone vanishing for corner
  observables.
-/

@[expose] public section

universe u

section AdjointDerivationBounds

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def adOp (H : A) : A →ₗ[ℂ] A where
  toFun X := H * X - X * H
  map_add' X Y := by
    rw [mul_add, add_mul]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

@[simp]
theorem adOp_apply (H X : A) : adOp H X = H * X - X * H :=
  rfl

theorem norm_adOp_le (H X : A) : ‖adOp H X‖ ≤ 2 * ‖H‖ * ‖X‖ := by
  calc
    ‖H * X - X * H‖ ≤ ‖H * X‖ + ‖X * H‖ := norm_sub_le _ _
    _ ≤ ‖H‖ * ‖X‖ + ‖X‖ * ‖H‖ := add_le_add (norm_mul_le H X) (norm_mul_le X H)
    _ = 2 * ‖H‖ * ‖X‖ := by ring

theorem norm_adOp_pow_le (H X : A) (k : ℕ) :
    ‖(adOp H ^ k) X‖ ≤ (2 * ‖H‖) ^ k * ‖X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc
      ‖adOp H ((adOp H ^ k) X)‖ ≤ 2 * ‖H‖ * ‖(adOp H ^ k) X‖ := norm_adOp_le H _
      _ ≤ 2 * ‖H‖ * ((2 * ‖H‖) ^ k * ‖X‖) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * ‖H‖) ^ (k + 1) * ‖X‖ := by rw [pow_succ']; ring

theorem adOp_pow_eq_zero_of_commute {H X : A} (hcomm : Commute H X) (k : ℕ) :
    (adOp H ^ (k + 1)) X = 0 := by
  induction k with
  | zero =>
    rw [pow_one, adOp_apply, hcomm.eq, sub_self]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_zero]

private theorem adOp_pow_mem_span (x y : A) (k : ℕ) :
    (adOp x ^ k) y ∈ Submodule.span ℂ { z : A | ∃ i j : ℕ, i + j = k ∧ z = x ^ i * y * x ^ j } := by
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact Submodule.subset_span ⟨0, 0, rfl, by simp⟩
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine Submodule.span_induction (p := fun w _ ↦
      adOp x w ∈ Submodule.span ℂ { z : A | ∃ i j : ℕ, i + j = k + 1 ∧ z = x ^ i * y * x ^ j })
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) ih
    rintro z ⟨i, j, hij, rfl⟩
    rw [adOp_apply]
    refine Submodule.sub_mem _ ?_ ?_
    · refine Submodule.subset_span ⟨i + 1, j, by omega, ?_⟩
      rw [pow_succ']; simp only [mul_assoc]
    · refine Submodule.subset_span ⟨i, j + 1, by omega, ?_⟩
      rw [pow_succ, mul_assoc]

theorem adOp_pow_eq_zero_of_pow_eq_zero {x : A} {d : ℕ} (hd : x ^ d = 0) (y : A) :
    (adOp x ^ (2 * d - 1)) y = 0 := by
  have hmem := adOp_pow_mem_span x y (2 * d - 1)
  have hbot : Submodule.span ℂ
      { z : A | ∃ i j : ℕ, i + j = 2 * d - 1 ∧ z = x ^ i * y * x ^ j } = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro z ⟨i, j, hij, rfl⟩
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp only [pow_zero] at hd
      have h0 : y = 0 := by rw [← one_mul y, hd, zero_mul]
      simp [h0]
    · by_cases hi : d ≤ i
      · have hxi : x ^ i = 0 := by
          rw [← Nat.add_sub_of_le hi, pow_add, hd, zero_mul]
        rw [hxi, zero_mul, zero_mul]
      · have hj : d ≤ j := by omega
        have hxj : x ^ j = 0 := by
          rw [← Nat.add_sub_of_le hj, pow_add, hd, zero_mul]
        rw [hxj, mul_zero]
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

end AdjointDerivationBounds

section GeneralCausalCutoff

variable {A : Type*} [CStarAlgebra A]

/-- Observables localized on orthogonal projections (`P * Q = 0`) have vanishing commutators at all
orders. -/
theorem adOp_pow_eq_zero_of_orthogonal_proj {P Q : A} (hP : IsProjection P) (hQ : IsProjection Q)
    (horth : P * Q = 0) {H X : A} (hH : H ∈ localizedSubalgebra P hP)
    (hX : X ∈ localizedSubalgebra Q hQ) (n : ℕ) :
    (adOp H ^ (n + 1)) X = 0 :=
  adOp_pow_eq_zero_of_commute (localizedSubalgebra_subset_algComplement hP hQ horth hH X hX).symm n

/-- Any self-adjoint Hamiltonian localized in `localizedSubalgebra P hP` leaves every observable in
an orthogonal `localizedSubalgebra Q hQ` (`P * Q = 0`) invariant. -/
theorem heisenbergEvol_eq_of_orthogonal_proj {P Q : A} (hP : IsProjection P) (hQ : IsProjection Q)
    (horth : P * Q = 0) {H X : A} (hH : IsSelfAdjoint H) (hHmem : H ∈ localizedSubalgebra P hP)
    (hXmem : X ∈ localizedSubalgebra Q hQ) (s : ℝ) :
    heisenbergEvol H hH s X = X :=
  heisenbergEvol_eq_of_commute hH
    (localizedSubalgebra_subset_algComplement hP hQ horth hHmem X hXmem).symm s

/-- Observables localized on disjoint cell sets in `kAryNet ht m` have vanishing commutators at all
orders. -/
theorem adOp_pow_eq_zero_of_disjoint_kAryNet {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ)
    {I J : Finset ℕ} (hdisj : Disjoint I J)
    {H X : A} (hH : H ∈ (kAryNet ht m).region I) (hX : X ∈ (kAryNet ht m).region J) (n : ℕ) :
    (adOp H ^ (n + 1)) X = 0 :=
  adOp_pow_eq_zero_of_orthogonal_proj (isProjection_kAryRegionProj ht m I)
    (isProjection_kAryRegionProj ht m J) (kAryRegionProj_mul_of_disjoint ht m hdisj) hH hX n

/-- Any self-adjoint Hamiltonian localized in `(kAryNet ht m).region I` leaves every observable in
a disjoint region `J` invariant. -/
theorem heisenbergEvol_eq_of_disjoint_kAryNet {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ)
    {I J : Finset ℕ} (hdisj : Disjoint I J)
    {H X : A} (hH : IsSelfAdjoint H) (hHmem : H ∈ (kAryNet ht m).region I)
    (hXmem : X ∈ (kAryNet ht m).region J) (s : ℝ) :
    heisenbergEvol H hH s X = X :=
  heisenbergEvol_eq_of_orthogonal_proj (isProjection_kAryRegionProj ht m I)
    (isProjection_kAryRegionProj ht m J) (kAryRegionProj_mul_of_disjoint ht m hdisj) hH hHmem
    hXmem s

/-- Level-`m` `k`-ary commutator cutoff `(adOp (kAryChain k t m))^(2 * k^m - 1) = 0`. -/
theorem adOp_kAryChain_pow_nilpotent {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) (X : A) :
    (adOp (kAryChain k t m) ^ (2 * k ^ m - 1)) X = 0 :=
  adOp_pow_eq_zero_of_pow_eq_zero (kAryChain_pow_nilpotent ht m) X

/-- Region `J` is causally coupled to region `I` in `r` steps along `kAryChain k t m` if
`P_{m,I} * (kAryChain k t m ^ r) * P_{m,J} ≠ 0`. -/
def kAryCausallyCoupled (k : ℕ) (t : ℕ → A) (m r : ℕ) (I J : Finset ℕ) : Prop :=
  kAryRegionProj k t m I * kAryChain k t m ^ r * kAryRegionProj k t m J ≠ 0

theorem not_kAryCausallyCoupled_of_le {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) {m r : ℕ}
    (hr : k ^ m ≤ r) (I J : Finset ℕ) :
    ¬ kAryCausallyCoupled k t m r I J := by
  intro h
  apply h
  have hpow : kAryChain k t m ^ r = 0 := by
    rw [← Nat.add_sub_of_le hr, pow_add, kAryChain_pow_nilpotent ht, zero_mul]
  rw [hpow, mul_zero, zero_mul]

theorem kAryCausallyCoupled_zero_iff {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ)
    (I J : Finset ℕ) :
    kAryCausallyCoupled k t m 0 I J ↔ kAryRegionProj k t m (I ∩ J) ≠ 0 := by
  rw [kAryCausallyCoupled, pow_zero, mul_one, kAryRegionProj_mul ht]

theorem not_kAryCausallyCoupled_zero_of_disjoint {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J) :
    ¬ kAryCausallyCoupled k t m 0 I J := by
  rw [kAryCausallyCoupled_zero_iff ht, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
    kAryRegionProj_empty]
  exact not_not.mpr rfl

theorem existsUnique_kAryCausalDist {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m : ℕ) (I J : Finset ℕ) :
    ∃! d : ℕ,
      (d = k ^ m ∧ ∀ r : ℕ, ¬ kAryCausallyCoupled k t m r I J) ∨
      (d < k ^ m ∧ kAryCausallyCoupled k t m d I J ∧
        ∀ r < d, ¬ kAryCausallyCoupled k t m r I J) := by
  classical
  by_cases h : ∃ r : ℕ, kAryCausallyCoupled k t m r I J
  · let d : ℕ := Nat.find h
    have hd_spec : kAryCausallyCoupled k t m d I J := Nat.find_spec h
    have hd_min : ∀ r < d, ¬ kAryCausallyCoupled k t m r I J := fun r hr ↦ Nat.find_min h hr
    have hd_lt : d < k ^ m := by
      by_contra hge
      exact not_kAryCausallyCoupled_of_le ht (by omega) I J hd_spec
    refine ⟨d, Or.inr ⟨hd_lt, hd_spec, hd_min⟩, ?_⟩
    rintro d' (⟨_, hnone⟩ | ⟨_, hd', hmin'⟩)
    · exact absurd hd_spec (hnone d)
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hd_min d' hlt hd'
      · exact hmin' d hgt hd_spec
  · refine ⟨k ^ m, Or.inl ⟨rfl, fun r hr ↦ h ⟨r, hr⟩⟩, ?_⟩
    rintro d' (⟨rfl, _⟩ | ⟨_, hd', _⟩)
    · rfl
    · exact absurd ⟨d', hd'⟩ h

/-- Level-`m` `k`-ary causal step-distance from region `J` to region `I`, the unique minimal `r`
with `kAryCausallyCoupled k t m r I J`, or `k ^ m` if uncoupled at all steps. -/
noncomputable def kAryCausalDist {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m : ℕ) (I J : Finset ℕ) : ℕ :=
  BoundedSystem.uniqueChoose (existsUnique_kAryCausalDist ht m I J)

theorem kAryCausalDist_le {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) (I J : Finset ℕ) :
    kAryCausalDist ht m I J ≤ k ^ m := by
  rcases BoundedSystem.uniqueChoose_spec (existsUnique_kAryCausalDist ht m I J) with
    ⟨heq, _⟩ | ⟨hlt, _, _⟩
  · exact heq.le
  · exact hlt.le

theorem not_kAryCausallyCoupled_of_lt_dist {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ)
    {I J : Finset ℕ} {r : ℕ} (hr : r < kAryCausalDist ht m I J) :
    ¬ kAryCausallyCoupled k t m r I J := by
  rcases BoundedSystem.uniqueChoose_spec (existsUnique_kAryCausalDist ht m I J) with
    ⟨_, hnone⟩ | ⟨_, _, hmin⟩
  · exact hnone r
  · exact hmin r hr

theorem one_le_kAryCausalDist_of_disjoint [Nontrivial A] {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (m : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J) :
    1 ≤ kAryCausalDist ht m I J := by
  have hkm : 1 ≤ k ^ m := Nat.one_le_pow m k ht.one_le
  rcases BoundedSystem.uniqueChoose_spec (existsUnique_kAryCausalDist ht m I J) with
    ⟨heq, _⟩ | ⟨_, hspec, _⟩
  · change 1 ≤ BoundedSystem.uniqueChoose (existsUnique_kAryCausalDist ht m I J)
    omega
  · by_contra hlt
    have h0 : kAryCausalDist ht m I J = 0 := by omega
    have hc : kAryCausallyCoupled k t m 0 I J := h0 ▸ hspec
    exact not_kAryCausallyCoupled_zero_of_disjoint ht m hdisj hc

/-- Whenever `¬ kAryCausallyCoupled k t m r I J`, every corner observable on `I` has zero `r`-step
coupling to every corner observable on `J`. -/
theorem corner_mul_kAryChain_pow_mul_eq_zero_of_not_coupled (k : ℕ) (t : ℕ → A) (m r : ℕ)
    {I J : Finset ℕ} (hnc : ¬ kAryCausallyCoupled k t m r I J) (x y : A) :
    (kAryRegionProj k t m I * x * kAryRegionProj k t m I) * kAryChain k t m ^ r *
      (kAryRegionProj k t m J * y * kAryRegionProj k t m J) = 0 := by
  have h0 : kAryRegionProj k t m I * kAryChain k t m ^ r * kAryRegionProj k t m J = 0 :=
    not_not.mp hnc
  calc
    (kAryRegionProj k t m I * x * kAryRegionProj k t m I) * kAryChain k t m ^ r *
        (kAryRegionProj k t m J * y * kAryRegionProj k t m J)
      = (kAryRegionProj k t m I * x) *
          (kAryRegionProj k t m I * kAryChain k t m ^ r * kAryRegionProj k t m J) *
          (y * kAryRegionProj k t m J) := by simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

end GeneralCausalCutoff

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem flipAut_adOp (H X : B.Alg) :
    B.flipAut (adOp H X) = adOp (B.flipAut H) (B.flipAut X) := by
  simp only [adOp_apply, map_sub, map_mul]

theorem signAut_adOp (H X : B.Alg) :
    B.signAut (adOp H X) = adOp (B.signAut H) (B.signAut X) := by
  simp only [adOp_apply, map_sub, map_mul]

end BoundedSystem
