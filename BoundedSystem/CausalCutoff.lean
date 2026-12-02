module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet
public import BoundedSystem.CausalGrowth

/-!
This module proves algebraic causal cutoffs, causal-horizon locality, and causal step-distance
inside a `BoundedSystem` `B`:

- Adjoint commutator operator `adOp H X = H * X - X * H`, iterated norm bounds, Klein-4 symmetry of
  `adOp`, and commutator cutoff `(adOp (B.dyadicChain k) ^ (2 * 2 ^ k - 1)) X = 0`.
- Disjointly localized observables on `B.dyadicNet k` commute and remain invariant under localized
  Heisenberg dynamics.
- Scale-`k` causal coupling `B.dyadicCausallyCoupled k m I J`, causal step-distance
  `B.dyadicCausalDist k I J ≤ 2 ^ k`, and signal-cone vanishing for corner observables.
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

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem flipAut_adOp (H X : B.Alg) :
    B.flipAut (adOp H X) = adOp (B.flipAut H) (B.flipAut X) := by
  simp only [adOp_apply, map_sub, map_mul]

theorem signAut_adOp (H X : B.Alg) :
    B.signAut (adOp H X) = adOp (B.signAut H) (B.signAut X) := by
  simp only [adOp_apply, map_sub, map_mul]

/-- Observables localized on disjoint cell sets in `B.dyadicNet k` have vanishing commutators at all
orders. -/
theorem adOp_pow_eq_zero_of_disjoint_dyadicNet (k : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J)
    {H X : B.Alg} (hH : H ∈ (B.dyadicNet k).region I) (hX : X ∈ (B.dyadicNet k).region J)
    (n : ℕ) : (adOp H ^ (n + 1)) X = 0 :=
  adOp_pow_eq_zero_of_commute (B.dyadicNet_isEinsteinLocal k hdisj hH X hX).symm n

/-- Any self-adjoint Hamiltonian localized in `(B.dyadicNet k).region I` leaves every observable in
a disjoint region `J` invariant for all `t : ℝ`. -/
theorem heisenbergEvol_eq_of_disjoint_dyadicNet (k : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J)
    {H X : B.Alg} (hH : IsSelfAdjoint H) (hHmem : H ∈ (B.dyadicNet k).region I)
    (hXmem : X ∈ (B.dyadicNet k).region J) (t : ℝ) :
    B.heisenbergEvol H hH t X = X :=
  B.heisenbergEvol_eq_of_commute hH (B.dyadicNet_isEinsteinLocal k hdisj hHmem X hXmem).symm t

theorem norm_heisenbergEvol (H : B.Alg) (hH : IsSelfAdjoint H) (t : ℝ) (X : B.Alg) :
    ‖B.heisenbergEvol H hH t X‖ = ‖X‖ :=
  StarAlgEquiv.norm_map (B.heisenbergEvol H hH t) X

theorem norm_unitaryEvol (H : B.Alg) (hH : IsSelfAdjoint H) (t : ℝ) :
    ‖B.unitaryEvol H t‖ = 1 := by
  have hsq : ‖B.unitaryEvol H t‖ * ‖B.unitaryEvol H t‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, B.star_unitaryEvol_mul_self hH t, norm_one]
  nlinarith [norm_nonneg (B.unitaryEvol H t)]

theorem norm_heisenbergEvol_sub_eq_commutator (H : B.Alg) (hH : IsSelfAdjoint H) (t : ℝ)
    (X : B.Alg) :
    ‖B.heisenbergEvol H hH t X - X‖ =
      ‖B.unitaryEvol H t * X - X * B.unitaryEvol H t‖ := by
  set U := B.unitaryEvol H t
  have hU1 : U * star U = 1 := B.unitaryEvol_mul_star_self hH t
  have hU2 : star U * U = 1 := B.star_unitaryEvol_mul_self hH t
  have hnormU : ‖U‖ = 1 := B.norm_unitaryEvol H hH t
  have hnormUs : ‖star U‖ = 1 := by rw [norm_star, hnormU]
  have heq : B.heisenbergEvol H hH t X - X = (U * X - X * U) * star U := by
    rw [B.heisenbergEvol_apply, ← B.star_unitaryEvol hH t]
    change U * X * star U - X = (U * X - X * U) * star U
    rw [sub_mul, mul_assoc X U (star U), hU1, mul_one]
  apply le_antisymm
  · rw [heq]
    calc
      ‖(U * X - X * U) * star U‖ ≤ ‖U * X - X * U‖ * ‖star U‖ := norm_mul_le _ _
      _ = ‖U * X - X * U‖ := by rw [hnormUs, mul_one]
  · have hrev : U * X - X * U = (B.heisenbergEvol H hH t X - X) * U := by
      rw [heq, mul_assoc, hU2, mul_one]
    rw [hrev]
    calc
      ‖(B.heisenbergEvol H hH t X - X) * U‖ ≤ ‖B.heisenbergEvol H hH t X - X‖ * ‖U‖ :=
        norm_mul_le _ _
      _ = ‖B.heisenbergEvol H hH t X - X‖ := by rw [hnormU, mul_one]

theorem norm_heisenbergEvol_sub_le (H : B.Alg) (hH : IsSelfAdjoint H) (t : ℝ) (X : B.Alg) :
    ‖B.heisenbergEvol H hH t X - X‖ ≤ 2 * ‖X‖ := by
  calc
    ‖B.heisenbergEvol H hH t X - X‖ ≤ ‖B.heisenbergEvol H hH t X‖ + ‖X‖ := norm_sub_le _ _
    _ = ‖X‖ + ‖X‖ := by rw [B.norm_heisenbergEvol]
    _ = 2 * ‖X‖ := by ring

/-- Scale-`k` commutator cutoff `(adOp (B.dyadicChain k))^(2 * 2^k - 1) = 0`. -/
theorem adOp_dyadicChain_pow_nilpotent (k : ℕ) (X : B.Alg) :
    (adOp (B.dyadicChain k) ^ (2 * 2 ^ k - 1)) X = 0 :=
  adOp_pow_eq_zero_of_pow_eq_zero (B.dyadicChain_pow_nilpotent k) X

/-- Dyadic region `J` is causally coupled to region `I` in `m` steps along `B.dyadicChain k` if
`P_{k,I} * (B.dyadicChain k ^ m) * P_{k,J} ≠ 0`. -/
def dyadicCausallyCoupled (k m : ℕ) (I J : Finset ℕ) : Prop :=
  B.dyadicRegionProj k I * B.dyadicChain k ^ m * B.dyadicRegionProj k J ≠ 0

theorem not_dyadicCausallyCoupled_of_le {k m : ℕ} (hm : 2 ^ k ≤ m) (I J : Finset ℕ) :
    ¬ B.dyadicCausallyCoupled k m I J := by
  intro h
  apply h
  have hpow : B.dyadicChain k ^ m = 0 := by
    rw [← Nat.add_sub_of_le hm, pow_add, B.dyadicChain_pow_nilpotent, zero_mul]
  rw [hpow, mul_zero, zero_mul]

theorem dyadicCausallyCoupled_zero_iff (k : ℕ) (I J : Finset ℕ) :
    B.dyadicCausallyCoupled k 0 I J ↔ B.dyadicRegionProj k (I ∩ J) ≠ 0 := by
  rw [dyadicCausallyCoupled, pow_zero, mul_one, B.dyadicRegionProj_mul]

theorem not_dyadicCausallyCoupled_zero_of_disjoint (k : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J) :
    ¬ B.dyadicCausallyCoupled k 0 I J := by
  rw [B.dyadicCausallyCoupled_zero_iff, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
    B.dyadicRegionProj_empty]
  exact not_not.mpr rfl

/-- Scale-`k` causal step-distance from region `J` to region `I`, the minimal `m : ℕ` with
`B.dyadicCausallyCoupled k m I J`, or `2 ^ k` if uncoupled at all steps. -/
noncomputable def dyadicCausalDist (k : ℕ) (I J : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, B.dyadicCausallyCoupled k m I J then Nat.find h else 2 ^ k

theorem dyadicCausalDist_le (k : ℕ) (I J : Finset ℕ) : B.dyadicCausalDist k I J ≤ 2 ^ k := by
  classical
  unfold dyadicCausalDist
  split_ifs with h
  · by_contra hgt
    have hle : 2 ^ k ≤ Nat.find h := by omega
    exact B.not_dyadicCausallyCoupled_of_le hle I J (Nat.find_spec h)
  · exact le_rfl

theorem not_dyadicCausallyCoupled_of_lt_dist (k : ℕ) {I J : Finset ℕ} {m : ℕ}
    (hm : m < B.dyadicCausalDist k I J) : ¬ B.dyadicCausallyCoupled k m I J := by
  classical
  unfold dyadicCausalDist at hm
  split_ifs at hm with h
  · exact Nat.find_min h hm
  · intro hc
    exact h ⟨m, hc⟩

theorem one_le_dyadicCausalDist_of_disjoint (k : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J) :
    1 ≤ B.dyadicCausalDist k I J := by
  classical
  unfold dyadicCausalDist
  split_ifs with h
  · by_contra hlt
    have h0 : Nat.find h = 0 := by omega
    have hc : B.dyadicCausallyCoupled k 0 I J := h0 ▸ Nat.find_spec h
    exact B.not_dyadicCausallyCoupled_zero_of_disjoint k hdisj hc
  · exact Nat.one_le_two_pow

/-- Whenever `¬ B.dyadicCausallyCoupled k m I J`, every corner observable on `I` has zero `m`-step
coupling to every corner observable on `J`. -/
theorem corner_mul_dyadicChain_pow_mul_eq_zero_of_not_coupled (k m : ℕ) {I J : Finset ℕ}
    (hnc : ¬ B.dyadicCausallyCoupled k m I J) (x y : B.Alg) :
    (B.dyadicRegionProj k I * x * B.dyadicRegionProj k I) * B.dyadicChain k ^ m *
      (B.dyadicRegionProj k J * y * B.dyadicRegionProj k J) = 0 := by
  have h0 : B.dyadicRegionProj k I * B.dyadicChain k ^ m * B.dyadicRegionProj k J = 0 :=
    not_not.mp hnc
  calc
    (B.dyadicRegionProj k I * x * B.dyadicRegionProj k I) * B.dyadicChain k ^ m *
        (B.dyadicRegionProj k J * y * B.dyadicRegionProj k J)
      = (B.dyadicRegionProj k I * x) *
          (B.dyadicRegionProj k I * B.dyadicChain k ^ m * B.dyadicRegionProj k J) *
          (y * B.dyadicRegionProj k J) := by simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

end BoundedSystem
