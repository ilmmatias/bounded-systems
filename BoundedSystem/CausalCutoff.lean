module

public import BoundedSystem.LocalNet
public import BoundedSystem.CausalGrowth

/-!
This module proves strict algebraic causal cutoffs, causal-horizon locality, and intrinsic causal
step-distance inside a single closed `BoundedSystem` `B`:

- Adjoint commutator operator `adOp H X = H * X - X * H`, iterated norm bounds, Klein-4 symmetry
  of `adOp`, and exact commutator cutoff `(adOp B.fwd ^ (2 * B.causalDepth - 1)) X = 0` (strict
  causality, stronger than exponential-tail Lieb-Robinson bounds).
- Disjointly localized observables on `B.pastLayerNet` and `B.futureLayerNet` commute and remain
  invariant under localized Heisenberg dynamics.
- Intrinsic causal coupling `B.causallyCoupled k I J`, causal step-distance
  `B.causalDist I J ≤ B.causalDepth`, and signal-cone vanishing for corner observables.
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

theorem flipAut_adOp_symGen (X : B.Alg) :
    B.flipAut (adOp B.symGen X) = adOp B.symGen (B.flipAut X) := by
  rw [B.flipAut_adOp, B.flipAut_symGen]

theorem flipAut_adOp_fluxGen (X : B.Alg) :
    B.flipAut (adOp B.fluxGen X) = -(adOp B.fluxGen (B.flipAut X)) := by
  rw [B.flipAut_adOp, B.flipAut_fluxGen, adOp_apply, adOp_apply, neg_mul, mul_neg]
  abel

theorem signAut_adOp_symGen (X : B.Alg) :
    B.signAut (adOp B.symGen X) = -(adOp B.symGen (B.signAut X)) := by
  rw [B.signAut_adOp, B.signAut_symGen, adOp_apply, adOp_apply, neg_mul, mul_neg]
  abel

theorem signAut_adOp_fluxGen (X : B.Alg) :
    B.signAut (adOp B.fluxGen X) = -(adOp B.fluxGen (B.signAut X)) := by
  rw [B.signAut_adOp, B.signAut_fluxGen, adOp_apply, adOp_apply, neg_mul, mul_neg]
  abel

/-- Any observable `H` and `X` localized on disjoint causal-layer sets in `B.pastLayerNet` have
vanishing `adOp H X` and vanishing higher commutators `(adOp H ^ (k + 1)) X`. -/
theorem adOp_pow_eq_zero_of_disjoint_pastLayerNet {I J : Finset ℕ} (hdisj : Disjoint I J)
    {H X : B.Alg} (hH : H ∈ B.pastLayerNet.region I) (hX : X ∈ B.pastLayerNet.region J)
    (k : ℕ) : (adOp H ^ (k + 1)) X = 0 :=
  adOp_pow_eq_zero_of_commute (B.pastLayerNet_isEinsteinLocal hdisj hH X hX).symm k

/-- Any self-adjoint Hamiltonian localized in `B.pastLayerNet.region I` leaves every observable in a
disjoint region `J` strictly invariant for all `t : ℝ`. -/
theorem heisenbergEvol_eq_of_disjoint_pastLayerNet {I J : Finset ℕ} (hdisj : Disjoint I J)
    {H X : B.Alg} (hH : IsSelfAdjoint H) (hHmem : H ∈ B.pastLayerNet.region I)
    (hXmem : X ∈ B.pastLayerNet.region J) (t : ℝ) :
    B.heisenbergEvol H hH t X = X :=
  B.heisenbergEvol_eq_of_commute hH (B.pastLayerNet_isEinsteinLocal hdisj hHmem X hXmem).symm t

/-- Future-layer counterpart of `heisenbergEvol_eq_of_disjoint_pastLayerNet`. -/
theorem heisenbergEvol_eq_of_disjoint_futureLayerNet {I J : Finset ℕ} (hdisj : Disjoint I J)
    {H X : B.Alg} (hH : IsSelfAdjoint H) (hHmem : H ∈ B.futureLayerNet.region I)
    (hXmem : X ∈ B.futureLayerNet.region J) (t : ℝ) :
    B.heisenbergEvol H hH t X = X :=
  B.heisenbergEvol_eq_of_commute hH (B.futureLayerNet_isEinsteinLocal hdisj hHmem X hXmem).symm t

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

/-- Non-trivial communication (`B.fwd ≠ 0`) forces non-vanishing commutator derivation between the
internal generators `B.symGen` and `B.fluxGen`. -/
theorem adOp_symGen_fluxGen_ne_zero (hf : B.fwd ≠ 0) : adOp B.symGen B.fluxGen ≠ 0 := by
  intro h0
  rw [adOp_apply, sub_eq_zero] at h0
  exact B.not_commute_symGen_fluxGen_of_fwd_ne_zero hf h0

/-- `(adOp B.fwd)^(2 * B.causalDepth - 1) = 0`. -/
theorem adOp_fwd_pow_causalDepth (X : B.Alg) :
    (adOp B.fwd ^ (2 * B.causalDepth - 1)) X = 0 :=
  adOp_pow_eq_zero_of_pow_eq_zero B.fwd_pow_causalDepth X

/-- `(adOp B.bwd)^(2 * B.causalDepth - 1) = 0`. -/
theorem adOp_bwd_pow_causalDepth (X : B.Alg) :
    (adOp B.bwd ^ (2 * B.causalDepth - 1)) X = 0 :=
  adOp_pow_eq_zero_of_pow_eq_zero B.bwd_pow_causalDepth X

end BoundedSystem

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Layer region `J` is causally coupled to layer region `I` in `k` forward steps if
`B.pastRegionProj I * B.fwd ^ k * B.pastRegionProj J ≠ 0`. -/
def causallyCoupled (k : ℕ) (I J : Finset ℕ) : Prop :=
  B.pastRegionProj I * B.fwd ^ k * B.pastRegionProj J ≠ 0

theorem not_causallyCoupled_of_causalDepth_le {k : ℕ} (hk : B.causalDepth ≤ k)
    (I J : Finset ℕ) : ¬ B.causallyCoupled k I J := by
  intro h
  apply h
  rw [B.fwd_pow_eq_zero_of_causalDepth_le hk, mul_zero, zero_mul]

theorem causallyCoupled_zero_iff (I J : Finset ℕ) :
    B.causallyCoupled 0 I J ↔ B.pastRegionProj (I ∩ J) ≠ 0 := by
  rw [causallyCoupled, pow_zero, mul_one, B.pastRegionProj_mul_pastRegionProj]

theorem not_causallyCoupled_zero_of_disjoint {I J : Finset ℕ} (hdisj : Disjoint I J) :
    ¬ B.causallyCoupled 0 I J := by
  rw [B.causallyCoupled_zero_iff, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
    B.pastRegionProj_empty]
  exact not_not.mpr rfl

theorem causallyCoupled_mono_left {k : ℕ} {I₁ I₂ J : Finset ℕ} (h : I₁ ⊆ I₂)
    (hc : B.causallyCoupled k I₁ J) : B.causallyCoupled k I₂ J := by
  intro h0
  apply hc
  have hsub : B.pastRegionProj I₁ * B.pastRegionProj I₂ = B.pastRegionProj I₁ :=
    B.pastRegionProj_mul_of_subset h
  calc
    B.pastRegionProj I₁ * B.fwd ^ k * B.pastRegionProj J
      = B.pastRegionProj I₁ * (B.pastRegionProj I₂ * B.fwd ^ k * B.pastRegionProj J) := by
          simp only [mul_assoc, ← mul_assoc (B.pastRegionProj I₁) (B.pastRegionProj I₂), hsub]
    _ = 0 := by rw [h0, mul_zero]

theorem causallyCoupled_mono_right {k : ℕ} {I J₁ J₂ : Finset ℕ} (h : J₁ ⊆ J₂)
    (hc : B.causallyCoupled k I J₁) : B.causallyCoupled k I J₂ := by
  intro h0
  apply hc
  have hsub : B.pastRegionProj J₂ * B.pastRegionProj J₁ = B.pastRegionProj J₁ := by
    rw [B.pastRegionProj_mul_pastRegionProj, Finset.inter_eq_right.mpr h]
  calc
    B.pastRegionProj I * B.fwd ^ k * B.pastRegionProj J₁
      = (B.pastRegionProj I * B.fwd ^ k * B.pastRegionProj J₂) * B.pastRegionProj J₁ := by
          simp only [mul_assoc, hsub]
    _ = 0 := by rw [h0, zero_mul]

/-- Intrinsic causal step-distance from layer region `J` to layer region `I`, the minimal `k : ℕ`
with `B.causallyCoupled k I J`, or `B.causalDepth` if uncoupled at all steps. -/
noncomputable def causalDist (I J : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, B.causallyCoupled k I J then Nat.find h else B.causalDepth

/-- `B.causalDist I J ≤ B.causalDepth`. -/
theorem causalDist_le_causalDepth (I J : Finset ℕ) : B.causalDist I J ≤ B.causalDepth := by
  classical
  unfold causalDist
  split_ifs with h
  · by_contra hgt
    have hle : B.causalDepth ≤ Nat.find h := by omega
    exact B.not_causallyCoupled_of_causalDepth_le hle I J (Nat.find_spec h)
  · exact le_rfl

theorem not_causallyCoupled_of_lt_causalDist {I J : Finset ℕ} {k : ℕ}
    (hk : k < B.causalDist I J) : ¬ B.causallyCoupled k I J := by
  classical
  unfold causalDist at hk
  split_ifs at hk with h
  · exact Nat.find_min h hk
  · intro hc
    exact h ⟨k, hc⟩

theorem causalDist_eq_zero_of_inter_ne_zero {I J : Finset ℕ}
    (h : B.pastRegionProj (I ∩ J) ≠ 0) : B.causalDist I J = 0 := by
  classical
  have h0 : B.causallyCoupled 0 I J := (B.causallyCoupled_zero_iff I J).mpr h
  have hex : ∃ k : ℕ, B.causallyCoupled k I J := ⟨0, h0⟩
  unfold causalDist
  rw [dite_eq_left hex]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)

/-- Disjoint regions in `B.pastLayerNet` have strictly positive causal step-distance
(`1 ≤ B.causalDist I J`). -/
theorem one_le_causalDist_of_disjoint {I J : Finset ℕ} (hdisj : Disjoint I J) :
    1 ≤ B.causalDist I J := by
  classical
  unfold causalDist
  split_ifs with h
  · by_contra hlt
    have h0 : Nat.find h = 0 := by omega
    have hc : B.causallyCoupled 0 I J := h0 ▸ Nat.find_spec h
    exact B.not_causallyCoupled_zero_of_disjoint hdisj hc
  · exact B.one_le_causalDepth

/-- Whenever `¬ B.causallyCoupled k I J` (in particular for any `k < B.causalDist I J` or
`B.causalDepth ≤ k`), every corner observable on `I` has zero `k`-step causal coupling to every
corner observable on `J`. -/
theorem corner_mul_fwd_pow_mul_eq_zero_of_not_coupled {k : ℕ} {I J : Finset ℕ}
    (hnc : ¬ B.causallyCoupled k I J) (x y : B.Alg) :
    (B.pastRegionProj I * x * B.pastRegionProj I) * B.fwd ^ k *
      (B.pastRegionProj J * y * B.pastRegionProj J) = 0 := by
  have h0 : B.pastRegionProj I * B.fwd ^ k * B.pastRegionProj J = 0 :=
    not_not.mp hnc
  calc
    (B.pastRegionProj I * x * B.pastRegionProj I) * B.fwd ^ k *
        (B.pastRegionProj J * y * B.pastRegionProj J)
      = (B.pastRegionProj I * x) *
          (B.pastRegionProj I * B.fwd ^ k * B.pastRegionProj J) *
          (y * B.pastRegionProj J) := by simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

end BoundedSystem
