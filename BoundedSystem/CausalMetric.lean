module

public import BoundedSystem.LocalNet
public import BoundedSystem.CausalGrowth

/-!
This module defines intrinsic algebraic causal coupling and causal step-distance between finite
layer regions inside a single closed `BoundedSystem` `B`:

- `B.causallyCoupled k I J`: `B.pastRegionProj I * B.fwd ^ k * B.pastRegionProj J ≠ 0`.
- Hard causal horizon cutoff (`not_causallyCoupled_of_causalDepth_le`), 0-step disjointness
  (`not_causallyCoupled_zero_of_disjoint`), and region monotonicity.
- Intrinsic causal step-distance `B.causalDist I J : ℕ`, uniformly bounded by `B.causalDepth`,
  vanishing on overlapping active regions, and at least `1` on disjoint `pastLayerNet` regions.
- Signal-cone vanishing (`corner_mul_fwd_pow_mul_eq_zero_of_not_coupled`): whenever
  `¬ B.causallyCoupled k I J`, no corner observable on `I` is coupled to any corner observable
  on `J` by `B.fwd ^ k`.
-/

@[expose] public section

universe u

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

/-- Intrinsic causal step-distance from layer region `J` to layer region `I`: the minimal
`k : ℕ` with `B.causallyCoupled k I J`, or `B.causalDepth` if uncoupled at all steps. -/
noncomputable def causalDist (I J : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, B.causallyCoupled k I J then Nat.find h else B.causalDepth

/-- Universal causal-horizon diameter bound: `B.causalDist I J ≤ B.causalDepth`. -/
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

/-- Signal-cone vanishing: whenever `¬ B.causallyCoupled k I J` (in particular for any
`k < B.causalDist I J` or `B.causalDepth ≤ k`), every corner observable on `I` has zero
`k`-step causal coupling to every corner observable on `J`. -/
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
