module

public import BoundedSystem.CausalDiamonds

/-!
This module defines algebraic nets of local `StarSubalgebra`s inside `B.Alg` and instantiates them
at every dyadic resolution scale `k : ℕ`:

- Isotone families `B.LocalNet ι` of `*-subalgebras` `region : ι → StarSubalgebra ℂ B.Alg`.
- Einstein locality (`IsEinsteinLocal`) via `algComplement` and `flipAut` transport `mapFlipAut`.
- Dyadic nets `B.dyadicNet k` indexed by finite cell sets `I : Finset ℕ`, satisfying Einstein
  locality for `Disjoint` regions, reducing to scalars on `∅`, exhausting `B.Alg` on
  `Finset.range (2 ^ k)`, and transforming covariantly under `B.flipAut`.
-/

@[expose] public section

universe u

namespace BoundedSystem

structure LocalNet (B : BoundedSystem.{u}) (ι : Type*) [Preorder ι] where
  /-- Assignment of a local `StarSubalgebra` to each region index. -/
  region : ι → StarSubalgebra ℂ B.Alg
  /-- Larger regions carry larger local subalgebras. -/
  isotone : Monotone region

variable {B : BoundedSystem.{u}} {ι : Type*} [Preorder ι]

def LocalNet.IsEinsteinLocal (N : B.LocalNet ι) (sep : ι → ι → Prop) : Prop :=
  ∀ {i j : ι}, sep i j → (N.region i : Set B.Alg) ⊆ algComplement (N.region j : Set B.Alg)

noncomputable def LocalNet.mapFlipAut (N : B.LocalNet ι) : B.LocalNet ι where
  region i := (N.region i).map B.flipAut.toStarAlgHom
  isotone _ _ hle := StarSubalgebra.map_mono (N.isotone hle)

variable (B : BoundedSystem.{u})

/-- Local net of observables localized on dyadic cell sets at resolution scale `k`. -/
noncomputable def dyadicNet (k : ℕ) : B.LocalNet (Finset ℕ) where
  region I := B.localizedSubalgebra (B.dyadicRegionProj k I) (B.isProjection_dyadicRegionProj k I)
  isotone _ _ hle :=
    B.localizedSubalgebra_mono (B.isProjection_dyadicRegionProj k _)
      (B.isProjection_dyadicRegionProj k _) (B.dyadicRegionProj_mul_of_subset k hle)

/-- Disjoint dyadic cell sets at scale `k` carry mutually commuting local subalgebras. -/
theorem dyadicNet_isEinsteinLocal (k : ℕ) : (B.dyadicNet k).IsEinsteinLocal Disjoint := by
  intro I J hdisj
  exact B.localizedSubalgebra_subset_algComplement
    (B.isProjection_dyadicRegionProj k I) (B.isProjection_dyadicRegionProj k J)
    (B.dyadicRegionProj_mul_of_disjoint k hdisj)

/-- Causal reversal `B.flipAut` transports `(B.dyadicNet k).region I` onto the reversed region
`dyadicFlipSet k I`. -/
theorem dyadicNet_mapFlipAut_region (k : ℕ) (I : Finset ℕ) :
    ((B.dyadicNet k).mapFlipAut).region I = (B.dyadicNet k).region (dyadicFlipSet k I) := by
  have hFP : IsProjection (B.flipAut (B.dyadicRegionProj k I)) := by
    rw [B.flipAut_dyadicRegionProj]
    exact B.isProjection_dyadicRegionProj k (dyadicFlipSet k I)
  calc
    ((B.dyadicNet k).mapFlipAut).region I
      = B.localizedSubalgebra (B.flipAut (B.dyadicRegionProj k I)) hFP :=
        B.localizedSubalgebra_map_flipAut (B.isProjection_dyadicRegionProj k I) hFP
    _ = (B.dyadicNet k).region (dyadicFlipSet k I) :=
        B.localizedSubalgebra_congr hFP (B.isProjection_dyadicRegionProj k (dyadicFlipSet k I))
          (B.flipAut_dyadicRegionProj k I)

@[simp]
theorem dyadicNet_empty (k : ℕ) : (B.dyadicNet k).region ∅ = ⊥ :=
  (B.localizedSubalgebra_congr (B.isProjection_dyadicRegionProj k ∅) isProjection_zero
    (B.dyadicRegionProj_empty k)).trans B.localizedSubalgebra_zero

@[simp]
theorem dyadicNet_range (k : ℕ) : (B.dyadicNet k).region (Finset.range (2 ^ k)) = ⊤ :=
  (B.localizedSubalgebra_congr (B.isProjection_dyadicRegionProj k _) isProjection_one
    (B.dyadicRegionProj_range k)).trans B.localizedSubalgebra_one

theorem dyadicProj_mem_dyadicNet {k i : ℕ} (hi : i < 2 ^ k) :
    B.dyadicProj k i ∈ (B.dyadicNet k).region {i} := by
  rw [← B.dyadicRegionProj_singleton hi]
  exact B.self_mem_localizedSubalgebra (B.isProjection_dyadicRegionProj k {i})

theorem corner_dyadicProj_mem_dyadicNet {k i : ℕ} (hi : i < 2 ^ k) (x : B.Alg) :
    B.dyadicProj k i * x * B.dyadicProj k i ∈ (B.dyadicNet k).region {i} := by
  rw [← B.dyadicRegionProj_singleton hi]
  exact B.corner_mem_localizedSubalgebra (B.isProjection_dyadicRegionProj k {i}) x

/-- Every scale-`k` net carries non-commuting observables on its full region. -/
theorem exists_not_commute_dyadicNet (k : ℕ) :
    ∃ x y : B.Alg, x ∈ (B.dyadicNet k).region (Finset.range (2 ^ k)) ∧
      y ∈ (B.dyadicNet k).region (Finset.range (2 ^ k)) ∧ ¬ Commute x y := by
  rcases B.exists_not_commute with ⟨x, y, hnc⟩
  exact ⟨x, y, by rw [B.dyadicNet_range]; trivial, by rw [B.dyadicNet_range]; trivial, hnc⟩

end BoundedSystem
