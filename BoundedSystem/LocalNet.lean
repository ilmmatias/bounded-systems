module

public import BoundedSystem.CausalDiamonds

/-!
This module defines algebraic nets of local `StarSubalgebra`s and instantiates them at `k`-ary
resolution levels `m : ℕ`:

- Isotone families `LocalNet A ι` of `*-subalgebras` `region : ι → StarSubalgebra ℂ A`.
- Einstein locality (`IsEinsteinLocal`) via `algComplement` and automorphism transport `mapEquiv`.
- `k`-ary nets `kAryNet ht m` indexed by finite cell sets `I : Finset ℕ`, satisfying Einstein
  locality for `Disjoint` regions, reducing to scalars on `∅`, exhausting `A` on
  `Finset.range (k ^ m)`, and transforming covariantly under `B.flipAut` on recursive splittings.
-/

@[expose] public section

universe u

section GeneralLocalNet

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

structure LocalNet (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (ι : Type*) [Preorder ι] where
  /-- Assignment of a local `StarSubalgebra` to each region index. -/
  region : ι → StarSubalgebra ℂ A
  /-- Larger regions carry larger local subalgebras. -/
  isotone : Monotone region

variable {ι : Type*} [Preorder ι]

def LocalNet.IsEinsteinLocal (N : LocalNet A ι) (sep : ι → ι → Prop) : Prop :=
  ∀ {i j : ι}, sep i j → (N.region i : Set A) ⊆ algComplement (N.region j : Set A)

noncomputable def LocalNet.mapEquiv (Φ : A ≃⋆ₐ[ℂ] A) (N : LocalNet A ι) : LocalNet A ι where
  region i := (N.region i).map Φ.toStarAlgHom
  isotone _ _ hle := StarSubalgebra.map_mono (N.isotone hle)

end GeneralLocalNet

section KAryNet

variable {A : Type*} [CStarAlgebra A]

/-- Local net of observables localized on `k`-ary cell sets at level `m`. -/
noncomputable def kAryNet {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    LocalNet A (Finset ℕ) where
  region I := localizedSubalgebra (kAryRegionProj k t m I) (isProjection_kAryRegionProj ht m I)
  isotone _ _ hle :=
    localizedSubalgebra_mono (isProjection_kAryRegionProj ht m _)
      (isProjection_kAryRegionProj ht m _) (kAryRegionProj_mul_of_subset ht m hle)

/-- Disjoint `k`-ary cell sets at level `m` carry mutually commuting local subalgebras. -/
theorem kAryNet_isEinsteinLocal {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    (kAryNet ht m).IsEinsteinLocal Disjoint := by
  intro I J hdisj
  exact localizedSubalgebra_subset_algComplement
    (isProjection_kAryRegionProj ht m I) (isProjection_kAryRegionProj ht m J)
    (kAryRegionProj_mul_of_disjoint ht m hdisj)

@[simp]
theorem kAryNet_empty {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    (kAryNet ht m).region ∅ = ⊥ :=
  (localizedSubalgebra_congr (isProjection_kAryRegionProj ht m ∅) isProjection_zero
    (kAryRegionProj_empty k t m)).trans localizedSubalgebra_zero

@[simp]
theorem kAryNet_range {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    (kAryNet ht m).region (Finset.range (k ^ m)) = ⊤ :=
  (localizedSubalgebra_congr (isProjection_kAryRegionProj ht m _) isProjection_one
    (kAryRegionProj_range ht m)).trans localizedSubalgebra_one

theorem kAryProj_mem_kAryNet {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) {m i : ℕ}
    (hi : i < k ^ m) : kAryProj k t m i ∈ (kAryNet ht m).region {i} := by
  rw [← kAryRegionProj_singleton t hi]
  exact self_mem_localizedSubalgebra (isProjection_kAryRegionProj ht m {i})

theorem corner_kAryProj_mem_kAryNet {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) {m i : ℕ}
    (hi : i < k ^ m) (x : A) :
    kAryProj k t m i * x * kAryProj k t m i ∈ (kAryNet ht m).region {i} := by
  rw [← kAryRegionProj_singleton t hi]
  exact corner_mem_localizedSubalgebra (isProjection_kAryRegionProj ht m {i}) x

end KAryNet

namespace BoundedSystem

variable {B : BoundedSystem.{u}} {s₁ s₂ : B.Alg}

/-- Causal reversal `B.flipAut` transports `(kAryNet hs.isCuntzTuple m).region I` onto the reversed
region `kAryFlipSet 2 m I`. -/
theorem kAryNet_mapFlipAut_region (hs : B.IsRecursiveSplitting s₁ s₂) (m : ℕ) (I : Finset ℕ) :
    ((kAryNet hs.isCuntzTuple m).mapEquiv B.flipAut).region I =
      (kAryNet hs.isCuntzTuple m).region (kAryFlipSet 2 m I) := by
  have hFP : IsProjection (B.flipAut (kAryRegionProj 2 (pairTuple s₁ s₂) m I)) := by
    rw [flipAut_kAryRegionProj_pairTuple hs]
    exact isProjection_kAryRegionProj hs.isCuntzTuple m (kAryFlipSet 2 m I)
  calc
    ((kAryNet hs.isCuntzTuple m).mapEquiv B.flipAut).region I
      = localizedSubalgebra (B.flipAut (kAryRegionProj 2 (pairTuple s₁ s₂) m I)) hFP :=
        localizedSubalgebra_map_equiv B.flipAut (isProjection_kAryRegionProj hs.isCuntzTuple m I)
          hFP
    _ = (kAryNet hs.isCuntzTuple m).region (kAryFlipSet 2 m I) :=
        localizedSubalgebra_congr hFP
          (isProjection_kAryRegionProj hs.isCuntzTuple m (kAryFlipSet 2 m I))
          (flipAut_kAryRegionProj_pairTuple hs m I)

/-- Every scale-`m` net of a recursive splitting carries non-commuting observables on its full
region. -/
theorem exists_not_commute_kAryNet (hs : B.IsRecursiveSplitting s₁ s₂) (m : ℕ) :
    ∃ x y : B.Alg, x ∈ (kAryNet hs.isCuntzTuple m).region (Finset.range (2 ^ m)) ∧
      y ∈ (kAryNet hs.isCuntzTuple m).region (Finset.range (2 ^ m)) ∧ ¬ Commute x y := by
  rcases B.exists_not_commute with ⟨x, y, hnc⟩
  exact ⟨x, y, by rw [kAryNet_range]; trivial, by rw [kAryNet_range]; trivial, hnc⟩

end BoundedSystem
