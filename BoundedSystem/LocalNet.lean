module

public import BoundedSystem.CausalDiamonds

/-!
This module defines algebraic nets of local `StarSubalgebra`s inside `B.Alg` and canonically
instantiates them on every `BoundedSystem` `B` via the past and future causal-rank foliations:

- `B.LocalNet ι`: an isotone family `region : ι → StarSubalgebra ℂ B.Alg`.
- Einstein locality (`IsEinsteinLocal`) via `algComplement`, `flipAut` transport `mapFlipAut`,
  and commutativity of every local subalgebra when `B.fwd = 0`.
- Canonical causal-layer nets `B.pastLayerNet` and `B.futureLayerNet` indexed by finite layer
  sets `I : Finset ℕ`: both satisfy strict Einstein locality for `Disjoint` regions, are
  swapped by `mapFlipAut`, reduce to scalars on `∅`, and exhaust `B.Alg` on
  `Finset.range B.causalDepth`.
-/

@[expose] public section

universe u

namespace BoundedSystem

structure LocalNet (B : BoundedSystem.{u}) (ι : Type*) [Preorder ι] where
  /-- Assignment of a local `StarSubalgebra` to each region index. -/
  region : ι → StarSubalgebra ℂ B.Alg
  /-- Isotony: larger regions carry larger local subalgebras. -/
  isotone : Monotone region

variable {B : BoundedSystem.{u}} {ι : Type*} [Preorder ι]

theorem LocalNet.ext {N₁ N₂ : B.LocalNet ι} (h : ∀ i, N₁.region i = N₂.region i) : N₁ = N₂ := by
  cases N₁
  cases N₂
  congr
  funext i
  exact h i

def LocalNet.IsEinsteinLocal (N : B.LocalNet ι) (sep : ι → ι → Prop) : Prop :=
  ∀ {i j : ι}, sep i j → (N.region i : Set B.Alg) ⊆ algComplement (N.region j : Set B.Alg)

noncomputable def LocalNet.mapFlipAut (N : B.LocalNet ι) : B.LocalNet ι where
  region i := (N.region i).map B.flipAut.toStarAlgHom
  isotone _ _ hle := StarSubalgebra.map_mono (N.isotone hle)

theorem LocalNet.commute_of_fwd_eq_zero (N : B.LocalNet ι)
    (hf : B.fwd = 0) (i : ι) (x y : N.region i) : Commute x y := by
  apply Subtype.ext
  exact B.commute_of_fwd_eq_zero hf x.1 y.1

variable (B : BoundedSystem.{u})

/-- Canonical local net of observables localized on finite sets of past causal rank layers. -/
noncomputable def pastLayerNet : B.LocalNet (Finset ℕ) where
  region I := B.localizedSubalgebra (B.pastRegionProj I) (B.isProjection_pastRegionProj I)
  isotone _ _ hle :=
    B.localizedSubalgebra_mono (B.isProjection_pastRegionProj _)
      (B.isProjection_pastRegionProj _) (B.pastRegionProj_mul_of_subset hle)

/-- Canonical local net of observables localized on finite sets of future causal rank layers. -/
noncomputable def futureLayerNet : B.LocalNet (Finset ℕ) where
  region I := B.localizedSubalgebra (B.futureRegionProj I) (B.isProjection_futureRegionProj I)
  isotone _ _ hle :=
    B.localizedSubalgebra_mono (B.isProjection_futureRegionProj _)
      (B.isProjection_futureRegionProj _) (B.futureRegionProj_mul_of_subset hle)

/-- Disjoint sets of past causal layers carry mutually commuting local subalgebras. -/
theorem pastLayerNet_isEinsteinLocal : B.pastLayerNet.IsEinsteinLocal Disjoint := by
  intro I J hdisj
  exact B.localizedSubalgebra_subset_algComplement
    (B.isProjection_pastRegionProj I) (B.isProjection_pastRegionProj J)
    (B.pastRegionProj_mul_of_disjoint hdisj)

/-- Disjoint sets of future causal layers carry mutually commuting local subalgebras. -/
theorem futureLayerNet_isEinsteinLocal : B.futureLayerNet.IsEinsteinLocal Disjoint := by
  intro I J hdisj
  exact B.localizedSubalgebra_subset_algComplement
    (B.isProjection_futureRegionProj I) (B.isProjection_futureRegionProj J)
    (B.futureRegionProj_mul_of_disjoint hdisj)

/-- Causal reversal `B.flipAut` transports `B.pastLayerNet` onto `B.futureLayerNet`. -/
theorem pastLayerNet_mapFlipAut : B.pastLayerNet.mapFlipAut = B.futureLayerNet := by
  apply LocalNet.ext
  intro I
  have hFP : IsProjection (B.flipAut (B.pastRegionProj I)) := by
    rw [B.flipAut_pastRegionProj]
    exact B.isProjection_futureRegionProj I
  calc
    B.pastLayerNet.mapFlipAut.region I
      = B.localizedSubalgebra (B.flipAut (B.pastRegionProj I)) hFP :=
        B.localizedSubalgebra_map_flipAut (B.isProjection_pastRegionProj I) hFP
    _ = B.futureLayerNet.region I :=
        B.localizedSubalgebra_congr hFP (B.isProjection_futureRegionProj I)
          (B.flipAut_pastRegionProj I)

/-- Causal reversal `B.flipAut` transports `B.futureLayerNet` onto `B.pastLayerNet`. -/
theorem futureLayerNet_mapFlipAut : B.futureLayerNet.mapFlipAut = B.pastLayerNet := by
  apply LocalNet.ext
  intro I
  have hFP : IsProjection (B.flipAut (B.futureRegionProj I)) := by
    rw [B.flipAut_futureRegionProj]
    exact B.isProjection_pastRegionProj I
  calc
    B.futureLayerNet.mapFlipAut.region I
      = B.localizedSubalgebra (B.flipAut (B.futureRegionProj I)) hFP :=
        B.localizedSubalgebra_map_flipAut (B.isProjection_futureRegionProj I) hFP
    _ = B.pastLayerNet.region I :=
        B.localizedSubalgebra_congr hFP (B.isProjection_pastRegionProj I)
          (B.flipAut_futureRegionProj I)

@[simp]
theorem pastLayerNet_empty : B.pastLayerNet.region ∅ = ⊥ := by
  have h0 : IsProjection (0 : B.Alg) :=
    ⟨mul_zero 0, by change star (0 : B.Alg) = 0; exact star_zero B.Alg⟩
  exact (B.localizedSubalgebra_congr (B.isProjection_pastRegionProj ∅) h0
    B.pastRegionProj_empty).trans (B.localizedSubalgebra_zero h0)

@[simp]
theorem futureLayerNet_empty : B.futureLayerNet.region ∅ = ⊥ := by
  have h0 : IsProjection (0 : B.Alg) :=
    ⟨mul_zero 0, by change star (0 : B.Alg) = 0; exact star_zero B.Alg⟩
  exact (B.localizedSubalgebra_congr (B.isProjection_futureRegionProj ∅) h0
    B.futureRegionProj_empty).trans (B.localizedSubalgebra_zero h0)

@[simp]
theorem pastLayerNet_range_causalDepth :
    B.pastLayerNet.region (Finset.range B.causalDepth) = ⊤ := by
  have h1 : IsProjection (1 : B.Alg) :=
    ⟨mul_one 1, by change star (1 : B.Alg) = 1; exact star_one B.Alg⟩
  exact (B.localizedSubalgebra_congr (B.isProjection_pastRegionProj _) h1
    B.pastRegionProj_range_causalDepth).trans (B.localizedSubalgebra_one h1)

@[simp]
theorem futureLayerNet_range_causalDepth :
    B.futureLayerNet.region (Finset.range B.causalDepth) = ⊤ := by
  have h1 : IsProjection (1 : B.Alg) :=
    ⟨mul_one 1, by change star (1 : B.Alg) = 1; exact star_one B.Alg⟩
  exact (B.localizedSubalgebra_congr (B.isProjection_futureRegionProj _) h1
    B.futureRegionProj_range_causalDepth).trans (B.localizedSubalgebra_one h1)

theorem pastLayerProj_mem_pastLayerNet (k : ℕ) :
    B.pastLayerProj k ∈ B.pastLayerNet.region {k} := by
  rw [← B.pastRegionProj_singleton k]
  exact B.self_mem_localizedSubalgebra (B.isProjection_pastRegionProj {k})

theorem corner_pastLayerProj_mem_pastLayerNet (k : ℕ) (x : B.Alg) :
    B.pastLayerProj k * x * B.pastLayerProj k ∈ B.pastLayerNet.region {k} := by
  rw [← B.pastRegionProj_singleton k]
  exact B.corner_mem_localizedSubalgebra (B.isProjection_pastRegionProj {k}) x

end BoundedSystem
