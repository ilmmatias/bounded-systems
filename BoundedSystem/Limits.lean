module

public import BoundedSystem.Information
public import BoundedSystem.TrivialModel

/-!
This module defines `flipAut`-equivariant `*-algebra` embeddings between bounded systems:

- `AlgebraEmbedding B₁ B₂`: unital `*-algebra` homomorphisms `B₁.Alg →⋆ₐ[ℂ] B₂.Alg` intertwining
  `B₁.flipAut` and `B₂.flipAut`.
- Identity, composition, and state pullback preserving normalization and `flipAut`-invariance.
- Pushforward of `LocalNet`s (`mapLocalNet`) intertwining `LocalNet.mapFlipAut`, preservation of
  `IsProjection`, and the canonical embedding `fromTrivial : AlgebraEmbedding trivial B` into any
  `B : BoundedSystem.{0}`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

/-- A `ℤ₂`-equivariant unital `*-algebra` homomorphism between bounded systems. -/
structure AlgebraEmbedding (B₁ B₂ : BoundedSystem.{u}) where
  /-- Underlying unital `*-algebra` homomorphism. -/
  toStarAlgHom : B₁.Alg →⋆ₐ[ℂ] B₂.Alg
  /-- Equivariance with respect to the internal `ℤ₂` gauge automorphisms. -/
  map_flipAut : ∀ x, toStarAlgHom (B₁.flipAut x) = B₂.flipAut (toStarAlgHom x)

namespace AlgebraEmbedding

def id (B : BoundedSystem.{u}) : AlgebraEmbedding B B where
  toStarAlgHom := StarAlgHom.id ℂ B.Alg
  map_flipAut _ := rfl

def comp {B₁ B₂ B₃ : BoundedSystem.{u}}
    (g : AlgebraEmbedding B₂ B₃) (f : AlgebraEmbedding B₁ B₂) :
    AlgebraEmbedding B₁ B₃ where
  toStarAlgHom := g.toStarAlgHom.comp f.toStarAlgHom
  map_flipAut x := by
    simp only [StarAlgHom.comp_apply, f.map_flipAut, g.map_flipAut]

theorem pullback_one {B₁ B₂ : BoundedSystem.{u}} (f : AlgebraEmbedding B₁ B₂)
    (ω : B₂.Alg →ₚ[ℂ] ℂ) (hω : ω 1 = 1) :
    pullbackPosMap f.toStarAlgHom ω 1 = 1 := by
  rw [pullbackPosMap_apply, map_one, hω]

theorem pullback_flipAut {B₁ B₂ : BoundedSystem.{u}} (f : AlgebraEmbedding B₁ B₂)
    (ω : B₂.Alg →ₚ[ℂ] ℂ) (hinv : ∀ y, ω (B₂.flipAut y) = ω y) (x : B₁.Alg) :
    pullbackPosMap f.toStarAlgHom ω (B₁.flipAut x) = pullbackPosMap f.toStarAlgHom ω x := by
  rw [pullbackPosMap_apply, pullbackPosMap_apply, f.map_flipAut, hinv]

theorem map_isProjection {B₁ B₂ : BoundedSystem.{u}} (f : AlgebraEmbedding B₁ B₂)
    {P : B₁.Alg} (hP : IsProjection P) : IsProjection (f.toStarAlgHom P) := by
  refine ⟨?_, ?_⟩
  · rw [← map_mul, hP.1]
  · change star (f.toStarAlgHom P) = f.toStarAlgHom P
    rw [← map_star, hP.2.star_eq]

/-- Pushforward of a `LocalNet` on `B₁` along an `AlgebraEmbedding B₁ B₂`. -/
noncomputable def mapLocalNet {B₁ B₂ : BoundedSystem.{u}} {ι : Type*} [Preorder ι]
    (f : AlgebraEmbedding B₁ B₂) (N : B₁.LocalNet ι) : B₂.LocalNet ι where
  region i := (N.region i).map f.toStarAlgHom
  isotone _ _ hle := StarSubalgebra.map_mono (N.isotone hle)

theorem mapLocalNet_mapFlipAut {B₁ B₂ : BoundedSystem.{u}} {ι : Type*} [Preorder ι]
    (f : AlgebraEmbedding B₁ B₂) (N : B₁.LocalNet ι) :
    f.mapLocalNet N.mapFlipAut = (f.mapLocalNet N).mapFlipAut := by
  apply LocalNet.ext
  intro i
  ext y
  simp only [mapLocalNet, LocalNet.mapFlipAut, StarSubalgebra.mem_map]
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨f.toStarAlgHom a, ⟨a, ha, rfl⟩, (f.map_flipAut a).symm⟩
  · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨B₁.flipAut a, ⟨a, ha, rfl⟩, f.map_flipAut a⟩

/-- Canonical `ℤ₂`-equivariant embedding of `BoundedSystem.trivial` into any `BoundedSystem.{0}`. -/
noncomputable def fromTrivial (B : BoundedSystem.{0}) : AlgebraEmbedding trivial B where
  toStarAlgHom :=
    { toFun := fun (c : ℂ) ↦ c • (1 : B.Alg)
      map_one' := one_smul ℂ (1 : B.Alg)
      map_mul' := fun (c₁ c₂ : ℂ) ↦ by rw [smul_mul_smul_comm, mul_one]; rfl
      map_zero' := zero_smul ℂ (1 : B.Alg)
      map_add' := fun (c₁ c₂ : ℂ) ↦ add_smul c₁ c₂ (1 : B.Alg)
      commutes' := fun (c : ℂ) ↦ (Algebra.algebraMap_eq_smul_one c).symm
      map_star' := fun (c : ℂ) ↦ by rw [star_smul, star_one]; rfl }
  map_flipAut := fun (c : ℂ) ↦ by
    change c • (1 : B.Alg) = B.flipAut (c • (1 : B.Alg))
    rw [map_smul, map_one]

end AlgebraEmbedding

end BoundedSystem
