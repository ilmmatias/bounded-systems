module

public import BoundedSystem.Information

/-!
This module defines `flipAut`-equivariant `*-algebra` embeddings between bounded systems:

- `AlgebraEmbedding B₁ B₂`: unital `*-algebra` homomorphisms `B₁.Alg →⋆ₐ[ℂ] B₂.Alg` intertwining
  `B₁.flipAut` and `B₂.flipAut`.
- Identity, composition, and state pullback preserving normalization and `flipAut`-invariance.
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

end AlgebraEmbedding

end BoundedSystem
