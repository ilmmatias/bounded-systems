module

public import BoundedSystem.GNS

/-!
This module defines Hilbert-space `*-representations` of a `BoundedSystem` `B`:

- `B.HilbertRep ℋ`: unital `*-algebra` homomorphisms `B.Alg →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)`.
- Entire-resolvent transport (`∀ z, IsUnit (1 - z • π B.fwd)`), the `flipAut`-twisted
  representation
  `π ∘ B.flipAut`, and the canonical GNS representation `B.gnsHilbertRep ω`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

abbrev HilbertRep (B : BoundedSystem.{u})
    (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] :=
  B.Alg →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)

variable (B : BoundedSystem.{u})

section RepProperties

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

theorem hilbertRep_isUnit_one_sub (π : B.HilbertRep ℋ) (z : ℂ) :
    IsUnit (1 - z • π B.fwd) := by
  have hu : IsUnit (π (1 - z • B.fwd)) := (B.acyclic z).map π.toRingHom
  simpa [map_sub, map_one, map_smul] using hu

noncomputable def hilbertRepTwist (π : B.HilbertRep ℋ) : B.HilbertRep ℋ :=
  π.comp B.flipAut.toStarAlgHom

@[simp]
theorem hilbertRepTwist_symGen (π : B.HilbertRep ℋ) :
    B.hilbertRepTwist π B.symGen = π B.symGen := by
  simp [hilbertRepTwist]

@[simp]
theorem hilbertRepTwist_fluxGen (π : B.HilbertRep ℋ) :
    B.hilbertRepTwist π B.fluxGen = -(π B.fluxGen) := by
  simp [hilbertRepTwist]

end RepProperties

noncomputable def gnsHilbertRep (ω : B.Alg →ₚ[ℂ] ℂ) : B.HilbertRep ω.GNS :=
  ω.gnsStarAlgHom

end BoundedSystem
