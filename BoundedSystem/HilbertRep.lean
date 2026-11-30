module

public import BoundedSystem.GNS

/-!
This module defines Hilbert-space `*-representations` of a `BoundedSystem` `B`:

- `B.HilbertRep ℋ`: unital `*-algebra` homomorphisms `B.Alg →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)`.
- Entire-resolvent transport (`∀ z, IsUnit (1 - z • π B.fwd)`), nilpotency at `B.causalDepth`,
  and scaled partial-isometry transport on `ℋ →L[ℂ] ℋ`.
- The `flipAut`-twisted and `signAut`-twisted representations `hilbertRepTwist` and
  `hilbertRepSignTwist`, plus the canonical GNS representation `B.gnsHilbertRep ω`.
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

theorem hilbertRep_fwd_pow_causalDepth (π : B.HilbertRep ℋ) :
    (π B.fwd) ^ B.causalDepth = 0 := by
  rw [← map_pow, B.fwd_pow_causalDepth, map_zero]

theorem hilbertRep_bwd_pow_causalDepth (π : B.HilbertRep ℋ) :
    (π B.bwd) ^ B.causalDepth = 0 := by
  rw [← map_pow, B.bwd_pow_causalDepth, map_zero]

theorem hilbertRep_power_scaled_partial_isometry (π : B.HilbertRep ℋ) (k : ℕ) :
    (π B.fwd) ^ k * star ((π B.fwd) ^ k) * (π B.fwd) ^ k =
      ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • (π B.fwd) ^ k := by
  have h := congrArg π (B.power_scaled_partial_isometry k)
  rw [map_mul, map_mul, map_star, map_smul, map_pow] at h
  exact h

noncomputable def hilbertRepTwist (π : B.HilbertRep ℋ) : B.HilbertRep ℋ :=
  π.comp B.flipAut.toStarAlgHom

noncomputable def hilbertRepSignTwist (π : B.HilbertRep ℋ) : B.HilbertRep ℋ :=
  π.comp B.signAut.toStarAlgHom

@[simp]
theorem hilbertRepTwist_fwd (π : B.HilbertRep ℋ) :
    B.hilbertRepTwist π B.fwd = π B.bwd := by
  change π (B.flipAut B.fwd) = π B.bwd
  rw [B.flipAut_fwd]
  rfl

@[simp]
theorem hilbertRepTwist_bwd (π : B.HilbertRep ℋ) :
    B.hilbertRepTwist π B.bwd = π B.fwd := by
  simp [hilbertRepTwist, flipAut_bwd]

@[simp]
theorem hilbertRepTwist_symGen (π : B.HilbertRep ℋ) :
    B.hilbertRepTwist π B.symGen = π B.symGen := by
  simp [hilbertRepTwist]

@[simp]
theorem hilbertRepTwist_fluxGen (π : B.HilbertRep ℋ) :
    B.hilbertRepTwist π B.fluxGen = -(π B.fluxGen) := by
  simp [hilbertRepTwist]

@[simp]
theorem hilbertRepSignTwist_symGen (π : B.HilbertRep ℋ) :
    B.hilbertRepSignTwist π B.symGen = -(π B.symGen) := by
  simp [hilbertRepSignTwist]

@[simp]
theorem hilbertRepSignTwist_fluxGen (π : B.HilbertRep ℋ) :
    B.hilbertRepSignTwist π B.fluxGen = -(π B.fluxGen) := by
  simp [hilbertRepSignTwist]

end RepProperties

noncomputable def gnsHilbertRep (ω : B.Alg →ₚ[ℂ] ℂ) : B.HilbertRep ω.GNS :=
  ω.gnsStarAlgHom

end BoundedSystem
