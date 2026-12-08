module

public import BoundedSystem.DoobSchur

/-!
This module develops renormalization group pullback and Lyapunov balance for any `BoundedSystem`:

- RG pullback `rgOpPullback E α L = E ∘ L ∘ α` for a coarse-graining operator
  `E : B.Alg →L[ℂ] B.Alg` and unital `*-endomorphism` `α : B.Alg →⋆ₐ[ℂ] B.Alg`, proving identity,
  composition, and intertwining fixed-point laws.
- Lyapunov balance `lyapunovOp L x = star (L x) * x + star x * L x`, vanishing on the kernel of `L`
  and covariant under intertwining `*-endomorphisms`.
- `exists_scale_endomorphism_rg_witness` exhibits a non-surjective unital `*-endomorphism` `α` with
  a left-inverse coarse-graining map `E` (`E ∘ α = 1`, `E 1 = 1`) fixing the identity under
  `rgOpPullback E α`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralRGFlow

variable {B : BoundedSystem.{u}}

/-- RG pullback `E ∘ L ∘ α` of a linear operator `L` along a unital `*-endomorphism` `α` and
coarse-graining operator `E`. -/
noncomputable def rgOpPullback (E : B.Alg →L[ℂ] B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg)
    (L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  E.comp (L.comp (starAlgHomCLM α))

theorem rgOpPullback_id (L : B.Alg →L[ℂ] B.Alg) :
    rgOpPullback (1 : B.Alg →L[ℂ] B.Alg) (StarAlgHom.id ℂ B.Alg) L = L := by
  ext x; rfl

theorem rgOpPullback_comp (E₁ E₂ : B.Alg →L[ℂ] B.Alg) (α₁ α₂ : B.Alg →⋆ₐ[ℂ] B.Alg)
    (L : B.Alg →L[ℂ] B.Alg) :
    rgOpPullback E₁ α₁ (rgOpPullback E₂ α₂ L) =
      rgOpPullback (E₁.comp E₂) (α₂.comp α₁) L := by
  ext x; rfl

/-- If `L` intertwines `α` (`L ∘ α = α ∘ L`) and `E` is a left inverse to `α` (`E ∘ α = 1`), then
`L` is a fixed point of `rgOpPullback E α`. -/
theorem rgOpPullback_fixed_of_intertwine {E L : B.Alg →L[ℂ] B.Alg} {α : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hleft : E.comp (starAlgHomCLM α) = 1)
    (hinter : L.comp (starAlgHomCLM α) = (starAlgHomCLM α).comp L) :
    rgOpPullback E α L = L := by
  unfold rgOpPullback
  rw [hinter, ← ContinuousLinearMap.comp_assoc, hleft]; ext x; rfl

/-- Lyapunov balance `star (L x) * x + star x * L x` of a linear operator `L`. -/
def lyapunovOp (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  star (L x) * x + star x * L x

theorem lyapunovOp_zero_of_ker {L : B.Alg →L[ℂ] B.Alg} {x : B.Alg} (hx : L x = 0) :
    lyapunovOp L x = 0 := by
  unfold lyapunovOp
  rw [hx, star_zero, zero_mul, mul_zero, add_zero]

theorem lyapunovOp_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {L L' : B.Alg →L[ℂ] B.Alg}
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    lyapunovOp L' (Φ x) = Φ (lyapunovOp L x) := by
  have hL' : L' (Φ x) = Φ (L x) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hL
  unfold lyapunovOp
  rw [hL', map_add, map_mul, map_mul, map_star, map_star]

end GeneralRGFlow

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a non-surjective unital `*-endomorphism` `α` and a left-inverse
coarse-graining operator `E` (`E ∘ α = 1`, `E 1 = 1`) such that `rgOpPullback E α` fixes the
identity operator. -/
theorem exists_scale_endomorphism_rg_witness :
    ∃ (α : B.Alg →⋆ₐ[ℂ] B.Alg) (E : B.Alg →L[ℂ] B.Alg),
      E 1 = 1 ∧
      E.comp (starAlgHomCLM α) = 1 ∧
      ¬ Function.Surjective α ∧
      rgOpPullback E α (1 : B.Alg →L[ℂ] B.Alg) = 1 := by
  rcases B.exists_proper_starAlgHom_leftInverse with ⟨α, E, hE1, hleft, hnot_surj⟩
  exact ⟨α, E, hE1, hleft, hnot_surj, rgOpPullback_fixed_of_intertwine hleft (by ext x; rfl)⟩

end BoundedSystem
