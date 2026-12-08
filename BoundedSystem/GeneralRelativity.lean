module

public import BoundedSystem.DoobSchur

/-!
This module derives the inverse-metric geometry for any `BoundedSystem`:

- The inverse metric `invMetricOp L x = genCarreDuChamp L x` identifies the inverse metric with the
  quadratic carré du champ of a linear operator `L`, proving self-adjointness, Kadison-Schwarz
  positivity, drift-derivation invariance, harmonic second-variation curvature
  (`invMetricOp_eq_curvature_of_harmonic`), and `*-endomorphism` covariance
  (`invMetricOp_starAlgHom`).
- `exists_invMetric_doob_curvature_witness` exhibits a conservative Cuntz transfer operator `L` with
  nonzero, nonnegative inverse metric `invMetricOp L x` and nontrivial Doob deformation
  `doobGen L (1 + star x) ≠ L`.
-/

@[expose] public section

open scoped ComplexOrder
open BoundedSystem

universe u

section GeneralRelativity

variable {B : BoundedSystem.{u}}

/-- Inverse metric `invMetricOp L x = genCarreDuChamp L x`. -/
def invMetricOp (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  genCarreDuChamp L x

theorem invMetricOp_one {L : B.Alg →L[ℂ] B.Alg} (hcons : L 1 = 0) :
    invMetricOp L 1 = 0 :=
  genCarreDuChamp_one hcons

theorem invMetricOp_isSelfAdjoint {L : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hLstar_x : L (star x) = star (L x))
    (hLstar_xx : star (L (star x * x)) = L (star x * x)) :
    IsSelfAdjoint (invMetricOp L x) :=
  genCarreDuChamp_isSelfAdjoint hLstar_x hLstar_xx

theorem invMetricOp_nonneg_of_kadison_schwarz {Φ : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hΦstar : Φ (star x) = star (Φ x))
    (hKS : Φ (star x) * Φ x ≤ Φ (star x * x)) :
    (0 : B.Alg) ≤ invMetricOp (Φ - 1) x :=
  genCarreDuChamp_nonneg_of_kadison_schwarz hΦstar hKS

/-- Adding a derivation drift `D` leaves the inverse metric `invMetricOp` unchanged. -/
theorem invMetricOp_add_derivation (L D L' : B.Alg →L[ℂ] B.Alg)
    (hadd : L' = L + D) {x : B.Alg}
    (hder : D (star x * x) = D (star x) * x + star x * D x) :
    invMetricOp L' x = invMetricOp L x :=
  genCarreDuChamp_add_derivation L D L' hadd hder

/-- Second-variation curvature identity `-L (-(star x * x)) = invMetricOp L x` for any harmonic
element (`L x = 0`, `L (star x) = 0`). -/
theorem invMetricOp_eq_curvature_of_harmonic {L : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hx : L x = 0) (hsx : L (star x) = 0) :
    -L (-(star x * x)) = invMetricOp L x :=
  curvature_eq_genCarreDuChamp_of_harmonic hx hsx

/-- Covariance of `invMetricOp` under any `*-endomorphism` `Φ` intertwining `L` and `L'`. -/
theorem invMetricOp_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {L L' : B.Alg →L[ℂ] B.Alg}
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    invMetricOp L' (Φ x) = Φ (invMetricOp L x) := by
  have hL' : ∀ a : B.Alg, L' (Φ a) = Φ (L a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hL
  unfold invMetricOp genCarreDuChamp
  rw [← map_star Φ, ← map_mul Φ, hL' (star x * x), hL' x, hL' (star x),
    map_sub Φ, map_sub Φ, map_mul Φ, map_mul Φ, map_star Φ]

end GeneralRelativity

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a conservative Cuntz transfer operator `L = P - 1` and an element
`x` with nonzero, nonnegative inverse metric `invMetricOp L x` and nontrivial Doob deformation
`doobGen L (1 + star x) ≠ L`. -/
theorem exists_invMetric_doob_curvature_witness :
    ∃ (P L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      P 1 = 1 ∧ L = P - 1 ∧ L 1 = 0 ∧
      (0 : B.Alg) ≤ invMetricOp L x ∧
      invMetricOp L x ≠ 0 ∧
      doobGen L (1 + star x) 1 = 0 ∧
      doobGen L (1 + star x) ≠ L := by
  rcases B.exists_doob_carreDuChamp_witness with
    ⟨P, L, x, _, _, hP1, hLP, hL1, hdoob1, _, hnn, hne, hdoob_ne, _⟩
  exact ⟨P, L, x, hP1, hLP, hL1, hnn, hne, hdoob1, hdoob_ne⟩

end BoundedSystem
