module

public import BoundedSystem.DoobSchur
public import BoundedSystem.MartinLevy

/-!
This module derives the inverse-metric and curvature geometry for any `BoundedSystem`:

- The inverse metric `invMetricOp L x = genCarreDuChamp L x` and the cross-variation form
  `invMetricCross L A x`, together with self-adjointness, Kadison-Schwarz positivity,
  drift-derivation invariance, and `*-endomorphism` covariance.
- Second-variation profile curvature (`invMetricOp_eq_curvature_of_harmonic`) and the Green-response
  equation `markovResolvent 1 (T - E) (invMetricOp (T - 1) x) = (1 - E) (-(star x * x))` for
  `T`-harmonic tangent elements (`invMetricOp_profile_green_response`).
- Metric variation operator `metricVariation A L x = A (invMetricOp L x) - invMetricCross L A x`,
  its kernel reduction (`metricVariation_of_ker`), and its `*-endomorphism` covariance
  (`metricVariation_starAlgHom`).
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

/-- Symmetric cross-variation `Γ_L(A x, x) + Γ_L(x, A x)` for operators `L, A` at `x`. -/
def invMetricCross (L A : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  (L (star (A x) * x) - star (A x) * L x - L (star (A x)) * x) +
    (L (star x * A x) - star x * L (A x) - L (star x) * A x)

theorem invMetricOp_one {L : B.Alg →L[ℂ] B.Alg} (hcons : L 1 = 0) :
    invMetricOp L 1 = 0 :=
  genCarreDuChamp_one hcons

theorem invMetricOp_isSelfAdjoint {L : B.Alg →L[ℂ] B.Alg} (hLstar : IsStarPreserving L)
    (x : B.Alg) :
    IsSelfAdjoint (invMetricOp L x) :=
  genCarreDuChamp_isSelfAdjoint hLstar x

theorem invMetricOp_nonneg_of_kadison_schwarz {Φ : B.Alg →L[ℂ] B.Alg}
    (hΦstar : IsStarPreserving Φ) (hKS : IsKadisonSchwarz Φ) (x : B.Alg) :
    (0 : B.Alg) ≤ invMetricOp (Φ - 1) x :=
  genCarreDuChamp_nonneg_of_kadison_schwarz hΦstar hKS x

/-- Adding a derivation drift `D` leaves the inverse metric `invMetricOp` unchanged. -/
theorem invMetricOp_add_derivation (L D L' : B.Alg →L[ℂ] B.Alg)
    (hadd : L' = L + D) (hder : IsDerivation D) (x : B.Alg) :
    invMetricOp L' x = invMetricOp L x :=
  genCarreDuChamp_add_derivation L D L' hadd hder x

/-- For any `*-automorphism` `Φ`, the conservative grading operator
`starAlgHomCLM Φ.toStarAlgHom - 1` has positive inverse metric `star (Φ y - y) * (Φ y - y)`. -/
theorem invMetricOp_aut_sub_one (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (y : B.Alg) :
    invMetricOp (starAlgHomCLM Φ.toStarAlgHom - 1) y = star (Φ y - y) * (Φ y - y) := by
  unfold invMetricOp genCarreDuChamp
  change (Φ (star y * y) - star y * y) - star y * (Φ y - y) - (Φ (star y) - star y) * y =
    star (Φ y - y) * (Φ y - y)
  rw [map_mul, map_star, star_sub]
  noncomm_ring

/-- Second-variation curvature identity `-L (-(star (E x) * E x)) = invMetricOp L (E x)` on the
range of any `*-preserving` harmonic projection `E` (`L ∘ E = 0`). -/
theorem invMetricOp_eq_curvature_of_harmonic {L E : B.Alg →L[ℂ] B.Alg}
    (hLE : L.comp E = 0) (hEstar : IsStarPreserving E) (x : B.Alg) :
    -L (-(star (E x) * E x)) = invMetricOp L (E x) :=
  curvature_eq_genCarreDuChamp_of_harmonic hLE hEstar x

/-- For a transition operator `T` with `*-preserving` stationary projection `E` (`E ∘ (1 - E) = 0`,
`T ∘ E = E`, `E ∘ T = E`, `‖T - E‖ < 1`), the Green operator `markovResolvent 1 (T - E)` maps the
local quadratic variation `invMetricOp (T - 1) (E x)` to `(1 - E) (-(star (E x) * E x))`. -/
theorem invMetricOp_profile_green_response {T E : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0) (hTE : T.comp E = E) (hET : E.comp T = E)
    (hEstar : IsStarPreserving E) (hK : ‖T - E‖ < 1) (x : B.Alg) :
    markovResolvent 1 (T - E) (invMetricOp (T - 1) (E x)) =
      ((1 : B.Alg →L[ℂ] B.Alg) - E) (-(star (E x) * E x)) := by
  have hLE : (T - 1).comp E = 0 := by
    ext y
    have hy : T (E y) = E y := congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U y) hTE
    change T (E y) - E y = 0
    rw [hy, sub_self]
  have hcurv : invMetricOp (T - 1) (E x) = -(star (E x) * E x) - T (-(star (E x) * E x)) := by
    rw [← invMetricOp_eq_curvature_of_harmonic hLE hEstar x]
    change -(T (-(star (E x) * E x)) - -(star (E x) * E x)) =
      -(star (E x) * E x) - T (-(star (E x) * E x))
    abel
  rw [hcurv]
  exact (riesz_potential_harmonic_decomp hE hTE hET hK (-(star (E x) * E x))).2.1

/-- Covariance of `invMetricOp` under any `*-endomorphism` `Φ` intertwining `L` and `L'`. -/
theorem invMetricOp_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {L L' : B.Alg →L[ℂ] B.Alg}
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    invMetricOp L' (Φ x) = Φ (invMetricOp L x) := by
  have hL' : ∀ a : B.Alg, L' (Φ a) = Φ (L a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hL
  unfold invMetricOp genCarreDuChamp
  rw [← map_star Φ, ← map_mul Φ, hL' (star x * x), hL' x, hL' (star x),
    map_sub Φ, map_sub Φ, map_mul Φ, map_mul Φ, map_star Φ]

/-- Variation of the inverse metric `invMetricOp L` along an operator `A`:
`A (invMetricOp L x) - invMetricCross L A x`. -/
def metricVariation (A L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  A (invMetricOp L x) - invMetricCross L A x

/-- On the range of any kernel projection `E` (`A ∘ E = 0`), `metricVariation A L (E x)` reduces to
`A (invMetricOp L (E x))`. -/
theorem metricVariation_of_ker {A L E : B.Alg →L[ℂ] B.Alg}
    (hAE : A.comp E = 0) (x : B.Alg) :
    metricVariation A L (E x) = A (invMetricOp L (E x)) := by
  have hx : A (E x) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hAE
  have hcross : invMetricCross L A (E x) = 0 := by
    unfold invMetricCross
    simp [hx]
  unfold metricVariation
  rw [hcross, sub_zero]

/-- Covariance of `metricVariation` under any `*-endomorphism` `Φ` intertwining `(A, L)` and
`(A', L')`. -/
theorem metricVariation_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {A A' L L' : B.Alg →L[ℂ] B.Alg}
    (hA : A'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp A)
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    metricVariation A' L' (Φ x) = Φ (metricVariation A L x) := by
  have hA' : ∀ a : B.Alg, A' (Φ a) = Φ (A a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hA
  have hL' : ∀ a : B.Alg, L' (Φ a) = Φ (L a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hL
  have hcross : invMetricCross L' A' (Φ x) = Φ (invMetricCross L A x) := by
    unfold invMetricCross
    have h1 : L' (star (A' (Φ x)) * Φ x) = Φ (L (star (A x) * x)) := by
      rw [hA' x, ← map_star Φ, ← map_mul Φ, hL']
    have h2 : L' (star (Φ x) * A' (Φ x)) = Φ (L (star x * A x)) := by
      rw [hA' x, ← map_star Φ, ← map_mul Φ, hL']
    have h3 : L' (star (A' (Φ x))) = Φ (L (star (A x))) := by
      rw [hA' x, ← map_star Φ, hL']
    have h4 : L' (star (Φ x)) = Φ (L (star x)) := by
      rw [← map_star Φ, hL']
    rw [h1, h2, h3, h4, hA' x, hL' x, hL' (A x), map_add Φ, map_sub Φ, map_sub Φ, map_sub Φ,
      map_sub Φ, map_mul Φ, map_mul Φ, map_mul Φ, map_mul Φ, map_star Φ, map_star Φ]
  unfold metricVariation
  rw [invMetricOp_starAlgHom hL x, hA' (invMetricOp L x), hcross, map_sub Φ]

end GeneralRelativity

