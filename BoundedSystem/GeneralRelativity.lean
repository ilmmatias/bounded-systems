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
- `exists_invMetric_doob_curvature_witness` constructs a conservative operator `L = P - 1` with
  nonzero nonnegative `invMetricOp L x`, nonzero `metricVariation P L x`, and Doob deformation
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

/-- Symmetric cross-variation `Γ_L(A x, x) + Γ_L(x, A x)` for operators `L, A` at `x`. -/
def invMetricCross (L A : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  (L (star (A x) * x) - star (A x) * L x - L (star (A x)) * x) +
    (L (star x * A x) - star x * L (A x) - L (star x) * A x)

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

/-- For any `*-automorphism` `Φ`, the conservative grading operator
`starAlgHomCLM Φ.toStarAlgHom - 1` has positive inverse metric `star (Φ y - y) * (Φ y - y)`. -/
theorem invMetricOp_aut_sub_one (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (y : B.Alg) :
    invMetricOp (starAlgHomCLM Φ.toStarAlgHom - 1) y = star (Φ y - y) * (Φ y - y) := by
  unfold invMetricOp genCarreDuChamp
  change (Φ (star y * y) - star y * y) - star y * (Φ y - y) - (Φ (star y) - star y) * y =
    star (Φ y - y) * (Φ y - y)
  rw [map_mul, map_star, star_sub]
  noncomm_ring

/-- Second-variation curvature identity `-L (-(star x * x)) = invMetricOp L x` for any harmonic
element (`L x = 0`, `L (star x) = 0`). -/
theorem invMetricOp_eq_curvature_of_harmonic {L : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hx : L x = 0) (hsx : L (star x) = 0) :
    -L (-(star x * x)) = invMetricOp L x :=
  curvature_eq_genCarreDuChamp_of_harmonic hx hsx

/-- For a transition operator `T` with stationary projection `E` (`E ∘ (1 - E) = 0`, `T ∘ E = E`,
`E ∘ T = E`, `‖T - E‖ < 1`) and a `T`-harmonic tangent element `x` (`T x = x`,
`T (star x) = star x`), the Green operator `markovResolvent 1 (T - E)` maps the local quadratic
variation `invMetricOp (T - 1) x` to the projected second-order logarithmic correction
`(1 - E) (-(star x * x))`. -/
theorem invMetricOp_profile_green_response {T E : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0) (hTE : T.comp E = E) (hET : E.comp T = E)
    (hK : ‖T - E‖ < 1) {x : B.Alg} (hx : T x = x) (hsx : T (star x) = star x) :
    markovResolvent 1 (T - E) (invMetricOp (T - 1) x) =
      ((1 : B.Alg →L[ℂ] B.Alg) - E) (-(star x * x)) := by
  have hLx : (T - 1) x = 0 := by
    change T x - x = 0; rw [hx, sub_self]
  have hLsx : (T - 1) (star x) = 0 := by
    change T (star x) - star x = 0; rw [hsx, sub_self]
  have hcurv : invMetricOp (T - 1) x = -(star x * x) - T (-(star x * x)) := by
    rw [← invMetricOp_eq_curvature_of_harmonic hLx hLsx]
    change -(T (-(star x * x)) - -(star x * x)) = -(star x * x) - T (-(star x * x))
    abel
  rw [hcurv]
  exact (riesz_potential_harmonic_decomp hE hTE hET hK (-(star x * x))).2.1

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

/-- Whenever `A x = 0` and `A (star x) = 0`, `metricVariation A L x` reduces to
`A (invMetricOp L x)`. -/
theorem metricVariation_of_ker {A L : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hx : A x = 0) (hsx : A (star x) = 0) (hAstar : A (star x) = star (A x)) :
    metricVariation A L x = A (invMetricOp L x) := by
  have _ : star (A x) = 0 := by rw [← hAstar, hsx]
  have hcross : invMetricCross L A x = 0 := by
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

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a conservative operator `L = P - 1` and an element `x` with nonzero
nonnegative inverse metric `invMetricOp L x`, nonzero metric variation `metricVariation P L x`, and
Doob deformation `doobGen L (1 + star x) ≠ L`. -/
theorem exists_invMetric_doob_curvature_witness :
    ∃ (P L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      P 1 = 1 ∧ L = P - 1 ∧ L 1 = 0 ∧
      (0 : B.Alg) ≤ invMetricOp L x ∧
      invMetricOp L x ≠ 0 ∧
      metricVariation P L x ≠ 0 ∧
      doobGen L (1 + star x) 1 = 0 ∧
      doobGen L (1 + star x) ≠ L := by
  rcases B.exists_signAut_odd_step with ⟨Φ, x, _, hx_ne, hinv, hmul, hΦx⟩
  have hxx : x * x = 0 := by
    rw [hinv, sub_mul, one_mul, mul_add, mul_one] at hmul
    have h1 : (1 : B.Alg) - x * x = 1 := by
      have h2 : (1 : B.Alg) + x - (x + x * x) = 1 - x * x := by abel
      rwa [h2] at hmul
    exact sub_eq_self.mp h1
  have hse_sq : star x * star x = 0 := by
    have h := congrArg star hxx
    simpa only [star_mul, star_zero] using h
  have hΦsx : Φ (star x) = -star x := by rw [map_star, hΦx, star_neg]
  have hΦsxx : Φ (star x * x) = star x * x := by rw [map_mul, hΦsx, hΦx, neg_mul_neg]
  let h : B.Alg := 1 + star x
  let g : B.Alg := 1 - star x
  have hgL : g * h = 1 := by
    dsimp only [g, h]; rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hse_sq]; abel
  have hgR : h * g = 1 := by
    dsimp only [g, h]; rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hse_sq]; abel
  have hinv_h : Ring.inverse h = g := Ring.inverse_unit ⟨h, g, hgR, hgL⟩
  let P : B.Alg →L[ℂ] B.Alg :=
    ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom)
  let L : B.Alg →L[ℂ] B.Alg := P - 1
  have hP1 : P 1 = 1 := by
    change ((2 : ℂ)⁻¹) • ((1 : B.Alg) + Φ 1) = 1
    rw [map_one, ← two_smul ℂ (1 : B.Alg), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hL1 : L 1 = 0 := by change P 1 - 1 = 0; rw [hP1, sub_self]
  have hPx : P x = 0 := by
    change ((2 : ℂ)⁻¹) • (x + Φ x) = 0; rw [hΦx, add_neg_cancel, smul_zero]
  have hPsx : P (star x) = 0 := by
    change ((2 : ℂ)⁻¹) • (star x + Φ (star x)) = 0; rw [hΦsx, add_neg_cancel, smul_zero]
  have hPsxx : P (star x * x) = star x * x := by
    change ((2 : ℂ)⁻¹) • (star x * x + Φ (star x * x)) = star x * x
    rw [hΦsxx, ← two_smul ℂ (star x * x), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hPh : P h = 1 := by dsimp only [h]; rw [map_add, hP1, hPsx, add_zero]
  have hLx : L x = -x := by change P x - x = -x; rw [hPx, zero_sub]
  have hLsx : L (star x) = -star x := by change P (star x) - star x = -star x; rw [hPsx, zero_sub]
  have hLsxx : L (star x * x) = 0 := by change P (star x * x) - star x * x = 0; rw [hPsxx, sub_self]
  have hLh : L h = -star x := by change P h - h = -star x; rw [hPh]; dsimp only [h]; abel
  have hcdc : invMetricOp L x = star x * x + star x * x := by
    unfold invMetricOp genCarreDuChamp
    rw [hLsxx, hLx, hLsx, mul_neg, neg_mul, zero_sub, neg_neg, sub_neg_eq_add]
  have hcdc_nn : (0 : B.Alg) ≤ invMetricOp L x := by
    rw [hcdc]; exact add_nonneg (star_mul_self_nonneg x) (star_mul_self_nonneg x)
  have hsxx_ne : star x * x ≠ 0 := fun h0 ↦ hx_ne (star_mul_self_eq_zero.mp h0)
  have h2sxx_ne : star x * x + star x * x ≠ 0 := by
    intro h0
    have h2 : (2 : ℂ) • (star x * x) = 0 := by rwa [two_smul]
    have h1 := congrArg (((2 : ℂ)⁻¹) • ·) h2
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at h1
    exact hsxx_ne h1
  have hcdc_ne : invMetricOp L x ≠ 0 := by rw [hcdc]; exact h2sxx_ne
  have hg2 : metricVariation P L x = invMetricOp L x := by
    have hPstar : P (star x) = star (P x) := by rw [hPsx, hPx, star_zero]
    rw [metricVariation_of_ker hPx hPsx hPstar, hcdc, map_add, hPsxx]
  have hg2_ne : metricVariation P L x ≠ 0 := by
    rw [hg2]; exact hcdc_ne
  have hhx : h * x = x + star x * x := by dsimp only [h]; rw [add_mul, one_mul]
  have hdoobGen_x : doobGen L h x = -x + (star x * x + star x * x) := by
    change Ring.inverse h * L (h * x) - (Ring.inverse h * L h) * x = _
    rw [hinv_h, hhx, map_add, hLx, hLsxx, add_zero, hLh]
    dsimp only [g]
    rw [sub_mul, one_mul, mul_neg, mul_neg, sub_mul, one_mul, neg_mul, hse_sq, sub_zero]
    abel
  refine ⟨P, L, x, hP1, rfl, hL1, hcdc_nn, hcdc_ne, hg2_ne, doobGen_one L h, ?_⟩
  intro heq
  have hx := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) heq
  change doobGen L h x = L x at hx
  rw [hdoobGen_x, hLx] at hx
  have h0 : star x * x + star x * x = 0 := by
    have h1 := congrArg (fun u : B.Alg ↦ x + u) hx
    simpa only [add_neg_cancel_left, add_neg_cancel] using h1
  exact h2sxx_ne h0

end BoundedSystem
