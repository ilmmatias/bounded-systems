module

public import BoundedSystem.MartinLevy
public import BoundedSystem.Dynamics

/-!
This module derives the Dyson-Schwinger resolvent equation and two-point perturbation theory for
any `BoundedSystem`:

- Two-point function `opTwoPoint R x = star x * R x` and its `*-endomorphism` covariance
  (`opTwoPoint_starAlgHom`).
- Second resolvent / Dyson-Schwinger identities (`dyson_schwinger_resolvent_left`,
  `dyson_schwinger_resolvent_right`) relating `markovResolvent S (L + V)` and `markovResolvent S L`
  for arbitrary shift operator `S`, free operator `L`, and interaction `V`.
- Two-point Dyson perturbation equation (`opTwoPoint_dyson_eq`).
- `exists_dyson_schwinger_qft_witness` exhibits a shift `S`, conservative free operator `L`, and
  conservative interaction `V` failing to commute with both `S` and `L`, satisfying the
  Dyson-Schwinger resolvent equation with distinct free and interacting two-point functions.
-/

@[expose] public section

open scoped ComplexOrder
open BoundedSystem

universe u

section GeneralQFT

variable {B : BoundedSystem.{u}}

/-- Two-point function `star x * R x` for a linear resolvent/propagator `R`. -/
def opTwoPoint (R : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  star x * R x

/-- Covariance of `opTwoPoint` under any `*-endomorphism` `Φ` intertwining `R` and `R'`. -/
theorem opTwoPoint_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {R R' : B.Alg →L[ℂ] B.Alg}
    (hR : R'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp R) (x : B.Alg) :
    opTwoPoint R' (Φ x) = Φ (opTwoPoint R x) := by
  have hR' : ∀ a : B.Alg, R' (Φ a) = Φ (R a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hR
  unfold opTwoPoint
  rw [← map_star Φ, hR' x, ← map_mul Φ]

/-- Left Dyson-Schwinger equation `R(L + V) - R(L) = R(L) ∘ V ∘ R(L + V)` for
`R = markovResolvent S`. -/
theorem dyson_schwinger_resolvent_left {S Sinv L V : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp L‖ < 1) (hLV : ‖Sinv.comp (L + V)‖ < 1) :
    markovResolvent S (L + V) - markovResolvent S L =
      (markovResolvent S L).comp (V.comp (markovResolvent S (L + V))) := by
  have hR0 := markovResolvent_spec_of_norm_lt hSL hSR hL
  have hR1 := markovResolvent_spec_of_norm_lt hSL hSR hLV
  ext x
  have h1 : markovResolvent S L ((S - L) (markovResolvent S (L + V) x)) =
      markovResolvent S (L + V) x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent S (L + V) x)) hR0.1
  have h2 : (S - (L + V)) (markovResolvent S (L + V) x) = x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hR1.2.1
  have hdiff : (S - L) (markovResolvent S (L + V) x) -
      (S - (L + V)) (markovResolvent S (L + V) x) = V (markovResolvent S (L + V) x) := by
    change (S (markovResolvent S (L + V) x) - L (markovResolvent S (L + V) x)) -
      (S (markovResolvent S (L + V) x) -
        (L (markovResolvent S (L + V) x) + V (markovResolvent S (L + V) x))) = _
    abel
  change markovResolvent S (L + V) x - markovResolvent S L x =
    markovResolvent S L (V (markovResolvent S (L + V) x))
  rw [← hdiff, map_sub, h1, h2]

/-- Right Dyson-Schwinger equation `R(L + V) - R(L) = R(L + V) ∘ V ∘ R(L)` for
`R = markovResolvent S`. -/
theorem dyson_schwinger_resolvent_right {S Sinv L V : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp L‖ < 1) (hLV : ‖Sinv.comp (L + V)‖ < 1) :
    markovResolvent S (L + V) - markovResolvent S L =
      (markovResolvent S (L + V)).comp (V.comp (markovResolvent S L)) := by
  have hR0 := markovResolvent_spec_of_norm_lt hSL hSR hL
  have hR1 := markovResolvent_spec_of_norm_lt hSL hSR hLV
  ext x
  have h1 : markovResolvent S (L + V) ((S - (L + V)) (markovResolvent S L x)) =
      markovResolvent S L x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent S L x)) hR1.1
  have h2 : (S - L) (markovResolvent S L x) = x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hR0.2.1
  have hdiff : (S - L) (markovResolvent S L x) -
      (S - (L + V)) (markovResolvent S L x) = V (markovResolvent S L x) := by
    change (S (markovResolvent S L x) - L (markovResolvent S L x)) -
      (S (markovResolvent S L x) -
        (L (markovResolvent S L x) + V (markovResolvent S L x))) = _
    abel
  change markovResolvent S (L + V) x - markovResolvent S L x =
    markovResolvent S (L + V) (V (markovResolvent S L x))
  rw [← hdiff, map_sub, h2, h1]

/-- Two-point Dyson perturbation equation
`opTwoPoint R x - opTwoPoint R₀ x = star x * R₀ (V (R x))`. -/
theorem opTwoPoint_dyson_eq {S Sinv L V : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp L‖ < 1) (hLV : ‖Sinv.comp (L + V)‖ < 1) (x : B.Alg) :
    opTwoPoint (markovResolvent S (L + V)) x - opTwoPoint (markovResolvent S L) x =
      star x * markovResolvent S L (V (markovResolvent S (L + V) x)) := by
  have hds := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x)
    (dyson_schwinger_resolvent_left hSL hSR hL hLV)
  change markovResolvent S (L + V) x - markovResolvent S L x =
    markovResolvent S L (V (markovResolvent S (L + V) x)) at hds
  unfold opTwoPoint
  rw [← mul_sub, hds]

end GeneralQFT

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a shift `S`, a conservative free operator `L`, a conservative
interaction `V` failing to commute with both `S` and `L`, and an element `x` satisfying the
Dyson-Schwinger resolvent equation with distinct free and interacting two-point functions. -/
theorem exists_dyson_schwinger_qft_witness :
    ∃ (S L V : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      L 1 = 0 ∧ V 1 = 0 ∧
      S.comp V ≠ V.comp S ∧
      V.comp L ≠ L.comp V ∧
      markovResolvent S (L + V) - markovResolvent S L =
        (markovResolvent S L).comp (V.comp (markovResolvent S (L + V))) ∧
      opTwoPoint (markovResolvent S (L + V)) x ≠ opTwoPoint (markovResolvent S L) x := by
  rcases B.exists_signAut_odd_step with ⟨Φ, e, hΦsymm, he_ne, hinv, hmul, hΦe⟩
  have hΦinv : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by
    simpa [hΦsymm] using Φ.apply_symm_apply y
  have hee : e * e = 0 := by
    rw [hinv, sub_mul, one_mul, mul_add, mul_one] at hmul
    have h1 : (1 : B.Alg) - e * e = 1 := by
      have h2 : (1 : B.Alg) + e - (e + e * e) = 1 - e * e := by abel
      rwa [h2] at hmul
    exact sub_eq_self.mp h1
  have hse_sq : star e * star e = 0 := by
    have h := congrArg star hee
    simpa only [star_mul, star_zero] using h
  have hΦse : Φ (star e) = -star e := by rw [map_star, hΦe, star_neg]
  let P : B.Alg →L[ℂ] B.Alg :=
    ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom)
  let Q : B.Alg →L[ℂ] B.Alg :=
    ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) - starAlgHomCLM Φ.toStarAlgHom)
  have hPP : P.comp P = P := by
    ext y
    change ((2 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • (y + Φ y) + Φ (((2 : ℂ)⁻¹) • (y + Φ y))) =
      ((2 : ℂ)⁻¹) • (y + Φ y)
    rw [map_smul, map_add, hΦinv, add_comm (Φ y) y, ← smul_add, ← two_smul ℂ (y + Φ y),
      smul_smul, smul_smul]
    congr 1; norm_num
  have hQQ : Q.comp Q = Q := by
    ext y
    change ((2 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • (y - Φ y) - Φ (((2 : ℂ)⁻¹) • (y - Φ y))) =
      ((2 : ℂ)⁻¹) • (y - Φ y)
    rw [map_smul, map_sub, hΦinv, ← smul_sub]
    have h1 : (y - Φ y) - (Φ y - y) = (2 : ℂ) • (y - Φ y) := by rw [two_smul]; abel
    rw [h1, smul_smul, smul_smul]
    congr 1; norm_num
  have hPQ : P.comp Q = 0 := by
    ext y
    change ((2 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • (y - Φ y) + Φ (((2 : ℂ)⁻¹) • (y - Φ y))) = 0
    rw [map_smul, map_sub, hΦinv, ← smul_add]
    have h1 : (y - Φ y) + (Φ y - y) = 0 := by abel
    rw [h1, smul_zero, smul_zero]
  have hQP : Q.comp P = 0 := by
    ext y
    change ((2 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • (y + Φ y) - Φ (((2 : ℂ)⁻¹) • (y + Φ y))) = 0
    rw [map_smul, map_add, hΦinv, add_comm (Φ y) y, sub_self, smul_zero]
  have hPaddQ : P + Q = 1 := by
    ext y
    change ((2 : ℂ)⁻¹) • (y + Φ y) + ((2 : ℂ)⁻¹) • (y - Φ y) = y
    rw [← smul_add]
    have h1 : (y + Φ y) + (y - Φ y) = (2 : ℂ) • y := by rw [two_smul]; abel
    rw [h1, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  let S : B.Alg →L[ℂ] B.Alg := (4 : ℂ) • P + (3 : ℂ) • Q
  let Sinv : B.Alg →L[ℂ] B.Alg := ((4 : ℂ)⁻¹) • P + ((3 : ℂ)⁻¹) • Q
  have hSL : Sinv.comp S = 1 := by
    dsimp only [S, Sinv]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hPP, hQQ, hPQ, hQP,
      smul_zero, add_zero, zero_add, smul_smul]
    rw [mul_inv_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), mul_inv_cancel₀ (by norm_num : (3 : ℂ) ≠ 0),
      one_smul, one_smul, hPaddQ]
  have hSR : S.comp Sinv = 1 := by
    dsimp only [S, Sinv]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hPP, hQQ, hPQ, hQP,
      smul_zero, add_zero, zero_add, smul_smul]
    rw [inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0),
      one_smul, one_smul, hPaddQ]
  let L : B.Alg →L[ℂ] B.Alg := (-(4 : ℂ)⁻¹) • Q
  let c : ℂ := ((8 : ℂ) * (((‖e‖ : ℝ) : ℂ) + 1))⁻¹
  have hc_pos : (0 : ℝ) < 8 * (‖e‖ + 1) := by positivity
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hden : (8 : ℂ) * (((‖e‖ : ℝ) : ℂ) + 1) = ((8 * (‖e‖ + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hden]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne')
  let V : B.Alg →L[ℂ] B.Alg := c • adOp (star e)
  have hΦnorm : ‖starAlgHomCLM Φ.toStarAlgHom‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [starAlgHomCLM_apply]
      simpa using NonUnitalStarAlgHom.norm_apply_le Φ.toStarAlgHom.toNonUnitalStarAlgHom y
  have hPnorm : ‖P‖ ≤ 1 := by
    dsimp only [P]
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    calc (2 : ℝ)⁻¹ * ‖(1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom‖
        ≤ (2 : ℝ)⁻¹ * (‖(1 : B.Alg →L[ℂ] B.Alg)‖ + ‖starAlgHomCLM Φ.toStarAlgHom‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = 1 := by norm_num
  have hQnorm : ‖Q‖ ≤ 1 := by
    dsimp only [Q]
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    calc (2 : ℝ)⁻¹ * ‖(1 : B.Alg →L[ℂ] B.Alg) - starAlgHomCLM Φ.toStarAlgHom‖
        ≤ (2 : ℝ)⁻¹ * (‖(1 : B.Alg →L[ℂ] B.Alg)‖ + ‖starAlgHomCLM Φ.toStarAlgHom‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = 1 := by norm_num
  have hSinv_norm : ‖Sinv‖ ≤ (7 / 12 : ℝ) := by
    dsimp only [Sinv]
    calc ‖((4 : ℂ)⁻¹) • P + ((3 : ℂ)⁻¹) • Q‖
        ≤ ‖((4 : ℂ)⁻¹) • P‖ + ‖((3 : ℂ)⁻¹) • Q‖ := norm_add_le _ _
      _ = (4 : ℝ)⁻¹ * ‖P‖ + (3 : ℝ)⁻¹ * ‖Q‖ := by
          rw [norm_smul ((4 : ℂ)⁻¹) P, norm_smul ((3 : ℂ)⁻¹) Q, norm_inv, norm_inv,
            Complex.norm_ofNat, Complex.norm_ofNat]
      _ ≤ (4 : ℝ)⁻¹ * 1 + (3 : ℝ)⁻¹ * 1 := by gcongr
      _ = 7 / 12 := by norm_num
  have hLnorm : ‖L‖ ≤ (4 : ℝ)⁻¹ := by
    dsimp only [L]
    rw [norm_smul, norm_neg, norm_inv, Complex.norm_ofNat]
    calc (4 : ℝ)⁻¹ * ‖Q‖ ≤ (4 : ℝ)⁻¹ * 1 := by gcongr
      _ = (4 : ℝ)⁻¹ := mul_one _
  have hVnorm : ‖V‖ ≤ (4 : ℝ)⁻¹ := by
    have had_norm : ‖adOp (star e)‖ ≤ 2 * ‖e‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      change ‖star e * y - y * star e‖ ≤ 2 * ‖e‖ * ‖y‖
      calc ‖star e * y - y * star e‖
          ≤ ‖star e * y‖ + ‖y * star e‖ := norm_sub_le _ _
        _ ≤ ‖star e‖ * ‖y‖ + ‖y‖ * ‖star e‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖e‖ * ‖y‖ := by rw [norm_star]; ring
    have hc_norm : ‖c‖ = (8 * (‖e‖ + 1))⁻¹ := by
      dsimp only [c]
      have hden : (8 : ℂ) * (((‖e‖ : ℝ) : ℂ) + 1) = ((8 * (‖e‖ + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [hden, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    dsimp only [V]
    rw [norm_smul, hc_norm]
    calc (8 * (‖e‖ + 1))⁻¹ * ‖adOp (star e)‖
        ≤ (8 * (‖e‖ + 1))⁻¹ * (2 * ‖e‖) := by gcongr
      _ ≤ (8 * (‖e‖ + 1))⁻¹ * (2 * (‖e‖ + 1)) := by gcongr; linarith
      _ = (4 : ℝ)⁻¹ := by field_simp [show ‖e‖ + 1 ≠ 0 by positivity]; ring
  have hSinvL : ‖Sinv.comp L‖ < 1 := by
    calc ‖Sinv.comp L‖ ≤ ‖Sinv‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (7 / 12 : ℝ) * (4 : ℝ)⁻¹ := by gcongr
      _ < 1 := by norm_num
  have hSinvLV : ‖Sinv.comp (L + V)‖ < 1 := by
    have hLV_norm : ‖L + V‖ ≤ (2 : ℝ)⁻¹ := by
      calc ‖L + V‖ ≤ ‖L‖ + ‖V‖ := norm_add_le _ _
        _ ≤ (4 : ℝ)⁻¹ + (4 : ℝ)⁻¹ := by gcongr
        _ = (2 : ℝ)⁻¹ := by norm_num
    calc ‖Sinv.comp (L + V)‖ ≤ ‖Sinv‖ * ‖L + V‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (7 / 12 : ℝ) * (2 : ℝ)⁻¹ := by gcongr
      _ < 1 := by norm_num
  have hL1 : L 1 = 0 := by
    change (-(4 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • ((1 : B.Alg) - Φ 1)) = 0
    rw [map_one, sub_self, smul_zero, smul_zero]
  have hV1 : V 1 = 0 := by
    change c • (star e * 1 - 1 * star e) = 0
    rw [mul_one, one_mul, sub_self, smul_zero]
  let w : B.Alg := star e * e - e * star e
  let t : B.Alg := star e * e * star e
  have hΦw : Φ w = w := by
    dsimp only [w]; rw [map_sub, map_mul, map_mul, hΦe, hΦse, neg_mul_neg, neg_mul_neg]
  have hΦt : Φ t = -t := by
    dsimp only [t]; rw [map_mul, map_mul, hΦse, hΦe, neg_mul_neg, mul_neg]
  have hPe : P e = 0 := by change ((2 : ℂ)⁻¹) • (e + Φ e) = 0; rw [hΦe, add_neg_cancel, smul_zero]
  have hQe : Q e = e := by
    change ((2 : ℂ)⁻¹) • (e - Φ e) = e
    rw [hΦe, sub_neg_eq_add, ← two_smul ℂ e, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hPw : P w = w := by
    change ((2 : ℂ)⁻¹) • (w + Φ w) = w
    rw [hΦw, ← two_smul ℂ w, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hQw : Q w = 0 := by change ((2 : ℂ)⁻¹) • (w - Φ w) = 0; rw [hΦw, sub_self, smul_zero]
  have hPt : P t = 0 := by change ((2 : ℂ)⁻¹) • (t + Φ t) = 0; rw [hΦt, add_neg_cancel, smul_zero]
  have hQt : Q t = t := by
    change ((2 : ℂ)⁻¹) • (t - Φ t) = t
    rw [hΦt, sub_neg_eq_add, ← two_smul ℂ t, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hSe : S e = (3 : ℂ) • e := by change (4 : ℂ) • P e + (3 : ℂ) • Q e = _; rw [hPe, hQe]; simp
  have hSw : S w = (4 : ℂ) • w := by change (4 : ℂ) • P w + (3 : ℂ) • Q w = _; rw [hPw, hQw]; simp
  have hSt : S t = (3 : ℂ) • t := by change (4 : ℂ) • P t + (3 : ℂ) • Q t = _; rw [hPt, hQt]; simp
  have hLe : L e = (-(4 : ℂ)⁻¹) • e := by change (-(4 : ℂ)⁻¹) • Q e = _; rw [hQe]
  have hLw : L w = 0 := by change (-(4 : ℂ)⁻¹) • Q w = 0; rw [hQw, smul_zero]
  have hLt : L t = (-(4 : ℂ)⁻¹) • t := by change (-(4 : ℂ)⁻¹) • Q t = _; rw [hQt]
  have hVe : V e = c • w := rfl
  have hVw : V w = ((-2 : ℂ) * c) • t := by
    change c • (star e * (star e * e - e * star e) - (star e * e - e * star e) * star e) = _
    rw [mul_sub, sub_mul, ← mul_assoc (star e) (star e) e, hse_sq, zero_mul, zero_sub,
      mul_assoc e (star e) (star e), hse_sq, mul_zero, sub_zero, ← mul_assoc (star e) e (star e)]
    have h1 : -(star e * e * star e) - star e * e * star e = (-2 : ℂ) • t := by
      dsimp only [t]; rw [neg_smul, two_smul]; abel
    rw [h1, smul_smul, mul_comm c (-2 : ℂ)]
  have hVt : V t = 0 := by
    change c • (star e * (star e * e * star e) - (star e * e * star e) * star e) = 0
    have h1 : star e * (star e * e * star e) = 0 := by
      calc star e * (star e * e * star e) = ((star e * star e) * e) * star e := by
            simp only [mul_assoc]
        _ = 0 := by rw [hse_sq, zero_mul, zero_mul]
    have h2 : (star e * e * star e) * star e = 0 := by
      calc (star e * e * star e) * star e = (star e * e) * (star e * star e) := by
            simp only [mul_assoc]
        _ = 0 := by rw [hse_sq, mul_zero]
    rw [h1, h2, sub_self, smul_zero]
  have ht_ne : t ≠ 0 := by
    intro h0
    have hprod : (e * star e) * (e * star e) = 0 := by
      calc (e * star e) * (e * star e) = e * t := by dsimp only [t]; simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
    have hsa : IsSelfAdjoint (e * star e) := by
      change star (e * star e) = e * star e; rw [star_mul, star_star]
    have hes0 : e * star e = 0 := star_mul_self_eq_zero.mp (by rwa [hsa.star_eq])
    exact he_ne (star_eq_zero.mp (star_mul_self_eq_zero.mp (by rwa [star_star])))
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 : star e * w = 0 := by rw [h0, mul_zero]
    have hsw : star e * w = -t := by
      dsimp only [w, t]
      rw [mul_sub, ← mul_assoc (star e) (star e) e, hse_sq, zero_mul, zero_sub,
        ← mul_assoc (star e) e (star e)]
    rw [hsw, neg_eq_zero] at h1
    exact ht_ne h1
  have hSV_ne : S.comp V ≠ V.comp S := by
    intro heq
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T e) heq
    change S (V e) = V (S e) at h1
    rw [hVe, map_smul, hSw, hSe, map_smul, hVe, smul_smul, smul_smul] at h1
    have h0 : c • w = 0 := by
      calc c • w = (c * 4 - 3 * c) • w := by congr 1; ring
        _ = (c * 4) • w - (3 * c) • w := sub_smul _ _ _
        _ = 0 := by rw [h1, sub_self]
    exact hw_ne ((smul_eq_zero.mp h0).resolve_left hc_ne)
  have hVL_ne : V.comp L ≠ L.comp V := by
    intro heq
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T e) heq
    change V (L e) = L (V e) at h1
    rw [hLe, map_smul, hVe, map_smul, hLw, smul_zero, smul_smul] at h1
    exact hw_ne ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hc_ne))
  have hR0_spec := markovResolvent_spec_of_norm_lt hSL hSR hSinvL
  have hR1_spec := markovResolvent_spec_of_norm_lt hSL hSR hSinvLV
  have hR0e : markovResolvent S L e = ((4 / 13 : ℂ)) • e := by
    have hSL_e : (S - L) e = ((13 / 4 : ℂ)) • e := by
      change S e - L e = _
      rw [hSe, hLe, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; norm_num
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T e) hR0_spec.1
    change markovResolvent S L ((S - L) e) = e at h1
    rw [hSL_e, map_smul] at h1
    have h2 := congrArg (((4 / 13 : ℂ)) • ·) h1
    rw [smul_smul, show (4 / 13 : ℂ) * (13 / 4 : ℂ) = 1 by norm_num, one_smul] at h2
    exact h2
  let u : B.Alg := ((4 / 13 : ℂ)) • e + (c / 13) • w + ((-(8 : ℂ) * c * c) / 169) • t
  have hSLVu : (S - (L + V)) u = e := by
    have hSL_e : (S - L) e = ((13 / 4 : ℂ)) • e := by
      change S e - L e = _; rw [hSe, hLe, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; norm_num
    have hSL_w : (S - L) w = (4 : ℂ) • w := by
      change S w - L w = _; rw [hSw, hLw, sub_zero]
    have hSL_t : (S - L) t = ((13 / 4 : ℂ)) • t := by
      change S t - L t = _; rw [hSt, hLt, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; norm_num
    have hsplit : (S - (L + V)) u = (S - L) u - V u := by
      change S u - (L u + V u) = (S u - L u) - V u; abel
    rw [hsplit]
    dsimp only [u]
    simp only [map_add, map_smul, hSL_e, hSL_w, hSL_t, hVe, hVw, hVt, smul_zero, add_zero,
      smul_smul]
    have he_c : (4 / 13 : ℂ) * (13 / 4 : ℂ) = 1 := by norm_num
    have hw_c : (c / 13) * 4 - (4 / 13 : ℂ) * c = 0 := by ring
    have ht_c : (-(8 : ℂ) * c * c / 169) * (13 / 4 : ℂ) - (c / 13) * ((-2 : ℂ) * c) = 0 := by
      ring
    calc ((4 / 13 : ℂ) * (13 / 4 : ℂ)) • e + ((c / 13) * 4) • w +
            ((-(8 : ℂ) * c * c / 169) * (13 / 4 : ℂ)) • t -
          (((4 / 13 : ℂ) * c) • w + ((c / 13) * ((-2 : ℂ) * c)) • t)
        = ((4 / 13 : ℂ) * (13 / 4 : ℂ)) • e + ((c / 13) * 4 - (4 / 13 : ℂ) * c) • w +
            ((-(8 : ℂ) * c * c / 169) * (13 / 4 : ℂ) - (c / 13) * ((-2 : ℂ) * c)) • t := by
          rw [sub_smul, sub_smul]; abel
      _ = e := by rw [he_c, hw_c, ht_c, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  have hR1e : markovResolvent S (L + V) e = u := by
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T u) hR1_spec.1
    change markovResolvent S (L + V) ((S - (L + V)) u) = u at h1
    rwa [hSLVu] at h1
  have h2pt_ne : opTwoPoint (markovResolvent S (L + V)) e ≠ opTwoPoint (markovResolvent S L) e := by
    intro heq
    unfold opTwoPoint at heq
    rw [hR1e, hR0e] at heq
    dsimp only [u] at heq
    have hdiff : star e * ((c / 13) • w + ((-(8 : ℂ) * c * c) / 169) • t) = 0 := by
      have h1 : star e * (((4 / 13 : ℂ)) • e + ((c / 13) • w + ((-(8 : ℂ) * c * c) / 169) • t)) =
          star e * (((4 / 13 : ℂ)) • e) := by simpa [add_assoc] using heq
      rw [mul_add] at h1
      exact add_left_cancel (h1.trans (add_zero _).symm)
    have hsw : star e * w = -t := by
      dsimp only [w, t]
      rw [mul_sub, ← mul_assoc (star e) (star e) e, hse_sq, zero_mul, zero_sub,
        ← mul_assoc (star e) e (star e)]
    have hst : star e * t = 0 := by
      calc star e * t = ((star e * star e) * e) * star e := by
            dsimp only [t]; simp only [mul_assoc]
        _ = 0 := by rw [hse_sq, zero_mul, zero_mul]
    rw [mul_add, mul_smul_comm, mul_smul_comm, hsw, hst, smul_zero, add_zero, smul_neg,
      neg_eq_zero] at hdiff
    exact ht_ne ((smul_eq_zero.mp hdiff).resolve_left (div_ne_zero hc_ne (by norm_num)))
  exact ⟨S, L, V, e, hL1, hV1, hSV_ne, hVL_ne,
    dyson_schwinger_resolvent_left hSL hSR hSinvL hSinvLV, h2pt_ne⟩

end BoundedSystem
