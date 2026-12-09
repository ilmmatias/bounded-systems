module

public import BoundedSystem.GeneralRelativity
public import BoundedSystem.YangMills
public import BoundedSystem.RGFlow
public import BoundedSystem.QuantumMechanics
public import BoundedSystem.QuantumFieldTheory

/-!
This module unifies the renormalization-group beta-function (`RGFlow`), non-abelian field strength
(`YangMills`), and the inverse metric (`GeneralRelativity`) for any `BoundedSystem`:

- The RG beta-function `rgBeta α L` equals `-fieldStrength (starAlgHomCLM α) L`.
- Under any scale `*-endomorphism` `α`, the failure of `invMetricOp L` to commute with `α` is
  determined by `rgBeta α L`, and vanishes at every RG fixed point (`rgBeta α L = 0`).
- For any `*-derivation` `D` and any linear operator `L`, the Lie variation `metricVariation D L x`
  equals `invMetricOp (fieldStrength D L) x`.
- Unified witness with a non-surjective scale `*-endomorphism` `α`, a shared conservative operator
  `L`, an inner `*-derivation` `D`, and an element `x` witnessing nonzero
  `rgBeta α L = -fieldStrength (starAlgHomCLM α) L`, nonzero nonnegative `invMetricOp L x`, and
  nonzero Lie variation `invMetricOp (fieldStrength D L) x`.
-/

@[expose] public section

open scoped ComplexOrder
open BoundedSystem

universe u

section UnifiedCoupling

variable {B : BoundedSystem.{u}}

/-- The RG beta-function `rgBeta α L` equals minus the field strength
`fieldStrength (starAlgHomCLM α) L`. -/
theorem rgBeta_eq_neg_fieldStrength (α : B.Alg →⋆ₐ[ℂ] B.Alg) (L : B.Alg →L[ℂ] B.Alg) :
    rgBeta α L = -fieldStrength (starAlgHomCLM α) L := by
  ext x
  change L (α x) - α (L x) = -(α (L x) - L (α x))
  abel

/-- The commutator defect `invMetricOp L (α x) - α (invMetricOp L x)` is given directly by
`rgBeta α L`. -/
theorem invMetricOp_rg_anomaly (α : B.Alg →⋆ₐ[ℂ] B.Alg) (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    invMetricOp L (α x) - α (invMetricOp L x) =
      rgBeta α L (star x * x) - α (star x) * rgBeta α L x - rgBeta α L (star x) * α x := by
  unfold invMetricOp genCarreDuChamp rgBeta
  change (L (star (α x) * α x) - star (α x) * L (α x) - L (star (α x)) * α x) -
      α (L (star x * x) - star x * L x - L (star x) * x) =
    (L (α (star x * x)) - α (L (star x * x))) -
      α (star x) * (L (α x) - α (L x)) - (L (α (star x)) - α (L (star x))) * α x
  rw [map_sub α, map_sub α, map_mul α, map_mul α, ← map_star α, ← map_mul α, mul_sub, sub_mul]
  abel

/-- At an RG fixed point (`rgBeta α L = 0`), the inverse metric is scale-covariant
(`invMetricOp L (α x) = α (invMetricOp L x)`). -/
theorem invMetricOp_rg_fixed_point {α : B.Alg →⋆ₐ[ℂ] B.Alg} {L : B.Alg →L[ℂ] B.Alg}
    (hfp : rgBeta α L = 0) (x : B.Alg) :
    invMetricOp L (α x) = α (invMetricOp L x) := by
  have h := invMetricOp_rg_anomaly α L x
  rw [hfp] at h
  change invMetricOp L (α x) - α (invMetricOp L x) = 0 - α (star x) * 0 - 0 * α x at h
  simp only [mul_zero, zero_mul, sub_zero] at h
  exact sub_eq_zero.mp h

/-- For any `*-derivation` `D` and any linear operator `L`, the Lie variation
`D (invMetricOp L x) - invMetricCross L D x` equals `invMetricOp (fieldStrength D L) x`. -/
theorem invMetricOp_deriv_fieldStrength {D L : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hD_star_x : D (star x) = star (D x))
    (hD_mul_xx : D (star x * x) = D (star x) * x + star x * D x)
    (hD_mul_xLx : D (star x * L x) = D (star x) * L x + star x * D (L x))
    (hD_mul_Lxx : D (L (star x) * x) = D (L (star x)) * x + L (star x) * D x) :
    metricVariation D L x = invMetricOp (fieldStrength D L) x := by
  unfold metricVariation invMetricOp genCarreDuChamp invMetricCross fieldStrength
  change D (L (star x * x) - star x * L x - L (star x) * x) -
      ((L (star (D x) * x) - star (D x) * L x - L (star (D x)) * x) +
        (L (star x * D x) - star x * L (D x) - L (star x) * D x)) =
    (D (L (star x * x)) - L (D (star x * x))) -
      star x * (D (L x) - L (D x)) - (D (L (star x)) - L (D (star x))) * x
  rw [map_sub, map_sub, hD_mul_xLx, hD_mul_Lxx, hD_mul_xx, map_add, ← hD_star_x,
    mul_sub, sub_mul]
  abel

end UnifiedCoupling

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a non-surjective scale `*-endomorphism` `α`, a shared conservative
operator `L`, an inner `*-derivation` `D`, and an element `x` witnessing nonzero coupled RG
beta-function and field strength `rgBeta α L = -fieldStrength (starAlgHomCLM α) L ≠ 0`, nonzero
nonnegative inverse metric `0 ≤ invMetricOp L x`, `invMetricOp L x ≠ 0`, and nonzero Lie variation
`metricVariation D L x = invMetricOp (fieldStrength D L) x ≠ 0`. -/
theorem exists_unified_rg_metric_gauge_witness :
    ∃ (α : B.Alg →⋆ₐ[ℂ] B.Alg) (D L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      ¬ Function.Surjective α ∧
      L 1 = 0 ∧
      rgBeta α L = -fieldStrength (starAlgHomCLM α) L ∧
      rgBeta α L ≠ 0 ∧
      (0 : B.Alg) ≤ invMetricOp L x ∧
      invMetricOp L x ≠ 0 ∧
      metricVariation D L x = invMetricOp (fieldStrength D L) x ∧
      invMetricOp (fieldStrength D L) x ≠ 0 := by
  rcases B.exists_proper_starAlgHom with ⟨α, hnot_surj⟩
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
  have hΦsee : Φ (star e * e) = star e * e := by rw [map_mul, hΦse, hΦe, neg_mul_neg]
  let H : B.Alg := symGenOf e
  have hH_sa : IsSelfAdjoint H := isSelfAdjoint_symGenOf e
  have hΦH : Φ H = -H := by dsimp only [H]; rw [symGenOf, map_add, hΦe, hΦse]; abel
  let D : B.Alg →L[ℂ] B.Alg := Complex.I • adOp H
  have hD_apply : ∀ y : B.Alg, D y = Complex.I • (H * y - y * H) := fun _ ↦ rfl
  have hD_star : ∀ y : B.Alg, D (star y) = star (D y) := fun y ↦ by
    rw [hD_apply, hD_apply, star_smul, star_sub, star_mul, star_mul, hH_sa.star_eq,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hD_mul : ∀ a b : B.Alg, D (a * b) = D a * b + a * D b := fun a b ↦ by
    rw [hD_apply, hD_apply, hD_apply, smul_mul_assoc, mul_smul_comm, ← smul_add]
    congr 1; noncomm_ring
  let P : B.Alg →L[ℂ] B.Alg :=
    ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom)
  let L0 : B.Alg →L[ℂ] B.Alg := P - 1
  have hP1 : P 1 = 1 := by
    change ((2 : ℂ)⁻¹) • ((1 : B.Alg) + Φ 1) = 1
    rw [map_one, ← two_smul ℂ (1 : B.Alg), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hL0_1 : L0 1 = 0 := by change P 1 - 1 = 0; rw [hP1, sub_self]
  have hPe : P e = 0 := by change ((2 : ℂ)⁻¹) • (e + Φ e) = 0; rw [hΦe, add_neg_cancel, smul_zero]
  have hPse : P (star e) = 0 := by
    change ((2 : ℂ)⁻¹) • (star e + Φ (star e)) = 0; rw [hΦse, add_neg_cancel, smul_zero]
  have hPsee : P (star e * e) = star e * e := by
    change ((2 : ℂ)⁻¹) • (star e * e + Φ (star e * e)) = star e * e
    rw [hΦsee, ← two_smul ℂ (star e * e), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hL0e : L0 e = -e := by change P e - e = -e; rw [hPe, zero_sub]
  have hL0se : L0 (star e) = -star e := by change P (star e) - star e = -star e; rw [hPse, zero_sub]
  have hL0see : L0 (star e * e) = 0 := by
    change P (star e * e) - star e * e = 0; rw [hPsee, sub_self]
  have hcdc0 : invMetricOp L0 e = star e * e + star e * e := by
    unfold invMetricOp genCarreDuChamp
    rw [hL0see, hL0e, hL0se, mul_neg, neg_mul, zero_sub, neg_neg, sub_neg_eq_add]
  have hcdc0_nn : (0 : B.Alg) ≤ invMetricOp L0 e := by
    rw [hcdc0]; exact add_nonneg (star_mul_self_nonneg e) (star_mul_self_nonneg e)
  have hsee_ne : star e * e ≠ 0 := fun h0 ↦ he_ne (star_mul_self_eq_zero.mp h0)
  have h2see_ne : star e * e + star e * e ≠ 0 := by
    intro h0
    have h2 : (2 : ℂ) • (star e * e) = 0 := by rwa [two_smul]
    have h1 := congrArg (((2 : ℂ)⁻¹) • ·) h2
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at h1
    exact hsee_ne h1
  have hcdc0_ne : invMetricOp L0 e ≠ 0 := by rw [hcdc0]; exact h2see_ne
  have hΦD : ∀ y : B.Alg, Φ (D y) = -D (Φ y) := fun y ↦ by
    rw [hD_apply, hD_apply, map_smul, map_sub, map_mul, map_mul, hΦH, neg_mul, mul_neg,
      ← smul_neg]
    congr 1; abel
  have hPDe : P (D e) = D e := by
    change ((2 : ℂ)⁻¹) • (D e + Φ (D e)) = D e
    rw [hΦD, hΦe, map_neg, neg_neg, ← two_smul ℂ (D e), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hPDse : P (D (star e)) = D (star e) := by
    change ((2 : ℂ)⁻¹) • (D (star e) + Φ (D (star e))) = D (star e)
    rw [hΦD, hΦse, map_neg, neg_neg, ← two_smul ℂ (D (star e)), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hPDsee : P (D (star e * e)) = 0 := by
    change ((2 : ℂ)⁻¹) • (D (star e * e) + Φ (D (star e * e))) = 0
    rw [hΦD, hΦsee, add_neg_cancel, smul_zero]
  have hL0De : L0 (D e) = 0 := by change P (D e) - D e = 0; rw [hPDe, sub_self]
  have hL0Dse : L0 (D (star e)) = 0 := by
    change P (D (star e)) - D (star e) = 0; rw [hPDse, sub_self]
  have hL0Dsee : L0 (D (star e * e)) = -D (star e * e) := by
    change P (D (star e * e)) - D (star e * e) = -D (star e * e); rw [hPDsee, zero_sub]
  have hFmetric0 : invMetricOp (fieldStrength D L0) e = (2 : ℂ) • D (star e * e) := by
    unfold invMetricOp genCarreDuChamp fieldStrength
    change (D (L0 (star e * e)) - L0 (D (star e * e))) -
        star e * (D (L0 e) - L0 (D e)) - (D (L0 (star e)) - L0 (D (star e))) * e =
      (2 : ℂ) • D (star e * e)
    rw [hL0see, map_zero, hL0Dsee, zero_sub, neg_neg, hL0e, map_neg, hL0De, sub_zero,
      hL0se, map_neg, hL0Dse, sub_zero, mul_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add,
      hD_mul (star e) e, two_smul]
    abel
  have hDsee_ne : D (star e * e) ≠ 0 := by
    intro h0
    rw [hD_apply] at h0
    have hcomm : H * (star e * e) - (star e * e) * H = 0 :=
      (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    have hexp : H * (star e * e) - (star e * e) * H =
        e * (star e * e) - (star e * e) * star e := by
      dsimp only [H, symGenOf]
      rw [add_mul, mul_add, ← mul_assoc (star e) (star e) e, hse_sq, zero_mul, add_zero,
        mul_assoc (star e) e e, hee, mul_zero, zero_add]
    rw [hexp] at hcomm
    have hmulL : star e * (e * (star e * e) - (star e * e) * star e) = 0 := by
      rw [hcomm, mul_zero]
    rw [mul_sub, ← mul_assoc (star e) (star e * e) (star e), ← mul_assoc (star e) (star e) e,
      hse_sq, zero_mul, zero_mul, sub_zero, ← mul_assoc (star e) e (star e * e)] at hmulL
    have hsa : IsSelfAdjoint (star e * e) := by
      change star (star e * e) = star e * e; rw [star_mul, star_star]
    exact hsee_ne (star_mul_self_eq_zero.mp (by rwa [hsa.star_eq]))
  have hFmetric0_ne : invMetricOp (fieldStrength D L0) e ≠ 0 := by
    rw [hFmetric0]
    intro h0
    exact hDsee_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hex_u : ∃ u : B.Alg, rgBeta α (adOp u) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨ψ, _, hψ1'⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
    have hψ1 : ψ 1 = 1 := by simpa using hψ1'
    apply hnot_surj
    intro w
    have hcent : adOp (w - α w) = 0 := by
      ext z
      have h0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T z) (hall (α w))
      change α w * α z - α z * α w - α (α w * z - z * α w) = 0 at h0
      have heq : α (w * z - z * w) = α (α w * z - z * α w) := by
        rw [map_sub, map_mul, map_mul]
        exact sub_eq_zero.mp h0
      have h1 : w * z - z * w = α w * z - z * α w := B.starAlgHom_injective α heq
      change (w - α w) * z - z * (w - α w) = 0
      rw [sub_mul, mul_sub]
      calc w * z - α w * z - (z * w - z * α w)
          = (w * z - z * w) - (α w * z - z * α w) := by abel
        _ = 0 := by rw [h1, sub_self]
    have hsc := B.trivial_center (w - α w) ψ hψ1 hcent
    refine ⟨w + ψ (w - α w) • (1 : B.Alg), ?_⟩
    rw [map_add, map_smul, map_one, ← hsc]
    abel
  by_cases hbeta0 : rgBeta α L0 ≠ 0
  · have hlie0 : metricVariation D L0 e = invMetricOp (fieldStrength D L0) e :=
      invMetricOp_deriv_fieldStrength (hD_star e)
        (hD_mul (star e) e) (hD_mul (star e) (L0 e)) (hD_mul (L0 (star e)) e)
    exact ⟨α, D, L0, e, hnot_surj, hL0_1, rgBeta_eq_neg_fieldStrength α L0, hbeta0,
      hcdc0_nn, hcdc0_ne, hlie0, hFmetric0_ne⟩
  · push Not at hbeta0
    rcases hex_u with ⟨u, hu_beta⟩
    let L : B.Alg →L[ℂ] B.Alg := L0 + adOp u
    have hL1 : L 1 = 0 := by
      change L0 1 + (u * 1 - 1 * u) = 0; rw [hL0_1, mul_one, one_mul, sub_self, add_zero]
    have hbeta_ne : rgBeta α L ≠ 0 := by
      dsimp only [L]
      rw [rgBeta_add, hbeta0, zero_add]
      exact hu_beta
    have hadu_der : ∀ a b : B.Alg, adOp u (a * b) = adOp u a * b + a * adOp u b := fun a b ↦ by
      change u * (a * b) - (a * b) * u = (u * a - a * u) * b + a * (u * b - b * u)
      noncomm_ring
    have hcdc_eq : invMetricOp L e = invMetricOp L0 e :=
      invMetricOp_add_derivation L0 (adOp u) L rfl (hadu_der (star e) e)
    have hlie : metricVariation D L e = invMetricOp (fieldStrength D L) e :=
      invMetricOp_deriv_fieldStrength (hD_star e)
        (hD_mul (star e) e) (hD_mul (star e) (L e)) (hD_mul (L (star e)) e)
    have hF_split : fieldStrength D L = fieldStrength D L0 + fieldStrength D (adOp u) := by
      ext y
      change D (L0 y + adOp u y) - (L0 (D y) + adOp u (D y)) =
        (D (L0 y) - L0 (D y)) + (D (adOp u y) - adOp u (D y))
      rw [map_add]; abel
    have hF_adu_der : ∀ a b : B.Alg,
        fieldStrength D (adOp u) (a * b) =
          fieldStrength D (adOp u) a * b + a * fieldStrength D (adOp u) b := fun a b ↦ by
      change D (adOp u (a * b)) - adOp u (D (a * b)) =
        (D (adOp u a) - adOp u (D a)) * b + a * (D (adOp u b) - adOp u (D b))
      rw [hadu_der, map_add, hD_mul, hD_mul, hD_mul, map_add, hadu_der, hadu_der, sub_mul, mul_sub]
      abel
    have hFmetric_eq : invMetricOp (fieldStrength D L) e = invMetricOp (fieldStrength D L0) e :=
      invMetricOp_add_derivation (fieldStrength D L0) (fieldStrength D (adOp u))
        (fieldStrength D L) hF_split (hF_adu_der (star e) e)
    exact ⟨α, D, L, e, hnot_surj, hL1, rgBeta_eq_neg_fieldStrength α L, hbeta_ne,
      by rwa [hcdc_eq], by rwa [hcdc_eq], hlie, by rwa [hFmetric_eq]⟩

end BoundedSystem
