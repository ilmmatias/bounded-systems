module

public import BoundedSystem.DoobSchur

/-!
This module derives dispersion and Robertson-Schrödinger uncertainty inequalities for any
`BoundedSystem`:

- Dispersion `opDispersion E x = E (star x * x) - E (star x) * E x` and its `*-endomorphism`
  covariance (`opDispersion_starAlgHom`).
- For any Kadison-Schwarz map `E`, any linear operator `T`, and any centered self-adjoint pair
  `(x, T x)` (`E x = 0`, `E (T x) = 0`),
  `0 ≤ opDispersion E x + opDispersion E (T x) + Complex.I • E (adOp x (T x))`, coupling the
  dispersions directly to the commutator `adOp x (T x)`.
- `exists_uncertainty_commutator_witness` constructs a Kadison-Schwarz map `E = (1/2) • (1 + Φ)`, an
  inner `*-derivation` `T`, and a centered self-adjoint `x` with nonzero dispersions, nonzero
  commutator `E (adOp x (T x))`, and the uncertainty inequality.
-/

@[expose] public section

open scoped ComplexOrder
open BoundedSystem

universe u

section GeneralQuantumUncertainty

variable {B : BoundedSystem.{u}}

/-- Dispersion `E (star x * x) - E (star x) * E x` for a linear operator `E`. -/
def opDispersion (E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  E (star x * x) - E (star x) * E x

theorem opDispersion_one {E : B.Alg →L[ℂ] B.Alg} (hE1 : E 1 = 1) :
    opDispersion E 1 = 0 := by
  simp [opDispersion, hE1]

/-- Covariance of `opDispersion` under a `*-endomorphism` `Φ` intertwining `E` and `E'`. -/
theorem opDispersion_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {E E' : B.Alg →L[ℂ] B.Alg}
    (hE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E) (x : B.Alg) :
    opDispersion E' (Φ x) = Φ (opDispersion E x) := by
  have hE' : ∀ a : B.Alg, E' (Φ a) = Φ (E a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hE
  unfold opDispersion
  rw [← map_star Φ, ← map_mul Φ, hE' (star x * x), hE' (star x), hE' x, map_sub Φ, map_mul Φ]

/-- For any Kadison-Schwarz operator `E`, any linear operator `T`, and any centered self-adjoint
pair `(x, T x)` (`E x = 0`, `E (T x) = 0`), the sum of dispersions bounds the commutator via
`0 ≤ opDispersion E x + opDispersion E (T x) + Complex.I • E (adOp x (T x))`. -/
theorem opDispersion_commutator_uncertainty {E T : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hx : IsSelfAdjoint x) (hTx : IsSelfAdjoint (T x))
    (hKS : E (star (x + Complex.I • T x)) * E (x + Complex.I • T x) ≤
      E (star (x + Complex.I • T x) * (x + Complex.I • T x)))
    (hEx : E x = 0) (hETx : E (T x) = 0) :
    (0 : B.Alg) ≤
      opDispersion E x + opDispersion E (T x) + Complex.I • E (adOp x (T x)) := by
  let z : B.Alg := x + Complex.I • T x
  have hEz : E z = 0 := by
    dsimp only [z]; rw [map_add, map_smul, hEx, hETx, smul_zero, add_zero]
  have hstarz : star z = x - Complex.I • T x := by
    dsimp only [z]
    rw [star_add, star_smul, hx.star_eq, hTx.star_eq, Complex.star_def, Complex.conj_I, neg_smul,
      sub_eq_add_neg]
  have hEsz : E (star z) = 0 := by
    rw [hstarz, map_sub, map_smul, hEx, hETx, smul_zero, sub_zero]
  have hdisp_z : (0 : B.Alg) ≤ E (star z * z) := by
    have h0 : (0 : B.Alg) ≤ E (star z * z) - E (star z) * E z := sub_nonneg.mpr hKS
    rwa [hEsz, hEz, mul_zero, sub_zero] at h0
  have hprod : star z * z =
      star x * x + star (T x) * T x + Complex.I • adOp x (T x) := by
    rw [hstarz, hx.star_eq, hTx.star_eq]
    dsimp only [z]
    change (x - Complex.I • T x) * (x + Complex.I • T x) =
      x * x + T x * T x + Complex.I • (x * T x - T x * x)
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_one_smul, smul_sub]
    abel
  have hdisp_x : opDispersion E x = E (star x * x) := by
    unfold opDispersion; rw [hx.star_eq, hEx, mul_zero, sub_zero]
  have hdisp_Tx : opDispersion E (T x) = E (star (T x) * T x) := by
    unfold opDispersion; rw [hTx.star_eq, hETx, mul_zero, sub_zero]
  rw [hprod, map_add, map_add, map_smul] at hdisp_z
  rwa [hdisp_x, hdisp_Tx]

end GeneralQuantumUncertainty

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits an unital Kadison-Schwarz map `E = (1/2) • (1 + Φ)`, an inner
`*-derivation` `T`, and a self-adjoint `E`-centered element `x` with nonzero nonnegative
dispersions, nonzero commutator `E (adOp x (T x))`, and the Robertson-Schrödinger uncertainty
inequality. -/
theorem exists_uncertainty_commutator_witness :
    ∃ (E T : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      E 1 = 1 ∧
      IsSelfAdjoint x ∧
      IsSelfAdjoint (T x) ∧
      E x = 0 ∧
      E (T x) = 0 ∧
      (0 : B.Alg) ≤ opDispersion E x ∧
      opDispersion E x ≠ 0 ∧
      (0 : B.Alg) ≤ opDispersion E (T x) ∧
      opDispersion E (T x) ≠ 0 ∧
      E (adOp x (T x)) ≠ 0 ∧
      (0 : B.Alg) ≤
        opDispersion E x + opDispersion E (T x) + Complex.I • E (adOp x (T x)) := by
  rcases B.exists_signAut_odd_step with ⟨Φ, e, _, he_ne, hinv, hmul, hΦe⟩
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
  have hsee_sa : IsSelfAdjoint (star e * e) := by
    change star (star e * e) = star e * e; rw [star_mul, star_star]
  let E : B.Alg →L[ℂ] B.Alg :=
    ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom)
  let T : B.Alg →L[ℂ] B.Alg := Complex.I • adOp (star e * e)
  let x : B.Alg := symGenOf e
  have hE1 : E 1 = 1 := by
    change ((2 : ℂ)⁻¹) • ((1 : B.Alg) + Φ 1) = 1
    rw [map_one, ← two_smul ℂ (1 : B.Alg), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hx_sa : IsSelfAdjoint x := isSelfAdjoint_symGenOf e
  have hΦx : Φ x = -x := by dsimp only [x]; rw [symGenOf, map_add, hΦe, hΦse]; abel
  have hEx : E x = 0 := by
    change ((2 : ℂ)⁻¹) • (x + Φ x) = 0; rw [hΦx, add_neg_cancel, smul_zero]
  have hT_star : ∀ y : B.Alg, T (star y) = star (T y) := fun y ↦ by
    change Complex.I • ((star e * e) * star y - star y * (star e * e)) =
      star (Complex.I • ((star e * e) * y - y * (star e * e)))
    rw [star_smul, star_sub, star_mul ((star e * e)) y, star_mul y (star e * e), hsee_sa.star_eq,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hTx_sa : IsSelfAdjoint (T x) := by
    change star (T x) = T x; rw [← hT_star, hx_sa.star_eq]
  have hΦT : ∀ y : B.Alg, Φ (T y) = T (Φ y) := fun y ↦ by
    change Φ (Complex.I • ((star e * e) * y - y * (star e * e))) =
      Complex.I • ((star e * e) * Φ y - Φ y * (star e * e))
    rw [map_smul, map_sub, map_mul (Φ) (star e * e) y, map_mul (Φ) y (star e * e), hΦsee]
  have hΦTx : Φ (T x) = -T x := by rw [hΦT, hΦx, map_neg]
  have hETx : E (T x) = 0 := by
    change ((2 : ℂ)⁻¹) • (T x + Φ (T x)) = 0; rw [hΦTx, add_neg_cancel, smul_zero]
  have hKS_all : ∀ z : B.Alg, E (star z) * E z ≤ E (star z * z) := fun z ↦ by
    have hdiff : E (star z * z) - E (star z) * E z =
        ((4 : ℂ)⁻¹) • (star (z - Φ z) * (z - Φ z)) := by
      change ((2 : ℂ)⁻¹) • (star z * z + Φ (star z * z)) -
          (((2 : ℂ)⁻¹) • (star z + Φ (star z))) * (((2 : ℂ)⁻¹) • (z + Φ z)) =
        ((4 : ℂ)⁻¹) • (star (z - Φ z) * (z - Φ z))
      rw [map_mul, map_star, smul_mul_smul_comm, star_sub]
      have h24 : ((2 : ℂ)⁻¹) = (2 : ℂ) * ((4 : ℂ)⁻¹) := by norm_num
      have h22 : ((2 : ℂ)⁻¹) * ((2 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by norm_num
      rw [h22]
      calc ((2 : ℂ)⁻¹) • (star z * z + star (Φ z) * Φ z) -
            ((4 : ℂ)⁻¹) • ((star z + star (Φ z)) * (z + Φ z))
          = ((4 : ℂ)⁻¹) • ((2 : ℂ) • (star z * z + star (Φ z) * Φ z) -
              (star z + star (Φ z)) * (z + Φ z)) := by
            rw [smul_sub, smul_smul, mul_comm ((4 : ℂ)⁻¹) (2 : ℂ), ← h24]
        _ = ((4 : ℂ)⁻¹) • ((star z - star (Φ z)) * (z - Φ z)) := by
            congr 1; rw [two_smul]; simp only [add_mul, mul_add, sub_mul, mul_sub]; abel
    have hnn : (0 : B.Alg) ≤ ((4 : ℂ)⁻¹) • (star (z - Φ z) * (z - Φ z)) := by
      have heq : ((4 : ℂ)⁻¹) • (star (z - Φ z) * (z - Φ z)) =
          star (((2 : ℂ)⁻¹) • (z - Φ z)) * (((2 : ℂ)⁻¹) • (z - Φ z)) := by
        rw [star_smul, smul_mul_smul_comm]; congr 1; norm_num
      rw [heq]; exact star_mul_self_nonneg _
    exact sub_nonneg.mp (by rw [hdiff]; exact hnn)
  have hE_of_even : ∀ y : B.Alg, Φ y = y → E y = y := fun y hy ↦ by
    change ((2 : ℂ)⁻¹) • (y + Φ y) = y
    rw [hy, ← two_smul ℂ y, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hsee_ne : star e * e ≠ 0 := fun h0 ↦ he_ne (star_mul_self_eq_zero.mp h0)
  have hsee2_ne : (star e * e) * (star e * e) ≠ 0 := by
    intro h0
    exact hsee_ne (star_mul_self_eq_zero.mp (by rwa [hsee_sa.star_eq]))
  have hsee3_ne : (star e * e) * ((star e * e) * (star e * e)) ≠ 0 := by
    intro h0
    have h4 : ((star e * e) * (star e * e)) * ((star e * e) * (star e * e)) = 0 := by
      calc ((star e * e) * (star e * e)) * ((star e * e) * (star e * e))
          = (star e * e) * ((star e * e) * ((star e * e) * (star e * e))) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
    have hsa2 : IsSelfAdjoint ((star e * e) * (star e * e)) := by
      change star ((star e * e) * (star e * e)) = (star e * e) * (star e * e)
      rw [star_mul, hsee_sa.star_eq]
    exact hsee2_ne (star_mul_self_eq_zero.mp (by rwa [hsa2.star_eq]))
  have hTx_eq : T x = Complex.I • ((star e * e) * star e - e * (star e * e)) := by
    change Complex.I • ((star e * e) * (e + star e) - (e + star e) * (star e * e)) = _
    congr 1
    rw [mul_add, add_mul, mul_assoc (star e) e e, hee, mul_zero, zero_add,
      ← mul_assoc (star e) (star e) e, hse_sq, zero_mul, add_zero]
  have hTx_ne : T x ≠ 0 := by
    intro h0
    rw [hTx_eq] at h0
    have h1 : (star e * e) * star e - e * (star e * e) = 0 :=
      (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    have h2 : star e * ((star e * e) * star e - e * (star e * e)) = 0 := by rw [h1, mul_zero]
    rw [mul_sub, ← mul_assoc (star e) (star e * e) (star e), ← mul_assoc (star e) (star e) e,
      hse_sq, zero_mul, zero_mul, zero_sub, neg_eq_zero, ← mul_assoc (star e) e (star e * e)] at h2
    exact hsee2_ne h2
  have hx_ne : x ≠ 0 := by
    intro h0; exact hTx_ne (by rw [h0, map_zero])
  have hdisp_x_ne : opDispersion E x ≠ 0 := by
    unfold opDispersion
    rw [hx_sa.star_eq, hEx, mul_zero, sub_zero, hE_of_even _ (by rw [map_mul, hΦx, neg_mul_neg])]
    intro h0
    exact hx_ne (star_mul_self_eq_zero.mp (by rwa [hx_sa.star_eq]))
  have hdisp_Tx_ne : opDispersion E (T x) ≠ 0 := by
    unfold opDispersion
    rw [hTx_sa.star_eq, hETx, mul_zero, sub_zero,
      hE_of_even _ (by rw [map_mul, hΦTx, neg_mul_neg])]
    intro h0
    exact hTx_ne (star_mul_self_eq_zero.mp (by rwa [hTx_sa.star_eq]))
  have hcomm_even : Φ (adOp x (T x)) = adOp x (T x) := by
    change Φ (x * T x - T x * x) = x * T x - T x * x
    rw [map_sub, map_mul, map_mul, hΦx, hΦTx, neg_mul_neg, neg_mul_neg]
  have hcomm_ne : E (adOp x (T x)) ≠ 0 := by
    rw [hE_of_even _ hcomm_even]
    intro h0
    change x * T x - T x * x = 0 at h0
    rw [hTx_eq, mul_smul_comm, smul_mul_assoc, ← smul_sub] at h0
    have h1 : x * ((star e * e) * star e - e * (star e * e)) -
        ((star e * e) * star e - e * (star e * e)) * x = 0 :=
      (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    have h2 : (star e * e) *
        (x * ((star e * e) * star e - e * (star e * e)) -
          ((star e * e) * star e - e * (star e * e)) * x) = 0 := by
      rw [h1, mul_zero]
    have h3 : (star e * e) *
        (x * ((star e * e) * star e - e * (star e * e)) -
          ((star e * e) * star e - e * (star e * e)) * x) =
        (-2 : ℂ) • ((star e * e) * ((star e * e) * (star e * e))) := by
      dsimp only [x, symGenOf]
      have hsee_e : (star e * e) * e = 0 := by rw [mul_assoc, hee, mul_zero]
      have hse_see : star e * (star e * e) = 0 := by rw [← mul_assoc, hse_sq, zero_mul]
      have hsee_ese : (star e * e) * (e * (star e * e)) = 0 := by
        rw [← mul_assoc, hsee_e, zero_mul]
      have hterm1 : (star e * e) * ((e + star e) * ((star e * e) * star e - e * (star e * e))) =
          -((star e * e) * ((star e * e) * (star e * e))) := by
        calc (star e * e) * ((e + star e) * ((star e * e) * star e - e * (star e * e)))
            = ((star e * e) * e + (star e * e) * star e) *
                ((star e * e) * star e - e * (star e * e)) := by
              rw [← mul_assoc, mul_add]
          _ = ((star e * e) * star e) * ((star e * e) * star e) -
                ((star e * e) * star e) * (e * (star e * e)) := by
              rw [hsee_e, zero_add, mul_sub]
          _ = (star e * e) * (star e * (star e * e)) * star e -
                (star e * e) * ((star e * e) * (star e * e)) := by
              simp only [mul_assoc]
          _ = -((star e * e) * ((star e * e) * (star e * e))) := by
              rw [hse_see, mul_zero, zero_mul, zero_sub]
      have hterm2 : (star e * e) * (((star e * e) * star e - e * (star e * e)) * (e + star e)) =
          (star e * e) * ((star e * e) * (star e * e)) := by
        calc (star e * e) * (((star e * e) * star e - e * (star e * e)) * (e + star e))
            = ((star e * e) * ((star e * e) * star e) - (star e * e) * (e * (star e * e))) *
                (e + star e) := by
              rw [← mul_assoc, mul_sub]
          _ = ((star e * e) * ((star e * e) * star e)) * e +
                ((star e * e) * ((star e * e) * star e)) * star e := by
              rw [hsee_ese, sub_zero, mul_add]
          _ = (star e * e) * ((star e * e) * (star e * e)) +
                (star e * e) * ((star e * e) * (star e * star e)) := by
              simp only [mul_assoc]
          _ = (star e * e) * ((star e * e) * (star e * e)) := by
              rw [hse_sq, mul_zero, mul_zero, add_zero]
      rw [mul_sub, hterm1, hterm2, neg_smul, two_smul]
      abel
    rw [h3] at h2
    exact hsee3_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  exact ⟨E, T, x, hE1, hx_sa, hTx_sa, hEx, hETx,
    sub_nonneg.mpr (hKS_all x), hdisp_x_ne,
    sub_nonneg.mpr (hKS_all (T x)), hdisp_Tx_ne,
    hcomm_ne, opDispersion_commutator_uncertainty hx_sa hTx_sa (hKS_all _) hEx hETx⟩

end BoundedSystem
