module

public import BoundedSystem.GeneralRelativity
public import BoundedSystem.YangMills
public import BoundedSystem.MartinLevy
public import BoundedSystem.RGFlow
public import BoundedSystem.QuantumFieldTheory

/-!
This module unifies the inverse metric, non-Abelian Yang-Mills curvature, Schur-Levy subordination,
and Cuntz RG scale endomorphism for any `BoundedSystem`:

- `unifiedDensity L D E x = invMetricOp L x + ymDensity D E x` sums the carré du champ inverse
  metric and the Yang-Mills Lagrangian density, preserving Kadison-Schwarz positivity,
  derivation-drift invariance, and `*-endomorphism` covariance.
- `exists_unified_field_witness` combines a conservative pinching operator `L` with nonzero,
  nonnegative inverse metric `invMetricOp L X`, non-Abelian Yang-Mills curvature and current with
  nonzero, nonnegative `unifiedDensity`, and a non-surjective Cuntz RG scale endomorphism `α` with
  left inverse `E`.
-/

@[expose] public section

open scoped ComplexOrder
open BoundedSystem

universe u

section GeneralUnifiedFieldTheory

variable {B : BoundedSystem.{u}}

/-- Unified density `invMetricOp L x + ymDensity D E x`. -/
noncomputable def unifiedDensity (L D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  invMetricOp L x + ymDensity D E x

theorem unifiedDensity_nonneg_of_kadison_schwarz {Φ D E : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hΦstar : Φ (star x) = star (Φ x))
    (hKS : Φ (star x) * Φ x ≤ Φ (star x * x)) :
    (0 : B.Alg) ≤ unifiedDensity (Φ - 1) D E x :=
  add_nonneg (invMetricOp_nonneg_of_kadison_schwarz hΦstar hKS) (ymDensity_nonneg D E x)

/-- Adding a derivation drift `Δ` to `L` leaves `unifiedDensity` unchanged. -/
theorem unifiedDensity_add_derivation (L Δ L' D E : B.Alg →L[ℂ] B.Alg)
    (hadd : L' = L + Δ) {x : B.Alg}
    (hder : Δ (star x * x) = Δ (star x) * x + star x * Δ x) :
    unifiedDensity L' D E x = unifiedDensity L D E x := by
  unfold unifiedDensity
  rw [invMetricOp_add_derivation L Δ L' hadd hder]

/-- Covariance of `unifiedDensity` under any `*-endomorphism` `Φ` intertwining `L`, `D`, and `E`. -/
theorem unifiedDensity_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {L L' D D' E E' : B.Alg →L[ℂ] B.Alg}
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L)
    (hD : D'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp D)
    (hE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E) (x : B.Alg) :
    unifiedDensity L' D' E' (Φ x) = Φ (unifiedDensity L D E x) := by
  unfold unifiedDensity
  rw [invMetricOp_starAlgHom hL x, ymDensity_starAlgHom hD hE x, map_add]

end GeneralUnifiedFieldTheory

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a Pauli-Clifford triple `(X, rotY X, rotZ X)`, a conservative
pinching operator `L` with nonzero, nonnegative inverse metric `invMetricOp L X`, non-Abelian
Yang-Mills covariant derivatives `(adOp X, adOp (rotY X))` with nonzero curvature, nonzero,
nonnegative `unifiedDensity`, and nonzero `ymCurrent`, and a non-surjective Cuntz RG scale
endomorphism `α` with left inverse `E` (`E ∘ α = 1`). -/
theorem exists_unified_field_witness :
    ∃ (L : B.Alg →L[ℂ] B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (E : B.Alg →L[ℂ] B.Alg)
      (rotY : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X : B.Alg),
      L 1 = 0 ∧
      (0 : B.Alg) ≤ invMetricOp L X ∧
      invMetricOp L X ≠ 0 ∧
      (0 : B.Alg) ≤ unifiedDensity L (adOp X) (adOp (rotY X)) X ∧
      unifiedDensity L (adOp X) (adOp (rotY X)) X ≠ 0 ∧
      fieldStrength (adOp X) (adOp (rotY X)) ≠ 0 ∧
      ymCurrent (adOp X) (adOp (rotY X)) ≠ 0 ∧
      E.comp (starAlgHomCLM α) = 1 ∧
      ¬ Function.Surjective α := by
  rcases B.exists_pauli_clifford_generators with
    ⟨rotY, rotZ, X, hX, hY, hZ, hXsq', hYsq', hZsq', hXY, hZX, _⟩
  rcases B.exists_scale_endomorphism_rg_witness with ⟨α, E, _, hleft, hnot_surj, _⟩
  set Y : B.Alg := rotY X
  set Z : B.Alg := rotZ X
  have hXsq : X * X = 1 := by rwa [hX.star_eq] at hXsq'
  have hYsq : Y * Y = 1 := by rwa [hY.star_eq] at hYsq'
  have hZsq : Z * Z = 1 := by rwa [hZ.star_eq] at hZsq'
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hX.star_eq, hY.star_eq, star_smul, hZ.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ.star_eq, hX.star_eq, star_smul, hY.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  let Φ : B.Alg →L[ℂ] B.Alg :=
    ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) + (leftMulCLM Z).comp (rightMulCLM Z))
  let L : B.Alg →L[ℂ] B.Alg := Φ - 1
  have hΦ1 : Φ 1 = 1 := by
    change ((2 : ℂ)⁻¹) • (1 + Z * (1 * Z)) = 1
    rw [one_mul, hZsq, ← two_smul ℂ (1 : B.Alg), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hL1 : L 1 = 0 := by change Φ 1 - 1 = 0; rw [hΦ1, sub_self]
  have hZXZ : Z * (X * Z) = -X := by
    calc Z * (X * Z) = (Z * X) * Z := (mul_assoc Z X Z).symm
      _ = (-(X * Z)) * Z := by rw [hZX, hXZ, neg_smul]
      _ = -(X * (Z * Z)) := by rw [neg_mul, mul_assoc]
      _ = -X := by rw [hZsq, mul_one]
  have hΦX : Φ X = 0 := by
    change ((2 : ℂ)⁻¹) • (X + Z * (X * Z)) = 0
    rw [hZXZ, add_neg_cancel, smul_zero]
  have hLX : L X = -X := by change Φ X - X = -X; rw [hΦX, zero_sub]
  have hinvM : invMetricOp L X = (2 : ℂ) • (1 : B.Alg) := by
    unfold invMetricOp genCarreDuChamp
    rw [hX.star_eq, hXsq, hL1, hLX, mul_neg, neg_mul, hXsq, zero_sub, neg_neg, sub_neg_eq_add,
      two_smul]
  have h1nn : (0 : B.Alg) ≤ 1 := by simp
  have hinvM_nn : (0 : B.Alg) ≤ invMetricOp L X := by
    rw [hinvM]; exact smul_nonneg (by norm_num : (0 : ℂ) ≤ 2) h1nn
  have hinvM_ne : invMetricOp L X ≠ 0 := by
    rw [hinvM]; intro h0
    exact one_ne_zero ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hFX : fieldStrength (adOp X) (adOp Y) X = (-4 : ℂ) • Y := by
    change X * (Y * X - X * Y) - (Y * X - X * Y) * X -
      (Y * (X * X - X * X) - (X * X - X * X) * Y) = (-4 : ℂ) • Y
    rw [sub_self, mul_zero, zero_mul, sub_self, sub_zero, hYX, hXY, neg_smul, sub_neg_eq_add,
      ← two_smul ℂ, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, hXZ, hZX, neg_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul,
      smul_smul]
    congr 1
    calc (2 : ℂ) * Complex.I * 2 * Complex.I = 4 * (Complex.I * Complex.I) := by ring
      _ = -4 := by rw [Complex.I_mul_I]; ring
  have hdens : ymDensity (adOp X) (adOp Y) X = (16 : ℂ) • (1 : B.Alg) := by
    unfold ymDensity
    rw [hFX, star_smul, smul_mul_smul_comm, hY.star_eq, hYsq]
    congr 1; simp; norm_num
  have huni : unifiedDensity L (adOp X) (adOp Y) X = (18 : ℂ) • (1 : B.Alg) := by
    unfold unifiedDensity
    rw [hinvM, hdens, ← add_smul]
    congr 1; norm_num
  have huni_nn : (0 : B.Alg) ≤ unifiedDensity L (adOp X) (adOp Y) X := by
    rw [huni]; exact smul_nonneg (by norm_num : (0 : ℂ) ≤ 18) h1nn
  have huni_ne : unifiedDensity L (adOp X) (adOp Y) X ≠ 0 := by
    rw [huni]; intro h0
    exact one_ne_zero ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hF_ne : fieldStrength (adOp X) (adOp Y) ≠ 0 := fun h0 ↦ by
    have h16 : (16 : ℂ) • (1 : B.Alg) = 0 := by
      rw [← hdens]; unfold ymDensity; rw [h0]; change star (0 : B.Alg) * 0 = 0; simp
    exact one_ne_zero ((smul_eq_zero.mp h16).resolve_left (by norm_num))
  have hcurX : ymCurrent (adOp X) (adOp Y) X = ((8 : ℂ) * Complex.I) • Z := by
    change adOp X (fieldStrength (adOp X) (adOp Y) X) -
      fieldStrength (adOp X) (adOp Y) (adOp X X) = ((8 : ℂ) * Complex.I) • Z
    have hXX : adOp X X = 0 := by change X * X - X * X = 0; exact sub_self _
    rw [hFX, hXX, map_zero, sub_zero]
    change X * ((-4 : ℂ) • Y) - ((-4 : ℂ) • Y) * X = _
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hXY, hYX, ← sub_smul, smul_smul]
    congr 1; ring
  have hcur_ne : ymCurrent (adOp X) (adOp Y) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T X) h0
    change ymCurrent (adOp X) (adOp Y) X = 0 at h1
    rw [hcurX] at h1
    have hZ0 : Z = 0 :=
      (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    rw [hZ0, mul_zero] at hZsq
    exact one_ne_zero hZsq.symm
  exact ⟨L, α, E, rotY, X, hL1, hinvM_nn, hinvM_ne, huni_nn, huni_ne,
    hF_ne, hcur_ne, hleft, hnot_surj⟩

end BoundedSystem
