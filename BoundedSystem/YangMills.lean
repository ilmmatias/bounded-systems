module

public import BoundedSystem.System

/-!
This module develops non-abelian field strength, gauge covariance, variational expansion of the
Yang-Mills density, and Bianchi identities for any `BoundedSystem`:

- Field strength `fieldStrength D E = D ∘ E - E ∘ D`, Bianchi identity (`bianchi_identity`),
  Yang-Mills current `ymCurrent D E = [D, [D, E]]`, and nonnegative density
  `ymDensity D E x = star (fieldStrength D E x) * fieldStrength D E x`.
- Gauge-transformation covariance under invertible conjugation `D ↦ U ∘ D ∘ Uinv`
  (`fieldStrength_gauge_cov`, `ymCurrent_gauge_cov`).
- Variational expansion of `ymDensity (D + η) E x` (`ymDensity_variation`) and flatness
  minimality (`ymDensity_min_of_flat`).
- `exists_yang_mills_nonabelian_witness` constructs a non-abelian pair `(D, E)` from an
  automorphism-odd step with nonzero field strength, nonzero Yang-Mills current, and nonzero
  nonnegative density.
-/

@[expose] public section

open scoped ComplexOrder
open BoundedSystem

universe u

section GeneralYangMills

variable {B : BoundedSystem.{u}}

/-- Field strength (commutator curvature) `D ∘ E - E ∘ D`. -/
noncomputable def fieldStrength (D E : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  D.comp E - E.comp D

/-- Yang-Mills current `[D, [D, E]]`. -/
noncomputable def ymCurrent (D E : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  fieldStrength D (fieldStrength D E)

/-- Nonnegative Yang-Mills energy density `star (F x) * F x` for `F = fieldStrength D E`. -/
noncomputable def ymDensity (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  star (fieldStrength D E x) * fieldStrength D E x

theorem fieldStrength_antisymm (D E : B.Alg →L[ℂ] B.Alg) :
    fieldStrength D E = -fieldStrength E D := by
  ext x; change D (E x) - E (D x) = -(E (D x) - D (E x)); abel

theorem fieldStrength_self (D : B.Alg →L[ℂ] B.Alg) :
    fieldStrength D D = 0 := by
  ext x; exact sub_self (D (D x))

theorem fieldStrength_eq_zero_iff (D E : B.Alg →L[ℂ] B.Alg) :
    fieldStrength D E = 0 ↔ D.comp E = E.comp D :=
  sub_eq_zero

/-- Bianchi/Jacobi identity for three linear operators `D, E, G`. -/
theorem bianchi_identity (D E G : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    fieldStrength D (fieldStrength E G) x +
      fieldStrength E (fieldStrength G D) x +
      fieldStrength G (fieldStrength D E) x = 0 := by
  change (D (E (G x) - G (E x)) - (E (G (D x)) - G (E (D x)))) +
      (E (G (D x) - D (G x)) - (G (D (E x)) - D (G (E x)))) +
      (G (D (E x) - E (D x)) - (D (E (G x)) - E (D (G x)))) = 0
  rw [map_sub, map_sub, map_sub]
  abel

theorem ymDensity_nonneg (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    (0 : B.Alg) ≤ ymDensity D E x :=
  star_mul_self_nonneg (fieldStrength D E x)

/-- Gauge-transformation covariance of `fieldStrength` under conjugation by an invertible
operator `U` with inverse `Uinv`. -/
theorem fieldStrength_gauge_cov {U Uinv D E : B.Alg →L[ℂ] B.Alg}
    (hUL : Uinv.comp U = 1) :
    fieldStrength (U.comp (D.comp Uinv)) (U.comp (E.comp Uinv)) =
      U.comp ((fieldStrength D E).comp Uinv) := by
  ext x
  have h1 : Uinv (U (E (Uinv x))) = E (Uinv x) :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (E (Uinv x))) hUL
  have h2 : Uinv (U (D (Uinv x))) = D (Uinv x) :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (D (Uinv x))) hUL
  change U (D (Uinv (U (E (Uinv x))))) - U (E (Uinv (U (D (Uinv x))))) =
    U (D (E (Uinv x)) - E (D (Uinv x)))
  rw [h1, h2, map_sub]

/-- Gauge-transformation covariance of `ymCurrent` under conjugation by an invertible `U`. -/
theorem ymCurrent_gauge_cov {U Uinv D E : B.Alg →L[ℂ] B.Alg}
    (hUL : Uinv.comp U = 1) :
    ymCurrent (U.comp (D.comp Uinv)) (U.comp (E.comp Uinv)) =
      U.comp ((ymCurrent D E).comp Uinv) := by
  unfold ymCurrent
  rw [fieldStrength_gauge_cov hUL, fieldStrength_gauge_cov hUL]

/-- Covariance of `ymDensity` under any `*-endomorphism` `Φ` intertwining `(D, E)` and
`(D', E')`. -/
theorem ymDensity_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {D D' E E' : B.Alg →L[ℂ] B.Alg}
    (hD : D'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp D)
    (hE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E) (x : B.Alg) :
    ymDensity D' E' (Φ x) = Φ (ymDensity D E x) := by
  have hD' : ∀ a : B.Alg, D' (Φ a) = Φ (D a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hD
  have hE' : ∀ a : B.Alg, E' (Φ a) = Φ (E a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hE
  have hF : fieldStrength D' E' (Φ x) = Φ (fieldStrength D E x) := by
    change D' (E' (Φ x)) - E' (D' (Φ x)) = Φ (D (E x) - E (D x))
    rw [hE', hD', hD', hE', map_sub]
  unfold ymDensity
  rw [hF, ← map_star Φ, ← map_mul Φ]

/-- Variational expansion of `ymDensity (D + η) E x` along any operator variation `η`. -/
theorem ymDensity_variation (D E η : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    ymDensity (D + η) E x - ymDensity D E x =
      star (fieldStrength D E x) * fieldStrength η E x +
        star (fieldStrength η E x) * fieldStrength D E x +
        ymDensity η E x := by
  have hF : fieldStrength (D + η) E x = fieldStrength D E x + fieldStrength η E x := by
    change (D (E x) + η (E x)) - E (D x + η x) = (D (E x) - E (D x)) + (η (E x) - E (η x))
    rw [map_add]
    abel
  unfold ymDensity
  rw [hF, star_add]
  simp only [add_mul, mul_add]
  abel

/-- Every variation `η` increases the density by `ymDensity η E x ≥ 0`. -/
theorem ymDensity_min_of_flat {D E : B.Alg →L[ℂ] B.Alg} (hflat : fieldStrength D E = 0)
    (η : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    ymDensity (D + η) E x = ymDensity η E x := by
  have hvar := ymDensity_variation D E η x
  have hF0 : fieldStrength D E x = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hflat
  have hym0 : ymDensity D E x = 0 := by unfold ymDensity; rw [hF0, star_zero, zero_mul]
  rw [hym0, sub_zero, hF0, star_zero, zero_mul, mul_zero, add_zero, zero_add] at hvar
  exact hvar

/-- Globally on all of `B.Alg`, the commutator curvature of an inner derivation `adOp (U x)` and
left multiplication `leftMulCLM (A x)` equals `leftMulCLM (adOp (U x) (A x))`. -/
theorem fieldStrength_adOp_leftMulCLM (U A : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    fieldStrength (adOp (U x)) (leftMulCLM (A x)) = leftMulCLM (adOp (U x) (A x)) := by
  ext y
  change (U x * (A x * y) - (A x * y) * U x) - A x * (U x * y - y * U x) =
    (U x * A x - A x * U x) * y
  noncomm_ring

/-- Globally on all of `B.Alg`, the commutator curvature of two inner derivations `adOp (U x)` and
`adOp (V x)` equals `adOp (U x * V x - V x * U x)`. -/
theorem fieldStrength_adOp_adOp (U V : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    fieldStrength (adOp (U x)) (adOp (V x)) = adOp (U x * V x - V x * U x) := by
  ext y
  change (U x * (V x * y - y * V x) - (V x * y - y * V x) * U x) -
      (V x * (U x * y - y * U x) - (U x * y - y * U x) * V x) =
    (U x * V x - V x * U x) * y - y * (U x * V x - V x * U x)
  noncomm_ring

end GeneralYangMills

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a non-abelian operator pair `(D, E)` built from an involutive
`*-automorphism` and an odd step, with nonzero field strength, nonzero Yang-Mills current, and
nonzero nonnegative Yang-Mills density. -/
theorem exists_yang_mills_nonabelian_witness :
    ∃ (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      fieldStrength D E ≠ 0 ∧
      ymCurrent D E ≠ 0 ∧
      (0 : B.Alg) ≤ ymDensity D E x ∧
      ymDensity D E x ≠ 0 := by
  rcases B.exists_signAut_odd_step with ⟨Φ, e, hΦsymm, he_ne, _, _, hΦe⟩
  have hΦinv : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by
    simpa [hΦsymm] using Φ.apply_symm_apply y
  let D : B.Alg →L[ℂ] B.Alg := starAlgHomCLM Φ.toStarAlgHom
  let E : B.Alg →L[ℂ] B.Alg := leftMulCLM e
  have hFE : ∀ y : B.Alg, fieldStrength D E y = (-2 : ℂ) • (e * Φ y) := fun y ↦ by
    change Φ (e * y) - e * Φ y = (-2 : ℂ) • (e * Φ y)
    rw [map_mul, hΦe, neg_mul, neg_smul, two_smul]
    abel
  have hCur : ∀ y : B.Alg, ymCurrent D E y = (4 : ℂ) • (e * y) := fun y ↦ by
    change Φ (fieldStrength D E y) - fieldStrength D E (Φ y) = (4 : ℂ) • (e * y)
    rw [hFE y, hFE (Φ y), map_smul, map_mul, hΦe, hΦinv, neg_mul, smul_neg, neg_smul,
      neg_neg, sub_neg_eq_add, ← add_smul]
    congr 1; norm_num
  have hF1 : fieldStrength D E 1 = (-2 : ℂ) • e := by
    rw [hFE 1, map_one, mul_one]
  have hC1 : ymCurrent D E 1 = (4 : ℂ) • e := by
    rw [hCur 1, mul_one]
  have hF_ne : fieldStrength D E ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) h0
    change fieldStrength D E 1 = 0 at h1
    rw [hF1] at h1
    exact he_ne ((smul_eq_zero.mp h1).resolve_left (by norm_num))
  have hC_ne : ymCurrent D E ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) h0
    change ymCurrent D E 1 = 0 at h1
    rw [hC1] at h1
    exact he_ne ((smul_eq_zero.mp h1).resolve_left (by norm_num))
  have hdens_ne : ymDensity D E 1 ≠ 0 := by
    unfold ymDensity
    intro h0
    have h1 : fieldStrength D E 1 = 0 := star_mul_self_eq_zero.mp h0
    rw [hF1] at h1
    exact he_ne ((smul_eq_zero.mp h1).resolve_left (by norm_num))
  exact ⟨D, E, 1, hF_ne, hC_ne, ymDensity_nonneg D E 1, hdens_ne⟩

end BoundedSystem
