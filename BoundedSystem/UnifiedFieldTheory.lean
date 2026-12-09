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
- Every normalized functional `ω` is non-tracial (`ω ∘ leftMulCLM u ≠ ω ∘ rightMulCLM u` for some
  `u`), and any KMS modular map `σ : B.Alg →ₗ[ℂ] B.Alg` twists the linear term in the Yang-Mills
  variational expansion.
- The `ω`-adjoint `IsStateAdjoint ω D Ddag`, KMS-deformed adjoint `kmsAdOp σ u` of `adOp u` built
  from the modular map `σ`, integration by parts, the Yang-Mills Euler-Lagrange equation
  `Ddag (fieldStrength D E x) = 0` at any isometry `x` in `ker D`
  (`ym_euler_lagrange_of_isometry_ker`), flatness of stationary points (`ym_stationary_iff_flat`),
  and separation between `kmsAdOp σ u` and the untwisted adjoint `adOp (star u)`.
- Indefinite Krein pairing `ω (star a * Φ b)` built from an `ω`-invariant involutive
  `*-automorphism` `Φ`, Krein adjoint `IsKreinAdjoint ω Φ D Dkrein` (with `kmsAdOp σ (Φ u)` for
  `adOp u`), Krein Euler-Lagrange equation (`ym_krein_euler_lagrange_of_isometry_ker`), nullity of
  stationary points (`ym_krein_stationary_implies_null`), and a non-flat stationary solution
  (`exists_krein_ym_nonflat_solution`).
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

/-- The commutator defect `invMetricOp L (α x) - α (invMetricOp L x)` is given by `rgBeta α L`. -/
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
`metricVariation D L x` equals `invMetricOp (fieldStrength D L) x`. -/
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

/-- There always exists an element `x` with `ω ∘ leftMulCLM x ≠ ω ∘ rightMulCLM x`. -/
theorem exists_non_tracial_left_right_mul (ω : StrongDual ℂ B.Alg) (hω1 : ω 1 = 1) :
    ∃ x : B.Alg, ω.comp (leftMulCLM x) ≠ ω.comp (rightMulCLM x) := by
  rcases B.not_exists_tracial_linearMap ω hω1 with ⟨x, hx⟩
  refine ⟨x, fun heq ↦ hx ?_⟩
  ext y
  have hxy := congrArg (fun T : StrongDual ℂ B.Alg ↦ T y) heq
  change ω (x * y) = ω (y * x) at hxy
  change ω (x * y - y * x) = 0
  rw [map_sub, hxy, sub_self]

/-- An element `a` satisfies the KMS intertwining relation with respect to `ω` and the modular map
`σ : B.Alg →ₗ[ℂ] B.Alg` when `ω (a * y) = ω (y * σ a)` for all `y`. -/
def IsKmsAnalytic (ω : StrongDual ℂ B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg) (a : B.Alg) : Prop :=
  ω.comp (leftMulCLM a) = ω.comp (rightMulCLM (σ a))

/-- Under a KMS intertwining condition with modular map `σ : B.Alg →ₗ[ℂ] B.Alg`, evaluating `ω` on
the Yang-Mills variation `ymDensity (D + η) E x - ymDensity D E x` twists the second linear term by
`σ`. -/
theorem ymDensity_variation_kms (ω : StrongDual ℂ B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    (D E η : B.Alg →L[ℂ] B.Alg) (x : B.Alg)
    (hkms : IsKmsAnalytic ω σ (star (fieldStrength η E x))) :
    ω (ymDensity (D + η) E x - ymDensity D E x) =
      ω (star (fieldStrength D E x) * fieldStrength η E x) +
        ω (fieldStrength D E x * σ (star (fieldStrength η E x))) +
        ω (ymDensity η E x) := by
  rw [ymDensity_variation, map_add, map_add]
  have htwist := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (fieldStrength D E x)) hkms
  change ω (star (fieldStrength η E x) * fieldStrength D E x) =
    ω (fieldStrength D E x * σ (star (fieldStrength η E x))) at htwist
  rw [htwist]

/-- `Ddag` is the `ω`-adjoint of `D` when `ω (star (D x) * y) = ω (star x * Ddag y)` for all
`x, y : B.Alg`. -/
def IsStateAdjoint (ω : StrongDual ℂ B.Alg) (D Ddag : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ x : B.Alg, ω.comp (leftMulCLM (star (D x))) = (ω.comp (leftMulCLM (star x))).comp Ddag

/-- The KMS-deformed adjoint `y ↦ star u * y - y * σ (star u)` of the inner derivation `adOp u`,
defined from the modular map `σ : B.Alg →ₗ[ℂ] B.Alg`. -/
noncomputable def kmsAdOp (σ : B.Alg →ₗ[ℂ] B.Alg) (u : B.Alg) : B.Alg →L[ℂ] B.Alg :=
  leftMulCLM (star u) - rightMulCLM (σ (star u))

/-- Whenever `star u` satisfies `IsKmsAnalytic ω σ (star u)`, `kmsAdOp σ u` is the `ω`-adjoint of
`adOp u`. -/
theorem isStateAdjoint_adOp_kms (ω : StrongDual ℂ B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg) (u : B.Alg)
    (hKMS_su : IsKmsAnalytic ω σ (star u)) :
    IsStateAdjoint ω (adOp u) (kmsAdOp σ u) := by
  intro x
  ext y
  change ω (star (u * x - x * u) * y) = ω (star x * (star u * y - y * σ (star u)))
  rw [star_sub, star_mul, star_mul, sub_mul, map_sub, mul_sub, map_sub, mul_assoc, mul_assoc]
  have htw := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star x * y)) hKMS_su
  change ω (star u * (star x * y)) = ω ((star x * y) * σ (star u)) at htw
  rw [htw, mul_assoc]

/-- Whenever `σ (star u) ≠ star u`, the untwisted adjoint `adOp (star u)` annihilates `1` while the
KMS-deformed adjoint `kmsAdOp σ u` does not. -/
theorem kmsAdOp_one_ne_adOp_one (σ : B.Alg →ₗ[ℂ] B.Alg) (u : B.Alg)
    (hne : σ (star u) ≠ star u) :
    adOp (star u) 1 = 0 ∧ kmsAdOp σ u 1 ≠ 0 := by
  refine ⟨by change star u * 1 - 1 * star u = 0; rw [mul_one, one_mul, sub_self], fun h0 ↦ ?_⟩
  change star u * 1 - 1 * σ (star u) = 0 at h0
  rw [mul_one, one_mul] at h0
  exact hne (sub_eq_zero.mp h0).symm

/-- Integration by parts for the linear Yang-Mills variation against an `ω`-adjoint pair
`(D, Ddag)`. -/
theorem ymAction_variation_ibp (ω : StrongDual ℂ B.Alg) (D Ddag E η : B.Alg →L[ℂ] B.Alg)
    (x : B.Alg) (hadj : IsStateAdjoint ω D Ddag) :
    ω (star (fieldStrength D η x) * fieldStrength D E x) =
      ω (star (η x) * Ddag (fieldStrength D E x)) -
        ω (star (η (D x)) * fieldStrength D E x) := by
  have h1 : fieldStrength D η x = D (η x) - η (D x) := rfl
  rw [h1, star_sub, sub_mul, map_sub]
  have h2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (fieldStrength D E x)) (hadj (η x))
  change ω (star (D (η x)) * fieldStrength D E x) =
    ω (star (η x) * Ddag (fieldStrength D E x)) at h2
  rw [h2]

/-- For an `ω`-adjoint pair `(D, Ddag)` with `D x = 0` and `star x * x = 1`, and a faithful
Hermitian functional `ω`, the first variation of the action at `x` vanishes for all variations `η`
if and only if `Ddag (fieldStrength D E x) = 0`. -/
theorem ym_euler_lagrange_of_isometry_ker (ω : StrongDual ℂ B.Alg) (D Ddag E : B.Alg →L[ℂ] B.Alg)
    (x : B.Alg) (hDx : D x = 0) (hx : star x * x = 1) (hadj : IsStateAdjoint ω D Ddag)
    (hω : ∀ T : B.Alg →L[ℂ] B.Alg,
      ω (star (T x)) = star (ω (T x)) ∧ ((0 : B.Alg) ≤ T x → ω (T x) = 0 → T x = 0)) :
    (∀ η : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D E x) * fieldStrength D η x) +
        ω (star (fieldStrength D η x) * fieldStrength D E x) = 0) ↔
      Ddag (fieldStrength D E x) = 0 := by
  have hω_eval : ∀ z : B.Alg,
      ω (star z) = star (ω z) ∧ ((0 : B.Alg) ≤ z → ω z = 0 → z = 0) := by
    intro z
    let T : B.Alg →L[ℂ] B.Alg := (leftMulCLM z).comp (leftMulCLM (star x))
    have hTx : T x = z := by
      change z * (star x * x) = z
      rw [hx, mul_one]
    simpa [hTx] using hω T
  constructor
  · intro hstat
    let J : B.Alg := Ddag (fieldStrength D E x)
    let η : B.Alg →L[ℂ] B.Alg := (leftMulCLM J).comp (leftMulCLM (star x))
    have hηx : η x = J := by
      change J * (star x * x) = J
      rw [hx, mul_one]
    have hibp : ω (star (fieldStrength D η x) * fieldStrength D E x) = ω (star J * J) := by
      rw [ymAction_variation_ibp ω D Ddag E η x hadj, hηx, hDx, map_zero, star_zero, zero_mul,
        map_zero, sub_zero]
    have hconj : ω (star (fieldStrength D E x) * fieldStrength D η x) =
        star (ω (star (fieldStrength D η x) * fieldStrength D E x)) := by
      have hst : star (star (fieldStrength D η x) * fieldStrength D E x) =
          star (fieldStrength D E x) * fieldStrength D η x := by
        rw [star_mul, star_star]
      rw [← hst, (hω_eval _).1]
    have hsum0 := hstat η
    rw [hconj, hibp] at hsum0
    have hreal : star (ω (star J * J)) = ω (star J * J) := by
      rw [← (hω_eval (star J * J)).1, star_mul, star_star]
    rw [hreal] at hsum0
    have hωJJ : ω (star J * J) = 0 := by
      have h2 : (2 : ℂ) * ω (star J * J) = 0 := by linear_combination hsum0
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact star_mul_self_eq_zero.mp ((hω_eval (star J * J)).2 (star_mul_self_nonneg J) hωJJ)
  · intro hJ η
    have hibp : ω (star (fieldStrength D η x) * fieldStrength D E x) = 0 := by
      rw [ymAction_variation_ibp ω D Ddag E η x hadj, hJ, mul_zero, map_zero, hDx, map_zero,
        star_zero, zero_mul, map_zero, sub_zero]
    have hconj : ω (star (fieldStrength D E x) * fieldStrength D η x) = 0 := by
      have hst : star (star (fieldStrength D η x) * fieldStrength D E x) =
          star (fieldStrength D E x) * fieldStrength D η x := by
        rw [star_mul, star_star]
      rw [← hst, (hω_eval _).1, hibp, star_zero]
    rw [hconj, hibp, add_zero]

/-- On `ker D`, every solution of the Euler-Lagrange equation `Ddag (fieldStrength D E x) = 0` for a
faithful functional `ω` is flat (`fieldStrength D E x = 0`). -/
theorem ym_stationary_iff_flat (ω : StrongDual ℂ B.Alg) (D Ddag E : B.Alg →L[ℂ] B.Alg)
    (x : B.Alg) (hDx : D x = 0) (hadj : IsStateAdjoint ω D Ddag)
    (hfaith : ω (ymDensity D E x) = 0 → ymDensity D E x = 0) :
    Ddag (fieldStrength D E x) = 0 ↔ fieldStrength D E x = 0 := by
  constructor
  · intro hJ
    have hF_eq : fieldStrength D E x = D (E x) := by
      change D (E x) - E (D x) = D (E x)
      rw [hDx, map_zero, sub_zero]
    have hω0 : ω (ymDensity D E x) = 0 := by
      unfold ymDensity
      have h2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (fieldStrength D E x)) (hadj (E x))
      change ω (star (D (E x)) * fieldStrength D E x) =
        ω (star (E x) * Ddag (fieldStrength D E x)) at h2
      calc ω (star (fieldStrength D E x) * fieldStrength D E x)
          = ω (star (D (E x)) * fieldStrength D E x) := by rw [hF_eq]
        _ = ω (star (E x) * Ddag (fieldStrength D E x)) := h2
        _ = 0 := by rw [hJ, mul_zero, map_zero]
    exact star_mul_self_eq_zero.mp (hfaith hω0)
  · intro hF
    rw [hF, map_zero]

/-- The Krein pairing `ω (star a * Φ b)` is Hermitian whenever `ω` is Hermitian and invariant under
the involutive `*-automorphism` `Φ`. -/
theorem kreinPair_hermitian (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (hΦinv : Φ.symm = Φ) (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (S T : B.Alg →L[ℂ] B.Alg) (x : B.Alg)
    (hω_star : ω (star (star (T x) * Φ (S x))) = star (ω (star (T x) * Φ (S x)))) :
    ω (star (S x) * Φ (T x)) = star (ω (star (T x) * Φ (S x))) := by
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by simpa [hΦinv] using Φ.apply_symm_apply y
  have h1 : ω (star (S x) * Φ (T x)) = ω (Φ (star (S x) * Φ (T x))) :=
    (congrArg (fun L : StrongDual ℂ B.Alg ↦ L (star (S x) * Φ (T x))) hωΦ).symm
  have h2 : Φ (star (S x) * Φ (T x)) = star (star (T x) * Φ (S x)) := by
    rw [map_mul, map_star, hΦ2, star_mul, star_star]
  rw [h1, h2, hω_star]

/-- For a faithful functional `ω` and an `ω`-invariant involutive `*-automorphism` `Φ`, the Krein
pairing `ω (star a * Φ b)` is non-degenerate in both arguments. -/
theorem kreinPair_nondegenerate (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (hΦinv : Φ.symm = Φ) (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (x : B.Alg) (hfaith : ω (star x * x) = 0 → star x * x = 0) :
    ((∀ T : B.Alg →L[ℂ] B.Alg, ω (star (T x) * Φ x) = 0) → x = 0) ∧
    ((∀ T : B.Alg →L[ℂ] B.Alg, ω (star x * Φ (T x)) = 0) → x = 0) := by
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by simpa [hΦinv] using Φ.apply_symm_apply y
  constructor
  · intro hL
    have h0 := hL (starAlgHomCLM Φ.toStarAlgHom)
    have h1 : star (Φ x) * Φ x = Φ (star x * x) := by rw [map_mul, map_star]
    change ω (star (Φ x) * Φ x) = 0 at h0
    rw [h1] at h0
    have h2 : ω (star x * x) = 0 :=
      (congrArg (fun L : StrongDual ℂ B.Alg ↦ L (star x * x)) hωΦ).symm.trans h0
    exact star_mul_self_eq_zero.mp (hfaith h2)
  · intro hR
    have h0 := hR (starAlgHomCLM Φ.toStarAlgHom)
    change ω (star x * Φ (Φ x)) = 0 at h0
    rw [hΦ2] at h0
    exact star_mul_self_eq_zero.mp (hfaith h0)

/-- `Dkrein` is the Krein `(ω, Φ)`-adjoint of `D` when
`ω (star (D x) * Φ y) = ω (star x * Φ (Dkrein y))` for all `x, y : B.Alg`. -/
def IsKreinAdjoint (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (D Dkrein : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ x : B.Alg,
    ω.comp ((leftMulCLM (star (D x))).comp (starAlgHomCLM Φ.toStarAlgHom)) =
      (ω.comp ((leftMulCLM (star x)).comp (starAlgHomCLM Φ.toStarAlgHom))).comp Dkrein

/-- Whenever `star u` is KMS-analytic for `(ω, σ)` and `Φ` commutes with `σ` on `star u`,
`kmsAdOp σ (Φ u)` is the Krein `(ω, Φ)`-adjoint of `adOp u`. -/
theorem isKreinAdjoint_adOp_kms (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (u : B.Alg) (hΦinv : Φ.symm = Φ)
    (hKMS_su : IsKmsAnalytic ω σ (star u)) (hΦσ : Φ (σ (star u)) = σ (star (Φ u))) :
    IsKreinAdjoint ω Φ (adOp u) (kmsAdOp σ (Φ u)) := by
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by simpa [hΦinv] using Φ.apply_symm_apply y
  have hadj := isStateAdjoint_adOp_kms ω σ u hKMS_su
  intro x
  ext y
  change ω (star (adOp u x) * Φ y) = ω (star x * Φ (kmsAdOp σ (Φ u) y))
  have h1 := congrArg (fun S : StrongDual ℂ B.Alg ↦ S (Φ y)) (hadj x)
  change ω (star (adOp u x) * Φ y) = ω (star x * kmsAdOp σ u (Φ y)) at h1
  rw [h1]
  congr 2
  change star u * Φ y - Φ y * σ (star u) = Φ (star (Φ u) * y - y * σ (star (Φ u)))
  rw [map_sub Φ, map_mul Φ, map_mul Φ, map_star Φ, hΦ2, ← hΦσ, hΦ2]

/-- Integration by parts for the linear Krein Yang-Mills variation against a Krein-adjoint pair
`(D, Dkrein)`. -/
theorem ymKrein_variation_ibp (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (D Dkrein E η : B.Alg →L[ℂ] B.Alg) (x : B.Alg)
    (hadj : IsKreinAdjoint ω Φ D Dkrein) :
    ω (star (fieldStrength D η x) * Φ (fieldStrength D E x)) =
      ω (star (η x) * Φ (Dkrein (fieldStrength D E x))) -
        ω (star (η (D x)) * Φ (fieldStrength D E x)) := by
  have h1 : fieldStrength D η x = D (η x) - η (D x) := rfl
  rw [h1, star_sub, sub_mul, map_sub]
  have h2 := congrArg (fun S : StrongDual ℂ B.Alg ↦ S (fieldStrength D E x)) (hadj (η x))
  change ω (star (D (η x)) * Φ (fieldStrength D E x)) =
    ω (star (η x) * Φ (Dkrein (fieldStrength D E x))) at h2
  rw [h2]

/-- For an `ω`-invariant involutive `Φ`, a faithful Hermitian `ω`, and a Krein-adjoint pair
`(D, Dkrein)` with `D x = 0` and `star x * x = 1`, the first variation of the Krein action vanishes
for all variations `η` if and only if `Dkrein (fieldStrength D E x) = 0`. -/
theorem ym_krein_euler_lagrange_of_isometry_ker (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (D Dkrein E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) (hDx : D x = 0) (hx : star x * x = 1)
    (hΦinv : Φ.symm = Φ) (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hadj : IsKreinAdjoint ω Φ D Dkrein)
    (hω : ∀ T : B.Alg →L[ℂ] B.Alg,
      ω (star (T x)) = star (ω (T x)) ∧ ((0 : B.Alg) ≤ T x → ω (T x) = 0 → T x = 0)) :
    (∀ η : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D E x) * Φ (fieldStrength D η x)) +
        ω (star (fieldStrength D η x) * Φ (fieldStrength D E x)) = 0) ↔
      Dkrein (fieldStrength D E x) = 0 := by
  have hω_eval : ∀ z : B.Alg,
      ω (star z) = star (ω z) ∧ ((0 : B.Alg) ≤ z → ω z = 0 → z = 0) := by
    intro z
    let T : B.Alg →L[ℂ] B.Alg := (leftMulCLM z).comp (leftMulCLM (star x))
    have hTx : T x = z := by
      change z * (star x * x) = z
      rw [hx, mul_one]
    simpa [hTx] using hω T
  constructor
  · intro hstat
    let J : B.Alg := Dkrein (fieldStrength D E x)
    let η : B.Alg →L[ℂ] B.Alg := (leftMulCLM (Φ J)).comp (leftMulCLM (star x))
    have hηx : η x = Φ J := by
      change Φ J * (star x * x) = Φ J
      rw [hx, mul_one]
    have hibp : ω (star (fieldStrength D η x) * Φ (fieldStrength D E x)) = ω (star J * J) := by
      rw [ymKrein_variation_ibp ω Φ D Dkrein E η x hadj, hηx, hDx, map_zero, star_zero, zero_mul,
        map_zero, sub_zero]
      have h3 : star (Φ J) * Φ J = Φ (star J * J) := by rw [map_mul, map_star]
      rw [h3]
      exact congrArg (fun S : StrongDual ℂ B.Alg ↦ S (star J * J)) hωΦ
    have hsum0 := hstat η
    rw [kreinPair_hermitian ω Φ hΦinv hωΦ (fieldStrength D E) (fieldStrength D η) x
      (hω_eval _).1, hibp] at hsum0
    have hreal : star (ω (star J * J)) = ω (star J * J) := by
      rw [← (hω_eval (star J * J)).1, star_mul, star_star]
    rw [hreal] at hsum0
    have hωJJ : ω (star J * J) = 0 := by
      have h2 : (2 : ℂ) * ω (star J * J) = 0 := by linear_combination hsum0
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact star_mul_self_eq_zero.mp ((hω_eval (star J * J)).2 (star_mul_self_nonneg J) hωJJ)
  · intro hJ η
    have hibp : ω (star (fieldStrength D η x) * Φ (fieldStrength D E x)) = 0 := by
      rw [ymKrein_variation_ibp ω Φ D Dkrein E η x hadj, hJ, map_zero, mul_zero, map_zero, hDx,
        map_zero, star_zero, zero_mul, map_zero, sub_zero]
    rw [kreinPair_hermitian ω Φ hΦinv hωΦ (fieldStrength D E) (fieldStrength D η) x
      (hω_eval _).1, hibp, star_zero, add_zero]

/-- On `ker D`, every solution of the indefinite Krein Euler-Lagrange equation
`Dkrein (fieldStrength D E x) = 0` is null
(`ω (star (fieldStrength D E x) * Φ (fieldStrength D E x)) = 0`), without being forced flat. -/
theorem ym_krein_stationary_implies_null (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (D Dkrein E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) (hDx : D x = 0)
    (hadj : IsKreinAdjoint ω Φ D Dkrein) (hstat : Dkrein (fieldStrength D E x) = 0) :
    ω (star (fieldStrength D E x) * Φ (fieldStrength D E x)) = 0 := by
  have hF_eq : fieldStrength D E x = D (E x) := by
    change D (E x) - E (D x) = D (E x)
    rw [hDx, map_zero, sub_zero]
  have h2 := congrArg (fun S : StrongDual ℂ B.Alg ↦ S (fieldStrength D E x)) (hadj (E x))
  change ω (star (D (E x)) * Φ (fieldStrength D E x)) =
    ω (star (E x) * Φ (Dkrein (fieldStrength D E x))) at h2
  calc ω (star (fieldStrength D E x) * Φ (fieldStrength D E x))
      = ω (star (D (E x)) * Φ (fieldStrength D E x)) := by rw [hF_eq]
    _ = ω (star (E x) * Φ (Dkrein (fieldStrength D E x))) := h2
    _ = 0 := by rw [hstat, map_zero, mul_zero, map_zero]

/-- For a faithful functional `ω` on `ymDensity D E x`, the Yang-Mills action `ω (ymDensity D E x)`
vanishes if and only if `fieldStrength D E x = 0`. -/
theorem ymAction_eq_zero_iff (ω : StrongDual ℂ B.Alg) (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg)
    (hfaith : ω (ymDensity D E x) = 0 → ymDensity D E x = 0) :
    ω (ymDensity D E x) = 0 ↔ fieldStrength D E x = 0 := by
  constructor
  · intro h0
    exact star_mul_self_eq_zero.mp (hfaith h0)
  · intro hF
    have hym : ymDensity D E x = 0 := by
      unfold ymDensity; rw [hF, star_zero, zero_mul]
    rw [hym, map_zero]

/-- For any scale-invariant functional `ω` (`ω ∘ α = ω`), the scale change
`ω (invMetricOp L (α x)) - ω (invMetricOp L x)` is determined by `rgBeta α L`. -/
theorem state_invMetricOp_rg_anomaly (ω : StrongDual ℂ B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg)
    (hω : ω.comp (starAlgHomCLM α) = ω) (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    ω (invMetricOp L (α x)) - ω (invMetricOp L x) =
      ω (rgBeta α L (star x * x) - α (star x) * rgBeta α L x - rgBeta α L (star x) * α x) := by
  have hα : ω (α (invMetricOp L x)) = ω (invMetricOp L x) :=
    congrArg (fun T : StrongDual ℂ B.Alg ↦ T (invMetricOp L x)) hω
  rw [← hα, ← map_sub, invMetricOp_rg_anomaly]

/-- At an RG fixed point (`rgBeta α L = 0`), any `α`-invariant functional `ω` satisfies
`ω (invMetricOp L (α x)) = ω (invMetricOp L x)`. -/
theorem state_invMetricOp_rg_fixed_point (ω : StrongDual ℂ B.Alg) {α : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hω : ω.comp (starAlgHomCLM α) = ω) {L : B.Alg →L[ℂ] B.Alg} (hfp : rgBeta α L = 0)
    (x : B.Alg) :
    ω (invMetricOp L (α x)) = ω (invMetricOp L x) := by
  have hα : ω (α (invMetricOp L x)) = ω (invMetricOp L x) :=
    congrArg (fun T : StrongDual ℂ B.Alg ↦ T (invMetricOp L x)) hω
  rw [invMetricOp_rg_fixed_point hfp, hα]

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

/-- Every `BoundedSystem` admits a normalized positive faithful functional `ω`, a non-surjective
scale `*-endomorphism` `α` leaving `ω` invariant (`ω ∘ α = ω`), a shared conservative operator `L`,
an inner `*-derivation` `D`, and an element `x` witnessing nonzero coupled RG beta-function and
field strength, nonzero nonnegative expected inverse metric `ω (invMetricOp L x)`, nonzero
nonnegative Yang-Mills action `ω (ymDensity D L x)`, and nonzero Lie variation
`metricVariation D L x = invMetricOp (fieldStrength D L) x`. -/
theorem exists_unified_kms_rg_metric_gauge_witness :
    ∃ (ω : StrongDual ℂ B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (D L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      ¬ Function.Surjective α ∧
      ω 1 = 1 ∧
      ω.comp (starAlgHomCLM α) = ω ∧
      L 1 = 0 ∧
      rgBeta α L = -fieldStrength (starAlgHomCLM α) L ∧
      rgBeta α L ≠ 0 ∧
      (0 : B.Alg) ≤ invMetricOp L x ∧
      (0 : ℂ) ≤ ω (invMetricOp L x) ∧
      ω (invMetricOp L x) ≠ 0 ∧
      (0 : ℂ) ≤ ω (ymDensity D L x) ∧
      ω (ymDensity D L x) ≠ 0 ∧
      metricVariation D L x = invMetricOp (fieldStrength D L) x ∧
      invMetricOp (fieldStrength D L) x ≠ 0 := by
  rcases B.exists_faithful_scale_invariant_state with ⟨ω, α, hnot_surj, hω1, hω_inv, hω_all⟩
  have hω_pos : ∀ z : B.Alg, (0 : B.Alg) ≤ z → (0 : ℂ) ≤ ω z ∧ (ω z = 0 → z = 0) :=
    fun z hz ↦ (hω_all z).2 hz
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
  have hDe_ne : D e ≠ 0 := by
    intro h0
    apply hDsee_ne
    rw [hD_mul, hD_star, h0, star_zero, zero_mul, mul_zero, add_zero]
  have hFL0e_ne : fieldStrength D L0 e ≠ 0 := by
    change D (L0 e) - L0 (D e) ≠ 0
    rw [hL0e, map_neg, hL0De, sub_zero, neg_ne_zero]
    exact hDe_ne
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
      rw [rgBeta_adOp] at h0
      change (α w - α (α w)) * α z - α z * (α w - α (α w)) = 0 at h0
      have heq : α ((w - α w) * z - z * (w - α w)) = 0 := by
        rw [map_sub, map_mul, map_mul, map_sub]
        exact h0
      exact B.starAlgHom_injective α (heq.trans (map_zero α).symm)
    have hsc := B.trivial_center (w - α w) ψ hψ1 hcent
    refine ⟨w + ψ (w - α w) • (1 : B.Alg), ?_⟩
    rw [map_add, map_smul, map_one, ← hsc]
    abel
  have hmk : ∀ L : B.Alg →L[ℂ] B.Alg,
      L 1 = 0 → rgBeta α L ≠ 0 → invMetricOp L e = invMetricOp L0 e →
      fieldStrength D L e ≠ 0 →
      invMetricOp (fieldStrength D L) e = invMetricOp (fieldStrength D L0) e →
      ∃ (ω : StrongDual ℂ B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (D L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
        ¬ Function.Surjective α ∧
        ω 1 = 1 ∧
        ω.comp (starAlgHomCLM α) = ω ∧
        L 1 = 0 ∧
        rgBeta α L = -fieldStrength (starAlgHomCLM α) L ∧
        rgBeta α L ≠ 0 ∧
        (0 : B.Alg) ≤ invMetricOp L x ∧
        (0 : ℂ) ≤ ω (invMetricOp L x) ∧
        ω (invMetricOp L x) ≠ 0 ∧
        (0 : ℂ) ≤ ω (ymDensity D L x) ∧
        ω (ymDensity D L x) ≠ 0 ∧
        metricVariation D L x = invMetricOp (fieldStrength D L) x ∧
        invMetricOp (fieldStrength D L) x ≠ 0 := by
    intro L hL1 hbeta hcdc hFLe hFm
    have hcdc_nn : (0 : B.Alg) ≤ invMetricOp L e := by rwa [hcdc]
    have hcdc_ne : invMetricOp L e ≠ 0 := by rwa [hcdc]
    have hω_cdc := hω_pos (invMetricOp L e) hcdc_nn
    have hω_ym := hω_pos (ymDensity D L e) (ymDensity_nonneg D L e)
    have hlie : metricVariation D L e = invMetricOp (fieldStrength D L) e :=
      invMetricOp_deriv_fieldStrength (hD_star e)
        (hD_mul (star e) e) (hD_mul (star e) (L e)) (hD_mul (L (star e)) e)
    refine ⟨ω, α, D, L, e, hnot_surj, hω1, hω_inv, hL1, rgBeta_eq_neg_fieldStrength α L, hbeta,
      hcdc_nn, hω_cdc.1, fun h0 ↦ hcdc_ne (hω_cdc.2 h0), hω_ym.1, ?_, hlie, by rwa [hFm]⟩
    exact fun h0 ↦ hFLe ((ymAction_eq_zero_iff ω D L e hω_ym.2).mp h0)
  by_cases hbeta0 : rgBeta α L0 ≠ 0
  · exact hmk L0 hL0_1 hbeta0 rfl hFL0e_ne rfl
  · push Not at hbeta0
    rcases hex_u with ⟨u, hu_beta⟩
    have hadu_der : ∀ (v : B.Alg) (a b : B.Alg),
        adOp v (a * b) = adOp v a * b + a * adOp v b := fun v a b ↦ by
      change v * (a * b) - (a * b) * v = (v * a - a * v) * b + a * (v * b - b * v)
      noncomm_ring
    have hstep : ∀ v : B.Alg, rgBeta α (adOp v) ≠ 0 → fieldStrength D (L0 + adOp v) e ≠ 0 →
        ∃ (ω : StrongDual ℂ B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (D L : B.Alg →L[ℂ] B.Alg)
          (x : B.Alg),
          ¬ Function.Surjective α ∧ ω 1 = 1 ∧ ω.comp (starAlgHomCLM α) = ω ∧ L 1 = 0 ∧
          rgBeta α L = -fieldStrength (starAlgHomCLM α) L ∧ rgBeta α L ≠ 0 ∧
          (0 : B.Alg) ≤ invMetricOp L x ∧ (0 : ℂ) ≤ ω (invMetricOp L x) ∧
          ω (invMetricOp L x) ≠ 0 ∧ (0 : ℂ) ≤ ω (ymDensity D L x) ∧
          ω (ymDensity D L x) ≠ 0 ∧
          metricVariation D L x = invMetricOp (fieldStrength D L) x ∧
          invMetricOp (fieldStrength D L) x ≠ 0 := by
      intro v hv_beta hFv_ne
      let L : B.Alg →L[ℂ] B.Alg := L0 + adOp v
      have hL1 : L 1 = 0 := by
        change L0 1 + (v * 1 - 1 * v) = 0; rw [hL0_1, mul_one, one_mul, sub_self, add_zero]
      have hbeta_ne : rgBeta α L ≠ 0 := by
        dsimp only [L]; rw [rgBeta_add, hbeta0, zero_add]; exact hv_beta
      have hcdc_eq : invMetricOp L e = invMetricOp L0 e :=
        invMetricOp_add_derivation L0 (adOp v) L rfl (hadu_der v (star e) e)
      have hF_split : fieldStrength D L = fieldStrength D L0 + fieldStrength D (adOp v) := by
        ext y
        change D (L0 y + adOp v y) - (L0 (D y) + adOp v (D y)) =
          (D (L0 y) - L0 (D y)) + (D (adOp v y) - adOp v (D y))
        rw [map_add]; abel
      have hF_adv_der : ∀ a b : B.Alg,
          fieldStrength D (adOp v) (a * b) =
            fieldStrength D (adOp v) a * b + a * fieldStrength D (adOp v) b := fun a b ↦ by
        change D (adOp v (a * b)) - adOp v (D (a * b)) =
          (D (adOp v a) - adOp v (D a)) * b + a * (D (adOp v b) - adOp v (D b))
        rw [hadu_der, map_add, hD_mul, hD_mul, hD_mul, map_add, hadu_der, hadu_der, sub_mul,
          mul_sub]
        abel
      have hFmetric_eq : invMetricOp (fieldStrength D L) e =
          invMetricOp (fieldStrength D L0) e :=
        invMetricOp_add_derivation (fieldStrength D L0) (fieldStrength D (adOp v))
          (fieldStrength D L) hF_split (hF_adv_der (star e) e)
      exact hmk L hL1 hbeta_ne hcdc_eq hFv_ne hFmetric_eq
    by_cases hFu : fieldStrength D (L0 + adOp u) e ≠ 0
    · exact hstep u hu_beta hFu
    · push Not at hFu
      have h2u_ad : adOp ((2 : ℂ) • u) = (2 : ℂ) • adOp u := by
        ext y
        change ((2 : ℂ) • u) * y - y * ((2 : ℂ) • u) = (2 : ℂ) • (u * y - y * u)
        rw [smul_mul_assoc, mul_smul_comm, smul_sub]
      have h2u_beta : rgBeta α (adOp ((2 : ℂ) • u)) ≠ 0 := by
        rw [h2u_ad]
        intro h0
        apply hu_beta
        ext y
        have hy := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) h0
        change (2 : ℂ) • adOp u (α y) - α ((2 : ℂ) • adOp u y) = 0 at hy
        rw [map_smul, ← smul_sub] at hy
        exact (smul_eq_zero.mp hy).resolve_left (by norm_num)
      have hF2u_ne : fieldStrength D (L0 + adOp ((2 : ℂ) • u)) e ≠ 0 := by
        have hsum1 : fieldStrength D (L0 + adOp u) e =
            fieldStrength D L0 e + fieldStrength D (adOp u) e := by
          change D (L0 e + adOp u e) - (L0 (D e) + adOp u (D e)) =
            (D (L0 e) - L0 (D e)) + (D (adOp u e) - adOp u (D e))
          rw [map_add]; abel
        have hFadu : fieldStrength D (adOp u) e = -fieldStrength D L0 e :=
          eq_neg_of_add_eq_zero_right (hsum1.symm.trans hFu)
        have hsum2 : fieldStrength D (L0 + adOp ((2 : ℂ) • u)) e = -fieldStrength D L0 e := by
          change D (L0 e + adOp ((2 : ℂ) • u) e) - (L0 (D e) + adOp ((2 : ℂ) • u) (D e)) =
            -fieldStrength D L0 e
          rw [h2u_ad]
          change D (L0 e + (2 : ℂ) • adOp u e) - (L0 (D e) + (2 : ℂ) • adOp u (D e)) =
            -fieldStrength D L0 e
          rw [map_add, map_smul]
          have h1' : (D (L0 e) + (2 : ℂ) • D (adOp u e)) - (L0 (D e) + (2 : ℂ) • adOp u (D e)) =
              fieldStrength D L0 e + (2 : ℂ) • fieldStrength D (adOp u) e := by
            change _ = (D (L0 e) - L0 (D e)) + (2 : ℂ) • (D (adOp u e) - adOp u (D e))
            rw [smul_sub]; abel
          rw [h1', hFadu, smul_neg, two_smul]
          abel
        rw [hsum2, neg_ne_zero]
        exact hFL0e_ne
      exact hstep ((2 : ℂ) • u) h2u_beta hF2u_ne

/-- Every `BoundedSystem` admits a faithful normalized Hermitian scale-invariant KMS functional `ω`,
a non-surjective scale `*-endomorphism` `α` leaving `ω` invariant, the modular map
`σ : B.Alg →ₗ[ℂ] B.Alg` (`σ 1 = 1`), a non-unit isometry `u` (`star u * u = 1`, `u ≠ 1`,
`σ (star u) ≠ star u`) in `ker (adOp u)`, an algebraic configuration `E`, an algebraic inner
derivation `η`, and a bounded operator `T` such that `kmsAdOp σ u` is the `ω`-adjoint of `adOp u`
(via `isStateAdjoint_adOp_kms`), and at the non-unit isometry `u`, `E` has nonzero curvature and
nonzero KMS Yang-Mills current and fails Euler-Lagrange stationarity
(via `ym_euler_lagrange_of_isometry_ker`), while the vacuum `0` satisfies stationarity, and at
`T u`, the curvature `fieldStrength (adOp u) E (T u)` is nonzero and annihilated by the untwisted
adjoint `adOp (star u)` while `kmsAdOp σ u` is nonzero on it, and `ymDensity_variation_kms` holds on
`η` at `u` with nontrivial modular twist `σ`. -/
theorem exists_kms_ym_field_equation_witness :
    ∃ (ω : StrongDual ℂ B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
      (u : B.Alg) (E η T : B.Alg →L[ℂ] B.Alg),
      ¬ Function.Surjective α ∧
      ω 1 = 1 ∧
      ω.comp (starAlgHomCLM α) = ω ∧
      σ 1 = 1 ∧
      star u * u = 1 ∧
      u ≠ 1 ∧
      σ (star u) ≠ star u ∧
      IsStateAdjoint ω (adOp u) (kmsAdOp σ u) ∧
      fieldStrength (adOp u) E u ≠ 0 ∧
      kmsAdOp σ u (fieldStrength (adOp u) E u) ≠ 0 ∧
      (¬ ∀ η' : B.Alg →L[ℂ] B.Alg,
        ω (star (fieldStrength (adOp u) E u) * fieldStrength (adOp u) η' u) +
          ω (star (fieldStrength (adOp u) η' u) * fieldStrength (adOp u) E u) = 0) ∧
      (∀ η' : B.Alg →L[ℂ] B.Alg,
        ω (star (fieldStrength (adOp u) 0 u) * fieldStrength (adOp u) η' u) +
          ω (star (fieldStrength (adOp u) η' u) * fieldStrength (adOp u) 0 u) = 0) ∧
      fieldStrength (adOp u) E (T u) ≠ 0 ∧
      adOp (star u) (fieldStrength (adOp u) E (T u)) = 0 ∧
      kmsAdOp σ u (fieldStrength (adOp u) E (T u)) ≠ 0 ∧
      fieldStrength η E u ≠ 0 ∧
      σ (star (fieldStrength η E u)) ≠ star (fieldStrength η E u) ∧
      ω (ymDensity (adOp u + η) E u - ymDensity (adOp u) E u) =
        ω (star (fieldStrength (adOp u) E u) * fieldStrength η E u) +
          ω (fieldStrength (adOp u) E u * σ (star (fieldStrength η E u))) +
          ω (ymDensity η E u) := by
  rcases B.exists_faithful_kms_state with
    ⟨ω, α, σ, u, E, η, T, hns, hω1, hωinv, hσ1, hu1, hu_ne1, hσsu_ne, hkms_su, hFu_ne, hFTu,
      hFη_ne, hσFη_ne, hkms_Fη, hω_all⟩
  have hadj : IsStateAdjoint ω (adOp u) (kmsAdOp σ u) :=
    isStateAdjoint_adOp_kms ω σ u hkms_su
  have hDu : adOp u u = 0 := by change u * u - u * u = 0; exact sub_self _
  have hFu_ne' : fieldStrength (adOp u) E u ≠ 0 := by
    have h1 : fieldStrength (adOp u) E u = u * E u - E u * u := by
      change (u * E u - E u * u) - E (u * u - u * u) = u * E u - E u * u
      rw [sub_self, map_zero, sub_zero]
    rw [h1]
    exact hFu_ne
  have hω_el : ∀ K : B.Alg →L[ℂ] B.Alg,
      ω (star (K u)) = star (ω (K u)) ∧ ((0 : B.Alg) ≤ K u → ω (K u) = 0 → K u = 0) :=
    fun K ↦ ⟨(hω_all K).1, fun hK ↦ ((hω_all K).2 hK).2⟩
  have hfaith_ym : ω (ymDensity (adOp u) E u) = 0 → ymDensity (adOp u) E u = 0 := by
    let K : B.Alg →L[ℂ] B.Alg :=
      (leftMulCLM (ymDensity (adOp u) E u)).comp (leftMulCLM (star u))
    have hKu : K u = ymDensity (adOp u) E u := by
      change ymDensity (adOp u) E u * (star u * u) = ymDensity (adOp u) E u
      rw [hu1, mul_one]
    intro h0
    have hpos : (0 : B.Alg) ≤ K u := by rw [hKu]; exact ymDensity_nonneg (adOp u) E u
    have hK0 : ω (K u) = 0 := by rwa [hKu]
    have hres := (hω_el K).2 hpos hK0
    rwa [hKu] at hres
  have hDdagF_ne : kmsAdOp σ u (fieldStrength (adOp u) E u) ≠ 0 := fun h0 ↦
    hFu_ne' ((ym_stationary_iff_flat ω (adOp u) (kmsAdOp σ u) E u hDu hadj hfaith_ym).mp h0)
  have hnot_stat : ¬ ∀ η' : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength (adOp u) E u) * fieldStrength (adOp u) η' u) +
        ω (star (fieldStrength (adOp u) η' u) * fieldStrength (adOp u) E u) = 0 :=
    fun hstat ↦ hDdagF_ne
      ((ym_euler_lagrange_of_isometry_ker ω (adOp u) (kmsAdOp σ u) E u hDu hu1 hadj hω_el).mp hstat)
  have hvac_stat : ∀ η' : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength (adOp u) 0 u) * fieldStrength (adOp u) η' u) +
        ω (star (fieldStrength (adOp u) η' u) * fieldStrength (adOp u) 0 u) = 0 := by
    refine (ym_euler_lagrange_of_isometry_ker ω (adOp u) (kmsAdOp σ u) 0 u hDu hu1 hadj hω_el).mpr
      ?_
    have hF0 : fieldStrength (adOp u) 0 u = 0 := by
      change adOp u ((0 : B.Alg →L[ℂ] B.Alg) u) - (0 : B.Alg →L[ℂ] B.Alg) (adOp u u) = 0
      simp
    rw [hF0, map_zero]
  have hFTu_eq : fieldStrength (adOp u) E (T u) = 1 := hFTu
  have hFTu_ne : fieldStrength (adOp u) E (T u) ≠ 0 := by rw [hFTu_eq]; exact one_ne_zero
  have hsep := kmsAdOp_one_ne_adOp_one σ u hσsu_ne
  have huntwisted_zero : adOp (star u) (fieldStrength (adOp u) E (T u)) = 0 := by
    rw [hFTu_eq]; exact hsep.1
  have htwisted_ne : kmsAdOp σ u (fieldStrength (adOp u) E (T u)) ≠ 0 := by
    rw [hFTu_eq]; exact hsep.2
  have hFη_ne' : fieldStrength η E u ≠ 0 := hFη_ne
  have hσFη_ne' : σ (star (fieldStrength η E u)) ≠ star (fieldStrength η E u) := hσFη_ne
  have hkms_Fη' : IsKmsAnalytic ω σ (star (fieldStrength η E u)) := hkms_Fη
  exact ⟨ω, α, σ, u, E, η, T, hns, hω1, hωinv, hσ1, hu1, hu_ne1, hσsu_ne, hadj, hFu_ne',
    hDdagF_ne, hnot_stat, hvac_stat, hFTu_ne, huntwisted_zero, htwisted_ne, hFη_ne', hσFη_ne',
    ymDensity_variation_kms ω σ (adOp u) E η u hkms_Fη'⟩

/-- Every `BoundedSystem` admits a non-flat stationary solution of the indefinite Krein Yang-Mills
Euler-Lagrange equation at a proper non-unit isometry `x` (`star x * x = 1`, `x * star x ≠ 1`,
`adOp (U x) x = 0`) coupled to the non-surjective scale shift `α` and the conservative grading
diffusion operator `L = starAlgHomCLM Φ.toStarAlgHom - 1`: with a faithful normalized Hermitian KMS
functional `ω` invariant under both `α` and the involutive grading `*-automorphism` `Φ`, the modular
map `σ : B.Alg →ₗ[ℂ] B.Alg` (`σ 1 = 1`), operators `Bpos`, `Bodd` witnessing indefiniteness of the
Krein form, a nonzero Krein-null stationary solution `E` failing the Euclidean KMS equation, and a
non-stationary configuration `E'` rejected by the same Krein wave operator, the null stationary
curvature `F = fieldStrength (adOp (U x)) E x` has nonvanishing RG beta-functions
`rgBeta α (leftMulCLM F) ≠ 0` and `rgBeta α (fieldStrength (adOp (U x)) E) ≠ 0`, nonvanishing
field-strength inverse metric `invMetricOp (fieldStrength (adOp (U x)) E) x = -F ≠ 0`, and positive
nonvanishing grading inverse metric `0 ≤ invMetricOp L F` with `0 ≤ ω (invMetricOp L F)` and
`ω (invMetricOp L F) ≠ 0`. -/
theorem exists_krein_ym_nonflat_solution :
    ∃ (ω : StrongDual ℂ B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
      (σ : B.Alg →ₗ[ℂ] B.Alg) (x : B.Alg) (U E E' Bpos Bodd L : B.Alg →L[ℂ] B.Alg),
      ¬ Function.Surjective α ∧
      ω 1 = 1 ∧
      ω.comp (starAlgHomCLM α) = ω ∧
      Φ.symm = Φ ∧
      ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω ∧
      σ 1 = 1 ∧
      L 1 = 0 ∧
      star x * x = 1 ∧
      x * star x ≠ 1 ∧
      adOp (U x) x = 0 ∧
      (0 : ℂ) < ω (star (Bpos x) * Φ (Bpos x)) ∧
      ω (star (Bodd x) * Φ (Bodd x)) < 0 ∧
      IsKreinAdjoint ω Φ (adOp (U x)) (kmsAdOp σ (Φ (U x))) ∧
      fieldStrength (adOp (U x)) E x ≠ 0 ∧
      kmsAdOp σ (Φ (U x)) (fieldStrength (adOp (U x)) E x) = 0 ∧
      (∀ η : B.Alg →L[ℂ] B.Alg,
        ω (star (fieldStrength (adOp (U x)) E x) * Φ (fieldStrength (adOp (U x)) η x)) +
          ω (star (fieldStrength (adOp (U x)) η x) * Φ (fieldStrength (adOp (U x)) E x)) = 0) ∧
      ω (star (fieldStrength (adOp (U x)) E x) * Φ (fieldStrength (adOp (U x)) E x)) = 0 ∧
      kmsAdOp σ (U x) (fieldStrength (adOp (U x)) E x) ≠ 0 ∧
      kmsAdOp σ (Φ (U x)) (fieldStrength (adOp (U x)) E' x) ≠ 0 ∧
      (¬ ∀ η : B.Alg →L[ℂ] B.Alg,
        ω (star (fieldStrength (adOp (U x)) E' x) * Φ (fieldStrength (adOp (U x)) η x)) +
          ω (star (fieldStrength (adOp (U x)) η x) * Φ (fieldStrength (adOp (U x)) E' x)) = 0) ∧
      rgBeta α (leftMulCLM (fieldStrength (adOp (U x)) E x)) ≠ 0 ∧
      rgBeta α (fieldStrength (adOp (U x)) E) ≠ 0 ∧
      invMetricOp (fieldStrength (adOp (U x)) E) x = -fieldStrength (adOp (U x)) E x ∧
      invMetricOp (fieldStrength (adOp (U x)) E) x ≠ 0 ∧
      (0 : B.Alg) ≤ invMetricOp L (fieldStrength (adOp (U x)) E x) ∧
      invMetricOp L (fieldStrength (adOp (U x)) E x) ≠ 0 ∧
      (0 : ℂ) ≤ ω (invMetricOp L (fieldStrength (adOp (U x)) E x)) ∧
      ω (invMetricOp L (fieldStrength (adOp (U x)) E x)) ≠ 0 := by
  rcases B.exists_krein_kms_nonflat_data with
    ⟨ω, α, Φ, σ, x, U, E, E', Bpos, Bodd, _, _, _, hns, hω1, hωα, hΦsymm, hωΦ, hσ1, hx_iso,
      hx_proper, hUx_comm, hBpos_even, hBpos_iso, hBodd_neg, hBodd_iso, _, _, _, _, _, _, hkms_su,
      hΦσ_su, hF_ne, hkrein_zero, heucl_ne, hkrein_ne, _, hαF_ne, hrgF_ne, hinv_metric_F,
      hω_all⟩
  let L : B.Alg →L[ℂ] B.Alg := starAlgHomCLM Φ.toStarAlgHom - 1
  have hL1 : L 1 = 0 := by
    change Φ 1 - 1 = 0
    rw [map_one, sub_self]
  have hadj : IsKreinAdjoint ω Φ (adOp (U x)) (kmsAdOp σ (Φ (U x))) :=
    isKreinAdjoint_adOp_kms ω Φ σ (U x) hΦsymm hkms_su hΦσ_su
  have hDx : adOp (U x) x = 0 := by
    change U x * x - x * U x = 0
    rw [hUx_comm, sub_self]
  have hpos_dir : (0 : ℂ) < ω (star (Bpos x) * Φ (Bpos x)) := by
    rw [hBpos_even, hBpos_iso, hω1]
    exact Complex.lt_def.mpr ⟨by norm_num, by simp⟩
  have hneg_dir : ω (star (Bodd x) * Φ (Bodd x)) < 0 := by
    rw [hBodd_neg, mul_neg, hBodd_iso, map_neg, hω1]
    exact Complex.lt_def.mpr ⟨by norm_num, by simp⟩
  have hF_eq : fieldStrength (adOp (U x)) E x = U x * E x - E x * U x := by
    change (U x * E x - E x * U x) - E (adOp (U x) x) = U x * E x - E x * U x
    rw [hDx, map_zero, sub_zero]
  have hF'_eq : fieldStrength (adOp (U x)) E' x = U x * E' x - E' x * U x := by
    change (U x * E' x - E' x * U x) - E' (adOp (U x) x) = U x * E' x - E' x * U x
    rw [hDx, map_zero, sub_zero]
  have hF_ne' : fieldStrength (adOp (U x)) E x ≠ 0 := by rw [hF_eq]; exact hF_ne
  have hkrein_zero' : kmsAdOp σ (Φ (U x)) (fieldStrength (adOp (U x)) E x) = 0 := by
    change star (Φ (U x)) * fieldStrength (adOp (U x)) E x -
      fieldStrength (adOp (U x)) E x * σ (star (Φ (U x))) = 0
    rw [hF_eq]
    exact hkrein_zero
  have heucl_ne' : kmsAdOp σ (U x) (fieldStrength (adOp (U x)) E x) ≠ 0 := by
    change star (U x) * fieldStrength (adOp (U x)) E x -
      fieldStrength (adOp (U x)) E x * σ (star (U x)) ≠ 0
    rw [hF_eq]
    exact heucl_ne
  have hkrein_ne' : kmsAdOp σ (Φ (U x)) (fieldStrength (adOp (U x)) E' x) ≠ 0 := by
    change star (Φ (U x)) * fieldStrength (adOp (U x)) E' x -
      fieldStrength (adOp (U x)) E' x * σ (star (Φ (U x))) ≠ 0
    rw [hF'_eq]
    exact hkrein_ne
  have hω_el : ∀ K : B.Alg →L[ℂ] B.Alg,
      ω (star (K x)) = star (ω (K x)) ∧ ((0 : B.Alg) ≤ K x → ω (K x) = 0 → K x = 0) :=
    fun K ↦ ⟨(hω_all K).1, fun hK ↦ ((hω_all K).2 hK).2⟩
  have hstat : ∀ η : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength (adOp (U x)) E x) * Φ (fieldStrength (adOp (U x)) η x)) +
        ω (star (fieldStrength (adOp (U x)) η x) * Φ (fieldStrength (adOp (U x)) E x)) = 0 :=
    (ym_krein_euler_lagrange_of_isometry_ker ω Φ (adOp (U x)) (kmsAdOp σ (Φ (U x))) E x hDx
      hx_iso hΦsymm hωΦ hadj hω_el).mpr hkrein_zero'
  have hnot_stat : ¬ ∀ η : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength (adOp (U x)) E' x) * Φ (fieldStrength (adOp (U x)) η x)) +
        ω (star (fieldStrength (adOp (U x)) η x) * Φ (fieldStrength (adOp (U x)) E' x)) = 0 :=
    fun hstat' ↦ hkrein_ne' ((ym_krein_euler_lagrange_of_isometry_ker ω Φ (adOp (U x))
      (kmsAdOp σ (Φ (U x))) E' x hDx hx_iso hΦsymm hωΦ hadj hω_el).mp hstat')
  have hnull : ω (star (fieldStrength (adOp (U x)) E x) * Φ (fieldStrength (adOp (U x)) E x)) = 0 :=
    ym_krein_stationary_implies_null ω Φ (adOp (U x)) (kmsAdOp σ (Φ (U x))) E x hDx hadj
      hkrein_zero'
  have hrg_mul_ne : rgBeta α (leftMulCLM (fieldStrength (adOp (U x)) E x)) ≠ 0 := by
    intro h0
    have hfix := (rgBeta_leftMulCLM_eq_zero_iff α (fieldStrength (adOp (U x)) E x)).mp h0
    rw [hF_eq] at hfix
    exact hαF_ne hfix
  have hrg_op_ne : rgBeta α (fieldStrength (adOp (U x)) E) ≠ 0 := by
    intro h0
    have hx0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) h0
    change fieldStrength (adOp (U x)) E (α x) - α (fieldStrength (adOp (U x)) E x) = 0 at hx0
    rw [hF_eq] at hx0
    exact hrgF_ne hx0
  have hinv_F_eq : invMetricOp (fieldStrength (adOp (U x)) E) x =
      -fieldStrength (adOp (U x)) E x := by
    unfold invMetricOp genCarreDuChamp
    rw [hx_iso, hF_eq]
    exact hinv_metric_F
  have hinv_F_ne : invMetricOp (fieldStrength (adOp (U x)) E) x ≠ 0 := by
    rw [hinv_F_eq, neg_ne_zero]
    exact hF_ne'
  have hinv_L_eq : invMetricOp L (fieldStrength (adOp (U x)) E x) =
      star (Φ (fieldStrength (adOp (U x)) E x) - fieldStrength (adOp (U x)) E x) *
        (Φ (fieldStrength (adOp (U x)) E x) - fieldStrength (adOp (U x)) E x) :=
    invMetricOp_aut_sub_one Φ (fieldStrength (adOp (U x)) E x)
  have hinv_L_nn : (0 : B.Alg) ≤ invMetricOp L (fieldStrength (adOp (U x)) E x) := by
    rw [hinv_L_eq]
    exact star_mul_self_nonneg _
  have hinv_L_ne : invMetricOp L (fieldStrength (adOp (U x)) E x) ≠ 0 := by
    rw [hinv_L_eq]
    intro hsq0
    have hΦF : Φ (fieldStrength (adOp (U x)) E x) = fieldStrength (adOp (U x)) E x :=
      sub_eq_zero.mp (star_mul_self_eq_zero.mp hsq0)
    have hωFF : ω (star (fieldStrength (adOp (U x)) E x) * fieldStrength (adOp (U x)) E x) = 0 := by
      simpa [hΦF] using hnull
    let K : B.Alg →L[ℂ] B.Alg :=
      (leftMulCLM (star (fieldStrength (adOp (U x)) E x) * fieldStrength (adOp (U x)) E x)).comp
        (leftMulCLM (star x))
    have hKx : K x = star (fieldStrength (adOp (U x)) E x) * fieldStrength (adOp (U x)) E x := by
      change (star (fieldStrength (adOp (U x)) E x) * fieldStrength (adOp (U x)) E x) *
        (star x * x) = _
      rw [hx_iso, mul_one]
    have hFF0 : star (fieldStrength (adOp (U x)) E x) * fieldStrength (adOp (U x)) E x = 0 := by
      have hres := (hω_el K).2 (by rw [hKx]; exact star_mul_self_nonneg _) (by rwa [hKx])
      rwa [hKx] at hres
    exact hF_ne' (star_mul_self_eq_zero.mp hFF0)
  have hω_inv_L : (0 : ℂ) ≤ ω (invMetricOp L (fieldStrength (adOp (U x)) E x)) ∧
      ω (invMetricOp L (fieldStrength (adOp (U x)) E x)) ≠ 0 := by
    let K : B.Alg →L[ℂ] B.Alg :=
      (leftMulCLM (invMetricOp L (fieldStrength (adOp (U x)) E x))).comp (leftMulCLM (star x))
    have hKx : K x = invMetricOp L (fieldStrength (adOp (U x)) E x) := by
      change invMetricOp L (fieldStrength (adOp (U x)) E x) * (star x * x) = _
      rw [hx_iso, mul_one]
    have hpos := (hω_all K).2 (by rw [hKx]; exact hinv_L_nn)
    rw [hKx] at hpos
    exact ⟨hpos.1, fun h0 ↦ hinv_L_ne (hpos.2 h0)⟩
  exact ⟨ω, α, Φ, σ, x, U, E, E', Bpos, Bodd, L, hns, hω1, hωα, hΦsymm, hωΦ, hσ1, hL1, hx_iso,
    hx_proper, hDx, hpos_dir, hneg_dir, hadj, hF_ne', hkrein_zero', hstat, hnull, heucl_ne',
    hkrein_ne', hnot_stat, hrg_mul_ne, hrg_op_ne, hinv_F_eq, hinv_F_ne, hinv_L_nn, hinv_L_ne,
    hω_inv_L.1, hω_inv_L.2⟩

end BoundedSystem
