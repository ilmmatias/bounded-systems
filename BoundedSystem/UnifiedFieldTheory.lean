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
  from the modular map `σ`, separation between `kmsAdOp σ u` and the untwisted adjoint
  `adOp (star u)`, and global Cuntz-frame Euclidean flatness
  (`ym_cuntzFrame_eucl_stationary_iff_flat`).
- Indefinite Krein pairing `ω (star a * Φ b)` built from an `ω`-invariant involutive
  `*-automorphism` `Φ`, Krein adjoint `IsKreinAdjoint ω Φ D Dkrein` (with `kmsAdOp σ (Φ u)` for
  `adOp u`), global Cuntz-frame Krein collapse (`cuntzFrame_kreinPair_leftMulCLM`), derivation-pair
  RG Laplacian (`cuntzFrame_kreinPair_adOp`), global linear and coupled nonlinear Krein
  Euler-Lagrange equations (`ym_cuntzFrame_krein_euler_lagrange`,
  `ym_cuntzFrame_krein_coupled_euler_lagrange`), global nullity
  (`ym_cuntzFrame_krein_stationary_implies_null`), and a non-flat coupled nonlinear stationary
  solution (`exists_cuntzFrame_coupled_krein_ym_solution`).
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

/-- For a `Φ`-odd Cuntz frame `(S₁ x, S₂ x)` with balanced branch weights
`ω (S₁ x * star (S₁ x)) = ω (S₂ x * star (S₂ x))` and KMS modular scaling
`ω (Sᵢ x * star (Sᵢ x)) • σ (star (Sᵢ x)) = star (Sᵢ x)`, the branch-weighted global frame Krein
pairing on left multiplications equals `-ω (star (F x) * Φ (G x))`. -/
theorem cuntzFrame_kreinPair_leftMulCLM (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (S₁ S₂ F G : B.Alg →L[ℂ] B.Alg) (x : B.Alg)
    (hsum : S₁ x * star (S₁ x) + S₂ x * star (S₂ x) = 1)
    (hΦs1 : Φ (S₁ x) = -S₁ x) (hΦs2 : Φ (S₂ x) = -S₂ x)
    (hωeq : ω (S₁ x * star (S₁ x)) = ω (S₂ x * star (S₂ x)))
    (hkms1 : IsKmsAnalytic ω σ (star (S₁ x))) (hkms2 : IsKmsAnalytic ω σ (star (S₂ x)))
    (hσ1 : ω (S₁ x * star (S₁ x)) • σ (star (S₁ x)) = star (S₁ x))
    (hσ2 : ω (S₂ x * star (S₂ x)) • σ (star (S₂ x)) = star (S₂ x)) :
    ω (S₁ x * star (S₁ x)) *
        (ω (star (leftMulCLM (F x) (S₁ x)) * Φ (leftMulCLM (G x) (S₁ x))) +
          ω (star (leftMulCLM (F x) (S₂ x)) * Φ (leftMulCLM (G x) (S₂ x)))) =
      -ω (star (F x) * Φ (G x)) := by
  have ht1 : ω (S₁ x * star (S₁ x)) *
        ω (star (leftMulCLM (F x) (S₁ x)) * Φ (leftMulCLM (G x) (S₁ x))) =
      -ω (star (F x) * Φ (G x) * (S₁ x * star (S₁ x))) := by
    change ω (S₁ x * star (S₁ x)) * ω (star (F x * S₁ x) * Φ (G x * S₁ x)) =
      -ω (star (F x) * Φ (G x) * (S₁ x * star (S₁ x)))
    rw [star_mul, map_mul Φ, hΦs1, mul_neg, mul_neg, map_neg, mul_assoc]
    have htw := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star (F x) * (Φ (G x) * S₁ x))) hkms1
    change ω (star (S₁ x) * (star (F x) * (Φ (G x) * S₁ x))) =
      ω ((star (F x) * (Φ (G x) * S₁ x)) * σ (star (S₁ x))) at htw
    rw [htw, mul_neg, ← smul_eq_mul, ← map_smul, ← mul_smul_comm, hσ1]
    have ha : star (F x) * (Φ (G x) * S₁ x) * star (S₁ x) =
        star (F x) * Φ (G x) * (S₁ x * star (S₁ x)) := by
      simp only [mul_assoc]
    rw [ha]
  have ht2 : ω (S₁ x * star (S₁ x)) *
        ω (star (leftMulCLM (F x) (S₂ x)) * Φ (leftMulCLM (G x) (S₂ x))) =
      -ω (star (F x) * Φ (G x) * (S₂ x * star (S₂ x))) := by
    rw [hωeq]
    change ω (S₂ x * star (S₂ x)) * ω (star (F x * S₂ x) * Φ (G x * S₂ x)) =
      -ω (star (F x) * Φ (G x) * (S₂ x * star (S₂ x)))
    rw [star_mul, map_mul Φ, hΦs2, mul_neg, mul_neg, map_neg, mul_assoc]
    have htw := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star (F x) * (Φ (G x) * S₂ x))) hkms2
    change ω (star (S₂ x) * (star (F x) * (Φ (G x) * S₂ x))) =
      ω ((star (F x) * (Φ (G x) * S₂ x)) * σ (star (S₂ x))) at htw
    rw [htw, mul_neg, ← smul_eq_mul, ← map_smul, ← mul_smul_comm, hσ2]
    have ha : star (F x) * (Φ (G x) * S₂ x) * star (S₂ x) =
        star (F x) * Φ (G x) * (S₂ x * star (S₂ x)) := by
      simp only [mul_assoc]
    rw [ha]
  rw [mul_add, ht1, ht2, ← neg_add, ← map_add, ← mul_add, hsum, mul_one]

/-- On inner derivations `adOp (F x)` and `adOp (G x)`, the branch-weighted global Cuntz-frame Krein
pairing couples the RG shift `α` and its transfer operator `S₁* · S₁ + S₂* · S₂`. -/
theorem cuntzFrame_kreinPair_adOp (ω : StrongDual ℂ B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg)
    (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg) (S₁ S₂ F G : B.Alg →L[ℂ] B.Alg) (x : B.Alg)
    (h1 : star (S₁ x) * S₁ x = 1) (h2 : star (S₂ x) * S₂ x = 1)
    (hsum : S₁ x * star (S₁ x) + S₂ x * star (S₂ x) = 1)
    (hα : α (G x) = S₁ x * G x * star (S₁ x) + S₂ x * G x * star (S₂ x))
    (hω1 : ω 1 = 1) (hωeq : ω (S₁ x * star (S₁ x)) = ω (S₂ x * star (S₂ x)))
    (hΦs1 : Φ (S₁ x) = -S₁ x) (hΦs2 : Φ (S₂ x) = -S₂ x)
    (hkms1 : IsKmsAnalytic ω σ (star (S₁ x))) (hkms2 : IsKmsAnalytic ω σ (star (S₂ x)))
    (hσ1 : ω (S₁ x * star (S₁ x)) • σ (star (S₁ x)) = star (S₁ x))
    (hσ2 : ω (S₂ x * star (S₂ x)) • σ (star (S₂ x)) = star (S₂ x)) :
    ω (S₁ x * star (S₁ x)) *
        (ω (star (adOp (F x) (S₁ x)) * Φ (adOp (G x) (S₁ x))) +
          ω (star (adOp (F x) (S₂ x)) * Φ (adOp (G x) (S₂ x)))) +
        ω (star (F x) * Φ (G x)) =
      ω (star (F x) * Φ (α (G x) +
        ω (S₁ x * star (S₁ x)) • (star (S₁ x) * G x * S₁ x + star (S₂ x) * G x * S₂ x) -
        G x)) := by
  let p : ℂ := ω (S₁ x * star (S₁ x))
  have hp2 : p + p = 1 := by
    have hadd : ω (S₁ x * star (S₁ x)) + ω (S₂ x * star (S₂ x)) = 1 := by
      rw [← map_add, hsum, hω1]
    rw [← hωeq] at hadd
    exact hadd
  have hterm : ∀ s : B.Alg, star s * s = 1 → Φ s = -s → IsKmsAnalytic ω σ (star s) →
      p • σ (star s) = star s →
      p * ω (star (adOp (F x) s) * Φ (adOp (G x) s)) =
        ω (star (F x) * (s * Φ (G x) * star s + p • (star s * Φ (G x) * s) -
          Φ (G x) * (s * star s) - p • Φ (G x))) := by
    intro s hs hΦs hkms hσs
    have hΦg : Φ (adOp (G x) s) = -Φ (G x) * s + s * Φ (G x) := by
      change Φ (G x * s - s * G x) = -Φ (G x) * s + s * Φ (G x)
      rw [map_sub, map_mul, map_mul, hΦs]
      noncomm_ring
    have hsf : star (adOp (F x) s) = star s * star (F x) - star (F x) * star s := by
      change star (F x * s - s * F x) = star s * star (F x) - star (F x) * star s
      rw [star_sub, star_mul, star_mul]
    rw [hsf, hΦg]
    have hexp : (star s * star (F x) - star (F x) * star s) * (-Φ (G x) * s + s * Φ (G x)) =
        -(star s * (star (F x) * (Φ (G x) * s))) + star s * (star (F x) * (s * Φ (G x))) +
          star (F x) * (star s * Φ (G x) * s) - star (F x) * Φ (G x) := by
      have hss : star (F x) * star s * (s * Φ (G x)) = star (F x) * Φ (G x) := by
        calc star (F x) * star s * (s * Φ (G x))
            = star (F x) * (star s * s) * Φ (G x) := by simp only [mul_assoc]
          _ = star (F x) * Φ (G x) := by rw [hs, mul_one]
      calc (star s * star (F x) - star (F x) * star s) * (-Φ (G x) * s + s * Φ (G x))
          = -(star s * star (F x) * (Φ (G x) * s)) + star s * star (F x) * (s * Φ (G x)) +
              star (F x) * star s * (Φ (G x) * s) - star (F x) * star s * (s * Φ (G x)) := by
              noncomm_ring
        _ = -(star s * (star (F x) * (Φ (G x) * s))) + star s * (star (F x) * (s * Φ (G x))) +
              star (F x) * (star s * Φ (G x) * s) - star (F x) * Φ (G x) := by
            rw [hss]; simp only [mul_assoc]
    rw [hexp, map_sub, map_add, map_add, map_neg]
    have htw1 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star (F x) * (Φ (G x) * s))) hkms
    change ω (star s * (star (F x) * (Φ (G x) * s))) =
      ω ((star (F x) * (Φ (G x) * s)) * σ (star s)) at htw1
    have htw2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star (F x) * (s * Φ (G x)))) hkms
    change ω (star s * (star (F x) * (s * Φ (G x)))) =
      ω ((star (F x) * (s * Φ (G x))) * σ (star s)) at htw2
    have hsmul (z : B.Alg) : p * ω z = ω (p • z) := by rw [map_smul, smul_eq_mul]
    have hscale (z : B.Alg) : p * ω (z * σ (star s)) = ω (z * star s) := by
      rw [hsmul, ← mul_smul_comm, hσs]
    rw [htw1, htw2, mul_sub, mul_add, mul_add, mul_neg, hscale, hscale, hsmul, hsmul,
      ← map_neg, ← map_add, ← map_add, ← map_sub]
    congr 1
    simp only [mul_sub, mul_add, mul_smul_comm, mul_assoc]
    abel
  have hσ2' : p • σ (star (S₂ x)) = star (S₂ x) := by dsimp only [p]; rw [hωeq]; exact hσ2
  change p * (ω (star (adOp (F x) (S₁ x)) * Φ (adOp (G x) (S₁ x))) +
      ω (star (adOp (F x) (S₂ x)) * Φ (adOp (G x) (S₂ x)))) + ω (star (F x) * Φ (G x)) = _
  rw [mul_add, hterm (S₁ x) h1 hΦs1 hkms1 hσ1, hterm (S₂ x) h2 hΦs2 hkms2 hσ2', ← map_add,
    ← map_add, ← mul_add, ← mul_add]
  congr 2
  have hΦrhs : Φ (α (G x) + p • (star (S₁ x) * G x * S₁ x + star (S₂ x) * G x * S₂ x) - G x) =
      (S₁ x * Φ (G x) * star (S₁ x) + S₂ x * Φ (G x) * star (S₂ x)) +
        p • (star (S₁ x) * Φ (G x) * S₁ x + star (S₂ x) * Φ (G x) * S₂ x) - Φ (G x) := by
    rw [hα]
    simp only [map_sub, map_add, map_smul, map_mul, map_star, hΦs1, hΦs2, star_neg, neg_mul,
      mul_neg, neg_neg]
  rw [hΦrhs]
  have hsum_term : Φ (G x) * (S₁ x * star (S₁ x)) + Φ (G x) * (S₂ x * star (S₂ x)) = Φ (G x) := by
    rw [← mul_add, hsum, mul_one]
  have hp_term : p • Φ (G x) + p • Φ (G x) = Φ (G x) := by
    rw [← add_smul, hp2, one_smul]
  calc (S₁ x * Φ (G x) * star (S₁ x) + p • (star (S₁ x) * Φ (G x) * S₁ x) -
          Φ (G x) * (S₁ x * star (S₁ x)) - p • Φ (G x)) +
        (S₂ x * Φ (G x) * star (S₂ x) + p • (star (S₂ x) * Φ (G x) * S₂ x) -
          Φ (G x) * (S₂ x * star (S₂ x)) - p • Φ (G x)) + Φ (G x)
      = (S₁ x * Φ (G x) * star (S₁ x) + S₂ x * Φ (G x) * star (S₂ x)) +
          p • (star (S₁ x) * Φ (G x) * S₁ x + star (S₂ x) * Φ (G x) * S₂ x) -
          (Φ (G x) * (S₁ x * star (S₁ x)) + Φ (G x) * (S₂ x * star (S₂ x))) -
          (p • Φ (G x) + p • Φ (G x)) + Φ (G x) := by rw [smul_add]; abel
    _ = (S₁ x * Φ (G x) * star (S₁ x) + S₂ x * Φ (G x) * star (S₂ x)) +
          p • (star (S₁ x) * Φ (G x) * S₁ x + star (S₂ x) * Φ (G x) * S₂ x) - Φ (G x) := by
        rw [hsum_term, hp_term]; abel

/-- Varying `E = leftMulCLM (A x)` by `leftMulCLM (H x)` over all `H : B.Alg →L[ℂ] B.Alg` in the
global Cuntz-frame Krein action vanishes if and only if
`kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)) = 0`. -/
theorem ym_cuntzFrame_krein_euler_lagrange (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (S₁ S₂ U A : B.Alg →L[ℂ] B.Alg) (x : B.Alg)
    (h1 : star (S₁ x) * S₁ x = 1) (hsum : S₁ x * star (S₁ x) + S₂ x * star (S₂ x) = 1)
    (hΦinv : Φ.symm = Φ) (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hΦs1 : Φ (S₁ x) = -S₁ x) (hΦs2 : Φ (S₂ x) = -S₂ x)
    (hωeq : ω (S₁ x * star (S₁ x)) = ω (S₂ x * star (S₂ x)))
    (hωp_pos : (0 : ℂ) < ω (S₁ x * star (S₁ x)))
    (hkms1 : IsKmsAnalytic ω σ (star (S₁ x))) (hkms2 : IsKmsAnalytic ω σ (star (S₂ x)))
    (hσ1 : ω (S₁ x * star (S₁ x)) • σ (star (S₁ x)) = star (S₁ x))
    (hσ2 : ω (S₂ x * star (S₂ x)) • σ (star (S₂ x)) = star (S₂ x))
    (hkms_u : IsKmsAnalytic ω σ (star (U x))) (hΦσ_u : Φ (σ (star (U x))) = σ (star (Φ (U x))))
    (hω : ∀ T : B.Alg →L[ℂ] B.Alg,
      ω (star (T x)) = star (ω (T x)) ∧ ((0 : B.Alg) ≤ T x → ω (T x) = 0 → T x = 0)) :
    (∀ H : B.Alg →L[ℂ] B.Alg,
      (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₁ x))) +
          ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₂ x)))) +
      (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₁ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
          ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₂ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)))) = 0) ↔
      kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)) = 0 := by
  let p : ℂ := ω (S₁ x * star (S₁ x))
  have hp_ne : p ≠ 0 := ne_of_gt hωp_pos
  have hp_real : star p = p := by
    have him : p.im = 0 := (Complex.lt_def.mp hωp_pos).2.symm
    exact Complex.ext rfl (by simp [him])
  have hω_eval : ∀ z : B.Alg,
      ω (star z) = star (ω z) ∧ ((0 : B.Alg) ≤ z → ω z = 0 → z = 0) := by
    intro z
    let T : B.Alg →L[ℂ] B.Alg := (leftMulCLM z).comp ((leftMulCLM (star (S₁ x))).comp S₁)
    have hTx : T x = z := by
      change z * (star (S₁ x) * S₁ x) = z
      rw [h1, mul_one]
    simpa [hTx] using hω T
  have hadj := isKreinAdjoint_adOp_kms ω Φ σ (U x) hΦinv hkms_u hΦσ_u
  have hvar : ∀ H : B.Alg →L[ℂ] B.Alg,
      p * (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₁ x)) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
        ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₂ x)) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)))) =
      -ω (star (H x) * Φ (kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)))) := by
    intro H
    rw [fieldStrength_adOp_leftMulCLM U H x, fieldStrength_adOp_leftMulCLM U A x]
    let FH : B.Alg →L[ℂ] B.Alg := (adOp (U x)).comp H
    let FA : B.Alg →L[ℂ] B.Alg := (adOp (U x)).comp A
    have hcol := cuntzFrame_kreinPair_leftMulCLM ω Φ σ S₁ S₂ FH FA x hsum hΦs1 hΦs2 hωeq hkms1
      hkms2 hσ1 hσ2
    have h2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (adOp (U x) (A x))) (hadj (H x))
    change ω (star (adOp (U x) (H x)) * Φ (adOp (U x) (A x))) =
      ω (star (H x) * Φ (kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)))) at h2
    exact hcol.trans (congrArg (-·) h2)
  have hherm : ∀ H : B.Alg →L[ℂ] B.Alg,
      (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₁ x))) +
          ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₂ x)))) =
      star (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₁ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
          ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₂ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)))) := by
    intro H
    rw [kreinPair_hermitian ω Φ hΦinv hωΦ (fieldStrength (adOp (U x)) (leftMulCLM (A x)))
        (fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₁ x) (hω_eval _).1,
      kreinPair_hermitian ω Φ hΦinv hωΦ (fieldStrength (adOp (U x)) (leftMulCLM (A x)))
        (fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₂ x) (hω_eval _).1, star_add]
  constructor
  · intro hstat
    let J : B.Alg := kmsAdOp σ (Φ (U x)) (adOp (U x) (A x))
    let H : B.Alg →L[ℂ] B.Alg := (leftMulCLM (Φ J)).comp ((leftMulCLM (star (S₁ x))).comp S₁)
    have hHx : H x = Φ J := by
      change Φ J * (star (S₁ x) * S₁ x) = Φ J
      rw [h1, mul_one]
    have h0 := congrArg (p * ·) (hstat H)
    rw [mul_zero, hherm H, mul_add, ← hp_real, ← star_mul, mul_comm _ p, hp_real, hvar H, hHx] at h0
    have hΦJ : ω (star (Φ J) * Φ J) = ω (star J * J) := by
      have hJ' : star (Φ J) * Φ J = Φ (star J * J) := by rw [map_mul, map_star]
      rw [hJ']
      exact congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star J * J)) hωΦ
    rw [hΦJ] at h0
    have hreal : star (ω (star J * J)) = ω (star J * J) := by
      rw [← (hω_eval (star J * J)).1, star_mul, star_star]
    rw [star_neg, hreal] at h0
    have hωJJ : ω (star J * J) = 0 := by
      have h2 : -(2 : ℂ) * ω (star J * J) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact star_mul_self_eq_zero.mp ((hω_eval (star J * J)).2 (star_mul_self_nonneg J) hωJJ)
  · intro hJ H
    have hv0 : ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₁ x)) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
        ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₂ x)) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x))) = 0 := by
      have hmul := hvar H
      rw [hJ, map_zero, mul_zero, map_zero, neg_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hp_ne
    rw [hherm H, hv0, star_zero, add_zero]

/-- Simultaneous variation of both `D = adOp (U x)` (by `adOp (K x)`) and `E = leftMulCLM (A x)`
(by `leftMulCLM (H x)`) vanishes for all `K, H : B.Alg →L[ℂ] B.Alg` if and only if both coupled
field equations `kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)) = 0` and
`kmsAdOp σ (Φ (A x)) (adOp (U x) (A x)) = 0` hold. -/
theorem ym_cuntzFrame_krein_coupled_euler_lagrange (ω : StrongDual ℂ B.Alg)
    (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    (S₁ S₂ U A : B.Alg →L[ℂ] B.Alg) (x : B.Alg)
    (h1 : star (S₁ x) * S₁ x = 1) (hsum : S₁ x * star (S₁ x) + S₂ x * star (S₂ x) = 1)
    (hΦinv : Φ.symm = Φ) (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hΦs1 : Φ (S₁ x) = -S₁ x) (hΦs2 : Φ (S₂ x) = -S₂ x)
    (hωeq : ω (S₁ x * star (S₁ x)) = ω (S₂ x * star (S₂ x)))
    (hωp_pos : (0 : ℂ) < ω (S₁ x * star (S₁ x)))
    (hkms1 : IsKmsAnalytic ω σ (star (S₁ x))) (hkms2 : IsKmsAnalytic ω σ (star (S₂ x)))
    (hσ1 : ω (S₁ x * star (S₁ x)) • σ (star (S₁ x)) = star (S₁ x))
    (hσ2 : ω (S₂ x * star (S₂ x)) • σ (star (S₂ x)) = star (S₂ x))
    (hkms_u : IsKmsAnalytic ω σ (star (U x))) (hΦσ_u : Φ (σ (star (U x))) = σ (star (Φ (U x))))
    (hkms_a : IsKmsAnalytic ω σ (star (A x))) (hΦσ_a : Φ (σ (star (A x))) = σ (star (Φ (A x))))
    (hω : ∀ T : B.Alg →L[ℂ] B.Alg,
      ω (star (T x)) = star (ω (T x)) ∧ ((0 : B.Alg) ≤ T x → ω (T x) = 0 → T x = 0)) :
    (∀ K H : B.Alg →L[ℂ] B.Alg,
      (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x)) *
            Φ ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
              fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₁ x))) +
          ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)) *
            Φ ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
              fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₂ x)))) +
      (ω (star ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
              fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₁ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
          ω (star ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
              fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₂ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)))) = 0) ↔
      kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)) = 0 ∧
        kmsAdOp σ (Φ (A x)) (adOp (U x) (A x)) = 0 := by
  let p : ℂ := ω (S₁ x * star (S₁ x))
  have hp_ne : p ≠ 0 := ne_of_gt hωp_pos
  have hp_real : star p = p := by
    have him : p.im = 0 := (Complex.lt_def.mp hωp_pos).2.symm
    exact Complex.ext rfl (by simp [him])
  have hω_eval : ∀ z : B.Alg,
      ω (star z) = star (ω z) ∧ ((0 : B.Alg) ≤ z → ω z = 0 → z = 0) := by
    intro z
    let T : B.Alg →L[ℂ] B.Alg := (leftMulCLM z).comp ((leftMulCLM (star (S₁ x))).comp S₁)
    have hTx : T x = z := by
      change z * (star (S₁ x) * S₁ x) = z
      rw [h1, mul_one]
    simpa [hTx] using hω T
  have hadj_u := isKreinAdjoint_adOp_kms ω Φ σ (U x) hΦinv hkms_u hΦσ_u
  have hadj_a := isKreinAdjoint_adOp_kms ω Φ σ (A x) hΦinv hkms_a hΦσ_a
  have hvar_kh : ∀ K H : B.Alg →L[ℂ] B.Alg,
      p * (ω (star ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
            fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₁ x)) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
        ω (star ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
            fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₂ x)) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)))) =
      ω (star (K x) * Φ (kmsAdOp σ (Φ (A x)) (adOp (U x) (A x)))) -
        ω (star (H x) * Φ (kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)))) := by
    intro K H
    let FKH : B.Alg →L[ℂ] B.Alg := (adOp (U x)).comp H - (adOp (A x)).comp K
    let FA : B.Alg →L[ℂ] B.Alg := (adOp (U x)).comp A
    have hsum_op : fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
        fieldStrength (adOp (U x)) (leftMulCLM (H x)) = leftMulCLM (FKH x) := by
      rw [fieldStrength_adOp_leftMulCLM K A x, fieldStrength_adOp_leftMulCLM U H x]
      ext y
      change (K x * A x - A x * K x) * y + (U x * H x - H x * U x) * y =
        ((U x * H x - H x * U x) - (A x * K x - K x * A x)) * y
      noncomm_ring
    rw [hsum_op, fieldStrength_adOp_leftMulCLM U A x]
    have hcol : p * (ω (star (leftMulCLM (FKH x) (S₁ x)) *
          Φ (leftMulCLM (adOp (U x) (A x)) (S₁ x))) +
        ω (star (leftMulCLM (FKH x) (S₂ x)) * Φ (leftMulCLM (adOp (U x) (A x)) (S₂ x)))) =
        -ω (star (adOp (U x) (H x) - adOp (A x) (K x)) * Φ (adOp (U x) (A x))) :=
      cuntzFrame_kreinPair_leftMulCLM ω Φ σ S₁ S₂ FKH FA x hsum hΦs1 hΦs2 hωeq hkms1 hkms2 hσ1
        hσ2
    rw [hcol, star_sub, sub_mul, map_sub]
    have hu := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (adOp (U x) (A x))) (hadj_u (H x))
    change ω (star (adOp (U x) (H x)) * Φ (adOp (U x) (A x))) =
      ω (star (H x) * Φ (kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)))) at hu
    have ha := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (adOp (U x) (A x))) (hadj_a (K x))
    change ω (star (adOp (A x) (K x)) * Φ (adOp (U x) (A x))) =
      ω (star (K x) * Φ (kmsAdOp σ (Φ (A x)) (adOp (U x) (A x)))) at ha
    rw [hu, ha]
    ring
  have hherm : ∀ K H : B.Alg →L[ℂ] B.Alg,
      (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x)) *
            Φ ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
              fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₁ x))) +
          ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)) *
            Φ ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
              fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₂ x)))) =
      star (ω (star ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
              fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₁ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
          ω (star ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
              fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₂ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)))) := by
    intro K H
    rw [kreinPair_hermitian ω Φ hΦinv hωΦ (fieldStrength (adOp (U x)) (leftMulCLM (A x)))
        (fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
          fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₁ x) (hω_eval _).1,
      kreinPair_hermitian ω Φ hΦinv hωΦ (fieldStrength (adOp (U x)) (leftMulCLM (A x)))
        (fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
          fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₂ x) (hω_eval _).1, star_add]
  constructor
  · intro hstat
    constructor
    · refine (ym_cuntzFrame_krein_euler_lagrange ω Φ σ S₁ S₂ U A x h1 hsum hΦinv hωΦ hΦs1 hΦs2
        hωeq hωp_pos hkms1 hkms2 hσ1 hσ2 hkms_u hΦσ_u hω).mp fun H ↦ ?_
      have h0 := hstat 0 H
      have hzero : fieldStrength (adOp (0 : B.Alg)) (leftMulCLM (A x)) = 0 := by
        ext y; change (0 * (A x * y) - (A x * y) * 0) - A x * (0 * y - y * 0) = 0; simp
      simpa [hzero] using h0
    · let J : B.Alg := kmsAdOp σ (Φ (A x)) (adOp (U x) (A x))
      let K : B.Alg →L[ℂ] B.Alg := (leftMulCLM (Φ J)).comp ((leftMulCLM (star (S₁ x))).comp S₁)
      have hKx : K x = Φ J := by
        change Φ J * (star (S₁ x) * S₁ x) = Φ J
        rw [h1, mul_one]
      have h0 := congrArg (p * ·) (hstat K 0)
      rw [mul_zero, hherm K 0, mul_add, ← hp_real, ← star_mul, mul_comm _ p, hp_real,
        hvar_kh K 0, hKx] at h0
      change star (ω (star (Φ J) * Φ J) - ω (star (0 : B.Alg) * _)) +
        (ω (star (Φ J) * Φ J) - ω (star (0 : B.Alg) * _)) = 0 at h0
      rw [star_zero, zero_mul, map_zero, sub_zero] at h0
      have hΦJ : ω (star (Φ J) * Φ J) = ω (star J * J) := by
        have hJ' : star (Φ J) * Φ J = Φ (star J * J) := by rw [map_mul, map_star]
        rw [hJ']
        exact congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star J * J)) hωΦ
      rw [hΦJ] at h0
      have hreal : star (ω (star J * J)) = ω (star J * J) := by
        rw [← (hω_eval (star J * J)).1, star_mul, star_star]
      rw [hreal] at h0
      have hωJJ : ω (star J * J) = 0 := by
        have h2 : (2 : ℂ) * ω (star J * J) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      exact star_mul_self_eq_zero.mp ((hω_eval (star J * J)).2 (star_mul_self_nonneg J) hωJJ)
  · rintro ⟨hJu, hJa⟩ K H
    have hv0 : ω (star ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
            fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₁ x)) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
        ω (star ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
            fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₂ x)) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x))) = 0 := by
      have hmul := hvar_kh K H
      simp only [hJu, hJa, map_zero, mul_zero, sub_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hp_ne
    rw [hherm K H, hv0, star_zero, add_zero]

/-- Any solution of the global Cuntz-frame Krein Euler-Lagrange equation is globally null. -/
theorem ym_cuntzFrame_krein_stationary_implies_null (ω : StrongDual ℂ B.Alg)
    (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    (S₁ S₂ U A : B.Alg →L[ℂ] B.Alg) (x : B.Alg)
    (hsum : S₁ x * star (S₁ x) + S₂ x * star (S₂ x) = 1) (hΦinv : Φ.symm = Φ)
    (hΦs1 : Φ (S₁ x) = -S₁ x) (hΦs2 : Φ (S₂ x) = -S₂ x)
    (hωeq : ω (S₁ x * star (S₁ x)) = ω (S₂ x * star (S₂ x)))
    (hωp_ne : ω (S₁ x * star (S₁ x)) ≠ 0)
    (hkms1 : IsKmsAnalytic ω σ (star (S₁ x))) (hkms2 : IsKmsAnalytic ω σ (star (S₂ x)))
    (hσ1 : ω (S₁ x * star (S₁ x)) • σ (star (S₁ x)) = star (S₁ x))
    (hσ2 : ω (S₂ x * star (S₂ x)) • σ (star (S₂ x)) = star (S₂ x))
    (hkms_u : IsKmsAnalytic ω σ (star (U x))) (hΦσ_u : Φ (σ (star (U x))) = σ (star (Φ (U x))))
    (hstat : kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)) = 0) :
    ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x)) *
        Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
      ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)) *
        Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x))) = 0 := by
  have hadj := isKreinAdjoint_adOp_kms ω Φ σ (U x) hΦinv hkms_u hΦσ_u
  rw [fieldStrength_adOp_leftMulCLM U A x]
  let FA : B.Alg →L[ℂ] B.Alg := (adOp (U x)).comp A
  have hcol := cuntzFrame_kreinPair_leftMulCLM ω Φ σ S₁ S₂ FA FA x hsum hΦs1 hΦs2 hωeq hkms1
    hkms2 hσ1 hσ2
  have h2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (adOp (U x) (A x))) (hadj (A x))
  change ω (star (adOp (U x) (A x)) * Φ (adOp (U x) (A x))) =
    ω (star (A x) * Φ (kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)))) at h2
  have hmul : ω (S₁ x * star (S₁ x)) *
      (ω (star (leftMulCLM (adOp (U x) (A x)) (S₁ x)) *
          Φ (leftMulCLM (adOp (U x) (A x)) (S₁ x))) +
        ω (star (leftMulCLM (adOp (U x) (A x)) (S₂ x)) *
          Φ (leftMulCLM (adOp (U x) (A x)) (S₂ x)))) = 0 := by
    refine hcol.trans ?_
    change -ω (star (adOp (U x) (A x)) * Φ (adOp (U x) (A x))) = 0
    rw [h2, hstat, map_zero, mul_zero, map_zero, neg_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hωp_ne

/-- Global Euclidean stationarity (`kmsAdOp σ (U x) (adOp (U x) (A x)) = 0`) forces flatness
(`fieldStrength (adOp (U x)) (leftMulCLM (A x)) = 0`). -/
theorem ym_cuntzFrame_eucl_stationary_iff_flat (ω : StrongDual ℂ B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (S₁ U A : B.Alg →L[ℂ] B.Alg) (x : B.Alg)
    (h1 : star (S₁ x) * S₁ x = 1)
    (hkms_u : IsKmsAnalytic ω σ (star (U x)))
    (hfaith : ∀ T : B.Alg →L[ℂ] B.Alg, (0 : B.Alg) ≤ T x → ω (T x) = 0 → T x = 0) :
    kmsAdOp σ (U x) (adOp (U x) (A x)) = 0 ↔
      fieldStrength (adOp (U x)) (leftMulCLM (A x)) = 0 := by
  have hadj := isStateAdjoint_adOp_kms ω σ (U x) hkms_u
  constructor
  · intro hstat
    have h2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (adOp (U x) (A x))) (hadj (A x))
    change ω (star (adOp (U x) (A x)) * adOp (U x) (A x)) =
      ω (star (A x) * kmsAdOp σ (U x) (adOp (U x) (A x))) at h2
    rw [hstat, mul_zero, map_zero] at h2
    let T : B.Alg →L[ℂ] B.Alg :=
      (leftMulCLM (star (adOp (U x) (A x)) * adOp (U x) (A x))).comp
        ((leftMulCLM (star (S₁ x))).comp S₁)
    have hTx : T x = star (adOp (U x) (A x)) * adOp (U x) (A x) := by
      change (star (adOp (U x) (A x)) * adOp (U x) (A x)) * (star (S₁ x) * S₁ x) = _
      rw [h1, mul_one]
    have h0sq : star (adOp (U x) (A x)) * adOp (U x) (A x) = 0 := by
      have hres := hfaith T (by rw [hTx]; exact star_mul_self_nonneg _) (by rwa [hTx])
      rwa [hTx] at hres
    have h0 : adOp (U x) (A x) = 0 := star_mul_self_eq_zero.mp h0sq
    rw [fieldStrength_adOp_leftMulCLM U A x, h0]
    ext y; change 0 * y = 0; simp
  · intro hflat
    have h0 : adOp (U x) (A x) = 0 := by
      have h1' := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) hflat
      rw [fieldStrength_adOp_leftMulCLM U A x] at h1'
      change adOp (U x) (A x) * 1 = 0 at h1'
      simpa using h1'
    rw [h0, map_zero]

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
`σ (star u) ≠ star u`), an algebraic configuration `E`, an algebraic inner derivation `η`, and an
operator `T` such that `kmsAdOp σ u` is the `ω`-adjoint of `adOp u` (via `isStateAdjoint_adOp_kms`),
the curvature `fieldStrength (adOp u) E (T u)` is nonzero and annihilated by the untwisted adjoint
`adOp (star u)` while `kmsAdOp σ u` is nonzero on it, and `ymDensity_variation_kms` holds on `η` at
`u` with modular twist `σ`. -/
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
    ⟨ω, α, σ, u, E, η, T, hns, hω1, hωinv, hσ1, hu1, hu_ne1, hσsu_ne, hkms_su, _, hFTu,
      hFη_ne, hσFη_ne, hkms_Fη, _⟩
  have hadj : IsStateAdjoint ω (adOp u) (kmsAdOp σ u) :=
    isStateAdjoint_adOp_kms ω σ u hkms_su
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
  exact ⟨ω, α, σ, u, E, η, T, hns, hω1, hωinv, hσ1, hu1, hu_ne1, hσsu_ne, hadj, hFTu_ne,
    huntwisted_zero, htwisted_ne, hFη_ne', hσFη_ne',
    ymDensity_variation_kms ω σ (adOp u) E η u hkms_Fη'⟩

/-- Every `BoundedSystem` admits a global coupled nonlinear Krein Yang-Mills solution on a Cuntz
frame `(S₁ x, S₂ x)` witnessing simultaneous variation of both `D = adOp (U x)` and
`E = leftMulCLM (A x)` in the global Cuntz-frame Krein action vanishes for all
`(K, H : B.Alg →L[ℂ] B.Alg)`, both coupled equations `kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)) = 0`
and `kmsAdOp σ (Φ (A x)) (adOp (U x) (A x)) = 0` hold with
`fieldStrength (adOp (U x)) (leftMulCLM (A x)) ≠ 0`, both Euclidean adjoints fail, the global frame
action is null yet indefinite, a non-stationary perturbation `A'` violates the global variation, and
the curvature exhibits RG running (`rgBeta α F ≠ 0`) and positive grading inverse metric
(`ω (invMetricOp L (adOp (U x) (A x))) ≠ 0`). -/
theorem exists_cuntzFrame_coupled_krein_ym_solution :
    ∃ (ω : StrongDual ℂ B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
      (σ : B.Alg →ₗ[ℂ] B.Alg) (x : B.Alg)
      (S₁ S₂ U A A' Bneg Bpos L : B.Alg →L[ℂ] B.Alg),
      star (S₁ x) * S₁ x = 1 ∧
      star (S₂ x) * S₂ x = 1 ∧
      S₁ x * star (S₁ x) + S₂ x * star (S₂ x) = 1 ∧
      ¬ Function.Surjective α ∧
      ω 1 = 1 ∧
      ω.comp (starAlgHomCLM α) = ω ∧
      Φ.symm = Φ ∧
      ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω ∧
      Φ (S₁ x) = -S₁ x ∧
      Φ (S₂ x) = -S₂ x ∧
      σ 1 = 1 ∧
      L 1 = 0 ∧
      ω (star (leftMulCLM (Bneg x) (S₁ x)) * Φ (leftMulCLM (Bneg x) (S₁ x))) +
        ω (star (leftMulCLM (Bneg x) (S₂ x)) * Φ (leftMulCLM (Bneg x) (S₂ x))) < 0 ∧
      (0 : ℂ) < ω (star (leftMulCLM (Bpos x) (S₁ x)) * Φ (leftMulCLM (Bpos x) (S₁ x))) +
        ω (star (leftMulCLM (Bpos x) (S₂ x)) * Φ (leftMulCLM (Bpos x) (S₂ x))) ∧
      fieldStrength (adOp (U x)) (leftMulCLM (A x)) ≠ 0 ∧
      kmsAdOp σ (Φ (U x)) (adOp (U x) (A x)) = 0 ∧
      kmsAdOp σ (Φ (A x)) (adOp (U x) (A x)) = 0 ∧
      (∀ K H : B.Alg →L[ℂ] B.Alg,
        (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x)) *
              Φ ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
                fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₁ x))) +
            ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)) *
              Φ ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
                fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₂ x)))) +
        (ω (star ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
                fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₁ x)) *
              Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
            ω (star ((fieldStrength (adOp (K x)) (leftMulCLM (A x)) +
                fieldStrength (adOp (U x)) (leftMulCLM (H x))) (S₂ x)) *
              Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)))) = 0) ∧
      ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x)) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₁ x))) +
        ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x)) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) (S₂ x))) = 0 ∧
      kmsAdOp σ (U x) (adOp (U x) (A x)) ≠ 0 ∧
      kmsAdOp σ (A x) (adOp (U x) (A x)) ≠ 0 ∧
      kmsAdOp σ (Φ (U x)) (adOp (U x) (A' x)) ≠ 0 ∧
      (¬ ∀ H : B.Alg →L[ℂ] B.Alg,
        (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A' x)) (S₁ x)) *
              Φ (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₁ x))) +
            ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A' x)) (S₂ x)) *
              Φ (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₂ x)))) +
        (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₁ x)) *
              Φ (fieldStrength (adOp (U x)) (leftMulCLM (A' x)) (S₁ x))) +
            ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₂ x)) *
              Φ (fieldStrength (adOp (U x)) (leftMulCLM (A' x)) (S₂ x)))) = 0) ∧
      rgBeta α (fieldStrength (adOp (U x)) (leftMulCLM (A x))) ≠ 0 ∧
      (0 : B.Alg) ≤ invMetricOp L (adOp (U x) (A x)) ∧
      invMetricOp L (adOp (U x) (A x)) ≠ 0 ∧
      (0 : ℂ) ≤ ω (invMetricOp L (adOp (U x) (A x))) ∧
      ω (invMetricOp L (adOp (U x) (A x))) ≠ 0 := by
  rcases B.exists_cuntzFrame_coupled_krein_data with
    ⟨ω, α, Φ, σ, x, S₁, S₂, U, A, A', Bneg, Bpos, _, h1, h2, hsum, hns, hω1, hωα,
      hΦsymm, hωΦ, hΦs1, hΦs2, hσ1, hωeq, hωp_pos, hkms1, hkms2, hσs1, hσs2, hkms_u, hΦσ_u,
      hkms_a, hΦσ_a, hBneg_even, hBneg_iso, hBpos_odd, hBpos_iso, _, _, _, hF_ne, hkrein_u,
      hkrein_a, hkrein_a', hαF_ne, hω_all⟩
  let L : B.Alg →L[ℂ] B.Alg := starAlgHomCLM Φ.toStarAlgHom - 1
  have hL1 : L 1 = 0 := by change Φ 1 - 1 = 0; rw [map_one, sub_self]
  have hωp_ne : ω (S₁ x * star (S₁ x)) ≠ 0 := ne_of_gt hωp_pos
  have hωp_half : ω (S₁ x * star (S₁ x)) = (2 : ℂ)⁻¹ := by
    have hadd : ω (S₁ x * star (S₁ x)) + ω (S₂ x * star (S₂ x)) = 1 := by
      rw [← map_add, hsum, hω1]
    rw [← hωeq] at hadd
    have h2' : (2 : ℂ) * ω (S₁ x * star (S₁ x)) = 1 := by linear_combination hadd
    have hinv := congrArg ((2 : ℂ)⁻¹ * ·) h2'
    simpa [← mul_assoc] using hinv
  have hω_el : ∀ K : B.Alg →L[ℂ] B.Alg,
      ω (star (K x)) = star (ω (K x)) ∧ ((0 : B.Alg) ≤ K x → ω (K x) = 0 → K x = 0) :=
    fun K ↦ ⟨(hω_all K).1, fun hK ↦ ((hω_all K).2 hK).2⟩
  have hF_op_ne : fieldStrength (adOp (U x)) (leftMulCLM (A x)) ≠ 0 := by
    intro h0
    have h1' := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) h0
    rw [fieldStrength_adOp_leftMulCLM U A x] at h1'
    change (U x * A x - A x * U x) * 1 = 0 at h1'
    rw [mul_one] at h1'
    exact hF_ne h1'
  have hneg_dir :
      ω (star (leftMulCLM (Bneg x) (S₁ x)) * Φ (leftMulCLM (Bneg x) (S₁ x))) +
        ω (star (leftMulCLM (Bneg x) (S₂ x)) * Φ (leftMulCLM (Bneg x) (S₂ x))) < 0 := by
    have hcol := cuntzFrame_kreinPair_leftMulCLM ω Φ σ S₁ S₂ Bneg Bneg x hsum hΦs1 hΦs2 hωeq
      hkms1 hkms2 hσs1 hσs2
    rw [hBneg_even, hBneg_iso, hω1, hωp_half] at hcol
    have hval : ω (star (leftMulCLM (Bneg x) (S₁ x)) * Φ (leftMulCLM (Bneg x) (S₁ x))) +
        ω (star (leftMulCLM (Bneg x) (S₂ x)) * Φ (leftMulCLM (Bneg x) (S₂ x))) = -(2 : ℂ) := by
      have h2' := congrArg ((2 : ℂ) * ·) hcol
      simpa [← mul_assoc] using h2'
    rw [hval]
    exact Complex.lt_def.mpr ⟨by norm_num, by simp⟩
  have hpos_dir :
      (0 : ℂ) < ω (star (leftMulCLM (Bpos x) (S₁ x)) * Φ (leftMulCLM (Bpos x) (S₁ x))) +
        ω (star (leftMulCLM (Bpos x) (S₂ x)) * Φ (leftMulCLM (Bpos x) (S₂ x))) := by
    have hcol := cuntzFrame_kreinPair_leftMulCLM ω Φ σ S₁ S₂ Bpos Bpos x hsum hΦs1 hΦs2 hωeq
      hkms1 hkms2 hσs1 hσs2
    rw [hBpos_odd, mul_neg, hBpos_iso, map_neg, hω1, neg_neg, hωp_half] at hcol
    have hval : ω (star (leftMulCLM (Bpos x) (S₁ x)) * Φ (leftMulCLM (Bpos x) (S₁ x))) +
        ω (star (leftMulCLM (Bpos x) (S₂ x)) * Φ (leftMulCLM (Bpos x) (S₂ x))) = (2 : ℂ) := by
      have h2' := congrArg ((2 : ℂ) * ·) hcol
      simpa [← mul_assoc] using h2'
    rw [hval]
    exact Complex.lt_def.mpr ⟨by norm_num, by simp⟩
  have hstat_coupled := (ym_cuntzFrame_krein_coupled_euler_lagrange ω Φ σ S₁ S₂ U A x h1 hsum
    hΦsymm hωΦ hΦs1 hΦs2 hωeq hωp_pos hkms1 hkms2 hσs1 hσs2 hkms_u hΦσ_u hkms_a hΦσ_a
    hω_el).mpr ⟨hkrein_u, hkrein_a⟩
  have hnull := ym_cuntzFrame_krein_stationary_implies_null ω Φ σ S₁ S₂ U A x hsum hΦsymm
    hΦs1 hΦs2 hωeq hωp_ne hkms1 hkms2 hσs1 hσs2 hkms_u hΦσ_u hkrein_u
  have heucl_u : kmsAdOp σ (U x) (adOp (U x) (A x)) ≠ 0 := fun h0 ↦
    hF_op_ne ((ym_cuntzFrame_eucl_stationary_iff_flat ω σ S₁ U A x h1 hkms_u
      (fun K hK ↦ ((hω_all K).2 hK).2)).mp h0)
  have heucl_a : kmsAdOp σ (A x) (adOp (U x) (A x)) ≠ 0 := by
    intro h0
    have hneg : adOp (A x) (U x) = -adOp (U x) (A x) := by
      change A x * U x - U x * A x = -(U x * A x - A x * U x); abel
    have h0' : kmsAdOp σ (A x) (adOp (A x) (U x)) = 0 := by rw [hneg, map_neg, h0, neg_zero]
    have hflat := (ym_cuntzFrame_eucl_stationary_iff_flat ω σ S₁ A U x h1 hkms_a
      (fun K hK ↦ ((hω_all K).2 hK).2)).mp h0'
    have h1' := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) hflat
    rw [fieldStrength_adOp_leftMulCLM A U x] at h1'
    change adOp (A x) (U x) * 1 = 0 at h1'
    rw [mul_one, hneg, neg_eq_zero] at h1'
    exact hF_ne h1'
  have hnot_stat_a' : ¬ ∀ H : B.Alg →L[ℂ] B.Alg,
      (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A' x)) (S₁ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₁ x))) +
          ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A' x)) (S₂ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₂ x)))) +
      (ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₁ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (A' x)) (S₁ x))) +
          ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H x)) (S₂ x)) *
            Φ (fieldStrength (adOp (U x)) (leftMulCLM (A' x)) (S₂ x)))) = 0 :=
    fun hstat' ↦ hkrein_a' ((ym_cuntzFrame_krein_euler_lagrange ω Φ σ S₁ S₂ U A'
      x h1 hsum hΦsymm hωΦ hΦs1 hΦs2 hωeq hωp_pos hkms1 hkms2 hσs1 hσs2 hkms_u hΦσ_u
      hω_el).mp hstat')
  have hrg_ne : rgBeta α (fieldStrength (adOp (U x)) (leftMulCLM (A x))) ≠ 0 := by
    intro h0
    rw [fieldStrength_adOp_leftMulCLM U A x] at h0
    exact hαF_ne ((rgBeta_leftMulCLM_eq_zero_iff α (adOp (U x) (A x))).mp h0)
  have hinv_L_eq : invMetricOp L (adOp (U x) (A x)) =
      star (Φ (adOp (U x) (A x)) - adOp (U x) (A x)) *
        (Φ (adOp (U x) (A x)) - adOp (U x) (A x)) :=
    invMetricOp_aut_sub_one Φ (adOp (U x) (A x))
  have hinv_L_nn : (0 : B.Alg) ≤ invMetricOp L (adOp (U x) (A x)) := by
    rw [hinv_L_eq]
    exact star_mul_self_nonneg _
  have hinv_L_ne : invMetricOp L (adOp (U x) (A x)) ≠ 0 := by
    rw [hinv_L_eq]
    intro hsq0
    have hΦF : Φ (adOp (U x) (A x)) = adOp (U x) (A x) :=
      sub_eq_zero.mp (star_mul_self_eq_zero.mp hsq0)
    let FA : B.Alg →L[ℂ] B.Alg := (adOp (U x)).comp A
    have hnull' : -ω (star (adOp (U x) (A x)) * Φ (adOp (U x) (A x))) = 0 := by
      have hcol : ω (S₁ x * star (S₁ x)) *
          (ω (star (leftMulCLM (adOp (U x) (A x)) (S₁ x)) *
              Φ (leftMulCLM (adOp (U x) (A x)) (S₁ x))) +
            ω (star (leftMulCLM (adOp (U x) (A x)) (S₂ x)) *
              Φ (leftMulCLM (adOp (U x) (A x)) (S₂ x)))) =
          -ω (star (adOp (U x) (A x)) * Φ (adOp (U x) (A x))) :=
        cuntzFrame_kreinPair_leftMulCLM ω Φ σ S₁ S₂ FA FA x hsum hΦs1 hΦs2 hωeq hkms1
          hkms2 hσs1 hσs2
      rw [← hcol]
      have hnull0 : ω (star (leftMulCLM (adOp (U x) (A x)) (S₁ x)) *
            Φ (leftMulCLM (adOp (U x) (A x)) (S₁ x))) +
          ω (star (leftMulCLM (adOp (U x) (A x)) (S₂ x)) *
            Φ (leftMulCLM (adOp (U x) (A x)) (S₂ x))) = 0 := by
        simpa only [fieldStrength_adOp_leftMulCLM U A x] using hnull
      rw [hnull0, mul_zero]
    have hωFF : ω (star (adOp (U x) (A x)) * adOp (U x) (A x)) = 0 := by
      rw [hΦF] at hnull'
      exact neg_eq_zero.mp hnull'
    let K : B.Alg →L[ℂ] B.Alg :=
      (leftMulCLM (star (adOp (U x) (A x)) * adOp (U x) (A x))).comp
        ((leftMulCLM (star (S₁ x))).comp S₁)
    have hKx : K x = star (adOp (U x) (A x)) * adOp (U x) (A x) := by
      change (star (adOp (U x) (A x)) * adOp (U x) (A x)) * (star (S₁ x) * S₁ x) = _
      rw [h1, mul_one]
    have hFF0 := (hω_el K).2 (by rw [hKx]; exact star_mul_self_nonneg _) (by rwa [hKx])
    rw [hKx] at hFF0
    exact hF_ne (star_mul_self_eq_zero.mp hFF0)
  have hω_inv_L : (0 : ℂ) ≤ ω (invMetricOp L (adOp (U x) (A x))) ∧
      ω (invMetricOp L (adOp (U x) (A x))) ≠ 0 := by
    let K : B.Alg →L[ℂ] B.Alg :=
      (leftMulCLM (invMetricOp L (adOp (U x) (A x)))).comp ((leftMulCLM (star (S₁ x))).comp S₁)
    have hKx : K x = invMetricOp L (adOp (U x) (A x)) := by
      change invMetricOp L (adOp (U x) (A x)) * (star (S₁ x) * S₁ x) = _
      rw [h1, mul_one]
    have hpos := (hω_all K).2 (by rw [hKx]; exact hinv_L_nn)
    rw [hKx] at hpos
    exact ⟨hpos.1, fun h0 ↦ hinv_L_ne (hpos.2 h0)⟩
  exact ⟨ω, α, Φ, σ, x, S₁, S₂, U, A, A', Bneg, Bpos, L, h1, h2, hsum, hns, hω1, hωα, hΦsymm,
    hωΦ, hΦs1, hΦs2, hσ1, hL1, hneg_dir, hpos_dir, hF_op_ne, hkrein_u, hkrein_a, hstat_coupled,
    hnull, heucl_u, heucl_a, hkrein_a', hnot_stat_a', hrg_ne, hinv_L_nn, hinv_L_ne, hω_inv_L.1,
    hω_inv_L.2⟩

end BoundedSystem
