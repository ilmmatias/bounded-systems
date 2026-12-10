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
- Under any `*-endomorphism` `α`, the failure of `invMetricOp L` to commute with `α` is determined
  by `rgBeta α L`, and vanishes at every RG fixed point (`rgBeta α L = 0`).
- For any `*-derivation` `D` and any linear operator `L`, the Lie variation `metricVariation D L x`
  equals `invMetricOp (fieldStrength D L) x`.
- Every normalized functional `ω` is non-tracial (`ω ∘ leftMulCLM u ≠ ω ∘ rightMulCLM u` for some
  `u`), and any KMS modular map `σ : B.Alg →ₗ[ℂ] B.Alg` twists the linear term in the Yang-Mills
  variational expansion and the two-point function (`state_opTwoPoint_kms_twist`).
- The `ω`-adjoint `IsStateAdjoint ω D Ddag`, KMS-deformed adjoint `kmsAdOp σ u` of `adOp u` built
  from the modular map `σ`, separation between `kmsAdOp σ u` and `adOp (star u)`, and Euclidean
  flatness (`ym_eucl_stationary_iff_flat`).
- Indefinite Krein pairing `ω (star a * Φ b)` built from an `ω`-invariant involutive
  `*-automorphism` `Φ`, Krein adjoint `IsKreinAdjoint ω Φ D Dkrein` (with `kmsAdOp σ (Φ u)` for
  `adOp u`), RG-metric coupling on `starAlgHomCLM α - 1` (including its `opAbs` square law), linear
  and coupled nonlinear Krein Euler-Lagrange equations (`ym_krein_euler_lagrange`,
  `ym_krein_coupled_euler_lagrange`), `*-endomorphism` covariance of the Krein Yang-Mills current
  (`kreinYMCurrent_starAlgHom`), and nullity (`ym_krein_stationary_implies_null`).
- Heisenberg-picture covariance across `GeneralRelativity`, `YangMills`, and `QuantumFieldTheory`
  (`invMetricOp_heisenbergConj`, `ymDensity_heisenbergConj`, `opTwoPoint_heisenbergConj`,
  `invMetricOp_heisenberg_self`) and the KMS-twisted Dyson-Schwinger two-point equation
  (`state_opTwoPoint_dyson_kms_twist`).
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
theorem invMetricOp_deriv_fieldStrength {D L : B.Alg →L[ℂ] B.Alg}
    (hD_star : IsStarPreserving D) (hD_mul : IsDerivation D) (x : B.Alg) :
    metricVariation D L x = invMetricOp (fieldStrength D L) x := by
  unfold metricVariation invMetricOp genCarreDuChamp invMetricCross fieldStrength
  change D (L (star x * x) - star x * L x - L (star x) * x) -
      ((L (star (D x) * x) - star (D x) * L x - L (star (D x)) * x) +
        (L (star x * D x) - star x * L (D x) - L (star x) * D x)) =
    (D (L (star x * x)) - L (D (star x * x))) -
      star x * (D (L x) - L (D x)) - (D (L (star x)) - L (D (star x))) * x
  have hm : ∀ a b : B.Alg, D (a * b) = D a * b + a * D b := fun a b ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T b) (hD_mul a)
  rw [map_sub, map_sub, hm (star x) (L x), hm (L (star x)) x, hm (star x) x, map_add,
    ← hD_star x, mul_sub, sub_mul]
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

/-- There always exists an `x : B.Alg` failing `IsKmsAnalytic ω 1 x` (an obstruction forced by
`B.not_exists_tracial_linearMap`). -/
theorem exists_not_kmsAnalytic_id (ω : StrongDual ℂ B.Alg) (hω1 : ω 1 = 1) :
    ∃ x : B.Alg, ¬ IsKmsAnalytic ω (1 : B.Alg →ₗ[ℂ] B.Alg) x := by
  rcases exists_non_tracial_left_right_mul ω hω1 with ⟨x, hx⟩
  exact ⟨x, fun hkms ↦ hx hkms⟩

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

/-- `Ddag` is the `ω`-adjoint of `D` when `ω (star (D x) * y) = ω (star x * Ddag y)`. -/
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
    (hω_star : IsHermitianFunctional ω) (S T : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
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
`ω (star (D x) * Φ y) = ω (star x * Φ (Dkrein y))`. -/
def IsKreinAdjoint (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (D Dkrein : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ x : B.Alg,
    ω.comp ((leftMulCLM (star (D x))).comp (starAlgHomCLM Φ.toStarAlgHom)) =
      (ω.comp ((leftMulCLM (star x)).comp (starAlgHomCLM Φ.toStarAlgHom))).comp Dkrein

/-- Whenever `U` has KMS-analytic range for `(ω, σ)` and `Φ` intertwines `σ` on `star (U ·)`,
`kmsAdOp σ (Φ (U x))` is the Krein `(ω, Φ)`-adjoint of `adOp (U x)`. -/
theorem isKreinAdjoint_adOp_kms (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (U : B.Alg →L[ℂ] B.Alg) (hΦinv : Φ.symm = Φ)
    (hKMS : IsKmsAnalyticRange ω σ U) (hΦσ : IsPhiSigmaEquivRange Φ σ U) (x : B.Alg) :
    IsKreinAdjoint ω Φ (adOp (U x)) (kmsAdOp σ (Φ (U x))) := by
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by simpa [hΦinv] using Φ.apply_symm_apply y
  have hadj := isStateAdjoint_adOp_kms ω σ (U x) (hKMS x)
  intro z
  ext y
  change ω (star (adOp (U x) z) * Φ y) = ω (star z * Φ (kmsAdOp σ (Φ (U x)) y))
  have h1 := congrArg (fun S : StrongDual ℂ B.Alg ↦ S (Φ y)) (hadj z)
  change ω (star (adOp (U x) z) * Φ y) = ω (star z * kmsAdOp σ (U x) (Φ y)) at h1
  rw [h1]
  congr 2
  change star (U x) * Φ y - Φ y * σ (star (U x)) =
    Φ (star (Φ (U x)) * y - y * σ (star (Φ (U x))))
  rw [map_sub Φ, map_mul Φ, map_mul Φ, map_star Φ, hΦ2, ← hΦσ x, hΦ2]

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

/-- For any `ω` with `ω ∘ α = ω`, `ω (invMetricOp L (α x)) - ω (invMetricOp L x)` is determined by
`rgBeta α L`. -/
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

/-- KMS fluctuation-dissipation twist for any linear resolvent/propagator `R`:
`ω (opTwoPoint R (U x)) = ω (R (U x) * σ (star (U x)))` whenever `U` has KMS-analytic range. -/
theorem state_opTwoPoint_kms_twist (ω : StrongDual ℂ B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    (R U : B.Alg →L[ℂ] B.Alg) (hKMS : IsKmsAnalyticRange ω σ U) (x : B.Alg) :
    ω (opTwoPoint R (U x)) = ω (R (U x) * σ (star (U x))) := by
  unfold opTwoPoint
  exact congrArg (fun T : StrongDual ℂ B.Alg ↦ T (R (U x))) (hKMS x)

/-- `IsKmsAnalyticRange` is closed under addition of operators. -/
theorem isKmsAnalyticRange_add (ω : StrongDual ℂ B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    {U V : B.Alg →L[ℂ] B.Alg} (hU : IsKmsAnalyticRange ω σ U)
    (hV : IsKmsAnalyticRange ω σ V) (x : B.Alg) :
    IsKmsAnalytic ω σ (star ((U + V) x)) := by
  ext y
  change ω (star (U x + V x) * y) = ω (y * σ (star (U x + V x)))
  rw [star_add, add_mul, map_add, map_add, mul_add, map_add]
  have hu := congrArg (fun T : StrongDual ℂ B.Alg ↦ T y) (hU x)
  have hv := congrArg (fun T : StrongDual ℂ B.Alg ↦ T y) (hV x)
  change ω (star (U x) * y) = ω (y * σ (star (U x))) at hu
  change ω (star (V x) * y) = ω (y * σ (star (V x))) at hv
  rw [hu, hv]

/-- `IsKmsAnalyticRange` is closed under right composition with any continuous linear operator. -/
theorem isKmsAnalyticRange_comp (ω : StrongDual ℂ B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    {U : B.Alg →L[ℂ] B.Alg} (hU : IsKmsAnalyticRange ω σ U)
    (T : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    IsKmsAnalytic ω σ (star ((U.comp T) x)) :=
  hU (T x)

/-- `IsPhiSigmaEquivRange` is closed under addition of operators. -/
theorem isPhiSigmaEquivRange_add (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    {U V : B.Alg →L[ℂ] B.Alg} (hU : IsPhiSigmaEquivRange Φ σ U)
    (hV : IsPhiSigmaEquivRange Φ σ V) (x : B.Alg) :
    Φ (σ (star ((U + V) x))) = σ (star (Φ ((U + V) x))) := by
  change Φ (σ (star (U x + V x))) = σ (star (Φ (U x + V x)))
  rw [star_add, map_add, map_add, map_add, star_add, map_add, hU x, hV x]

/-- `IsPhiSigmaEquivRange` is closed under right composition with any continuous linear operator. -/
theorem isPhiSigmaEquivRange_comp (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    {U : B.Alg →L[ℂ] B.Alg} (hU : IsPhiSigmaEquivRange Φ σ U)
    (T : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    Φ (σ (star ((U.comp T) x))) = σ (star (Φ ((U.comp T) x))) :=
  hU (T x)

/-- Sum-of-squares form of the inverse metric for the discrete RG generator `starAlgHomCLM α - 1`
(`invMetricOp (starAlgHomCLM α - 1) x = star (α x - x) * (α x - x)`). -/
theorem invMetricOp_rgStep_eq_star_mul_self (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    invMetricOp (starAlgHomCLM α - 1) x = star (α x - x) * (α x - x) := by
  unfold invMetricOp genCarreDuChamp
  change (α (star x * x) - star x * x) - star x * (α x - x) - (α (star x) - star x) * x =
    star (α x - x) * (α x - x)
  rw [map_mul, map_star, star_sub]
  noncomm_ring

/-- For any `*-endomorphism` `α`, `starAlgHomCLM α - 1` is conservative with positive inverse
metric. -/
theorem invMetricOp_rgStep_nonneg (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    (starAlgHomCLM α - 1) 1 = 0 ∧ (0 : B.Alg) ≤ invMetricOp (starAlgHomCLM α - 1) x := by
  refine ⟨?_, ?_⟩
  · change α 1 - 1 = 0
    rw [map_one, sub_self]
  · rw [invMetricOp_rgStep_eq_star_mul_self]
    exact star_mul_self_nonneg _

/-- `*-endomorphism` covariance of the inverse metric of `starAlgHomCLM α - 1` under any
intertwining `*-endomorphism` `Ψ`. -/
theorem invMetricOp_rgStep_starAlgHom {Ψ α α' : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hα : (starAlgHomCLM α').comp (starAlgHomCLM Ψ) = (starAlgHomCLM Ψ).comp (starAlgHomCLM α))
    (x : B.Alg) :
    invMetricOp (starAlgHomCLM α' - 1) (Ψ x) = Ψ (invMetricOp (starAlgHomCLM α - 1) x) := by
  have hint : (starAlgHomCLM α' - 1).comp (starAlgHomCLM Ψ) =
      (starAlgHomCLM Ψ).comp (starAlgHomCLM α - 1) := by
    ext y
    have hαy : α' (Ψ y) = Ψ (α y) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hα
    change α' (Ψ y) - Ψ y = Ψ (α y - y)
    rw [hαy, map_sub]
  exact invMetricOp_starAlgHom hint x

/-- Lie variation of the discrete RG generator `starAlgHomCLM α - 1` along any `*-derivation` `D`
equals the inverse metric of its field strength `fieldStrength D (starAlgHomCLM α - 1)`. -/
theorem metricVariation_rgStep_eq_fieldStrength (α : B.Alg →⋆ₐ[ℂ] B.Alg) (D : B.Alg →L[ℂ] B.Alg)
    (hD_star : IsStarPreserving D) (hD_mul : IsDerivation D) (x : B.Alg) :
    metricVariation D (starAlgHomCLM α - 1) x =
      invMetricOp (fieldStrength D (starAlgHomCLM α - 1)) x :=
  invMetricOp_deriv_fieldStrength hD_star hD_mul x

private lemma eq_zero_of_krein_real_pair_zero (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω)
    (J : B.Alg) (h0 : star (ω (star (Φ J) * Φ J)) + ω (star (Φ J) * Φ J) = 0) : J = 0 := by
  have hΦJ : ω (star (Φ J) * Φ J) = ω (star J * J) := by
    have hJ' : star (Φ J) * Φ J = Φ (star J * J) := by rw [map_mul, map_star]
    rw [hJ']
    exact congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star J * J)) hωΦ
  rw [hΦJ] at h0
  have hreal : star (ω (star J * J)) = ω (star J * J) := by
    rw [← hω_herm (star J * J), star_mul, star_star]
  rw [hreal] at h0
  have hωJJ : ω (star J * J) = 0 := by
    have h2 : (2 : ℂ) * ω (star J * J) = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact star_mul_self_eq_zero.mp (hω_faith (star J * J) (star_mul_self_nonneg J) hωJJ)

/-- For any conservative operator `D` (`D 1 = 0`) with Krein adjoint `D'`
(`IsKreinAdjoint ω Φ D D'`) and any Krein-symmetric `L`, the first variation of the Krein
action `ω (star (F 1) * Φ (L (F 1)))` (where `F = fieldStrength D (leftMulCLM (A x))`) with respect
to `A` vanishes if and only if `D' (L (D (A x))) = 0`. -/
theorem ym_krein_euler_lagrange_general (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (D D' L A : B.Alg →L[ℂ] B.Alg)
    (hD1 : D 1 = 0) (hadj : IsKreinAdjoint ω Φ D D')
    (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
          Φ (L (fieldStrength D (leftMulCLM (H 1)) 1))) +
        ω (star (fieldStrength D (leftMulCLM (H 1)) 1) *
          Φ (L (fieldStrength D (leftMulCLM (A x)) 1))) = 0) ↔
      D' (L (D (A x))) = 0 := by
  have hF1 : ∀ b : B.Alg, fieldStrength D (leftMulCLM b) 1 = D b := fun b ↦ by
    change D (b * 1) - b * D 1 = D b
    rw [mul_one, hD1, mul_zero, sub_zero]
  have hvar : ∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D (leftMulCLM (H 1)) 1) *
        Φ (L (fieldStrength D (leftMulCLM (A x)) 1))) =
      ω (star (H 1) * Φ (D' (L (D (A x))))) := by
    intro H
    rw [hF1 (H 1), hF1 (A x)]
    exact congrArg (fun T : StrongDual ℂ B.Alg ↦ T (L (D (A x)))) (hadj (H 1))
  have hherm : ∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
        Φ (L (fieldStrength D (leftMulCLM (H 1)) 1))) =
      star (ω (star (fieldStrength D (leftMulCLM (H 1)) 1) *
        Φ (L (fieldStrength D (leftMulCLM (A x)) 1)))) := by
    intro H
    have hsym : ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
          Φ (L (fieldStrength D (leftMulCLM (H 1)) 1))) =
        ω (star (L (fieldStrength D (leftMulCLM (A x)) 1)) *
          Φ (fieldStrength D (leftMulCLM (H 1)) 1)) :=
      (congrArg (fun T : StrongDual ℂ B.Alg ↦
        T (fieldStrength D (leftMulCLM (H 1)) 1))
        (hL_symm (fieldStrength D (leftMulCLM (A x)) 1))).symm
    rw [hsym]
    exact kreinPair_hermitian ω Φ hΦinv hωΦ hω_herm
      (L.comp (fieldStrength D (leftMulCLM (A x))))
      (fieldStrength D (leftMulCLM (H 1))) 1
  constructor
  · intro hstat
    let J : B.Alg := D' (L (D (A x)))
    let H : B.Alg →L[ℂ] B.Alg := leftMulCLM (Φ J)
    have hH1 : H 1 = Φ J := mul_one _
    have h0 := hstat H
    rw [hherm H, hvar H, hH1] at h0
    exact eq_zero_of_krein_real_pair_zero ω Φ hωΦ hω_herm hω_faith J h0
  · intro hJ H
    have hv0 : ω (star (fieldStrength D (leftMulCLM (H 1)) 1) *
        Φ (L (fieldStrength D (leftMulCLM (A x)) 1))) = 0 := by
      rw [hvar H, hJ, map_zero, mul_zero, map_zero]
    rw [hherm H, hv0, star_zero, add_zero]

/-- For any Krein-symmetric operator `L : B.Alg →L[ℂ] B.Alg` (`IsKreinAdjoint ω Φ L L`), the first
variation of the Krein Yang-Mills action `ω (star (F 1) * Φ (L (F 1)))` (where
`F = fieldStrength (adOp (U x)) (leftMulCLM (A x))`) with respect to `A` vanishes if and only if the
field equation `kmsAdOp σ (Φ (U x)) (L (adOp (U x) (A x))) = 0` holds. -/
theorem ym_krein_euler_lagrange (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (L U A : B.Alg →L[ℂ] B.Alg)
    (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hKMS_u : IsKmsAnalyticRange ω σ U) (hΦσ_u : IsPhiSigmaEquivRange Φ σ U)
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) *
          Φ (L (fieldStrength (adOp (U x)) (leftMulCLM (H 1)) 1))) +
        ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H 1)) 1) *
          Φ (L (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1))) = 0) ↔
      kmsAdOp σ (Φ (U x)) (L (adOp (U x) (A x))) = 0 := by
  have hD1 : adOp (U x) 1 = 0 := by change U x * 1 - 1 * U x = 0; simp
  exact ym_krein_euler_lagrange_general ω Φ (adOp (U x)) (kmsAdOp σ (Φ (U x))) L A hD1
    (isKreinAdjoint_adOp_kms ω Φ σ U hΦinv hKMS_u hΦσ_u x) hL_symm hΦinv hωΦ hω_herm hω_faith x

/-- Any `ω`-preserving `*-automorphism` `α` commuting with `Φ` gives the Krein adjoint
`(starAlgHomCLM α - 1)† = starAlgHomCLM α.symm - 1`. -/
theorem isKreinAdjoint_rgStep (ω : StrongDual ℂ B.Alg) (Φ α : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (hωα : ω.comp (starAlgHomCLM α.toStarAlgHom) = ω)
    (hΦα : (starAlgHomCLM Φ.toStarAlgHom).comp (starAlgHomCLM α.toStarAlgHom) =
      (starAlgHomCLM α.toStarAlgHom).comp (starAlgHomCLM Φ.toStarAlgHom)) (x : B.Alg) :
    ω.comp ((leftMulCLM (star ((starAlgHomCLM α.toStarAlgHom - 1) x))).comp
        (starAlgHomCLM Φ.toStarAlgHom)) =
      (ω.comp ((leftMulCLM (star x)).comp (starAlgHomCLM Φ.toStarAlgHom))).comp
        (starAlgHomCLM α.symm.toStarAlgHom - 1) := by
  ext b
  change ω (star (α x - x) * Φ b) = ω (star x * Φ (α.symm b - b))
  have hcomm : α.symm (Φ b) = Φ (α.symm b) := by
    have h1 := congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F (α.symm b)) hΦα
    change Φ (α (α.symm b)) = α (Φ (α.symm b)) at h1
    rw [α.apply_symm_apply] at h1
    have h2 := congrArg α.symm h1
    simpa [α.symm_apply_apply] using h2
  have hterm : ω (star (α x) * Φ b) = ω (star x * Φ (α.symm b)) := by
    have hmul : star (α x) * Φ b = α (star x * α.symm (Φ b)) := by
      rw [map_mul, map_star, α.apply_symm_apply]
    rw [hmul, hcomm]
    exact congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star x * Φ (α.symm b))) hωα
  rw [star_sub, sub_mul, map_sub, hterm, map_sub, mul_sub, map_sub]

/-- Discrete RG-step Krein Yang-Mills Euler-Lagrange theorem: for any `ω`-preserving, `Φ`-commuting
`*-automorphism` `α`, stationarity of the Krein action built from `rgBeta α` is equivalent to
`(starAlgHomCLM α.symm - 1) (L (rgBeta α (leftMulCLM (A x)) 1)) = 0`. -/
theorem ym_krein_rgStep_euler_lagrange (ω : StrongDual ℂ B.Alg) (Φ α : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (L A : B.Alg →L[ℂ] B.Alg)
    (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hωα : ω.comp (starAlgHomCLM α.toStarAlgHom) = ω)
    (hΦα : (starAlgHomCLM Φ.toStarAlgHom).comp (starAlgHomCLM α.toStarAlgHom) =
      (starAlgHomCLM α.toStarAlgHom).comp (starAlgHomCLM Φ.toStarAlgHom))
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1) *
          Φ (L (rgBeta α.toStarAlgHom (leftMulCLM (H 1)) 1))) +
        ω (star (rgBeta α.toStarAlgHom (leftMulCLM (H 1)) 1) *
          Φ (L (rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1))) = 0) ↔
      (starAlgHomCLM α.symm.toStarAlgHom - 1)
        (L (rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1)) = 0 := by
  have hD1 : (starAlgHomCLM α.toStarAlgHom - 1) (1 : B.Alg) = 0 := by
    change α 1 - 1 = 0
    rw [map_one, sub_self]
  have hbase := ym_krein_euler_lagrange_general ω Φ
    (starAlgHomCLM α.toStarAlgHom - 1) (starAlgHomCLM α.symm.toStarAlgHom - 1) L A
    hD1 (isKreinAdjoint_rgStep ω Φ α hωα hΦα) hL_symm hΦinv hωΦ hω_herm hω_faith x
  have hrg : ∀ b : B.Alg,
      rgBeta α.toStarAlgHom (leftMulCLM b) 1 =
        -(fieldStrength (starAlgHomCLM α.toStarAlgHom - 1) (leftMulCLM b) 1) := fun b ↦ by
    rw [rgBeta_eq_neg_fieldStrength]
    change -(α (b * 1) - b * α 1) = -((α (b * 1) - b * 1) - b * (α 1 - 1))
    simp
  have hF1 : fieldStrength (starAlgHomCLM α.toStarAlgHom - 1) (leftMulCLM (A x)) 1 =
      (starAlgHomCLM α.toStarAlgHom - 1) (A x) := by
    change (starAlgHomCLM α.toStarAlgHom - 1) (A x * 1) -
      A x * (starAlgHomCLM α.toStarAlgHom - 1) 1 = (starAlgHomCLM α.toStarAlgHom - 1) (A x)
    rw [mul_one, hD1, mul_zero, sub_zero]
  have hLHS : (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1) *
          Φ (L (rgBeta α.toStarAlgHom (leftMulCLM (H 1)) 1))) +
        ω (star (rgBeta α.toStarAlgHom (leftMulCLM (H 1)) 1) *
          Φ (L (rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1))) = 0) ↔
      (∀ H : B.Alg →L[ℂ] B.Alg,
        ω (star (fieldStrength (starAlgHomCLM α.toStarAlgHom - 1) (leftMulCLM (A x)) 1) *
            Φ (L (fieldStrength (starAlgHomCLM α.toStarAlgHom - 1) (leftMulCLM (H 1)) 1))) +
          ω (star (fieldStrength (starAlgHomCLM α.toStarAlgHom - 1) (leftMulCLM (H 1)) 1) *
            Φ (L (fieldStrength (starAlgHomCLM α.toStarAlgHom - 1) (leftMulCLM (A x)) 1))) =
          0) := by
    constructor <;> intro h H <;>
      simpa only [hrg, star_neg, map_neg, neg_mul, mul_neg, neg_neg] using h H
  rw [hLHS, hbase, hrg (A x), hF1, map_neg, map_neg, neg_eq_zero]

/-- For `L = 1`, stationarity of the `rgBeta α` Krein action reduces to the symmetric discrete
Laplace equation `rgBeta α (leftMulCLM (A x)) 1 + rgBeta α.symm (leftMulCLM (A x)) 1 = 0`, i.e.,
`(1 - α) (A x) + (1 - α.symm) (A x) = 0` (`α (A x) + α.symm (A x) = 2 A x`). -/
theorem ym_krein_rgStep_discrete_laplace (ω : StrongDual ℂ B.Alg) (Φ α : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (A : B.Alg →L[ℂ] B.Alg) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hωα : ω.comp (starAlgHomCLM α.toStarAlgHom) = ω)
    (hΦα : (starAlgHomCLM Φ.toStarAlgHom).comp (starAlgHomCLM α.toStarAlgHom) =
      (starAlgHomCLM α.toStarAlgHom).comp (starAlgHomCLM Φ.toStarAlgHom))
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1) *
          Φ (rgBeta α.toStarAlgHom (leftMulCLM (H 1)) 1)) +
        ω (star (rgBeta α.toStarAlgHom (leftMulCLM (H 1)) 1) *
          Φ (rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1)) = 0) ↔
      rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1 +
        rgBeta α.symm.toStarAlgHom (leftMulCLM (A x)) 1 = 0 := by
  have hL1 : IsKreinAdjoint ω Φ (1 : B.Alg →L[ℂ] B.Alg) 1 := fun _ ↦ rfl
  have hbase := ym_krein_rgStep_euler_lagrange ω Φ α 1 A hL1 hΦinv hωΦ hωα hΦα hω_herm hω_faith x
  simp only [one_apply_eq_self] at hbase
  rw [hbase]
  have hrg1 : rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1 = A x - α (A x) := by
    rw [rgBeta_eq_neg_fieldStrength]
    change -(α (A x * 1) - A x * α 1) = A x - α (A x)
    simp
  have hrg2 : rgBeta α.symm.toStarAlgHom (leftMulCLM (A x)) 1 = A x - α.symm (A x) := by
    rw [rgBeta_eq_neg_fieldStrength]
    change -(α.symm (A x * 1) - A x * α.symm 1) = A x - α.symm (A x)
    simp
  rw [hrg1, hrg2]
  change α.symm (A x - α (A x)) - (A x - α (A x)) = 0 ↔
    (A x - α (A x)) + (A x - α.symm (A x)) = 0
  rw [map_sub, α.symm_apply_apply]
  have hneg : α.symm (A x) - A x - (A x - α (A x)) =
      -((A x - α (A x)) + (A x - α.symm (A x))) := by abel
  rw [hneg, neg_eq_zero]

/-- For any unital `*-endomorphism` `α` with Krein transfer operator `T`
(`IsKreinAdjoint ω Φ (starAlgHomCLM α) T`), the Krein adjoint of the forward RG step
`starAlgHomCLM α - 1` is `T - 1`. -/
theorem isKreinAdjoint_rgStep_transfer (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (α : B.Alg →⋆ₐ[ℂ] B.Alg) (T : B.Alg →L[ℂ] B.Alg)
    (hT : IsKreinAdjoint ω Φ (starAlgHomCLM α) T) (x : B.Alg) :
    ω.comp ((leftMulCLM (star ((starAlgHomCLM α - 1) x))).comp (starAlgHomCLM Φ.toStarAlgHom)) =
      (ω.comp ((leftMulCLM (star x)).comp (starAlgHomCLM Φ.toStarAlgHom))).comp (T - 1) := by
  ext b
  have h1 := congrArg (fun F : StrongDual ℂ B.Alg ↦ F b) (hT x)
  change ω (star (α x) * Φ b) = ω (star x * Φ (T b)) at h1
  change ω (star (α x - x) * Φ b) = ω (star x * Φ (T b - b))
  rw [star_sub, sub_mul, map_sub, h1, map_sub, mul_sub, map_sub]

/-- For any `*-endomorphism` `α` with Krein transfer operator `T`, stationarity of the `rgBeta α`
Krein action is equivalent to `(T - 1) (L (rgBeta α (leftMulCLM (A x)) 1)) = 0`. -/
theorem ym_krein_rgStep_transfer_euler_lagrange (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (α : B.Alg →⋆ₐ[ℂ] B.Alg) (T L A : B.Alg →L[ℂ] B.Alg)
    (hT : IsKreinAdjoint ω Φ (starAlgHomCLM α) T)
    (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (rgBeta α (leftMulCLM (A x)) 1) *
          Φ (L (rgBeta α (leftMulCLM (H 1)) 1))) +
        ω (star (rgBeta α (leftMulCLM (H 1)) 1) *
          Φ (L (rgBeta α (leftMulCLM (A x)) 1))) = 0) ↔
      (T - 1) (L (rgBeta α (leftMulCLM (A x)) 1)) = 0 := by
  have hD1 : (starAlgHomCLM α - 1) (1 : B.Alg) = 0 := by
    change α 1 - 1 = 0
    rw [map_one, sub_self]
  have hbase := ym_krein_euler_lagrange_general ω Φ (starAlgHomCLM α - 1) (T - 1) L A
    hD1 (isKreinAdjoint_rgStep_transfer ω Φ α T hT) hL_symm hΦinv hωΦ hω_herm hω_faith x
  have hrg : ∀ b : B.Alg,
      rgBeta α (leftMulCLM b) 1 =
        -(fieldStrength (starAlgHomCLM α - 1) (leftMulCLM b) 1) := fun b ↦ by
    rw [rgBeta_eq_neg_fieldStrength]
    change -(α (b * 1) - b * α 1) = -((α (b * 1) - b * 1) - b * (α 1 - 1))
    simp
  have hF1 : fieldStrength (starAlgHomCLM α - 1) (leftMulCLM (A x)) 1 =
      (starAlgHomCLM α - 1) (A x) := by
    change (starAlgHomCLM α - 1) (A x * 1) - A x * (starAlgHomCLM α - 1) 1 =
      (starAlgHomCLM α - 1) (A x)
    rw [mul_one, hD1, mul_zero, sub_zero]
  have hLHS : (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (rgBeta α (leftMulCLM (A x)) 1) *
          Φ (L (rgBeta α (leftMulCLM (H 1)) 1))) +
        ω (star (rgBeta α (leftMulCLM (H 1)) 1) *
          Φ (L (rgBeta α (leftMulCLM (A x)) 1))) = 0) ↔
      (∀ H : B.Alg →L[ℂ] B.Alg,
        ω (star (fieldStrength (starAlgHomCLM α - 1) (leftMulCLM (A x)) 1) *
            Φ (L (fieldStrength (starAlgHomCLM α - 1) (leftMulCLM (H 1)) 1))) +
          ω (star (fieldStrength (starAlgHomCLM α - 1) (leftMulCLM (H 1)) 1) *
            Φ (L (fieldStrength (starAlgHomCLM α - 1) (leftMulCLM (A x)) 1))) = 0) := by
    constructor <;> intro h H <;>
      simpa only [hrg, star_neg, map_neg, neg_mul, mul_neg, neg_neg] using h H
  rw [hLHS, hbase, hrg (A x), hF1, map_neg, map_neg, neg_eq_zero]

/-- The Krein adjoint of `markovResolvent S D` is `markovResolvent S' D'` whenever
`IsKreinAdjoint ω Φ S S'` and `IsKreinAdjoint ω Φ D D'`. -/
theorem isKreinAdjoint_markovResolvent (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (S Sinv D S' S'inv D' : B.Alg →L[ℂ] B.Alg)
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hnorm : ‖Sinv.comp D‖ < 1)
    (hSL' : S'inv.comp S' = 1) (hSR' : S'.comp S'inv = 1) (hnorm' : ‖S'inv.comp D'‖ < 1)
    (hS : IsKreinAdjoint ω Φ S S') (hD : IsKreinAdjoint ω Φ D D') (x : B.Alg) :
    ω.comp ((leftMulCLM (star (markovResolvent S D x))).comp (starAlgHomCLM Φ.toStarAlgHom)) =
      (ω.comp ((leftMulCLM (star x)).comp (starAlgHomCLM Φ.toStarAlgHom))).comp
        (markovResolvent S' D') := by
  rcases markovResolvent_spec_of_norm_lt hSL hSR hnorm with ⟨_, hRR, _⟩
  rcases markovResolvent_spec_of_norm_lt hSL' hSR' hnorm' with ⟨_, hRR', _⟩
  ext b
  change ω (star (markovResolvent S D x) * Φ b) = ω (star x * Φ (markovResolvent S' D' b))
  have hb : (S' - D') (markovResolvent S' D' b) = b :=
    congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F b) hRR'
  have hx : (S - D) (markovResolvent S D x) = x :=
    congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F x) hRR
  have hS1 := congrArg (fun F : StrongDual ℂ B.Alg ↦ F (markovResolvent S' D' b))
    (hS (markovResolvent S D x))
  have hD1 := congrArg (fun F : StrongDual ℂ B.Alg ↦ F (markovResolvent S' D' b))
    (hD (markovResolvent S D x))
  change ω (star (S (markovResolvent S D x)) * Φ (markovResolvent S' D' b)) =
    ω (star (markovResolvent S D x) * Φ (S' (markovResolvent S' D' b))) at hS1
  change ω (star (D (markovResolvent S D x)) * Φ (markovResolvent S' D' b)) =
    ω (star (markovResolvent S D x) * Φ (D' (markovResolvent S' D' b))) at hD1
  calc ω (star (markovResolvent S D x) * Φ b)
      = ω (star (markovResolvent S D x) * Φ ((S' - D') (markovResolvent S' D' b))) := by rw [hb]
    _ = ω (star (markovResolvent S D x) * Φ (S' (markovResolvent S' D' b))) -
          ω (star (markovResolvent S D x) * Φ (D' (markovResolvent S' D' b))) := by
        change ω (star (markovResolvent S D x) *
            Φ (S' (markovResolvent S' D' b) - D' (markovResolvent S' D' b))) = _
        rw [map_sub, mul_sub, map_sub]
    _ = ω (star (S (markovResolvent S D x)) * Φ (markovResolvent S' D' b)) -
          ω (star (D (markovResolvent S D x)) * Φ (markovResolvent S' D' b)) := by rw [hS1, hD1]
    _ = ω (star ((S - D) (markovResolvent S D x)) * Φ (markovResolvent S' D' b)) := by
        change _ = ω (star (S (markovResolvent S D x) - D (markovResolvent S D x)) *
          Φ (markovResolvent S' D' b))
        rw [star_sub, sub_mul, map_sub]
    _ = ω (star x * Φ (markovResolvent S' D' b)) := by rw [hx]

/-- The Krein adjoint of the Bernstein-subordinated operator `levySubordGen S D` is identically
`levySubordGen S' D'` whenever `IsKreinAdjoint ω Φ S S'` and `IsKreinAdjoint ω Φ D D'`. -/
theorem isKreinAdjoint_levySubord (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (S Sinv D S' S'inv D' : B.Alg →L[ℂ] B.Alg)
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hnorm : ‖Sinv.comp D‖ < 1)
    (hSL' : S'inv.comp S' = 1) (hSR' : S'.comp S'inv = 1) (hnorm' : ‖S'inv.comp D'‖ < 1)
    (hS : IsKreinAdjoint ω Φ S S') (hD : IsKreinAdjoint ω Φ D D') (x : B.Alg) :
    ω.comp ((leftMulCLM (star (levySubordGen S D x))).comp (starAlgHomCLM Φ.toStarAlgHom)) =
      (ω.comp ((leftMulCLM (star x)).comp (starAlgHomCLM Φ.toStarAlgHom))).comp
        (levySubordGen S' D') := by
  rcases markovResolvent_spec_of_norm_lt hSL' hSR' hnorm' with ⟨hRL', hRR', _⟩
  have hsym' : S'.comp ((markovResolvent S' D').comp D') = levySubordGen S' D' := by
    have hsplit : S' = (S' - D') + D' := by abel
    calc S'.comp ((markovResolvent S' D').comp D')
        = ((S' - D') + D').comp ((markovResolvent S' D').comp D') := by rw [← hsplit]
      _ = ((S' - D').comp (markovResolvent S' D')).comp D' +
            D'.comp ((markovResolvent S' D').comp D') := by
          ext y; simp [ContinuousLinearMap.comp_apply]
      _ = D' + D'.comp ((markovResolvent S' D').comp D') := by
          rw [hRR']; ext y; simp
      _ = D'.comp ((markovResolvent S' D').comp (S' - D')) +
            D'.comp ((markovResolvent S' D').comp D') := by
          rw [hRL']; ext y; simp
      _ = D'.comp ((markovResolvent S' D').comp ((S' - D') + D')) := by
          ext y; simp [ContinuousLinearMap.comp_apply]
      _ = levySubordGen S' D' := by rw [← hsplit]; rfl
  ext b
  have h1 := congrArg (fun F : StrongDual ℂ B.Alg ↦ F b)
    (hD (markovResolvent S D (S x)))
  have h2 := congrArg (fun F : StrongDual ℂ B.Alg ↦ F (D' b))
    (isKreinAdjoint_markovResolvent ω Φ S Sinv D S' S'inv D'
      hSL hSR hnorm hSL' hSR' hnorm' hS hD (S x))
  have h3 := congrArg (fun F : StrongDual ℂ B.Alg ↦ F (markovResolvent S' D' (D' b))) (hS x)
  have hb : S' (markovResolvent S' D' (D' b)) = levySubordGen S' D' b :=
    congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F b) hsym'
  change ω (star (D (markovResolvent S D (S x))) * Φ b) = ω (star x * Φ (levySubordGen S' D' b))
  calc ω (star (D (markovResolvent S D (S x))) * Φ b)
      = ω (star (markovResolvent S D (S x)) * Φ (D' b)) := h1
    _ = ω (star (S x) * Φ (markovResolvent S' D' (D' b))) := h2
    _ = ω (star x * Φ (S' (markovResolvent S' D' (D' b)))) := h3
    _ = ω (star x * Φ (levySubordGen S' D' b)) := by rw [hb]

/-- For any conservative `D` (`D 1 = 0`) and Krein-paired `(S, S')`, `(D, D')`, stationarity of the
subordinated Krein action is equivalent to
`levySubordGen S' D' (L (levySubordGen S D (A x))) = 0`. -/
theorem ym_krein_levySubord_euler_lagrange (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (S Sinv D S' S'inv D' L A : B.Alg →L[ℂ] B.Alg)
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hnorm : ‖Sinv.comp D‖ < 1)
    (hSL' : S'inv.comp S' = 1) (hSR' : S'.comp S'inv = 1) (hnorm' : ‖S'inv.comp D'‖ < 1)
    (hD1 : D 1 = 0) (hS : IsKreinAdjoint ω Φ S S') (hD : IsKreinAdjoint ω Φ D D')
    (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength (levySubordGen S D) (leftMulCLM (A x)) 1) *
          Φ (L (fieldStrength (levySubordGen S D) (leftMulCLM (H 1)) 1))) +
        ω (star (fieldStrength (levySubordGen S D) (leftMulCLM (H 1)) 1) *
          Φ (L (fieldStrength (levySubordGen S D) (leftMulCLM (A x)) 1))) = 0) ↔
      levySubordGen S' D' (L (levySubordGen S D (A x))) = 0 :=
  ym_krein_euler_lagrange_general ω Φ (levySubordGen S D) (levySubordGen S' D') L A
    (levySubordGen_one hSL hSR hnorm hD1)
    (isKreinAdjoint_levySubord ω Φ S Sinv D S' S'inv D' hSL hSR hnorm hSL' hSR' hnorm' hS hD)
    hL_symm hΦinv hωΦ hω_herm hω_faith x

/-- Simultaneous variation `D₁ (H 1) - D₂ (K 1)` of a Krein-paired field `F x` vanishes for all
`(K, H)` if and only if both field equations `D₁' (L (F x)) = 0` and `D₂' (L (F x)) = 0` hold. -/
theorem ym_krein_coupled_euler_lagrange_general (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (D₁ D₁' D₂ D₂' L F : B.Alg →L[ℂ] B.Alg)
    (hadj₁ : IsKreinAdjoint ω Φ D₁ D₁') (hadj₂ : IsKreinAdjoint ω Φ D₂ D₂')
    (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ K H : B.Alg →L[ℂ] B.Alg,
      ω (star (F x) * Φ (L (D₁ (H 1) - D₂ (K 1)))) +
        ω (star (D₁ (H 1) - D₂ (K 1)) * Φ (L (F x))) = 0) ↔
      D₁' (L (F x)) = 0 ∧ D₂' (L (F x)) = 0 := by
  have hvar : ∀ K H : B.Alg →L[ℂ] B.Alg,
      ω (star (D₁ (H 1) - D₂ (K 1)) * Φ (L (F x))) =
        ω (star (H 1) * Φ (D₁' (L (F x)))) - ω (star (K 1) * Φ (D₂' (L (F x)))) := by
    intro K H
    rw [star_sub, sub_mul, map_sub]
    have h1 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (L (F x))) (hadj₁ (H 1))
    have h2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (L (F x))) (hadj₂ (K 1))
    change ω (star (D₁ (H 1)) * Φ (L (F x))) = ω (star (H 1) * Φ (D₁' (L (F x)))) at h1
    change ω (star (D₂ (K 1)) * Φ (L (F x))) = ω (star (K 1) * Φ (D₂' (L (F x)))) at h2
    rw [h1, h2]
  have hherm : ∀ K H : B.Alg →L[ℂ] B.Alg,
      ω (star (F x) * Φ (L (D₁ (H 1) - D₂ (K 1)))) =
        star (ω (star (D₁ (H 1) - D₂ (K 1)) * Φ (L (F x)))) := by
    intro K H
    have hsym : ω (star (F x) * Φ (L (D₁ (H 1) - D₂ (K 1)))) =
        ω (star (L (F x)) * Φ (D₁ (H 1) - D₂ (K 1))) :=
      (congrArg (fun T : StrongDual ℂ B.Alg ↦ T (D₁ (H 1) - D₂ (K 1))) (hL_symm (F x))).symm
    rw [hsym]
    simpa [leftMulCLM, ContinuousLinearMap.comp_apply] using
      kreinPair_hermitian ω Φ hΦinv hωΦ hω_herm
        (leftMulCLM (L (F x))) (D₁.comp H - D₂.comp K) 1
  have hnull_of := eq_zero_of_krein_real_pair_zero ω Φ hωΦ hω_herm hω_faith
  constructor
  · intro hstat
    constructor
    · let J : B.Alg := D₁' (L (F x))
      have h0 := hstat 0 (leftMulCLM (Φ J))
      rw [hherm 0 (leftMulCLM (Φ J)), hvar 0 (leftMulCLM (Φ J))] at h0
      have hH1 : leftMulCLM (Φ J) (1 : B.Alg) = Φ J := mul_one _
      have hK0 : (0 : B.Alg →L[ℂ] B.Alg) (1 : B.Alg) = 0 := rfl
      rw [hH1, hK0, star_zero, zero_mul, map_zero, sub_zero] at h0
      exact hnull_of J h0
    · let J : B.Alg := D₂' (L (F x))
      have h0 := hstat (leftMulCLM (Φ J)) 0
      rw [hherm (leftMulCLM (Φ J)) 0, hvar (leftMulCLM (Φ J)) 0] at h0
      have hK1 : leftMulCLM (Φ J) (1 : B.Alg) = Φ J := mul_one _
      have hH0 : (0 : B.Alg →L[ℂ] B.Alg) (1 : B.Alg) = 0 := rfl
      rw [hK1, hH0, star_zero, zero_mul, map_zero, zero_sub, star_neg] at h0
      refine hnull_of J ?_
      linear_combination -h0
  · rintro ⟨h1, h2⟩ K H
    have hv0 : ω (star (D₁ (H 1) - D₂ (K 1)) * Φ (L (F x))) = 0 := by
      rw [hvar K H, h1, h2]; simp
    rw [hherm K H, hv0, star_zero, add_zero]

/-- Adding the metric variation `δL(H) y = H 1 * y + Φ (star (H 1)) * y` to the Krein Yang-Mills
variation produces the quadratic stress-energy source `D (A x) * Φ (σ (star (D (A x))))` in the
Euler-Lagrange equation. -/
theorem ym_krein_backreaction_euler_lagrange (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (D D' L A : B.Alg →L[ℂ] B.Alg)
    (hD1 : D 1 = 0) (hadj : IsKreinAdjoint ω Φ D D')
    (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hKMS_f : IsKmsAnalyticRange ω σ (D.comp A))
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
          Φ (L (fieldStrength D (leftMulCLM (H 1)) 1))) +
        ω (star (fieldStrength D (leftMulCLM (H 1)) 1) *
          Φ (L (fieldStrength D (leftMulCLM (A x)) 1))) +
        ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
          Φ ((leftMulCLM (H 1) + leftMulCLM (Φ (star (H 1))))
            (fieldStrength D (leftMulCLM (A x)) 1))) = 0) ↔
      D' (L (D (A x))) + D (A x) * Φ (σ (star (D (A x)))) = 0 := by
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by simpa [hΦinv] using Φ.apply_symm_apply y
  have hF1 : ∀ b : B.Alg, fieldStrength D (leftMulCLM b) 1 = D b := fun b ↦ by
    change D (b * 1) - b * D 1 = D b
    rw [mul_one, hD1, mul_zero, sub_zero]
  set f : B.Alg := D (A x)
  set Θ : B.Alg := f * Φ (σ (star f))
  have hvarF : ∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D (leftMulCLM (H 1)) 1) *
        Φ (L (fieldStrength D (leftMulCLM (A x)) 1))) =
      ω (star (H 1) * Φ (D' (L f))) := fun H ↦ by
    rw [hF1 (H 1), hF1 (A x)]
    exact congrArg (fun T : StrongDual ℂ B.Alg ↦ T (L f)) (hadj (H 1))
  have hhermF : ∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
        Φ (L (fieldStrength D (leftMulCLM (H 1)) 1))) =
      star (ω (star (H 1) * Φ (D' (L f)))) := fun H ↦ by
    rw [← hvarF H]
    have hsym : ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
          Φ (L (fieldStrength D (leftMulCLM (H 1)) 1))) =
        ω (star (L (fieldStrength D (leftMulCLM (A x)) 1)) *
          Φ (fieldStrength D (leftMulCLM (H 1)) 1)) :=
      (congrArg (fun T : StrongDual ℂ B.Alg ↦ T (fieldStrength D (leftMulCLM (H 1)) 1))
        (hL_symm (fieldStrength D (leftMulCLM (A x)) 1))).symm
    rw [hsym]
    exact kreinPair_hermitian ω Φ hΦinv hωΦ hω_herm
      (L.comp (fieldStrength D (leftMulCLM (A x))))
      (fieldStrength D (leftMulCLM (H 1))) 1
  have hvarL : ∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
        Φ ((leftMulCLM (H 1) + leftMulCLM (Φ (star (H 1))))
          (fieldStrength D (leftMulCLM (A x)) 1))) =
      star (ω (star (H 1) * Φ Θ)) + ω (star (H 1) * Φ Θ) := fun H ↦ by
    rw [hF1 (A x)]
    change ω (star f * Φ (H 1 * f + Φ (star (H 1)) * f)) = _
    have hΦsplit : Φ (H 1 * f + Φ (star (H 1)) * f) = Φ (H 1 * f) + star (H 1) * Φ f := by
      rw [map_add, map_mul Φ (Φ (star (H 1))) f, hΦ2]
    rw [hΦsplit, mul_add, map_add]
    have h2 : ω (star f * (star (H 1) * Φ f)) = ω (star (H 1) * Φ Θ) := by
      have hkms := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star (H 1) * Φ f)) (hKMS_f x)
      change ω (star f * (star (H 1) * Φ f)) = ω ((star (H 1) * Φ f) * σ (star f)) at hkms
      rw [hkms, mul_assoc]
      have hΦΘ : Φ Θ = Φ f * σ (star f) := by
        dsimp only [Θ]
        rw [map_mul, hΦ2]
      rw [hΦΘ]
    have h1 : ω (star f * Φ (H 1 * f)) = star (ω (star (H 1) * Φ Θ)) := by
      have hkh := kreinPair_hermitian ω Φ hΦinv hωΦ hω_herm (leftMulCLM f)
        ((leftMulCLM (H 1)).comp (leftMulCLM f)) 1
      change ω (star (f * 1) * Φ (H 1 * (f * 1))) =
        star (ω (star (H 1 * (f * 1)) * Φ (f * 1))) at hkh
      rw [mul_one, star_mul, mul_assoc] at hkh
      rw [hkh, h2]
    rw [h1, h2]
  have htot : ∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
          Φ (L (fieldStrength D (leftMulCLM (H 1)) 1))) +
        ω (star (fieldStrength D (leftMulCLM (H 1)) 1) *
          Φ (L (fieldStrength D (leftMulCLM (A x)) 1))) +
        ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
          Φ ((leftMulCLM (H 1) + leftMulCLM (Φ (star (H 1))))
            (fieldStrength D (leftMulCLM (A x)) 1))) =
      star (ω (star (H 1) * Φ (D' (L f) + Θ))) + ω (star (H 1) * Φ (D' (L f) + Θ)) := fun H ↦ by
    rw [hhermF H, hvarF H, hvarL H, map_add, mul_add, map_add, star_add]
    abel
  constructor
  · intro hstat
    let J : B.Alg := D' (L f) + Θ
    have h0 := hstat (leftMulCLM (Φ J))
    rw [htot (leftMulCLM (Φ J))] at h0
    have hH1 : leftMulCLM (Φ J) (1 : B.Alg) = Φ J := mul_one _
    rw [hH1] at h0
    exact eq_zero_of_krein_real_pair_zero ω Φ hωΦ hω_herm hω_faith J h0
  · intro hJ H
    rw [htot H, hJ, map_zero, mul_zero, map_zero, star_zero, add_zero]

/-- For any Krein-symmetric background metric `L` and involutive `Φ`, the field-dependent
constitutive metric `L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x)))` is identically
Krein-symmetric. -/
theorem isKreinAdjoint_fieldDepMetric (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (L A : B.Alg →L[ℂ] B.Alg) (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (x : B.Alg) :
    IsKreinAdjoint ω Φ
      (L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x))))
      (L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x)))) := by
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by simpa [hΦinv] using Φ.apply_symm_apply y
  intro a
  ext b
  have hL := congrArg (fun T : StrongDual ℂ B.Alg ↦ T b) (hL_symm a)
  change ω (star (L a) * Φ b) = ω (star a * Φ (L b)) at hL
  change ω (star (L a + A x * a + Φ (star (A x)) * a) * Φ b) =
    ω (star a * Φ (L b + A x * b + Φ (star (A x)) * b))
  have hΦs : star (Φ (star (A x))) = Φ (A x) := by rw [← map_star, star_star]
  have h1 : star (L a + A x * a + Φ (star (A x)) * a) * Φ b =
      star (L a) * Φ b + star a * (star (A x) * Φ b + Φ (A x) * Φ b) := by
    rw [star_add, star_add, star_mul, star_mul, hΦs, add_mul, add_mul, mul_assoc, mul_assoc,
      add_assoc, ← mul_add]
  have h2 : star a * Φ (L b + A x * b + Φ (star (A x)) * b) =
      star a * Φ (L b) + star a * (Φ (A x) * Φ b + star (A x) * Φ b) := by
    rw [map_add, map_add, map_mul, map_mul, hΦ2, mul_add, mul_add, add_assoc, ← mul_add]
  rw [h1, h2, map_add, map_add, hL, add_comm (star (A x) * Φ b) (Φ (A x) * Φ b)]

/-- The metric variation `L_eff(A x + H 1) - L_eff(A x)` yields the quadratic KMS-twisted
stress-energy source `D (A x) * Φ (σ (star (D (A x))))`. -/
theorem ym_krein_fieldDep_backreaction_euler_lagrange (ω : StrongDual ℂ B.Alg)
    (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg) (D D' L A : B.Alg →L[ℂ] B.Alg)
    (hD1 : D 1 = 0) (hadj : IsKreinAdjoint ω Φ D D')
    (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hKMS_f : IsKmsAnalyticRange ω σ (D.comp A))
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
          Φ ((L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x))))
            (fieldStrength D (leftMulCLM (H 1)) 1))) +
        ω (star (fieldStrength D (leftMulCLM (H 1)) 1) *
          Φ ((L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x))))
            (fieldStrength D (leftMulCLM (A x)) 1))) +
        ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
          Φ (((L + leftMulCLM (A x + H 1) + leftMulCLM (Φ (star (A x + H 1)))) -
              (L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x)))))
            (fieldStrength D (leftMulCLM (A x)) 1))) = 0) ↔
      D' ((L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x)))) (D (A x))) +
        D (A x) * Φ (σ (star (D (A x)))) = 0 := by
  have hLeff : IsKreinAdjoint ω Φ
      (L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x))))
      (L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x)))) :=
    isKreinAdjoint_fieldDepMetric ω Φ L A hL_symm hΦinv x
  have hdiff : ∀ H : B.Alg →L[ℂ] B.Alg,
      (L + leftMulCLM (A x + H 1) + leftMulCLM (Φ (star (A x + H 1)))) -
          (L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x)))) =
        leftMulCLM (H 1) + leftMulCLM (Φ (star (H 1))) := fun H ↦ by
    ext y
    change (L y + (A x + H 1) * y + Φ (star (A x + H 1)) * y) -
        (L y + A x * y + Φ (star (A x)) * y) =
      H 1 * y + Φ (star (H 1)) * y
    rw [star_add, map_add, add_mul, add_mul]
    abel
  simpa only [hdiff] using ym_krein_backreaction_euler_lagrange ω Φ σ D D'
    (L + leftMulCLM (A x) + leftMulCLM (Φ (star (A x)))) A
    hD1 hadj hLeff hΦinv hωΦ hKMS_f hω_herm hω_faith x

/-- `Φ ∘ σ` acts on `star (F a)` by left multiplication by the positive element `star (W 1) * W 1`
across the range of `F` (covering every positive real modular eigenvalue `λ = |w|² ≥ 0` via
`W = leftMulCLM w`, and reducing to fixed modes at `W = 1`). -/
def IsPhiSigmaPosRescaleRange (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    (W F : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ a : B.Alg, Φ (σ (star (F a))) = (star (W 1) * W 1) * star (F a)

/-- `Φ ∘ σ` fixes `star (F a)` across the range of `F` (the `W = 1` specialization of
`IsPhiSigmaPosRescaleRange`). -/
def IsPhiSigmaFixedRange (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    (F : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ a : B.Alg, Φ (σ (star (F a))) = star (F a)

/-- The source equals `star (W 1 * star (F x)) * (W 1 * star (F x)) ≥ 0` in the C⋆-algebra order. -/
theorem backreaction_source_nonneg_of_posRescaleRange (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (W F : B.Alg →L[ℂ] B.Alg)
    (hpos : IsPhiSigmaPosRescaleRange Φ σ W F) (x : B.Alg) :
    (0 : B.Alg) ≤ F x * Φ (σ (star (F x))) := by
  have heq : F x * Φ (σ (star (F x))) = star (W 1 * star (F x)) * (W 1 * star (F x)) := by
    rw [hpos x, star_mul, star_star]
    simp only [mul_assoc]
  rw [heq]
  exact star_mul_self_nonneg (W 1 * star (F x))

/-- Under `IsPhiSigmaFixedRange Φ σ F`, the source `F x * Φ (σ (star (F x)))` is positive
(`0 ≤ F x * Φ (σ (star (F x)))`) in the C⋆-algebra order. -/
theorem backreaction_source_nonneg_of_fixedRange (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (F : B.Alg →L[ℂ] B.Alg)
    (hfix : IsPhiSigmaFixedRange Φ σ F) (x : B.Alg) :
    (0 : B.Alg) ≤ F x * Φ (σ (star (F x))) :=
  backreaction_source_nonneg_of_posRescaleRange Φ σ 1 F (fun a ↦ by
    change Φ (σ (star (F a))) = (star (1 : B.Alg) * 1) * star (F a)
    rw [star_one, mul_one, one_mul, hfix a]) x

/-- `ω (star (adOp (U x) a) * Φ b) - ω (star a * Φ (kmsAdOp σ (Φ (U x)) b))` equals the right-action
pairing against the modular defect `Φ (σ (star (U x))) - σ (star (Φ (U x)))`. -/
theorem kreinAdjoint_adOp_modular_anomaly (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (U : B.Alg →L[ℂ] B.Alg) (hΦinv : Φ.symm = Φ)
    (hKMS : IsKmsAnalyticRange ω σ U) (x : B.Alg) :
    IsKreinAdjoint ω Φ (adOp (U x))
      (kmsAdOp σ (Φ (U x)) -
        rightMulCLM (Φ (σ (star (U x))) - σ (star (Φ (U x))))) := by
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by simpa [hΦinv] using Φ.apply_symm_apply y
  have hadj := isStateAdjoint_adOp_kms ω σ (U x) (hKMS x)
  intro a
  ext b
  have h1 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (Φ b)) (hadj a)
  change ω (star (adOp (U x) a) * Φ b) =
    ω (star a * (star (U x) * Φ b - Φ b * σ (star (U x)))) at h1
  change ω (star (adOp (U x) a) * Φ b) =
    ω (star a * Φ ((kmsAdOp σ (Φ (U x)) -
      rightMulCLM (Φ (σ (star (U x))) - σ (star (Φ (U x))))) b))
  rw [h1]
  congr 1
  congr 1
  change star (U x) * Φ b - Φ b * σ (star (U x)) =
    Φ (star (Φ (U x)) * b - b * σ (star (Φ (U x))) -
      b * (Φ (σ (star (U x))) - σ (star (Φ (U x)))))
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_star Φ, hΦ2, map_sub, hΦ2, mul_sub]
  abel

/-- Breaking `Φ ∘ σ = σ ∘ Φ` places the modular anomaly current
`L (adOp (U x) (A x)) * (Φ (σ (star (U x))) - σ (star (Φ (U x))))` on the RHS of the field
equation. -/
theorem ym_krein_anomalous_euler_lagrange (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (L U A : B.Alg →L[ℂ] B.Alg)
    (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hKMS_u : IsKmsAnalyticRange ω σ U)
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) *
          Φ (L (fieldStrength (adOp (U x)) (leftMulCLM (H 1)) 1))) +
        ω (star (fieldStrength (adOp (U x)) (leftMulCLM (H 1)) 1) *
          Φ (L (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1))) = 0) ↔
      kmsAdOp σ (Φ (U x)) (L (adOp (U x) (A x))) =
        L (adOp (U x) (A x)) * (Φ (σ (star (U x))) - σ (star (Φ (U x)))) := by
  have hD1 : adOp (U x) 1 = 0 := by change U x * 1 - 1 * U x = 0; simp
  have hbase := ym_krein_euler_lagrange_general ω Φ (adOp (U x))
    (kmsAdOp σ (Φ (U x)) - rightMulCLM (Φ (σ (star (U x))) - σ (star (Φ (U x))))) L A
    hD1 (kreinAdjoint_adOp_modular_anomaly ω Φ σ U hΦinv hKMS_u x)
    hL_symm hΦinv hωΦ hω_herm hω_faith x
  rw [hbase]
  change kmsAdOp σ (Φ (U x)) (L (adOp (U x) (A x))) -
      L (adOp (U x) (A x)) * (Φ (σ (star (U x))) - σ (star (Φ (U x)))) = 0 ↔ _
  exact sub_eq_zero

/-- Simultaneous variation of both potentials `U` (by `K`) and `A` (by `H`) in the Krein action
`ω (star (F 1) * Φ (L (F 1)))` vanishes if and only if both coupled field equations
`kmsAdOp σ (Φ (U x)) (L (adOp (U x) (A x))) = 0` and
`kmsAdOp σ (Φ (A x)) (L (adOp (U x) (A x))) = 0` hold. -/
theorem ym_krein_coupled_euler_lagrange (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (L U A : B.Alg →L[ℂ] B.Alg)
    (hL_symm : IsKreinAdjoint ω Φ L L) (hΦinv : Φ.symm = Φ)
    (hωΦ : ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω)
    (hKMS_u : IsKmsAnalyticRange ω σ U) (hΦσ_u : IsPhiSigmaEquivRange Φ σ U)
    (hKMS_a : IsKmsAnalyticRange ω σ A) (hΦσ_a : IsPhiSigmaEquivRange Φ σ A)
    (hω_herm : IsHermitianFunctional ω) (hω_faith : IsFaithfulState ω) (x : B.Alg) :
    (∀ K H : B.Alg →L[ℂ] B.Alg,
      ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) *
          Φ (L ((fieldStrength (adOp (K 1)) (leftMulCLM (A x)) +
            fieldStrength (adOp (U x)) (leftMulCLM (H 1))) 1))) +
        ω (star ((fieldStrength (adOp (K 1)) (leftMulCLM (A x)) +
            fieldStrength (adOp (U x)) (leftMulCLM (H 1))) 1) *
          Φ (L (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1))) = 0) ↔
      kmsAdOp σ (Φ (U x)) (L (adOp (U x) (A x))) = 0 ∧
        kmsAdOp σ (Φ (A x)) (L (adOp (U x) (A x))) = 0 := by
  have hF1 : ∀ a b : B.Alg, fieldStrength (adOp a) (leftMulCLM b) 1 = adOp a b := fun a b ↦ by
    change (a * (b * 1) - (b * 1) * a) - b * (a * 1 - 1 * a) = a * b - b * a
    simp
  have hsum1 : ∀ K H : B.Alg →L[ℂ] B.Alg,
      (fieldStrength (adOp (K 1)) (leftMulCLM (A x)) +
        fieldStrength (adOp (U x)) (leftMulCLM (H 1))) 1 =
      adOp (U x) (H 1) - adOp (A x) (K 1) := fun K H ↦ by
    change fieldStrength (adOp (K 1)) (leftMulCLM (A x)) 1 +
      fieldStrength (adOp (U x)) (leftMulCLM (H 1)) 1 = _
    rw [hF1 (K 1) (A x), hF1 (U x) (H 1)]
    change (K 1 * A x - A x * K 1) + (U x * H 1 - H 1 * U x) =
      (U x * H 1 - H 1 * U x) - (A x * K 1 - K 1 * A x)
    abel
  have hgen := ym_krein_coupled_euler_lagrange_general ω Φ
    (adOp (U x)) (kmsAdOp σ (Φ (U x))) (adOp (A x)) (kmsAdOp σ (Φ (A x))) L
    ((adOp (U x)).comp A)
    (isKreinAdjoint_adOp_kms ω Φ σ U hΦinv hKMS_u hΦσ_u x)
    (isKreinAdjoint_adOp_kms ω Φ σ A hΦinv hKMS_a hΦσ_a x)
    hL_symm hΦinv hωΦ hω_herm hω_faith x
  simpa only [hF1 (U x) (A x), hsum1, ContinuousLinearMap.comp_apply] using hgen

/-- Krein Yang-Mills stationarity
`kmsAdOp σ (Φ (U a)) (L (adOp (U a) (A a))) = 0`. -/
def IsKreinOpYMStationary (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    (L U A : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ a : B.Alg, kmsAdOp σ (Φ (U a)) (L (adOp (U a) (A a))) = 0

/-- Any solution of the generalized Krein Yang-Mills field equation `D' (L (D (A x))) = 0` for
conservative `D` (`D 1 = 0`) with Krein adjoint `D'` is null in the Krein Yang-Mills action. -/
theorem ym_krein_stationary_implies_null_general (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (D D' L A : B.Alg →L[ℂ] B.Alg)
    (hD1 : D 1 = 0) (hadj : IsKreinAdjoint ω Φ D D')
    (hstat : D'.comp (L.comp (D.comp A)) = 0) (x : B.Alg) :
    ω (star (fieldStrength D (leftMulCLM (A x)) 1) *
      Φ (L (fieldStrength D (leftMulCLM (A x)) 1))) = 0 := by
  have hF1 : fieldStrength D (leftMulCLM (A x)) 1 = D (A x) := by
    change D (A x * 1) - A x * D 1 = D (A x)
    rw [mul_one, hD1, mul_zero, sub_zero]
  rw [hF1]
  have h2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (L (D (A x)))) (hadj (A x))
  change ω (star (D (A x)) * Φ (L (D (A x)))) = ω (star (A x) * Φ (D' (L (D (A x))))) at h2
  have hx : D' (L (D (A x))) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hstat
  rw [hx, map_zero, mul_zero, map_zero] at h2
  exact h2

/-- Any solution of the Krein Yang-Mills field equation is null in the Krein Yang-Mills action
`ω (star (F 1) * Φ (L (F 1)))`. -/
theorem ym_krein_stationary_implies_null (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (L U A : B.Alg →L[ℂ] B.Alg)
    (hΦinv : Φ.symm = Φ)
    (hKMS_u : IsKmsAnalyticRange ω σ U) (hΦσ_u : IsPhiSigmaEquivRange Φ σ U)
    (hstat : IsKreinOpYMStationary Φ σ L U A) (x : B.Alg) :
    ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) *
      Φ (L (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1))) = 0 := by
  have hadj : IsKreinAdjoint ω Φ (adOp (U x)) (kmsAdOp σ (Φ (U x))) :=
    isKreinAdjoint_adOp_kms ω Φ σ U hΦinv hKMS_u hΦσ_u x
  have hF1 : fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1 = adOp (U x) (A x) := by
    change (U x * (A x * 1) - (A x * 1) * U x) - A x * (U x * 1 - 1 * U x) =
      U x * A x - A x * U x
    simp
  rw [hF1]
  have h2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (L (adOp (U x) (A x)))) (hadj (A x))
  change ω (star (adOp (U x) (A x)) * Φ (L (adOp (U x) (A x)))) =
    ω (star (A x) * Φ (kmsAdOp σ (Φ (U x)) (L (adOp (U x) (A x))))) at h2
  rw [hstat x, map_zero, mul_zero, map_zero] at h2
  exact h2

/-- Breaking `IsPhiSigmaEquivRange` breaks exact action-nullity: on any naive solution
`IsKreinOpYMStationary Φ σ L U A`, the Krein Yang-Mills action equals the modular anomaly pairing
`-ω (star (A x) * Φ (L (adOp (U x) (A x)) * (Φ (σ (star (U x))) - σ (star (Φ (U x))))))`. -/
theorem ym_krein_modular_anomaly_action (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (σ : B.Alg →ₗ[ℂ] B.Alg) (L U A : B.Alg →L[ℂ] B.Alg)
    (hΦinv : Φ.symm = Φ) (hKMS_u : IsKmsAnalyticRange ω σ U)
    (hstat : IsKreinOpYMStationary Φ σ L U A) (x : B.Alg) :
    ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) *
        Φ (L (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1))) =
      -ω (star (A x) * Φ (L (adOp (U x) (A x)) *
        (Φ (σ (star (U x))) - σ (star (Φ (U x)))))) := by
  have hF1 : fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1 = adOp (U x) (A x) := by
    change (U x * (A x * 1) - (A x * 1) * U x) - A x * (U x * 1 - 1 * U x) =
      U x * A x - A x * U x
    simp
  rw [hF1]
  have h2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (L (adOp (U x) (A x))))
    (kreinAdjoint_adOp_modular_anomaly ω Φ σ U hΦinv hKMS_u x (A x))
  change ω (star (adOp (U x) (A x)) * Φ (L (adOp (U x) (A x)))) =
    ω (star (A x) * Φ (kmsAdOp σ (Φ (U x)) (L (adOp (U x) (A x))) -
      L (adOp (U x) (A x)) * (Φ (σ (star (U x))) - σ (star (Φ (U x)))))) at h2
  rw [hstat x, zero_sub, map_neg, mul_neg, map_neg] at h2
  exact h2

/-- Any solution of the discrete RG-step Krein Yang-Mills field equation is null in the
`rgBeta` Krein action. -/
theorem ym_krein_rgStep_stationary_implies_null (ω : StrongDual ℂ B.Alg) (Φ α : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (L A : B.Alg →L[ℂ] B.Alg)
    (hωα : ω.comp (starAlgHomCLM α.toStarAlgHom) = ω)
    (hΦα : (starAlgHomCLM Φ.toStarAlgHom).comp (starAlgHomCLM α.toStarAlgHom) =
      (starAlgHomCLM α.toStarAlgHom).comp (starAlgHomCLM Φ.toStarAlgHom))
    (hstat : (starAlgHomCLM α.symm.toStarAlgHom - 1).comp
      (L.comp ((starAlgHomCLM α.toStarAlgHom - 1).comp A)) = 0) (x : B.Alg) :
    ω (star (rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1) *
      Φ (L (rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1))) = 0 := by
  have hD1 : (starAlgHomCLM α.toStarAlgHom - 1) (1 : B.Alg) = 0 := by
    change α 1 - 1 = 0
    rw [map_one, sub_self]
  have hnull := ym_krein_stationary_implies_null_general ω Φ
    (starAlgHomCLM α.toStarAlgHom - 1) (starAlgHomCLM α.symm.toStarAlgHom - 1) L A
    hD1 (isKreinAdjoint_rgStep ω Φ α hωα hΦα) hstat x
  have hrg : rgBeta α.toStarAlgHom (leftMulCLM (A x)) 1 =
      -(fieldStrength (starAlgHomCLM α.toStarAlgHom - 1) (leftMulCLM (A x)) 1) := by
    rw [rgBeta_eq_neg_fieldStrength]
    change -(α (A x * 1) - A x * α 1) = -((α (A x * 1) - A x * 1) - A x * (α 1 - 1))
    simp
  simpa only [hrg, star_neg, map_neg, neg_mul, mul_neg, neg_neg] using hnull

/-- Euclidean Yang-Mills stationarity `kmsAdOp σ (U a) (adOp (U a) (A a)) = 0`. -/
def IsEuclYMStationary (σ : B.Alg →ₗ[ℂ] B.Alg) (U A : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ a : B.Alg, kmsAdOp σ (U a) (adOp (U a) (A a)) = 0

/-- For `Φ = StarAlgEquiv.refl` and `L = 1`, Euclidean Yang-Mills stationarity in the faithful state
`ω` is equivalent to global flatness `∀ a, adOp (U a) (A a) = 0`. -/
theorem ym_eucl_stationary_iff_flat (ω : StrongDual ℂ B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    (U A : B.Alg →L[ℂ] B.Alg) (hKMS_u : IsKmsAnalyticRange ω σ U)
    (hω_faith : IsFaithfulState ω) :
    IsEuclYMStationary σ U A ↔ ∀ a : B.Alg, adOp (U a) (A a) = 0 := by
  constructor
  · intro hstat a
    have hnull := ym_krein_stationary_implies_null ω (StarAlgEquiv.refl ℂ B.Alg) σ
      1 U A rfl hKMS_u (fun _ ↦ rfl) hstat a
    have hF1 : fieldStrength (adOp (U a)) (leftMulCLM (A a)) 1 = adOp (U a) (A a) := by
      change (U a * (A a * 1) - (A a * 1) * U a) - A a * (U a * 1 - 1 * U a) =
        U a * A a - A a * U a
      simp
    rw [hF1] at hnull
    exact star_mul_self_eq_zero.mp (hω_faith _ (star_mul_self_nonneg _) hnull)
  · intro hflat a
    rw [hflat a, map_zero]

/-- The inverse metric of the discrete RG step `starAlgHomCLM α - 1` equals the squared operator
modulus `star (opAbs (α x - x)) * opAbs (α x - x)`. -/
theorem invMetricOp_rgStep_eq_opAbs_sq (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    star (opAbs (α x - x)) * opAbs (α x - x) = invMetricOp (starAlgHomCLM α - 1) x := by
  rw [opAbs_mul_self, invMetricOp_rgStep_eq_star_mul_self]

/-- The inverse metric of the Heisenberg-step generator
`starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom - 1` vanishes on its own Hamiltonian `H`. -/
theorem invMetricOp_heisenberg_self {H : B.Alg} (hH : IsSelfAdjoint H) :
    invMetricOp (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom - 1) H = 0 := by
  rw [invMetricOp_rgStep_eq_star_mul_self]
  change star (heisenbergEvol H hH H - H) * (heisenbergEvol H hH H - H) = 0
  rw [heisenbergEvol_self hH, sub_self, star_zero, zero_mul]

/-- Heisenberg-picture covariance of the inverse metric `invMetricOp`. -/
theorem invMetricOp_heisenbergConj (L T : B.Alg →L[ℂ] B.Alg) {H : B.Alg} (hH : IsSelfAdjoint H) :
    invMetricOp (heisenbergConj H L) (heisenbergEvol H hH (T H)) =
      heisenbergEvol H hH (invMetricOp L (T H)) := by
  have hint : (heisenbergConj H L).comp (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom) =
      (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom).comp L := by
    ext y
    change unitaryEvol H * (L (unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) *
      unitaryEvol H)) * unitaryEvol (-H)) = unitaryEvol H * L y * unitaryEvol (-H)
    have hy : unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) * unitaryEvol H) = y := by
      calc unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) * unitaryEvol H)
          = (unitaryEvol (-H) * unitaryEvol H) * y * (unitaryEvol (-H) * unitaryEvol H) := by
            simp only [mul_assoc]
        _ = y := by rw [unitaryEvol_neg_mul, one_mul, mul_one]
    rw [hy, mul_assoc]
  exact invMetricOp_starAlgHom hint (T H)

/-- Heisenberg-picture covariance of the Yang-Mills density `ymDensity`. -/
theorem ymDensity_heisenbergConj (D E T : B.Alg →L[ℂ] B.Alg) {H : B.Alg} (hH : IsSelfAdjoint H) :
    ymDensity (heisenbergConj H D) (heisenbergConj H E) (heisenbergEvol H hH (T H)) =
      heisenbergEvol H hH (ymDensity D E (T H)) := by
  have hD : (heisenbergConj H D).comp (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom) =
      (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom).comp D := by
    ext y
    change unitaryEvol H * (D (unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) *
      unitaryEvol H)) * unitaryEvol (-H)) = unitaryEvol H * D y * unitaryEvol (-H)
    have hy : unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) * unitaryEvol H) = y := by
      calc unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) * unitaryEvol H)
          = (unitaryEvol (-H) * unitaryEvol H) * y * (unitaryEvol (-H) * unitaryEvol H) := by
            simp only [mul_assoc]
        _ = y := by rw [unitaryEvol_neg_mul, one_mul, mul_one]
    rw [hy, mul_assoc]
  have hE : (heisenbergConj H E).comp (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom) =
      (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom).comp E := by
    ext y
    change unitaryEvol H * (E (unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) *
      unitaryEvol H)) * unitaryEvol (-H)) = unitaryEvol H * E y * unitaryEvol (-H)
    have hy : unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) * unitaryEvol H) = y := by
      calc unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) * unitaryEvol H)
          = (unitaryEvol (-H) * unitaryEvol H) * y * (unitaryEvol (-H) * unitaryEvol H) := by
            simp only [mul_assoc]
        _ = y := by rw [unitaryEvol_neg_mul, one_mul, mul_one]
    rw [hy, mul_assoc]
  exact ymDensity_starAlgHom hD hE (T H)

/-- Heisenberg-picture covariance of the QFT two-point function `opTwoPoint`. -/
theorem opTwoPoint_heisenbergConj (R T : B.Alg →L[ℂ] B.Alg) {H : B.Alg} (hH : IsSelfAdjoint H) :
    opTwoPoint (heisenbergConj H R) (heisenbergEvol H hH (T H)) =
      heisenbergEvol H hH (opTwoPoint R (T H)) := by
  have hR : (heisenbergConj H R).comp (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom) =
      (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom).comp R := by
    ext y
    change unitaryEvol H * (R (unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) *
      unitaryEvol H)) * unitaryEvol (-H)) = unitaryEvol H * R y * unitaryEvol (-H)
    have hy : unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) * unitaryEvol H) = y := by
      calc unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) * unitaryEvol H)
          = (unitaryEvol (-H) * unitaryEvol H) * y * (unitaryEvol (-H) * unitaryEvol H) := by
            simp only [mul_assoc]
        _ = y := by rw [unitaryEvol_neg_mul, one_mul, mul_one]
    rw [hy, mul_assoc]
  exact opTwoPoint_starAlgHom hR (T H)

/-- KMS-twisted Dyson-Schwinger equation for the interacting two-point function:
`ω (opTwoPoint (R (L + V)) (U x)) - ω (opTwoPoint (R L) (U x))` equals
`ω (R L (V (R (L + V) (U x))) * σ (star (U x)))`. -/
theorem state_opTwoPoint_dyson_kms_twist (ω : StrongDual ℂ B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    {S Sinv L V : B.Alg →L[ℂ] B.Alg} (U : B.Alg →L[ℂ] B.Alg)
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp L‖ < 1) (hLV : ‖Sinv.comp (L + V)‖ < 1)
    (hKMS : IsKmsAnalyticRange ω σ U) (x : B.Alg) :
    ω (opTwoPoint (markovResolvent S (L + V)) (U x)) -
        ω (opTwoPoint (markovResolvent S L) (U x)) =
      ω (markovResolvent S L (V (markovResolvent S (L + V) (U x))) * σ (star (U x))) := by
  rw [← map_sub, opTwoPoint_dyson_eq hSL hSR hL hLV (U x)]
  exact congrArg (fun T : StrongDual ℂ B.Alg ↦
    T (markovResolvent S L (V (markovResolvent S (L + V) (U x))))) (hKMS x)

/-- A unital `*-endomorphism` `Ψ` intertwines modular maps `σ` and `σ'` when
`σ' (Ψ y) = Ψ (σ y)`. -/
def IsModularIntertwining (Ψ : B.Alg →⋆ₐ[ℂ] B.Alg) (σ σ' : B.Alg →ₗ[ℂ] B.Alg) : Prop :=
  ∀ y : B.Alg, σ' (starAlgHomCLM Ψ y) = starAlgHomCLM Ψ (σ y)

/-- Covariance of the Krein Yang-Mills current `kmsAdOp σ (Φ (U x)) (L (adOp (U x) (A x)))` under
any unital `*-endomorphism` `Ψ` intertwining `(Φ, Φ')`, `(σ, σ')`, `(L, L')`, `(U, U')`, and
`(A, A')`. -/
theorem kreinYMCurrent_starAlgHom {Ψ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {Φ Φ' : B.Alg ≃⋆ₐ[ℂ] B.Alg} {σ σ' : B.Alg →ₗ[ℂ] B.Alg}
    {L L' U U' A A' : B.Alg →L[ℂ] B.Alg}
    (hΦ : (starAlgHomCLM Φ'.toStarAlgHom).comp (starAlgHomCLM Ψ) =
      (starAlgHomCLM Ψ).comp (starAlgHomCLM Φ.toStarAlgHom))
    (hσ : IsModularIntertwining Ψ σ σ')
    (hL : L'.comp (starAlgHomCLM Ψ) = (starAlgHomCLM Ψ).comp L)
    (hU : U'.comp (starAlgHomCLM Ψ) = (starAlgHomCLM Ψ).comp U)
    (hA : A'.comp (starAlgHomCLM Ψ) = (starAlgHomCLM Ψ).comp A) (x : B.Alg) :
    kmsAdOp σ' (Φ' (U' (Ψ x))) (L' (adOp (U' (Ψ x)) (A' (Ψ x)))) =
      Ψ (kmsAdOp σ (Φ (U x)) (L (adOp (U x) (A x)))) := by
  have hΦ' : ∀ y : B.Alg, Φ' (Ψ y) = Ψ (Φ y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hΦ
  have hσ' : ∀ y : B.Alg, σ' (Ψ y) = Ψ (σ y) := hσ
  have hL' : ∀ y : B.Alg, L' (Ψ y) = Ψ (L y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hL
  have hU' : ∀ y : B.Alg, U' (Ψ y) = Ψ (U y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hU
  have hA' : ∀ y : B.Alg, A' (Ψ y) = Ψ (A y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hA
  have had : adOp (U' (Ψ x)) (A' (Ψ x)) = Ψ (adOp (U x) (A x)) := by
    change U' (Ψ x) * A' (Ψ x) - A' (Ψ x) * U' (Ψ x) = Ψ (U x * A x - A x * U x)
    rw [hU', hA', map_sub, map_mul, map_mul]
  rw [had, hL', hU', hΦ']
  change star (Ψ (Φ (U x))) * Ψ (L (adOp (U x) (A x))) -
      Ψ (L (adOp (U x) (A x))) * σ' (star (Ψ (Φ (U x)))) =
    Ψ (star (Φ (U x)) * L (adOp (U x) (A x)) -
      L (adOp (U x) (A x)) * σ (star (Φ (U x))))
  rw [← map_star Ψ, hσ', map_sub, map_mul, map_mul]

/-- Energy conservation as an RG fixed point (`rgBeta (heisenbergEvol H hH) (adOp H) = 0`). -/
theorem rgBeta_heisenbergEvol_adOp {H : B.Alg} (hH : IsSelfAdjoint H) :
    rgBeta (heisenbergEvol H hH).toStarAlgHom (adOp H) = 0 := by
  rw [rgBeta_adOp, show H - (heisenbergEvol H hH).toStarAlgHom H = 0 by
    change H - heisenbergEvol H hH H = 0
    rw [heisenbergEvol_self hH, sub_self]]
  ext x
  change (0 : B.Alg) * heisenbergEvol H hH x - heisenbergEvol H hH x * (0 : B.Alg) = 0
  simp

/-- For any faithful functional `ω`, any two modular maps `σ₁, σ₂` satisfying
`IsKmsAnalyticRange ω σ₁ U` and `IsKmsAnalyticRange ω σ₂ U` agree on `star (U x)`. -/
theorem kms_modular_unique_of_faithful (ω : StrongDual ℂ B.Alg) (σ₁ σ₂ : B.Alg →ₗ[ℂ] B.Alg)
    (U : B.Alg →L[ℂ] B.Alg) (hω_faith : IsFaithfulState ω)
    (h1 : IsKmsAnalyticRange ω σ₁ U) (h2 : IsKmsAnalyticRange ω σ₂ U) (x : B.Alg) :
    σ₁ (star (U x)) = σ₂ (star (U x)) := by
  let d : B.Alg := σ₁ (star (U x)) - σ₂ (star (U x))
  have hωd : ω (star d * d) = 0 := by
    dsimp only [d]
    rw [mul_sub, map_sub]
    have e1 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star (σ₁ (star (U x)) - σ₂ (star (U x)))))
      (h1 x)
    have e2 := congrArg (fun T : StrongDual ℂ B.Alg ↦ T (star (σ₁ (star (U x)) - σ₂ (star (U x)))))
      (h2 x)
    change ω (star (U x) * star (σ₁ (star (U x)) - σ₂ (star (U x)))) =
      ω (star (σ₁ (star (U x)) - σ₂ (star (U x))) * σ₁ (star (U x))) at e1
    change ω (star (U x) * star (σ₁ (star (U x)) - σ₂ (star (U x)))) =
      ω (star (σ₁ (star (U x)) - σ₂ (star (U x))) * σ₂ (star (U x))) at e2
    rw [← e1, ← e2, sub_self]
  exact sub_eq_zero.mp (star_mul_self_eq_zero.mp (hω_faith _ (star_mul_self_nonneg d) hωd))

/-- `kmsAdOp σ (Φ (A x))` annihilates `L (adOp (U x) (A x))` for every `x`. -/
def IsKreinOpYMCoupledStationary (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
    (L U A : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ x : B.Alg, kmsAdOp σ (Φ (A x)) (L (adOp (U x) (A x))) = 0

/-- Every `BoundedSystem` has a non-flat solution `(ω, Φ, σ, U, A)` of both coupled `L = 1`
Yang-Mills Euler-Lagrange equations (`ym_krein_coupled_euler_lagrange`) with nontrivial involutive
`ω`-preserving symmetry `Φ` (`Φ (U x) ≠ U x`), where its Krein action vanishes
(`ym_krein_stationary_implies_null`), yet at `x` its field strength and Euclidean Yang-Mills action
are nonzero and Euclidean stationarity `IsEuclYMStationary σ U A` fails
(`ym_eucl_stationary_iff_flat`). -/
theorem exists_nonflat_krein_ym_stationary :
    ∃ (ω : StrongDual ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (σ : B.Alg →ₗ[ℂ] B.Alg)
      (U A : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      ω 1 = 1 ∧
      IsHermitianFunctional ω ∧
      IsFaithfulState ω ∧
      Φ.symm = Φ ∧
      Φ (U x) ≠ U x ∧
      ω.comp (starAlgHomCLM Φ.toStarAlgHom) = ω ∧
      IsKmsAnalyticRange ω σ U ∧
      IsPhiSigmaEquivRange Φ σ U ∧
      IsKmsAnalyticRange ω σ A ∧
      IsPhiSigmaEquivRange Φ σ A ∧
      IsKreinOpYMStationary Φ σ 1 U A ∧
      IsKreinOpYMCoupledStationary Φ σ 1 U A ∧
      ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1)) = 0 ∧
      adOp (U x) (A x) ≠ 0 ∧
      fieldStrength (adOp (U x)) (leftMulCLM (A x)) ≠ 0 ∧
      ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) *
          fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) ≠ 0 ∧
      ¬ IsEuclYMStationary σ U A := by
  rcases B.exists_sym_kms_krein_pair with
    ⟨ω, Φ, σ, U, A, x, hω1, hω_herm, hω_faith, hΦinv, hΦne, hωΦ, hKMS_U, hΦσ_U,
      hKMS_A, hΦσ_A, horth, had_ne⟩
  have hstat_U : IsKreinOpYMStationary Φ σ 1 U A := fun y ↦ by
    change star (Φ (U y)) * adOp (U y) (A y) - adOp (U y) (A y) * σ (star (Φ (U y))) = 0
    rw [(horth y).1, (horth y).2.1, sub_self]
  have hstat_A : IsKreinOpYMCoupledStationary Φ σ 1 U A := fun y ↦ by
    change star (Φ (A y)) * adOp (U y) (A y) - adOp (U y) (A y) * σ (star (Φ (A y))) = 0
    rw [(horth y).2.2.1, (horth y).2.2.2, sub_self]
  have hnull_x :
      ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) *
          Φ (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1)) = 0 :=
    ym_krein_stationary_implies_null ω Φ σ 1 U A hΦinv hKMS_U hΦσ_U hstat_U x
  have hF_x : fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1 = adOp (U x) (A x) := by
    change (U x * (A x * 1) - (A x * 1) * U x) - A x * (U x * 1 - 1 * U x) =
      U x * A x - A x * U x
    simp
  have hF_ne : fieldStrength (adOp (U x)) (leftMulCLM (A x)) ≠ 0 := by
    intro h0
    have h01 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) h0
    rw [hF_x, zero_apply] at h01
    exact had_ne h01
  have heucl_ne :
      ω (star (fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) *
          fieldStrength (adOp (U x)) (leftMulCLM (A x)) 1) ≠ 0 := by
    rw [hF_x]
    intro h0
    exact had_ne (star_mul_self_eq_zero.mp (hω_faith _ (star_mul_self_nonneg _) h0))
  have hnot_eucl : ¬ IsEuclYMStationary σ U A := fun heucl ↦
    had_ne ((ym_eucl_stationary_iff_flat ω σ U A hKMS_U hω_faith).mp heucl x)
  exact ⟨ω, Φ, σ, U, A, x, hω1, hω_herm, hω_faith, hΦinv, hΦne, hωΦ, hKMS_U, hΦσ_U,
    hKMS_A, hΦσ_A, hstat_U, hstat_A, hnull_x, had_ne, hF_ne, heucl_ne, hnot_eucl⟩

end UnifiedCoupling
