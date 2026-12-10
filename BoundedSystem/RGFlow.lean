module

public import BoundedSystem.GeneralRelativity

/-!
This module develops renormalization group operators and Lyapunov balance for any `BoundedSystem`:

- Scale-defect operator `rgBeta α L = L ∘ α - α ∘ L` for a unital `*-endomorphism`
  `α : B.Alg →⋆ₐ[ℂ] B.Alg` and linear operator `L : B.Alg →L[ℂ] B.Alg`, proving the fixed-point
  criterion (`rgBeta_eq_zero_iff`), the scale-composition 1-cocycle law (`rgBeta_comp`), Weyl
  linearity (`rgBeta_add`, `rgBeta_neg`, `invMetricOp_add`), `*-endomorphism` covariance
  (`rgBeta_starAlgHom`), and formulas on `leftMulCLM` and `adOp`.
- Scale covariance of `invMetricOp` and `lyapunovOp` at RG fixed points (`rgBeta α L = 0`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section RGFlow

variable {B : BoundedSystem.{u}}

/-- Scale-defect operator `L ∘ α - α ∘ L` measuring failure of `L` to intertwine a unital
`*-endomorphism` `α`. -/
noncomputable def rgBeta (α : B.Alg →⋆ₐ[ℂ] B.Alg) (L : B.Alg →L[ℂ] B.Alg) :
    B.Alg →L[ℂ] B.Alg :=
  L.comp (starAlgHomCLM α) - (starAlgHomCLM α).comp L

theorem rgBeta_id (L : B.Alg →L[ℂ] B.Alg) :
    rgBeta (StarAlgHom.id ℂ B.Alg) L = 0 := by
  ext x
  change L x - L x = 0
  exact sub_self _

theorem rgBeta_eq_zero_iff (α : B.Alg →⋆ₐ[ℂ] B.Alg) (L : B.Alg →L[ℂ] B.Alg) :
    rgBeta α L = 0 ↔ L.comp (starAlgHomCLM α) = (starAlgHomCLM α).comp L := by
  unfold rgBeta
  exact sub_eq_zero

/-- Scale-composition 1-cocycle law for `rgBeta`. -/
theorem rgBeta_comp (α₁ α₂ : B.Alg →⋆ₐ[ℂ] B.Alg) (L : B.Alg →L[ℂ] B.Alg) :
    rgBeta (α₂.comp α₁) L =
      (rgBeta α₂ L).comp (starAlgHomCLM α₁) + (starAlgHomCLM α₂).comp (rgBeta α₁ L) := by
  ext x
  change L (α₂ (α₁ x)) - α₂ (α₁ (L x)) =
    (L (α₂ (α₁ x)) - α₂ (L (α₁ x))) + α₂ (L (α₁ x) - α₁ (L x))
  rw [map_sub]
  abel

theorem rgBeta_neg (α : B.Alg →⋆ₐ[ℂ] B.Alg) (L : B.Alg →L[ℂ] B.Alg) :
    rgBeta α (-L) = -rgBeta α L := by
  ext x
  change -(L (α x)) - α (-(L x)) = -(L (α x) - α (L x))
  rw [map_neg]
  abel

theorem rgBeta_add (α : B.Alg →⋆ₐ[ℂ] B.Alg) (L₁ L₂ : B.Alg →L[ℂ] B.Alg) :
    rgBeta α (L₁ + L₂) = rgBeta α L₁ + rgBeta α L₂ := by
  ext x
  change (L₁ (α x) + L₂ (α x)) - α (L₁ x + L₂ x) =
    (L₁ (α x) - α (L₁ x)) + (L₂ (α x) - α (L₂ x))
  rw [map_add]
  abel

/-- Covariance of `rgBeta` under any `*-endomorphism` `Φ` intertwining `(α, α')` and `(L, L')`. -/
theorem rgBeta_starAlgHom {Φ α α' : B.Alg →⋆ₐ[ℂ] B.Alg} {L L' : B.Alg →L[ℂ] B.Alg}
    (hα : (starAlgHomCLM α').comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp (starAlgHomCLM α))
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) :
    (rgBeta α' L').comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp (rgBeta α L) := by
  have hα' : ∀ x : B.Alg, α' (Φ x) = Φ (α x) := fun x ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hα
  have hL' : ∀ x : B.Alg, L' (Φ x) = Φ (L x) := fun x ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hL
  ext x
  change L' (α' (Φ x)) - α' (L' (Φ x)) = Φ (L (α x) - α (L x))
  rw [hα' x, hL' (α x), hL' x, hα' (L x), map_sub]

/-- Action of `rgBeta α` on left multiplication `leftMulCLM x`. -/
theorem rgBeta_leftMulCLM (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    rgBeta α (leftMulCLM x) = (leftMulCLM (x - α x)).comp (starAlgHomCLM α) := by
  ext y
  change x * α y - α (x * y) = (x - α x) * α y
  rw [map_mul, sub_mul]

/-- `leftMulCLM x` is an `α`-fixed point if and only if `α x = x`. -/
theorem rgBeta_leftMulCLM_eq_zero_iff (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    rgBeta α (leftMulCLM x) = 0 ↔ α x = x := by
  constructor
  · intro h
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) h
    change x * α 1 - α (x * 1) = 0 at h1
    rw [map_one, mul_one] at h1
    exact (sub_eq_zero.mp h1).symm
  · intro hx
    rw [rgBeta_leftMulCLM, hx, sub_self]
    ext y
    change (0 : B.Alg) * α y = 0
    exact zero_mul _

/-- Action of `rgBeta α` on the inner derivation `adOp x`. -/
theorem rgBeta_adOp (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    rgBeta α (adOp x) = (adOp (x - α x)).comp (starAlgHomCLM α) := by
  ext y
  change (x * α y - α y * x) - α (x * y - y * x) = (x - α x) * α y - α y * (x - α x)
  rw [map_sub, map_mul, map_mul, sub_mul, mul_sub]
  abel

/-- At an RG fixed point (`rgBeta α L = 0`), the inverse metric `invMetricOp L` is `α`-covariant. -/
theorem invMetricOp_of_rgBeta_eq_zero {α : B.Alg →⋆ₐ[ℂ] B.Alg} {L : B.Alg →L[ℂ] B.Alg}
    (hfix : rgBeta α L = 0) (x : B.Alg) :
    invMetricOp L (α x) = α (invMetricOp L x) :=
  invMetricOp_starAlgHom ((rgBeta_eq_zero_iff α L).mp hfix) x

/-- Additivity of `invMetricOp` in the linear operator `L`. -/
theorem invMetricOp_add (L₁ L₂ : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    invMetricOp (L₁ + L₂) x = invMetricOp L₁ x + invMetricOp L₂ x := by
  unfold invMetricOp BoundedSystem.genCarreDuChamp
  change (L₁ (star x * x) + L₂ (star x * x)) - star x * (L₁ x + L₂ x) -
      (L₁ (star x) + L₂ (star x)) * x =
    (L₁ (star x * x) - star x * L₁ x - L₁ (star x) * x) +
    (L₂ (star x * x) - star x * L₂ x - L₂ (star x) * x)
  rw [mul_add, add_mul]
  abel

/-- Lyapunov balance `star (L x) * x + star x * L x` of a linear operator `L`. -/
def lyapunovOp (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  star (L x) * x + star x * L x

theorem lyapunovOp_zero_of_ker {L E : B.Alg →L[ℂ] B.Alg} (hLE : L.comp E = 0) (x : B.Alg) :
    lyapunovOp L (E x) = 0 := by
  have hx : L (E x) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hLE
  unfold lyapunovOp
  rw [hx, star_zero, zero_mul, mul_zero, add_zero]

theorem lyapunovOp_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {L L' : B.Alg →L[ℂ] B.Alg}
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    lyapunovOp L' (Φ x) = Φ (lyapunovOp L x) := by
  have hL' : L' (Φ x) = Φ (L x) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hL
  unfold lyapunovOp
  rw [hL', map_add, map_mul, map_mul, map_star, map_star]

/-- At an RG fixed point (`rgBeta α L = 0`), `lyapunovOp L` is `α`-covariant. -/
theorem lyapunovOp_of_rgBeta_eq_zero {α : B.Alg →⋆ₐ[ℂ] B.Alg} {L : B.Alg →L[ℂ] B.Alg}
    (hfix : rgBeta α L = 0) (x : B.Alg) :
    lyapunovOp L (α x) = α (lyapunovOp L x) :=
  lyapunovOp_starAlgHom ((rgBeta_eq_zero_iff α L).mp hfix) x

/-- Every unital `*-endomorphism` `α : B.Alg →⋆ₐ[ℂ] B.Alg` preserves left-multiplication operator
norms (`‖leftMulCLM (α x)‖ = ‖leftMulCLM x‖`), so RG coarse-graining preserves operator norms
without kernel loss (via `B.starAlgHom_injective`). -/
theorem rg_starAlgHom_leftMul_norm_eq (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    ‖leftMulCLM (α x)‖ = ‖leftMulCLM x‖ := by
  have hlm : ∀ a : B.Alg, ‖leftMulCLM a‖ = ‖a‖ := fun a ↦ by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun y ↦ norm_mul_le a y
    · simpa only [leftMulCLM, ContinuousLinearMap.mul_apply', mul_one, norm_one] using
        (leftMulCLM a).le_opNorm (1 : B.Alg)
  rw [hlm (α x), hlm x]
  exact NonUnitalStarAlgHom.norm_map α.toNonUnitalStarAlgHom (B.starAlgHom_injective α) x

/-- Under any `*-automorphism` `α`, an inner derivation `adOp H` is an RG fixed point
(`rgBeta α.toStarAlgHom (adOp H) = 0`) if and only if `α` shifts `H` by a scalar multiple of `1`
(`α H = H + ψ (α H - H) • 1`), an obstruction forced by `B.trivial_center`. -/
theorem rgBeta_adOp_eq_zero_iff_scalar_shift (α : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    (ψ : StrongDual ℂ B.Alg) (hψ1 : ψ 1 = 1) (H : B.Alg) :
    rgBeta α.toStarAlgHom (adOp H) = 0 ↔ α H = H + ψ (α H - H) • (1 : B.Alg) := by
  constructor
  · intro hfix
    have had : adOp (α H - H) = 0 := by
      ext y
      have h0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (α.symm y)) hfix
      rw [rgBeta_adOp] at h0
      change (H - α H) * α (α.symm y) - α (α.symm y) * (H - α H) = 0 at h0
      rw [α.apply_symm_apply] at h0
      change (α H - H) * y - y * (α H - H) = 0
      have hneg : (α H - H) * y - y * (α H - H) = -((H - α H) * y - y * (H - α H)) := by
        noncomm_ring
      rw [hneg, h0, neg_zero]
    have hshift := (B.trivial_center (α H - H) ψ hψ1).mp had
    exact eq_add_of_sub_eq' hshift
  · intro hshift
    set c : ℂ := ψ (α H - H)
    have hsub : H - α.toStarAlgHom H = (-c) • (1 : B.Alg) := by
      change H - α H = (-c) • (1 : B.Alg)
      rw [hshift, sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
    rw [rgBeta_adOp, hsub]
    ext y
    change ((-c) • (1 : B.Alg)) * α y - α y * ((-c) • (1 : B.Alg)) = 0
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]

/-- Every `BoundedSystem` admits an isometric, non-surjective RG coarse-graining
`α : B.Alg →⋆ₐ[ℂ] B.Alg` together with an observable `x` whose left-multiplication flow has nonzero
scale defect (`rgBeta α (leftMulCLM x) ≠ 0`). -/
theorem exists_proper_isometric_rg_flow :
    ∃ (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg),
      Function.Injective α ∧ ¬ Function.Surjective α ∧
        ‖leftMulCLM (α x)‖ = ‖leftMulCLM x‖ ∧ rgBeta α (leftMulCLM x) ≠ 0 := by
  rcases B.exists_proper_starAlgHom with ⟨α, hnsurj⟩
  have hnotall : ¬ ∀ y : B.Alg, ∃ z : B.Alg, α z = y := hnsurj
  push Not at hnotall
  rcases hnotall with ⟨x, hx⟩
  refine ⟨α, x, B.starAlgHom_injective α, hnsurj, rg_starAlgHom_leftMul_norm_eq α x, ?_⟩
  intro hzero
  have hfix : α x = x := (rgBeta_leftMulCLM_eq_zero_iff α x).mp hzero
  exact hx x hfix

end RGFlow
