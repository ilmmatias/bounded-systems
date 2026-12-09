module

public import BoundedSystem.GeneralRelativity

/-!
This module develops renormalization group-related operators and Lyapunov balance for any
`BoundedSystem`:

- Scale-defect operator `rgBeta α L = L ∘ α - α ∘ L` for a unital `*-endomorphism`
  `α : B.Alg →⋆ₐ[ℂ] B.Alg` and linear operator `L : B.Alg →L[ℂ] B.Alg`, proving the fixed-point
  criterion (`rgBeta_eq_zero_iff`), the scale-composition 1-cocycle law (`rgBeta_comp`), Weyl
  linearity (`rgBeta_add`, `rgBeta_neg`, `invMetricOp_add`), `*-endomorphism` covariance
  (`rgBeta_starAlgHom`), and formulas on `leftMulCLM` and `adOp`.
- Scale covariance of `invMetricOp` and `lyapunovOp` at RG fixed points (`rgBeta α L = 0`).
- `exists_scale_endomorphism_rg_witness` exhibits a non-surjective unital `*-endomorphism` `α`
  together with a nonzero conservative fixed point `Lfp` (`Lfp 1 = 0`, `Lfp ≠ 0`,
  `rgBeta α Lfp = 0`) and a conservative running inner derivation `L` (`L 1 = 0`, `rgBeta α L ≠ 0`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralRGFlow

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

theorem lyapunovOp_zero_of_ker {L : B.Alg →L[ℂ] B.Alg} {x : B.Alg} (hx : L x = 0) :
    lyapunovOp L x = 0 := by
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

end GeneralRGFlow

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a non-surjective unital `*-endomorphism` `α` together with a
nonzero conservative fixed point `Lfp` (`Lfp 1 = 0`, `Lfp ≠ 0`, `rgBeta α Lfp = 0`) and a
conservative running inner derivation `L` (`L 1 = 0`, `rgBeta α L ≠ 0`). -/
theorem exists_scale_endomorphism_rg_witness :
    ∃ (α : B.Alg →⋆ₐ[ℂ] B.Alg) (Lfp L : B.Alg →L[ℂ] B.Alg),
      ¬ Function.Surjective α ∧
      Lfp 1 = 0 ∧ Lfp ≠ 0 ∧ rgBeta α Lfp = 0 ∧
      L 1 = 0 ∧ rgBeta α L ≠ 0 := by
  rcases B.exists_proper_starAlgHom with ⟨α, hnot_surj⟩
  let Lfp : B.Alg →L[ℂ] B.Alg := starAlgHomCLM α - (1 : B.Alg →L[ℂ] B.Alg)
  have hLfp1 : Lfp 1 = 0 := by
    change α 1 - 1 = 0
    rw [map_one, sub_self]
  have hLfp_ne : Lfp ≠ 0 := by
    intro h0
    apply hnot_surj
    intro u
    refine ⟨u, ?_⟩
    have h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T u) h0
    change α u - u = 0 at h
    exact sub_eq_zero.mp h
  have hLfp_fix : rgBeta α Lfp = 0 := by
    ext x
    change (α (α x) - α x) - α (α x - x) = 0
    rw [map_sub, sub_self]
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
  rcases hex_u with ⟨u, hu_beta⟩
  have hL1 : adOp u 1 = 0 := by
    change u * 1 - 1 * u = 0
    rw [mul_one, one_mul, sub_self]
  exact ⟨α, Lfp, adOp u, hnot_surj, hLfp1, hLfp_ne, hLfp_fix, hL1, hu_beta⟩

end BoundedSystem
