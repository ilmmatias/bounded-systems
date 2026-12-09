module

public import BoundedSystem.GeneralRelativity

/-!
This module develops renormalization group-related operators and Lyapunov balance for any
`BoundedSystem`:

- Scale-defect operator `rgBeta α L = L ∘ α - α ∘ L` for a unital `*-endomorphism`
  `α : B.Alg →⋆ₐ[ℂ] B.Alg` and linear operator `L : B.Alg →L[ℂ] B.Alg`, proving the fixed-point
  criterion (`rgBeta_eq_zero_iff`), the scale-composition 1-cocycle law (`rgBeta_comp`), Weyl
  linearity (`rgBeta_add`, `rgBeta_neg`, `invMetricOp_add`), and `*-endomorphism` covariance
  (`rgBeta_starAlgHom`).
- Scale covariance of `invMetricOp` and `lyapunovOp` at RG fixed points (`rgBeta α L = 0`).
- `exists_scale_endomorphism_rg_witness` exhibits a non-surjective unital `*-endomorphism` `α`
  together with a nonzero conservative fixed point `Lfp` (`Lfp 1 = 0`, `Lfp ≠ 0`,
  `rgBeta α Lfp = 0`) and a conservative running operator `L` (`L 1 = 0`, `rgBeta α L ≠ 0`).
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
conservative running operator `L` (`L 1 = 0`, `rgBeta α L ≠ 0`). -/
theorem exists_scale_endomorphism_rg_witness :
    ∃ (α : B.Alg →⋆ₐ[ℂ] B.Alg) (Lfp L : B.Alg →L[ℂ] B.Alg),
      ¬ Function.Surjective α ∧
      Lfp 1 = 0 ∧ Lfp ≠ 0 ∧ rgBeta α Lfp = 0 ∧
      L 1 = 0 ∧ rgBeta α L ≠ 0 := by
  rcases B.exists_proper_starAlgHom with ⟨α, hnot_surj⟩
  have hex_miss : ∃ y : B.Alg, ∀ u : B.Alg, α u ≠ y := by
    by_contra h
    push Not at h
    exact hnot_surj h
  rcases hex_miss with ⟨y, hy⟩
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
  rcases B.exists_square_zero_step with ⟨e, he_ne, hinv, hmul, _⟩
  have hee : e * e = 0 := by
    rw [hinv, sub_mul, one_mul, mul_add, mul_one] at hmul
    have h1 : (1 : B.Alg) - e * e = 1 := by
      have h2 : (1 : B.Alg) + e - (e + e * e) = 1 - e * e := by abel
      rwa [h2] at hmul
    exact sub_eq_self.mp h1
  have hae_ne : α e ≠ 0 := by
    intro h0
    exact he_ne (B.starAlgHom_injective α (h0.trans (map_zero α).symm))
  have hae_sq : α e * α e = 0 := by
    rw [← map_mul, hee, map_zero]
  obtain ⟨g0, _, hg0_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hg0_1 : g0 1 = 1 := by simpa using hg0_one
  let x0 : B.Alg := α e - g0 (α e) • (1 : B.Alg)
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    have hEq : α e = g0 (α e) • (1 : B.Alg) := sub_eq_zero.mp h0
    have hcsq : (g0 (α e) * g0 (α e)) • (1 : B.Alg) = 0 := by
      have h := hae_sq
      rw [hEq, smul_mul_smul_comm, mul_one] at h
      exact h
    have hc0 : g0 (α e) = 0 :=
      mul_self_eq_zero.mp ((smul_eq_zero.mp hcsq).resolve_right one_ne_zero)
    rw [hc0, zero_smul] at hEq
    exact hae_ne hEq
  obtain ⟨g1, _, hg1_x0⟩ := exists_dual_vector ℂ x0 (norm_ne_zero_iff.mpr hx0_ne)
  let φ : StrongDual ℂ B.Alg := g1 - g1 1 • g0
  have hφ1 : φ 1 = 0 := by
    change g1 1 - g1 1 * g0 1 = 0
    rw [hg0_1, mul_one, sub_self]
  have hφae_ne : φ (α e) ≠ 0 := by
    have hEq : φ (α e) = g1 x0 := by
      change g1 (α e) - g1 1 * g0 (α e) = g1 (α e - g0 (α e) • (1 : B.Alg))
      rw [map_sub, map_smul, smul_eq_mul, mul_comm]
    rw [hEq, hg1_x0]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0_ne)
  let L : B.Alg →L[ℂ] B.Alg := ((φ (α e))⁻¹ • φ).smulRight y
  have hL1 : L 1 = 0 := by
    change ((φ (α e))⁻¹ * φ 1) • y = 0
    rw [hφ1, mul_zero, zero_smul]
  have hLae : L (α e) = y := by
    change ((φ (α e))⁻¹ * φ (α e)) • y = y
    rw [inv_mul_cancel₀ hφae_ne, one_smul]
  refine ⟨α, Lfp, L, hnot_surj, hLfp1, hLfp_ne, hLfp_fix, hL1, ?_⟩
  intro hbeta0
  have heq : L (α e) = α (L e) :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T e) ((rgBeta_eq_zero_iff α L).mp hbeta0)
  rw [hLae] at heq
  exact hy (L e) heq.symm

end BoundedSystem
