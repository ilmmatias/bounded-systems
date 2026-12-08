module

public import BoundedSystem.QuantumMechanics
public import BoundedSystem.InnerFluctuations

/-!
This module derives noncommutative Connes spectral metric geometry, horizon capacity bounds,
and Doob-Schur diffusion geometry for a `BoundedSystem`:

- GNS Lipschitz seminorm `lipNorm ω₀ δ a = Real.sqrt (gnsNormSq ω₀ (δ a))` for a reference state
  `ω₀` and bounded linear generator `δ : B.Alg →L[ℂ] B.Alg`, and Connes spectral distance
  `spectralDist ω₀ δ ω φ` between states `ω` and `φ`, satisfying metric axioms, separation bounds,
  and automorphism invariance.
- `exists_unit_spectralDist_separation` constructs two distinct states separated by spectral
  distance at least `1` with respect to an internal derivation generator.
- `exists_full_gns_backreaction_horizon_and_dim_flow_witness` pairs full-GNS inner-fluctuation
  back-reaction with horizon capacity saturation, spectral-dimension growth, and modular
  inverse-temperature decrease.
- `exists_doob_schur_diffusion_geometry_witness` combines the Doob-Schur diffusion metric witness
  with full-GNS horizon capacity and spectral-dimension flow.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section SpectralGeometry

variable {B : BoundedSystem.{u}}

/-- GNS Lipschitz seminorm `Real.sqrt (gnsNormSq ω₀ (δ a))` induced by a reference state `ω₀` and a
bounded linear generator `δ : B.Alg →L[ℂ] B.Alg`. -/
noncomputable def lipNorm (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg) (a : B.Alg) : ℝ :=
  Real.sqrt (gnsNormSq ω₀ (δ a))

theorem lipNorm_nonneg (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg) (a : B.Alg) :
    0 ≤ lipNorm ω₀ δ a :=
  Real.sqrt_nonneg _

theorem lipNorm_zero (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg) :
    lipNorm ω₀ δ 0 = 0 := by
  unfold lipNorm gnsNormSq
  rw [map_zero, star_zero, mul_zero, map_zero, Complex.zero_re, Real.sqrt_zero]

theorem lipNorm_one (ω₀ : B.Alg →ₚ[ℂ] ℂ) {δ : B.Alg →L[ℂ] B.Alg} (hδ1 : δ 1 = 0) :
    lipNorm ω₀ δ 1 = 0 := by
  unfold lipNorm gnsNormSq
  rw [hδ1, star_zero, mul_zero, map_zero, Complex.zero_re, Real.sqrt_zero]

theorem lipNorm_neg (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg) (a : B.Alg) :
    lipNorm ω₀ δ (-a) = lipNorm ω₀ δ a := by
  unfold lipNorm gnsNormSq
  rw [map_neg, star_neg, neg_mul_neg]

/-- Connes spectral distance `sup { ‖ω a - φ a‖ | lipNorm ω₀ δ a ≤ 1 }` between states `ω` and `φ`
with respect to a reference state `ω₀` and bounded linear generator `δ`. -/
noncomputable def spectralDist (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg)
    (ω φ : B.Alg →ₚ[ℂ] ℂ) : ENNReal :=
  ⨆ (a : B.Alg), ⨆ (_ : lipNorm ω₀ δ a ≤ 1), ENNReal.ofReal ‖ω a - φ a‖

theorem spectralDist_self (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) :
    spectralDist ω₀ δ ω ω = 0 := by
  unfold spectralDist
  apply le_antisymm
  · exact iSup_le fun a ↦ iSup_le fun _ ↦ by simp
  · exact bot_le

theorem spectralDist_symm (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg)
    (ω φ : B.Alg →ₚ[ℂ] ℂ) :
    spectralDist ω₀ δ ω φ = spectralDist ω₀ δ φ ω := by
  unfold spectralDist
  congr 1; ext a; congr 1; ext _
  rw [norm_sub_rev]

theorem spectralDist_triangle (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg)
    (ω φ ψ : B.Alg →ₚ[ℂ] ℂ) :
    spectralDist ω₀ δ ω ψ ≤ spectralDist ω₀ δ ω φ + spectralDist ω₀ δ φ ψ := by
  unfold spectralDist
  refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
  have htri : ‖ω a - ψ a‖ ≤ ‖ω a - φ a‖ + ‖φ a - ψ a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h1 : ENNReal.ofReal ‖ω a - φ a‖ ≤
      ⨆ (b : B.Alg), ⨆ (_ : lipNorm ω₀ δ b ≤ 1), ENNReal.ofReal ‖ω b - φ b‖ :=
    le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  have h2 : ENNReal.ofReal ‖φ a - ψ a‖ ≤
      ⨆ (b : B.Alg), ⨆ (_ : lipNorm ω₀ δ b ≤ 1), ENNReal.ofReal ‖φ b - ψ b‖ :=
    le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  calc ENNReal.ofReal ‖ω a - ψ a‖
      ≤ ENNReal.ofReal (‖ω a - φ a‖ + ‖φ a - ψ a‖) := ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal ‖ω a - φ a‖ + ENNReal.ofReal ‖φ a - ψ a‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := add_le_add h1 h2

/-- Any element `a` with `0 < lipNorm ω₀ δ a` lower-bounds `spectralDist ω₀ δ ω φ` by
`‖ω a - φ a‖ / lipNorm ω₀ δ a`. -/
theorem ofReal_div_lipNorm_le_spectralDist (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg)
    (ω φ : B.Alg →ₚ[ℂ] ℂ) {a : B.Alg} (ha : 0 < lipNorm ω₀ δ a) :
    ENNReal.ofReal (‖ω a - φ a‖ / lipNorm ω₀ δ a) ≤ spectralDist ω₀ δ ω φ := by
  let c : ℝ := (lipNorm ω₀ δ a)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr ha
  let b : B.Alg := (c : ℂ) • a
  have hb_lip : lipNorm ω₀ δ b ≤ 1 := by
    unfold lipNorm gnsNormSq; dsimp only [b]
    rw [map_smul, star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Real.sqrt_mul (mul_self_nonneg c),
      Real.sqrt_mul_self hc_pos.le]
    change c * lipNorm ω₀ δ a ≤ 1
    dsimp only [c]; rw [inv_mul_cancel₀ ha.ne']
  have hval : ‖ω b - φ b‖ = ‖ω a - φ a‖ / lipNorm ω₀ δ a := by
    dsimp only [b]
    rw [map_smul, map_smul, ← smul_sub, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, div_eq_inv_mul]
  rw [← hval]
  exact le_iSup_of_le b (le_iSup_of_le hb_lip le_rfl)

/-- If `lipNorm ω₀ δ a = 0` and `ω a ≠ φ a`, then `spectralDist ω₀ δ ω φ = ⊤`. -/
theorem spectralDist_eq_top_of_ker_ne (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg)
    (ω φ : B.Alg →ₚ[ℂ] ℂ) {a : B.Alg} (hker : lipNorm ω₀ δ a = 0) (hne : ω a ≠ φ a) :
    spectralDist ω₀ δ ω φ = ⊤ := by
  rw [eq_top_iff]
  have hpos : 0 < ‖ω a - φ a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ENNReal.le_of_forall_pos_le_add fun ε _ _ ↦ ?_
  by_contra hlt
  push Not at hlt
  have hfin : spectralDist ω₀ δ ω φ ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt le_self_add hlt)
  let M : ℝ := (spectralDist ω₀ δ ω φ).toReal + 1
  have hM_pos : 0 < M := by positivity
  let t : ℝ := M / ‖ω a - φ a‖
  have ht_pos : 0 < t := div_pos hM_pos hpos
  let b : B.Alg := (t : ℂ) • a
  have hb_lip : lipNorm ω₀ δ b ≤ 1 := by
    unfold lipNorm gnsNormSq; dsimp only [b]
    rw [map_smul, star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Real.sqrt_mul (mul_self_nonneg t),
      Real.sqrt_mul_self ht_pos.le]
    change t * lipNorm ω₀ δ a ≤ 1
    rw [hker, mul_zero]; norm_num
  have hle : ENNReal.ofReal ‖ω b - φ b‖ ≤ spectralDist ω₀ δ ω φ :=
    le_iSup_of_le b (le_iSup_of_le hb_lip le_rfl)
  have hval : ‖ω b - φ b‖ = M := by
    dsimp only [b]
    rw [map_smul, map_smul, ← smul_sub, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le]
    dsimp only [t]; exact div_mul_cancel₀ M hpos.ne'
  rw [hval] at hle
  have hle_real : M ≤ (spectralDist ω₀ δ ω φ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  linarith

/-- Any element `a` separating `ω` and `φ` forces `0 < spectralDist ω₀ δ ω φ`. -/
theorem spectralDist_pos_of_posMap_ne (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg)
    (ω φ : B.Alg →ₚ[ℂ] ℂ) {a : B.Alg} (hne : ω a ≠ φ a) :
    0 < spectralDist ω₀ δ ω φ := by
  by_cases hker : lipNorm ω₀ δ a = 0
  · rw [spectralDist_eq_top_of_ker_ne ω₀ δ ω φ hker hne]; exact ENNReal.zero_lt_top
  · have hlip : 0 < lipNorm ω₀ δ a := lt_of_le_of_ne (lipNorm_nonneg ω₀ δ a) (Ne.symm hker)
    have hpos : 0 < ‖ω a - φ a‖ / lipNorm ω₀ δ a :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hlip
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos)
      (ofReal_div_lipNorm_le_spectralDist ω₀ δ ω φ hlip)

/-- Automorphism covariance of `spectralDist` when `Φ` preserves `ω₀` and intertwines `δ` and
`δ'`. -/
theorem spectralDist_aut_of_intertwine (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    {ω₀ : B.Alg →ₚ[ℂ] ℂ} {δ δ' : B.Alg →L[ℂ] B.Alg}
    (hω₀ : pullbackPosMap Φ.toStarAlgHom ω₀ = ω₀)
    (hinter : δ'.comp (starAlgHomCLM Φ.toStarAlgHom) = (starAlgHomCLM Φ.toStarAlgHom).comp δ)
    (ω φ : B.Alg →ₚ[ℂ] ℂ) :
    spectralDist ω₀ δ (pullbackPosMap Φ.toStarAlgHom ω) (pullbackPosMap Φ.toStarAlgHom φ) =
      spectralDist ω₀ δ' ω φ := by
  have hinter' : ∀ a : B.Alg, δ' (Φ a) = Φ (δ a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hinter
  unfold spectralDist
  apply le_antisymm
  · refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    have ha' : lipNorm ω₀ δ' (Φ a) ≤ 1 := by
      unfold lipNorm at *
      rw [hinter' a]
      change Real.sqrt (gnsNormSq ω₀ (Φ.toStarAlgHom (δ a))) ≤ 1
      rw [gnsNormSq_starAlgHom_of_invariant hω₀]
      exact ha
    exact le_iSup_of_le (Φ a) (le_iSup_of_le ha' le_rfl)
  · refine iSup_le fun b ↦ iSup_le fun hb ↦ ?_
    have hb' : lipNorm ω₀ δ (Φ.symm b) ≤ 1 := by
      unfold lipNorm at *
      have h1 : δ' b = Φ.toStarAlgHom (δ (Φ.symm b)) := by simpa using hinter' (Φ.symm b)
      rw [h1, gnsNormSq_starAlgHom_of_invariant hω₀] at hb
      exact hb
    refine le_iSup_of_le (Φ.symm b) (le_iSup_of_le hb' ?_)
    simp only [pullbackPosMap_apply, StarAlgEquiv.toStarAlgHom_apply,
      StarAlgEquiv.apply_symm_apply, le_refl]

/-- Lower bound `1 ≤ spectralDist ω₀ δ ω φ` from an element `a` with `lipNorm ω₀ δ a ≤ 1` and
`1 ≤ ‖ω a - φ a‖`. -/
theorem one_le_spectralDist_of_lipNorm_le (ω₀ : B.Alg →ₚ[ℂ] ℂ) (δ : B.Alg →L[ℂ] B.Alg)
    (ω φ : B.Alg →ₚ[ℂ] ℂ) {a : B.Alg} (hlip : lipNorm ω₀ δ a ≤ 1) (hsep : 1 ≤ ‖ω a - φ a‖) :
    1 ≤ spectralDist ω₀ δ ω φ :=
  (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hsep).trans
    (le_iSup_of_le a (le_iSup_of_le hlip le_rfl))

end SpectralGeometry

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a normalized state `ω`, two distinct states `φ_plus` and `φ_minus`, and an internal
self-adjoint derivation generator `adOp X` with `1 ≤ spectralDist ω (adOp X) φ_plus φ_minus`. -/
theorem exists_unit_spectralDist_separation :
    ∃ (ω φ_plus φ_minus : B.Alg →ₚ[ℂ] ℂ) (X : B.Alg),
      ω 1 = 1 ∧ φ_plus 1 = 1 ∧ φ_minus 1 = 1 ∧
      IsSelfAdjoint X ∧
      1 ≤ spectralDist ω (adOp X) φ_plus φ_minus := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, rotY, rotZ, X, hω1, _, _, _, _, _, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, _, _, _, _, _, _, _, _, _, _, hωZ⟩
  set Y : B.Alg := rotY X
  set Z : B.Alg := rotZ X
  have hZsq' : Z * Z = 1 := by rwa [hZ_sa.star_eq] at hZsq
  let P : B.Alg := ((2 : ℂ)⁻¹) • (1 + Z)
  let Q : B.Alg := ((2 : ℂ)⁻¹) • (1 - Z)
  have hP_sa : IsSelfAdjoint P := by
    change star (((2 : ℂ)⁻¹) • (1 + Z)) = ((2 : ℂ)⁻¹) • (1 + Z)
    rw [star_smul, star_add, star_one, hZ_sa.star_eq]
    congr 1; simp
  have hQ_sa : IsSelfAdjoint Q := by
    change star (((2 : ℂ)⁻¹) • (1 - Z)) = ((2 : ℂ)⁻¹) • (1 - Z)
    rw [star_smul, star_sub, star_one, hZ_sa.star_eq]
    congr 1; simp
  have hPsq : P * P = P := by
    dsimp only [P]
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hZsq']
    have h2 : (1 + Z) + (Z + 1) = (2 : ℂ) • (1 + Z) := by rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hQsq : Q * Q = Q := by
    dsimp only [Q]
    rw [smul_mul_smul_comm, sub_mul, mul_sub 1, mul_sub Z, one_mul, one_mul, mul_one, hZsq']
    have h2 : (1 - Z) - (Z - 1) = (2 : ℂ) • (1 - Z) := by rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hP : IsProjection P := ⟨by rw [hP_sa.star_eq]; exact hPsq, hP_sa⟩
  have hQ : IsProjection Q := ⟨by rw [hQ_sa.star_eq]; exact hQsq, hQ_sa⟩
  have hωP : ω P = (2 : ℂ)⁻¹ := by
    dsimp only [P]; rw [map_smul, map_add, hω1, hωZ, add_zero, smul_eq_mul, mul_one]
  have hωQ : ω Q = (2 : ℂ)⁻¹ := by
    dsimp only [Q]; rw [map_smul, map_sub, hω1, hωZ, sub_zero, smul_eq_mul, mul_one]
  have hposP : 0 < (ω P).re := by rw [hωP]; norm_num
  have hposQ : 0 < (ω Q).re := by rw [hωQ]; norm_num
  let φ_plus : B.Alg →ₚ[ℂ] ℂ := ludersState ω P hP hposP
  let φ_minus : B.Alg →ₚ[ℂ] ℂ := ludersState ω Q hQ hposQ
  have hPZ : P * Z * P = P := by
    have h1 : P * Z = P := by
      dsimp only [P]; rw [smul_mul_assoc, add_mul, one_mul, hZsq', add_comm]
    rw [h1, hPsq]
  have hQZ : Q * Z * Q = -Q := by
    have h1 : Q * Z = -Q := by
      dsimp only [Q]; rw [smul_mul_assoc, sub_mul, one_mul, hZsq', ← smul_neg, neg_sub]
    rw [h1, neg_mul, hQsq]
  have hφpZ : φ_plus Z = 1 := by
    change (ω P)⁻¹ * ω (star P * Z * P) = 1
    rw [hP_sa.star_eq, hPZ, inv_mul_cancel₀ (by rw [hωP]; norm_num)]
  have hφmZ : φ_minus Z = -1 := by
    change (ω Q)⁻¹ * ω (star Q * Z * Q) = -1
    rw [hQ_sa.star_eq, hQZ, map_neg, mul_neg, inv_mul_cancel₀ (by rw [hωQ]; norm_num)]
  let a : B.Alg := ((2 : ℂ)⁻¹) • Z
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hlip_a : lipNorm ω (adOp X) a ≤ 1 := by
    unfold lipNorm gnsNormSq; dsimp only [a]
    change Real.sqrt (ω (star (X * (((2 : ℂ)⁻¹) • Z) - (((2 : ℂ)⁻¹) • Z) * X) *
      (X * (((2 : ℂ)⁻¹) • Z) - (((2 : ℂ)⁻¹) • Z) * X))).re ≤ 1
    have had : X * (((2 : ℂ)⁻¹) • Z) - (((2 : ℂ)⁻¹) • Z) * X = Complex.I • Y := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hXZ, hZX, neg_smul, sub_neg_eq_add,
        ← two_smul ℂ, smul_smul, smul_smul]
      congr 1; ring
    rw [had, star_smul, smul_mul_smul_comm, hYsq, Complex.star_def, Complex.conj_I,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul, hω1, Complex.one_re, Real.sqrt_one]
  have hsep_a : 1 ≤ ‖φ_plus a - φ_minus a‖ := by
    dsimp only [a]
    rw [map_smul, map_smul, hφpZ, hφmZ, smul_eq_mul, smul_eq_mul, mul_one, mul_neg, mul_one,
      sub_neg_eq_add]
    have h1 : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
    rw [h1, norm_one]
  exact ⟨ω, φ_plus, φ_minus, X, hω1, ludersState_one hP hposP, ludersState_one hQ hposQ,
    hX_sa, one_le_spectralDist_of_lipNorm_le ω (adOp X) φ_plus φ_minus hlip_a hsep_a⟩

private theorem uniform_horizon_sat {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg}
    (hP : IsProjection P) (hpos : 0 < (ω P).re) :
    ((ω P)⁻¹ • P) * P = (ω P)⁻¹ • P ∧
    ω ((ω P)⁻¹ • P) = 1 ∧
    (ω P).re * gnsNormSq ω ((ω P)⁻¹ • P) = 1 := by
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hne : ω P ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hre : ω P = ((ω P).re : ℂ) := by
    have hnn := Complex.le_def.mp (posMap_nonneg ω (by
      simpa only [hP.1] using star_mul_self_nonneg P))
    exact Complex.ext rfl (by simpa [Complex.ofReal_im] using hnn.2.symm)
  have hsupp : ((ω P)⁻¹ • P) * P = (ω P)⁻¹ • P := by
    rw [smul_mul_assoc, hPsq]
  have hnorm : ω ((ω P)⁻¹ • P) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  have hstar : star ((ω P)⁻¹ • P) = (ω P)⁻¹ • P := by
    rw [star_smul, hP.2.star_eq, hre, ← Complex.ofReal_inv, RCLike.star_def, Complex.conj_ofReal]
  have hgn : gnsNormSq ω ((ω P)⁻¹ • P) = (ω P).re⁻¹ := by
    change (ω (star ((ω P)⁻¹ • P) * ((ω P)⁻¹ • P))).re = (ω P).re⁻¹
    rw [hstar, smul_mul_smul_comm, hPsq, map_smul, smul_eq_mul,
      mul_assoc, inv_mul_cancel₀ hne, mul_one, hre, ← Complex.ofReal_inv]; simp [Complex.ofReal_re]
  exact ⟨hsupp, hnorm, by rw [hgn, mul_inv_cancel₀ (ne_of_gt hpos)]⟩

/-- Full-GNS inner-fluctuation back-reaction witness pairing resolvent dressing with horizon
capacity saturation, spectral-dimension growth, and modular inverse-temperature decrease. -/
theorem exists_full_gns_backreaction_horizon_and_dim_flow_witness :
    ∃ (ω ψ_A : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (E : B.Alg →ₚ[ℂ] B.Alg)
      (T : B.Alg →L[ℂ] B.Alg) (P : B.Alg)
      (R_D R_A A M : ω.GNS →L[ℂ] ω.GNS),
      ω 1 = 1 ∧ ψ_A 1 = 1 ∧ ψ_A ≠ ω ∧
      ¬ Function.Surjective α ∧
      E 1 = 1 ∧ posMapEndComp E (starAlgHomPosMap α) = starAlgHomPosMap (StarAlgHom.id ℂ B.Alg) ∧
      B.rgPullback E ω = ω ∧
      1 < (ω (T 1)).re ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧
      B.resolventState ω R_D = ω ∧
      IsSelfAdjoint A ∧
      M.comp (1 + A.comp R_D) = 1 ∧ (1 + A.comp R_D).comp M = 1 ∧
      R_A = B.connesFluctResolvent ω R_D A ∧
      ‖R_D‖ < ‖R_A‖ ∧
      ψ_A = B.resolventState ω R_A ∧
      ((ω P)⁻¹ • P) * P = (ω P)⁻¹ • P ∧ ω ((ω P)⁻¹ • P) = 1 ∧
      ((ψ_A P)⁻¹ • P) * P = (ψ_A P)⁻¹ • P ∧ ψ_A ((ψ_A P)⁻¹ • P) = 1 ∧
      (ω P).re * gnsNormSq ω ((ω P)⁻¹ • P) = 1 ∧
      (ψ_A P).re * gnsNormSq ψ_A ((ψ_A P)⁻¹ • P) = 1 ∧
      gnsNormSq ψ_A ((ψ_A P)⁻¹ • P) < gnsNormSq ω ((ω P)⁻¹ • P) ∧
      0 < B.spectralDim T P ω ∧
      B.spectralDim T P ω < B.spectralDim T P ψ_A ∧
      0 < B.modularBeta P ψ_A ∧
      B.modularBeta P ψ_A < B.modularBeta P ω := by
  rcases B.exists_full_gns_inner_fluctuation_backreaction_witness with
    ⟨ω, ψ_A, α, E, T, P, _, R_D, R_A, _, _, A, M,
      hω1, hα_ns, hE1, hE_left, hω_fix, hT_norm, _, _, hP, hP0, hP1,
      hωP_pos, _, _, hRD_sa, hRD_inj, _, hRD_st, _, _, _, _, _, _, _, _, _, _,
      hA_sa, hML, hMR, hRA_eq, _, _, _, _, _, hnorm_lt, _, _, hψA_eq, hψA1, hψA_ne,
      hωP_lt_ψAP, hψAP_lt_ψAQ, _, hdim_pos, hdim_lt, hbeta_pos, hbeta_lt⟩
  have hψAP_pos : 0 < (ψ_A P).re := lt_trans hωP_pos hωP_lt_ψAP
  rcases B.uniform_horizon_sat hP hωP_pos with ⟨hsupp_ω, hnorm_ω, hsat_ω⟩
  rcases B.uniform_horizon_sat hP hψAP_pos with ⟨hsupp_A, hnorm_A, hsat_A⟩
  have hω_inv : gnsNormSq ω ((ω P)⁻¹ • P) = (ω P).re⁻¹ := by
    have h := congrArg (fun x ↦ (ω P).re⁻¹ * x) hsat_ω
    simpa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hωP_pos)] using h
  have hψ_inv : gnsNormSq ψ_A ((ψ_A P)⁻¹ • P) = (ψ_A P).re⁻¹ := by
    have h := congrArg (fun x ↦ (ψ_A P).re⁻¹ * x) hsat_A
    simpa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hψAP_pos)] using h
  have hcap_lt : gnsNormSq ψ_A ((ψ_A P)⁻¹ • P) < gnsNormSq ω ((ω P)⁻¹ • P) := by
    rw [hψ_inv, hω_inv]
    exact inv_strictAnti₀ hωP_pos hωP_lt_ψAP
  exact ⟨ω, ψ_A, α, E, T, P, R_D, R_A, A, M,
    hω1, hψA1, hψA_ne, hα_ns, hE1, hE_left, hω_fix, hT_norm, hP, hP0, hP1,
    hRD_sa, hRD_inj, hRD_st, hA_sa, hML, hMR, hRA_eq, hnorm_lt, hψA_eq,
    hsupp_ω, hnorm_ω, hsupp_A, hnorm_A, hsat_ω, hsat_A, hcap_lt,
    hdim_pos, hdim_lt, hbeta_pos, hbeta_lt⟩

/-- Combined Doob-Schur diffusion geometry witness pairing non-commuting Doob metric deformation
with full-GNS horizon capacity and spectral-dimension flow on a common projection `P`. -/
theorem exists_doob_schur_diffusion_geometry_witness :
    ∃ (P : B.Alg) (ω ψ_A : B.Alg →ₚ[ℂ] ℂ) (P_d L_d T : B.Alg →L[ℂ] B.Alg),
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      ω 1 = 1 ∧ ψ_A 1 = 1 ∧ ψ_A ≠ ω ∧
      P_d 1 = 1 ∧ L_d = P_d - 1 ∧ L_d 1 = 0 ∧
      Ring.inverse (1 + P) * (1 + P) = 1 ∧ (1 + P) * Ring.inverse (1 + P) = 1 ∧
      B.doobGen L_d (1 + P) 1 = 0 ∧
      (B.doobNormSim P_d (1 + P) - 1) 1 = 0 ∧
      (0 : B.Alg) ≤ B.genCarreDuChamp L_d P ∧
      0 < (B.diffMetric ω L_d P).re ∧
      B.doobGen L_d (1 + P) ≠ L_d ∧
      B.doobNormSim P_d (1 + P) - 1 ≠ L_d ∧
      1 < (ω (T 1)).re ∧
      (ω P).re * gnsNormSq ω ((ω P)⁻¹ • P) = 1 ∧
      (ψ_A P).re * gnsNormSq ψ_A ((ψ_A P)⁻¹ • P) = 1 ∧
      gnsNormSq ψ_A ((ψ_A P)⁻¹ • P) < gnsNormSq ω ((ω P)⁻¹ • P) ∧
      0 < B.spectralDim T P ω ∧
      B.spectralDim T P ω < B.spectralDim T P ψ_A ∧
      B.modularBeta P ψ_A < B.modularBeta P ω := by
  rcases B.exists_doob_schur_inner_fluctuation_witness with
    ⟨P, _, ω, ψ_A, P_d, L_d, T, _, _, _, _, _,
      hP, hP0, hP1, _, _, _, _, _, _,
      hPd1, hLd_eq, hLd1, hinvL, hinvR, hdg1, hdn1, hcdc_nn, hdm_pos, hdg_ne, hdn_ne,
      hω1, hT_norm, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hψ1, hψne, hωP_lt_ψAP, hψAP_lt_ψAQ, hdim0, hdim_lt, hβ_lt⟩
  have hωP_pos : 0 < (ω P).re := by
    by_contra hle
    push Not at hle
    have hPnn : (0 : B.Alg) ≤ P := by rw [← hP.1]; exact star_mul_self_nonneg P
    have hnn := (Complex.le_def.mp (posMap_nonneg ω hPnn)).1
    have h0 : (ω P).re = 0 := le_antisymm hle hnn
    have hdim_zero : B.spectralDim T P ω = 0 := by
      unfold spectralDim modularBeta
      rw [h0, div_zero, Real.log_zero, div_zero]
    linarith
  have hψAP_pos : 0 < (ψ_A P).re := lt_trans hωP_pos hωP_lt_ψAP
  rcases B.uniform_horizon_sat hP hωP_pos with ⟨_, _, hsat_ω⟩
  rcases B.uniform_horizon_sat hP hψAP_pos with ⟨_, _, hsat_A⟩
  have hω_inv : gnsNormSq ω ((ω P)⁻¹ • P) = (ω P).re⁻¹ := by
    have h := congrArg (fun x ↦ (ω P).re⁻¹ * x) hsat_ω
    simpa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hωP_pos)] using h
  have hψ_inv : gnsNormSq ψ_A ((ψ_A P)⁻¹ • P) = (ψ_A P).re⁻¹ := by
    have h := congrArg (fun x ↦ (ψ_A P).re⁻¹ * x) hsat_A
    simpa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hψAP_pos)] using h
  have hcap_lt : gnsNormSq ψ_A ((ψ_A P)⁻¹ • P) < gnsNormSq ω ((ω P)⁻¹ • P) := by
    rw [hψ_inv, hω_inv]
    exact inv_strictAnti₀ hωP_pos hωP_lt_ψAP
  exact ⟨P, ω, ψ_A, P_d, L_d, T, hP, hP0, hP1, hω1, hψ1, hψne,
    hPd1, hLd_eq, hLd1, hinvL, hinvR, hdg1, hdn1, hcdc_nn, hdm_pos, hdg_ne, hdn_ne,
    hT_norm, hsat_ω, hsat_A, hcap_lt, hdim0, hdim_lt, hβ_lt⟩

end BoundedSystem
