module

public import BoundedSystem.QuantumFieldTheory
public import BoundedSystem.InnerFluctuations

/-!
This module develops algebraic spacetime geometry, unitary gauge invariance, causal focusing,
holographic horizon capacity bounds, and quadratic GNS seminorm thermodynamics for any
`BoundedSystem`:

- Unitary conjugation `U * x * star U` is isometric for `star U * U = 1` and preserves `ω`,
  `gnsNormSq ω`, `hsDistSq ω`, and `projectionEntropy ω` for `U ∈ stateCentralizer ω`.
- The commutator Lipschitz seminorm `lipNorm D a = ‖adOp D a‖` induces the Connes spectral extended
  pseudometric `spectralDist ω D ρ₁ ρ₂ : ENNReal` and its reference-scaled form
  `relSpectralDist ω D D₀ ρ₁ ρ₂` (taking value `⊤` whenever the commutant of `D` separates states),
  invariant under centralizer unitaries and monotone under `ω`-preserving `*-endomorphisms` and
  `scaleShift s₁ s₂`.
- Causal focusing (`exists_dir_causalFocusingDefect_pos`), horizon capacity bound
  `1 ≤ (ω P).re * gnsNormSq ω ρ`, quadratic GNS seminorm expansion `gnsNormSq_add_eq`,
  off-fixed-point RG horizon-capacity running (`exists_rg_horizon_capacity_flow_witness`), finite
  anisotropic RG scale-metric (`exists_anisotropic_rg_scale_metric_witness`), the diagonal
  Christensen–Ivan spectral-geometry horizon witness scoped to `H_diag ⊂ ω.GNS`
  (`exists_spectral_geometry_rg_horizon_witness`), horizon-capacity vs spectral-dimension
  back-reaction monotonicity (`horizon_capacity_spectralDim_anti_of_weight_lt`), alongside full-GNS
  back-reaction and `scaleShift` dimensional-flow horizon witnesses
  (`exists_full_gns_backreaction_horizon_and_dim_flow_witness`,
  `exists_scaleShift_horizon_and_dim_flow_witness`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralAlgebraicGeometry

variable {B : BoundedSystem.{u}}

/-- Left multiplication by an isometry `star U * U = 1` preserves the C⋆-norm on `A`. -/
theorem norm_unitary_mul {U : B.Alg} (hU : star U * U = 1) (x : B.Alg) : ‖U * x‖ = ‖x‖ := by
  have hsq : ‖U * x‖ * ‖U * x‖ = ‖x‖ * ‖x‖ := by
    rw [← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self, star_mul, mul_assoc,
      ← mul_assoc (star U) U, hU, one_mul]
  nlinarith [norm_nonneg (U * x), norm_nonneg x]

/-- Conjugation `U * x * star U` by an isometry `star U * U = 1` is an isometry of `A`. -/
theorem norm_unitary_conj {U : B.Alg} (hU : star U * U = 1) (x : B.Alg) :
    ‖U * x * star U‖ = ‖x‖ := by
  have h1 : ‖U * x * star U‖ = ‖star (U * x * star U)‖ := (norm_star _).symm
  rw [h1, star_mul, star_mul, star_star, norm_unitary_mul hU, ← star_mul, norm_star,
    norm_unitary_mul hU]

/-- Commutator Lipschitz seminorm `‖[D, a]‖` induced by a Dirac operator `D : A`. -/
noncomputable def lipNorm (D a : B.Alg) : ℝ :=
  ‖adOp D a‖

theorem lipNorm_nonneg (D a : B.Alg) : 0 ≤ lipNorm D a :=
  norm_nonneg _

@[simp]
theorem lipNorm_zero (D : B.Alg) : lipNorm D 0 = 0 := by
  simp [lipNorm]

@[simp]
theorem lipNorm_one (D : B.Alg) : lipNorm D 1 = 0 := by
  simp [lipNorm, adOp_apply]

theorem lipNorm_add_le (D a b : B.Alg) : lipNorm D (a + b) ≤ lipNorm D a + lipNorm D b := by
  simp only [lipNorm, map_add]
  exact norm_add_le _ _

theorem lipNorm_neg (D a : B.Alg) : lipNorm D (-a) = lipNorm D a := by
  simp only [lipNorm, map_neg, norm_neg]

theorem lipNorm_star {D : B.Alg} (hD : IsSelfAdjoint D) (a : B.Alg) :
    lipNorm D (star a) = lipNorm D a := by
  have h : adOp D (star a) = -star (adOp D a) := by
    simp only [adOp_apply, star_sub, star_mul, hD.star_eq, neg_sub]
  rw [lipNorm, h, norm_neg, norm_star]
  rfl

/-- Leibniz inequality for the commutator Lipschitz seminorm `lipNorm D`. -/
theorem lipNorm_mul_le (D a b : B.Alg) :
    lipNorm D (a * b) ≤ lipNorm D a * ‖b‖ + ‖a‖ * lipNorm D b := by
  have hleib : adOp D (a * b) = adOp D a * b + a * adOp D b := by
    simp only [adOp_apply]
    noncomm_ring
  calc
    ‖adOp D (a * b)‖ = ‖adOp D a * b + a * adOp D b‖ := by rw [hleib]
    _ ≤ ‖adOp D a * b‖ + ‖a * adOp D b‖ := norm_add_le _ _
    _ ≤ ‖adOp D a‖ * ‖b‖ + ‖a‖ * ‖adOp D b‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)

/-- The commutator Lipschitz seminorm is invariant under isometric conjugation `U * · * star U`. -/
theorem lipNorm_unitary_conj {U : B.Alg} (hU : star U * U = 1) (D a : B.Alg) :
    lipNorm (U * D * star U) (U * a * star U) = lipNorm D a := by
  have had : adOp (U * D * star U) (U * a * star U) = U * adOp D a * star U := by
    simp only [adOp_apply, mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
    noncomm_ring
  rw [lipNorm, had, norm_unitary_conj hU]
  rfl

/-- The commutator Lipschitz seminorm is invariant under every `*-algebra` automorphism. -/
theorem lipNorm_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (D a : B.Alg) : lipNorm (Φ D) (Φ a) = lipNorm D a := by
  have had : adOp (Φ D) (Φ a) = Φ (adOp D a) := by
    simp [adOp_apply, map_sub, map_mul]
  rw [lipNorm, had, StarAlgEquiv.norm_map, lipNorm]

end GeneralAlgebraicGeometry

section StateCovariantGR

variable {B : BoundedSystem.{u}}

/-- Any positive functional `ω` is invariant under conjugation by any isometry
`U ∈ stateCentralizer ω` with `star U * U = 1`. -/
theorem posMap_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (x : B.Alg) : ω (U * x * star U) = ω x := by
  rw [← (star_mem hU_cent) (U * x), ← mul_assoc, hU, one_mul]

/-- `gnsNormSq ω` is invariant under conjugation by any centralizer isometry `star U * U = 1`. -/
theorem gnsNormSq_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (ρ : B.Alg) : gnsNormSq ω (U * ρ * star U) = gnsNormSq ω ρ := by
  have hmul : star (U * ρ * star U) * (U * ρ * star U) = U * (star ρ * ρ) * star U := by
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul]
  change (ω (star (U * ρ * star U) * (U * ρ * star U))).re = _
  rw [hmul, posMap_unitary_conj hU_cent hU]
  rfl

/-- `hsDistSq ω` is invariant under centralizer isometric conjugation. -/
theorem hsDistSq_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (ρ₁ ρ₂ : B.Alg) :
    hsDistSq ω (U * ρ₁ * star U) (U * ρ₂ * star U) = hsDistSq ω ρ₁ ρ₂ := by
  have hsub : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by noncomm_ring
  change gnsNormSq ω (U * ρ₁ * star U - U * ρ₂ * star U) = gnsNormSq ω (ρ₁ - ρ₂)
  rw [hsub, gnsNormSq_unitary_conj hU_cent hU]

/-- `projectionEntropy ω` is invariant under centralizer isometric conjugation. -/
theorem projectionEntropy_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent :
    U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (P : B.Alg) :
    projectionEntropy ω (U * P * star U) = projectionEntropy ω P := by
  simp only [projectionEntropy, posMap_unitary_conj hU_cent hU]

/-- State-covariant Connes spectral distance between internal states `ρ₁, ρ₂ : A` relative to a
Dirac operator `D : A` and positive functional `ω : A →ₚ[ℂ] ℂ`, valued in `ENNReal`. -/
noncomputable def spectralDist (ω : B.Alg →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ : B.Alg) : ENNReal :=
  ⨆ (a : B.Alg) (_ : lipNorm D a ≤ 1), ENNReal.ofReal ‖ω ((ρ₁ - ρ₂) * a)‖

@[simp]
theorem spectralDist_self (ω : B.Alg →ₚ[ℂ] ℂ) (D ρ : B.Alg) : spectralDist ω D ρ ρ = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup₂_le fun a _ ↦ ?_
  simp

theorem spectralDist_symm (ω : B.Alg →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ : B.Alg) :
    spectralDist ω D ρ₁ ρ₂ = spectralDist ω D ρ₂ ρ₁ := by
  have hneg : ∀ a : B.Alg, ‖ω ((ρ₁ - ρ₂) * a)‖ = ‖ω ((ρ₂ - ρ₁) * a)‖ := by
    intro a
    rw [← neg_sub ρ₂ ρ₁, neg_mul, map_neg, norm_neg]
  simp only [spectralDist, hneg]

/-- Triangle inequality for the Connes spectral distance `spectralDist ω D`. -/
theorem spectralDist_triangle (ω : B.Alg →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ ρ₃ : B.Alg) :
    spectralDist ω D ρ₁ ρ₃ ≤ spectralDist ω D ρ₁ ρ₂ + spectralDist ω D ρ₂ ρ₃ := by
  refine iSup₂_le fun a ha ↦ ?_
  have hsplit : (ρ₁ - ρ₃) * a = (ρ₁ - ρ₂) * a + (ρ₂ - ρ₃) * a := by noncomm_ring
  have hnorm : ‖ω ((ρ₁ - ρ₃) * a)‖ ≤ ‖ω ((ρ₁ - ρ₂) * a)‖ + ‖ω ((ρ₂ - ρ₃) * a)‖ := by
    rw [hsplit, map_add]
    exact norm_add_le _ _
  calc
    ENNReal.ofReal ‖ω ((ρ₁ - ρ₃) * a)‖
      ≤ ENNReal.ofReal (‖ω ((ρ₁ - ρ₂) * a)‖ + ‖ω ((ρ₂ - ρ₃) * a)‖) :=
        ENNReal.ofReal_le_ofReal hnorm
    _ = ENNReal.ofReal ‖ω ((ρ₁ - ρ₂) * a)‖ + ENNReal.ofReal ‖ω ((ρ₂ - ρ₃) * a)‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ spectralDist ω D ρ₁ ρ₂ + spectralDist ω D ρ₂ ρ₃ :=
        add_le_add (le_iSup₂_of_le a ha le_rfl) (le_iSup₂_of_le a ha le_rfl)

/-- Lower bound on `spectralDist ω D` from any non-commuting test element `a`. -/
theorem ofReal_div_lipNorm_le_spectralDist (ω : B.Alg →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ a : B.Alg) (ha :
    lipNorm D a ≠ 0) :
    ENNReal.ofReal (‖ω ((ρ₁ - ρ₂) * a)‖ / lipNorm D a) ≤ spectralDist ω D ρ₁ ρ₂ := by
  have hpos : 0 < lipNorm D a := lt_of_le_of_ne (lipNorm_nonneg D a) (Ne.symm ha)
  let c : ℝ := lipNorm D a
  have hc_pos : 0 < c := hpos
  let a' : B.Alg := ((c⁻¹ : ℝ) : ℂ) • a
  have ha'_lip : lipNorm D a' ≤ 1 := by
    have hscale : lipNorm D a' = c⁻¹ * c := by
      simp only [lipNorm, a', map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hc_pos)]
      rfl
    rw [hscale, inv_mul_cancel₀ hpos.ne']
  have hval : ‖ω ((ρ₁ - ρ₂) * a')‖ = ‖ω ((ρ₁ - ρ₂) * a)‖ / lipNorm D a := by
    simp only [a', mul_smul_comm, map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), div_eq_inv_mul]
    rfl
  rw [← hval]
  exact le_iSup₂_of_le a' ha'_lip le_rfl

/-- If `a` commutes with `D` and distinguishes `ρ₁` from `ρ₂`, then `spectralDist ω D ρ₁ ρ₂ = ⊤`. -/
theorem spectralDist_eq_top_of_commute_ne (ω : B.Alg →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ a : B.Alg)
    (hcomm : Commute D a) (hne : ω ((ρ₁ - ρ₂) * a) ≠ 0) :
    spectralDist ω D ρ₁ ρ₂ = ⊤ := by
  rw [eq_top_iff]
  have hpos : 0 < ‖ω ((ρ₁ - ρ₂) * a)‖ := norm_pos_iff.mpr hne
  have hle : ∀ r : ℝ, ENNReal.ofReal r ≤ spectralDist ω D ρ₁ ρ₂ := by
    intro r
    let t : ℝ := max r 0 / ‖ω ((ρ₁ - ρ₂) * a)‖
    have ht0 : 0 ≤ t := div_nonneg (le_max_right r 0) hpos.le
    let b : B.Alg := (t : ℂ) • a
    have hb_lip : lipNorm D b ≤ 1 := by
      have h0 : adOp D b = 0 := by
        simp only [b, map_smul, adOp_apply, hcomm.eq, sub_self, smul_zero]
      rw [lipNorm, h0, norm_zero]
      norm_num
    have hval : ‖ω ((ρ₁ - ρ₂) * b)‖ = max r 0 := by
      simp only [b, mul_smul_comm, map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht0]
      exact div_mul_cancel₀ (max r 0) hpos.ne'
    calc
      ENNReal.ofReal r ≤ ENNReal.ofReal (max r 0) := ENNReal.ofReal_le_ofReal (le_max_left r 0)
      _ = ENNReal.ofReal ‖ω ((ρ₁ - ρ₂) * b)‖ := by rw [hval]
      _ ≤ spectralDist ω D ρ₁ ρ₂ := le_iSup₂_of_le b hb_lip le_rfl
  by_contra hlt
  have hfin : spectralDist ω D ρ₁ ρ₂ ≠ ⊤ := fun htop ↦ hlt (by rw [htop])
  have hbound := hle ((spectralDist ω D ρ₁ ρ₂).toReal + 1)
  have hlt' : spectralDist ω D ρ₁ ρ₂ < ENNReal.ofReal ((spectralDist ω D ρ₁ ρ₂).toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hfin one_ne_zero
  exact not_le_of_gt hlt' hbound

/-- Any element `a` with `ω ((ρ₁ - ρ₂) * a) ≠ 0` gives `0 < spectralDist ω D ρ₁ ρ₂`. -/
theorem spectralDist_pos_of_posMap_ne (ω : B.Alg →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ a : B.Alg)
    (hne : ω ((ρ₁ - ρ₂) * a) ≠ 0) : 0 < spectralDist ω D ρ₁ ρ₂ := by
  by_cases ha : lipNorm D a = 0
  · have hcomm : Commute D a := sub_eq_zero.mp (norm_eq_zero.mp ha)
    rw [spectralDist_eq_top_of_commute_ne ω D ρ₁ ρ₂ a hcomm hne]
    exact bot_lt_top
  · have hpos_num : 0 < ‖ω ((ρ₁ - ρ₂) * a)‖ := norm_pos_iff.mpr hne
    have hpos_den : 0 < lipNorm D a := lt_of_le_of_ne (lipNorm_nonneg D a) (Ne.symm ha)
    have hdiv : 0 < ‖ω ((ρ₁ - ρ₂) * a)‖ / lipNorm D a := div_pos hpos_num hpos_den
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hdiv)
      (ofReal_div_lipNorm_le_spectralDist ω D ρ₁ ρ₂ a ha)

/-- Centralizer two-sided unitary gauge invariance of `spectralDist ω D`. -/
theorem spectralDist_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU1 : star U * U = 1) (hU2 : U * star U = 1) (D ρ₁ ρ₂ : B.Alg) :
    spectralDist ω (U * D * star U) (U * ρ₁ * star U) (U * ρ₂ * star U) =
      spectralDist ω D ρ₁ ρ₂ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a ha ↦ ?_
    let b : B.Alg := star U * a * U
    have hUb : U * b * star U = a := by
      simp only [b, mul_assoc]
      rw [← mul_assoc U (star U), hU2, one_mul, mul_one]
    have hb_lip : lipNorm D b ≤ 1 := by
      rw [← lipNorm_unitary_conj hU1 D b, hUb]
      exact ha
    have hvac : ω ((U * ρ₁ * star U - U * ρ₂ * star U) * a) = ω ((ρ₁ - ρ₂) * b) := by
      rw [← hUb]
      have hmul : (U * ρ₁ * star U - U * ρ₂ * star U) * (U * b * star U) =
          U * ((ρ₁ - ρ₂) * b) * star U := by
        have h1 : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by noncomm_ring
        rw [h1]
        simp only [mul_assoc]
        rw [← mul_assoc (star U) U, hU1, one_mul]
      rw [hmul, posMap_unitary_conj hU_cent hU1]
    rw [hvac]
    exact le_iSup₂_of_le b hb_lip le_rfl
  · refine iSup₂_le fun a ha ↦ ?_
    let b : B.Alg := U * a * star U
    have hb_lip : lipNorm (U * D * star U) b ≤ 1 := by
      rw [lipNorm_unitary_conj hU1 D a]
      exact ha
    have hvac : ω ((U * ρ₁ * star U - U * ρ₂ * star U) * b) = ω ((ρ₁ - ρ₂) * a) := by
      have hmul : (U * ρ₁ * star U - U * ρ₂ * star U) * (U * a * star U) =
          U * ((ρ₁ - ρ₂) * a) * star U := by
        have h1 : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by noncomm_ring
        rw [h1]
        simp only [mul_assoc]
        rw [← mul_assoc (star U) U, hU1, one_mul]
      rw [hmul, posMap_unitary_conj hU_cent hU1]
    rw [← hvac]
    exact le_iSup₂_of_le b hb_lip le_rfl

/-- Any `ω`-preserving `*-algebra` automorphism fixing `D` is an isometry of `spectralDist ω D`. -/
theorem spectralDist_aut_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) {D : B.Alg} (hD : Φ D = D) (ρ₁ ρ₂ : B.Alg) :
    spectralDist ω D (Φ ρ₁) (Φ ρ₂) = spectralDist ω D ρ₁ ρ₂ := by
  have hlip : ∀ a : B.Alg, lipNorm D (Φ a) = lipNorm D a := fun a ↦ by
    conv_lhs => rw [← hD]
    exact lipNorm_aut Φ D a
  have hlip_symm : ∀ a : B.Alg, lipNorm D (Φ.symm a) = lipNorm D a := fun a ↦ by
    rw [← hlip (Φ.symm a), Φ.apply_symm_apply]
  have hvac : ∀ a : B.Alg, ω ((Φ ρ₁ - Φ ρ₂) * Φ a) = ω ((ρ₁ - ρ₂) * a) := fun a ↦ by
    rw [← map_sub Φ, ← map_mul Φ, hinv]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a ha ↦ ?_
    have hb : lipNorm D (Φ.symm a) ≤ 1 := by rwa [hlip_symm]
    have hvac' : ω ((Φ ρ₁ - Φ ρ₂) * a) = ω ((ρ₁ - ρ₂) * Φ.symm a) := by
      have h := hvac (Φ.symm a)
      rwa [Φ.apply_symm_apply] at h
    rw [hvac']
    exact le_iSup₂_of_le (Φ.symm a) hb le_rfl
  · refine iSup₂_le fun a ha ↦ ?_
    have hb : lipNorm D (Φ a) ≤ 1 := by rwa [hlip]
    rw [← hvac a]
    exact le_iSup₂_of_le (Φ a) hb le_rfl

/-- Any element `a` with positive `lipNorm D a ≤ ‖ω ((ρ₁ - ρ₂) * a)‖` bounds
`spectralDist ω D ρ₁ ρ₂` below by `1`. -/
theorem one_le_spectralDist_of_lipNorm_le (ω : B.Alg →ₚ[ℂ] ℂ) {D ρ₁ ρ₂ a : B.Alg}
    (hlip_pos : 0 < lipNorm D a) (hle : lipNorm D a ≤ ‖ω ((ρ₁ - ρ₂) * a)‖) :
    (1 : ENNReal) ≤ spectralDist ω D ρ₁ ρ₂ := by
  have hlb := ofReal_div_lipNorm_le_spectralDist ω D ρ₁ ρ₂ a (ne_of_gt hlip_pos)
  have h1 : (1 : ℝ) ≤ ‖ω ((ρ₁ - ρ₂) * a)‖ / lipNorm D a :=
    (one_le_div hlip_pos).mpr hle
  exact (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1).trans hlb
private theorem hsDistSq_uniform_horizon_eq {ω : B.Alg →ₚ[ℂ] ℂ} {P ρ : B.Alg}
    (hP : IsProjection P) (hP_pos : 0 < (ω P).re) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_ω : ω ρ = 1) (hsupp : P * ρ = ρ) :
    hsDistSq ω ρ ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = gnsNormSq ω ρ - (ω P).re⁻¹ := by
  let p : ℝ := (ω P).re
  have hP_im : (ω P).im = 0 := by
    have hnn : (0 : ℂ) ≤ ω P := by
      have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
      rw [← hsq]
      exact posMap_nonneg ω (star_mul_self_nonneg P)
    exact (Complex.le_def.mp hnn).2.symm
  have hP_real : ω P = (p : ℂ) := Complex.ext rfl hP_im
  have hρP : ρ * P = ρ := by
    have h := congrArg star hsupp
    simpa [star_mul, hP.2.star_eq, hρ_sa.star_eq] using h
  let δ : B.Alg := ρ - ((p⁻¹ : ℝ) : ℂ) • P
  have hδ_sa : IsSelfAdjoint δ := by
    change star (ρ - ((p⁻¹ : ℝ) : ℂ) • P) = ρ - ((p⁻¹ : ℝ) : ℂ) • P
    rw [star_sub, star_smul, hρ_sa.star_eq, hP.2.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hexp : star δ * δ =
      star ρ * ρ - ((p⁻¹ : ℝ) : ℂ) • ρ - ((p⁻¹ : ℝ) : ℂ) • ρ +
        (((p⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) • P := by
    rw [hδ_sa.star_eq]
    calc
      δ * δ = ρ * ρ - ((p⁻¹ : ℝ) : ℂ) • (ρ * P) - ((p⁻¹ : ℝ) : ℂ) • (P * ρ) +
          (((p⁻¹ : ℝ) : ℂ) * ((p⁻¹ : ℝ) : ℂ)) • (P * P) := by
        simp only [δ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
        abel
      _ = star ρ * ρ - ((p⁻¹ : ℝ) : ℂ) • ρ - ((p⁻¹ : ℝ) : ℂ) • ρ +
          (((p⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) • P := by
        rw [hρ_sa.star_eq, hρP, hsupp, hP.1, ← Complex.ofReal_mul, sq]
  change (ω (star δ * δ)).re = gnsNormSq ω ρ - p⁻¹
  rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, hρ_ω, hP_real]
  simp only [smul_eq_mul, mul_one, ← Complex.ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  change gnsNormSq ω ρ - p⁻¹ - p⁻¹ + p⁻¹ ^ 2 * p = gnsNormSq ω ρ - p⁻¹
  have hp_ne : p ≠ 0 := hP_pos.ne'
  field_simp
  ring

/-- Every normalized self-adjoint state `ρ` supported inside a projection `P` with positive weight
satisfies the holographic horizon capacity bound `1 ≤ (ω P).re * gnsNormSq ω ρ`. -/
theorem one_le_posMap_mul_gnsNormSq_of_supported {ω : B.Alg →ₚ[ℂ] ℂ} {P ρ : B.Alg}
    (hP : IsProjection P) (hP_pos : 0 < (ω P).re) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_ω : ω ρ = 1) (hsupp : P * ρ = ρ) :
    1 ≤ (ω P).re * gnsNormSq ω ρ := by
  have hnn : 0 ≤ hsDistSq ω ρ ((((ω P).re⁻¹ : ℝ) : ℂ) • P) := hsDistSq_nonneg ω _ _
  rw [hsDistSq_uniform_horizon_eq hP hP_pos hρ_sa hρ_ω hsupp] at hnn
  have hinv : (ω P).re⁻¹ ≤ gnsNormSq ω ρ := sub_nonneg.mp hnn
  have hmul := mul_le_mul_of_nonneg_left hinv hP_pos.le
  rwa [mul_inv_cancel₀ hP_pos.ne'] at hmul

/-- Equality in the holographic horizon capacity bound holds if and only if `ρ` has zero
Hilbert–Schmidt distance from the uniform horizon state `(ω P).re⁻¹ • P`. -/
theorem posMap_mul_gnsNormSq_eq_one_iff_hsDistSq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {P ρ : B.Alg}
    (hP : IsProjection P) (hP_pos : 0 < (ω P).re) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_ω : ω ρ = 1) (hsupp : P * ρ = ρ) :
    (ω P).re * gnsNormSq ω ρ = 1 ↔ hsDistSq ω ρ ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = 0 := by
  rw [hsDistSq_uniform_horizon_eq hP hP_pos hρ_sa hρ_ω hsupp]
  have hp_ne : (ω P).re ≠ 0 := hP_pos.ne'
  constructor
  · intro heq
    have hpur : gnsNormSq ω ρ = (ω P).re⁻¹ := by
      calc
        gnsNormSq ω ρ = (ω P).re⁻¹ * ((ω P).re * gnsNormSq ω ρ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
        _ = (ω P).re⁻¹ := by rw [heq, mul_one]
    rw [hpur, sub_self]
  · intro h0
    have hpur : gnsNormSq ω ρ = (ω P).re⁻¹ := sub_eq_zero.mp h0
    rw [hpur, mul_inv_cancel₀ hp_ne]

/-- Quadratic expansion of `gnsNormSq ω (ρ₀ + δρ)` for self-adjoint `ρ₀, δρ`. -/
theorem gnsNormSq_add_eq (ω : B.Alg →ₚ[ℂ] ℂ) {ρ₀ δρ : B.Alg} (h0 : IsSelfAdjoint ρ₀)
    (hδ : IsSelfAdjoint δρ) :
    gnsNormSq ω (ρ₀ + δρ) =
      gnsNormSq ω ρ₀ + (ω (ρ₀ * δρ)).re + (ω (δρ * ρ₀)).re + gnsNormSq ω δρ := by
  have hsa : IsSelfAdjoint (ρ₀ + δρ) := by
    change star (ρ₀ + δρ) = ρ₀ + δρ
    rw [star_add, h0.star_eq, hδ.star_eq]
  have hmul : star (ρ₀ + δρ) * (ρ₀ + δρ) =
      star ρ₀ * ρ₀ + ρ₀ * δρ + δρ * ρ₀ + star δρ * δρ := by
    rw [hsa.star_eq, h0.star_eq, hδ.star_eq]
    simp only [add_mul, mul_add]
    abel
  change (ω (star (ρ₀ + δρ) * (ρ₀ + δρ))).re = _
  rw [hmul, map_add, map_add, map_add, Complex.add_re, Complex.add_re, Complex.add_re]
  rfl

/-- The Dirac Lipschitz seminorm `lipNorm` is invariant under the isometric scale shift
`scaleShift s₁ s₂`. -/
theorem lipNorm_scaleShift {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (D a : B.Alg) :
    lipNorm (scaleShift s₁ s₂ D) (scaleShift s₁ s₂ a) = lipNorm D a := by
  simp only [lipNorm, adOp_apply, ← scaleShift_mul h1 h2 hsum, ← scaleShift_sub,
    norm_scaleShift h1 h2 hsum]

/-- Connes spectral distance is monotone under an `ω`-preserving scale refinement
`scaleShift s₁ s₂`. -/
theorem spectralDist_le_scaleShift_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hinv : ∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x) (D ρ₁ ρ₂ : B.Alg) :
    spectralDist ω D ρ₁ ρ₂ ≤
      spectralDist ω (scaleShift s₁ s₂ D) (scaleShift s₁ s₂ ρ₁) (scaleShift s₁ s₂ ρ₂) := by
  refine iSup₂_le fun a ha ↦ ?_
  have hb : lipNorm (scaleShift s₁ s₂ D) (scaleShift s₁ s₂ a) ≤ 1 := by
    rwa [lipNorm_scaleShift h1 h2 hsum]
  have hω : ω ((scaleShift s₁ s₂ ρ₁ - scaleShift s₁ s₂ ρ₂) * scaleShift s₁ s₂ a) =
      ω ((ρ₁ - ρ₂) * a) := by
    rw [← scaleShift_sub, ← scaleShift_mul h1 h2 hsum, hinv]
  rw [← hω]
  exact le_iSup₂_of_le (scaleShift s₁ s₂ a) hb le_rfl

/-- Connes spectral distance with Lipschitz bound `lipNorm D a ≤ ‖D₀‖` relative to `D₀`. -/
noncomputable def relSpectralDist (ω : B.Alg →ₚ[ℂ] ℂ) (D D₀ ρ₁ ρ₂ : B.Alg) : ENNReal :=
  ⨆ (a : B.Alg) (_ : lipNorm D a ≤ ‖D₀‖), ENNReal.ofReal ‖ω ((ρ₁ - ρ₂) * a)‖

theorem relSpectralDist_eq_spectralDist_of_norm_eq_one (ω : B.Alg →ₚ[ℂ] ℂ) {D₀ : B.Alg}
    (hD₀ : ‖D₀‖ = 1) (D ρ₁ ρ₂ : B.Alg) :
    relSpectralDist ω D D₀ ρ₁ ρ₂ = spectralDist ω D ρ₁ ρ₂ := by
  simp only [relSpectralDist, spectralDist, hD₀]

/-- Relative Connes spectral distance is invariant under positive rescaling of `(D, D₀)` by any
nonzero element's norm `‖s‖`. -/
theorem relSpectralDist_rescale (ω : B.Alg →ₚ[ℂ] ℂ) {s : B.Alg} (hs : s ≠ 0)
    (D D₀ ρ₁ ρ₂ : B.Alg) :
    relSpectralDist ω (((‖s‖ : ℝ) : ℂ) • D) (((‖s‖ : ℝ) : ℂ) • D₀) ρ₁ ρ₂ =
      relSpectralDist ω D D₀ ρ₁ ρ₂ := by
  have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hcn : ‖((‖s‖ : ℝ) : ℂ)‖ = ‖s‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg s)]
  have hiff : ∀ a : B.Alg,
      lipNorm (((‖s‖ : ℝ) : ℂ) • D) a ≤ ‖((‖s‖ : ℝ) : ℂ) • D₀‖ ↔ lipNorm D a ≤ ‖D₀‖ := by
    intro a
    have had : adOp (((‖s‖ : ℝ) : ℂ) • D) a = ((‖s‖ : ℝ) : ℂ) • adOp D a := by
      simp only [adOp_apply, smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [lipNorm, had, norm_smul, norm_smul, hcn]
    exact ⟨fun hle ↦ le_of_mul_le_mul_left hle hpos,
      fun hle ↦ mul_le_mul_of_nonneg_left hle (le_of_lt hpos)⟩
  unfold relSpectralDist
  exact iSup_congr fun a ↦ by simp only [hiff a]

/-- The Connes Lipschitz seminorm is invariant under every `*-endomorphism`
`α : B.Alg →⋆ₐ[ℂ] B.Alg`. -/
theorem lipNorm_starAlgHom (α : B.Alg →⋆ₐ[ℂ] B.Alg) (D a : B.Alg) :
    lipNorm (α D) (α a) = lipNorm D a := by
  simp only [lipNorm, adOp_apply, ← map_mul, ← map_sub, starAlgHom_isometric]

/-- Connes spectral distance is monotone under any `ω`-preserving `*-endomorphism` `α`. -/
theorem spectralDist_le_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {α : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (α x) = ω x) (D ρ₁ ρ₂ : B.Alg) :
    spectralDist ω D ρ₁ ρ₂ ≤ spectralDist ω (α D) (α ρ₁) (α ρ₂) := by
  refine iSup₂_le fun a ha ↦ ?_
  have hb : lipNorm (α D) (α a) ≤ 1 := by rwa [lipNorm_starAlgHom]
  have hω : ω ((α ρ₁ - α ρ₂) * α a) = ω ((ρ₁ - ρ₂) * a) := by
    rw [← map_sub, ← map_mul, hinv]
  rw [← hω]
  exact le_iSup₂_of_le (α a) hb le_rfl

/-- Relative Connes spectral distance is monotone under any `ω`-preserving `*-endomorphism` `α`. -/
theorem relSpectralDist_le_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {α : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (α x) = ω x) (D D₀ ρ₁ ρ₂ : B.Alg) :
    relSpectralDist ω D D₀ ρ₁ ρ₂ ≤ relSpectralDist ω (α D) (α D₀) (α ρ₁) (α ρ₂) := by
  refine iSup₂_le fun a ha ↦ ?_
  have hb : lipNorm (α D) (α a) ≤ ‖α D₀‖ := by
    rwa [lipNorm_starAlgHom, starAlgHom_isometric]
  have hω : ω ((α ρ₁ - α ρ₂) * α a) = ω ((ρ₁ - ρ₂) * a) := by
    rw [← map_sub, ← map_mul, hinv]
  rw [← hω]
  exact le_iSup₂_of_le (α a) hb le_rfl

/-- Reference-scaled Connes spectral distance is monotone under an `ω`-preserving scale refinement
`scaleShift s₁ s₂`. -/
theorem relSpectralDist_le_scaleShift_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hinv : ∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x) (D D₀ ρ₁ ρ₂ : B.Alg) :
    relSpectralDist ω D D₀ ρ₁ ρ₂ ≤
      relSpectralDist ω (scaleShift s₁ s₂ D) (scaleShift s₁ s₂ D₀)
        (scaleShift s₁ s₂ ρ₁) (scaleShift s₁ s₂ ρ₂) := by
  refine iSup₂_le fun a ha ↦ ?_
  have hb : lipNorm (scaleShift s₁ s₂ D) (scaleShift s₁ s₂ a) ≤ ‖scaleShift s₁ s₂ D₀‖ := by
    rwa [lipNorm_scaleShift h1 h2 hsum, norm_scaleShift h1 h2 hsum]
  have hω : ω ((scaleShift s₁ s₂ ρ₁ - scaleShift s₁ s₂ ρ₂) * scaleShift s₁ s₂ a) =
      ω ((ρ₁ - ρ₂) * a) := by
    rw [← scaleShift_sub, ← scaleShift_mul h1 h2 hsum, hinv]
  rw [← hω]
  exact le_iSup₂_of_le (scaleShift s₁ s₂ a) hb le_rfl

end StateCovariantGR

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` contains a nonzero directed mode `f ∈ B.dirOf s₁ s₂` with positive causal
decay `0 < causalDecay f`. -/
theorem exists_dir_causalFocusingDefect_pos :
    ∃ s₁ s₂ f : B.Alg, f ∈ B.dirOf s₁ s₂ ∧ f ≠ 0 ∧ 0 < causalDecay f := by
  rcases B.exists_square_zero_in_dir with ⟨s₁, s₂, f, hf_dir, hf_ne, hsq⟩
  exact ⟨s₁, s₂, f, hf_dir, hf_ne, causalDecay_pos_of_sq_eq_zero hf_ne hsq⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a unit-norm self-adjoint Dirac operator `D`
(`D * D = 1`), and two normalized density states `ρ₁, ρ₂` supported on complementary projections
`P₁, P₂` (`P₁ + P₂ = 1`) separated by Connes spectral distance at least `1`. -/
theorem exists_unit_spectralDist_separation :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (D P₁ P₂ ρ₁ ρ₂ : B.Alg),
      ω 1 = 1 ∧ IsSelfAdjoint D ∧ D * D = 1 ∧
      IsProjection P₁ ∧ IsProjection P₂ ∧ P₁ + P₂ = 1 ∧
      IsDensityState ω ρ₁ ∧ IsDensityState ω ρ₂ ∧
      P₁ * ρ₁ = ρ₁ ∧ P₂ * ρ₂ = ρ₂ ∧
      (1 : ENNReal) ≤ spectralDist ω D ρ₁ ρ₂ := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, _, _, hZ_cent, hX, hY, hZ, hXsq, hYsq, hZsq, _, hZX, _,
      _, _, _, _, _, _, _, _, _, hωZ⟩
  let P₁ : B.Alg := ((2 : ℂ)⁻¹) • (1 + Z)
  let P₂ : B.Alg := ((2 : ℂ)⁻¹) • (1 - Z)
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2s : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
  have hP₁ : IsProjection P₁ :=
    ⟨by
      simp only [P₁, smul_mul_smul_comm]
      have h : ((1 : B.Alg) + Z) * ((1 : B.Alg) + Z) = (2 : ℂ) • ((1 : B.Alg) + Z) := by
        simp only [add_mul, mul_add, mul_one, one_mul, hZsq, two_smul]; abel
      rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one],
     by
      change star (((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z)) = ((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z)
      rw [star_smul, h2s, star_add, star_one, hZ.star_eq]⟩
  have hP₂ : IsProjection P₂ :=
    ⟨by
      simp only [P₂, smul_mul_smul_comm]
      have h : ((1 : B.Alg) - Z) * ((1 : B.Alg) - Z) = (2 : ℂ) • ((1 : B.Alg) - Z) := by
        simp only [sub_mul, mul_sub, mul_one, one_mul, hZsq, two_smul]; abel
      rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one],
     by
      change star (((2 : ℂ)⁻¹) • ((1 : B.Alg) - Z)) = ((2 : ℂ)⁻¹) • ((1 : B.Alg) - Z)
      rw [star_smul, h2s, star_sub, star_one, hZ.star_eq]⟩
  have hadd : P₁ + P₂ = 1 := by
    simp only [P₁, P₂, ← smul_add]
    have h : ((1 : B.Alg) + Z) + ((1 : B.Alg) - Z) = (2 : ℂ) • (1 : B.Alg) := by
      rw [two_smul]; abel
    rw [h, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  let ρ₁ : B.Alg := (2 : ℂ) • P₁
  let ρ₂ : B.Alg := (2 : ℂ) • P₂
  have hρ₁_eq : ρ₁ = 1 + Z := by
    simp only [ρ₁, P₁, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hρ₂_eq : ρ₂ = 1 - Z := by
    simp only [ρ₂, P₂, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hρ₁_ds : IsDensityState ω ρ₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hρ₁_eq]; exact add_mem (one_mem _) hZ_cent
    · have hnn : (0 : B.Alg) ≤ P₁ := by
        have hsq : star P₁ * P₁ = P₁ := by rw [hP₁.2.star_eq, hP₁.1]
        rw [← hsq]; exact star_mul_self_nonneg P₁
      dsimp only [ρ₁]; rw [two_smul]; exact add_nonneg hnn hnn
    · rw [hρ₁_eq, map_add, hω1, hωZ, add_zero]
  have hρ₂_ds : IsDensityState ω ρ₂ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hρ₂_eq]; exact sub_mem (one_mem _) hZ_cent
    · have hnn : (0 : B.Alg) ≤ P₂ := by
        have hsq : star P₂ * P₂ = P₂ := by rw [hP₂.2.star_eq, hP₂.1]
        rw [← hsq]; exact star_mul_self_nonneg P₂
      dsimp only [ρ₂]; rw [two_smul]; exact add_nonneg hnn hnn
    · rw [hρ₂_eq, map_sub, hω1, hωZ, sub_zero]
  have hdiff : ρ₁ - ρ₂ = Z + Z := by rw [hρ₁_eq, hρ₂_eq]; abel
  have hlip : lipNorm X Z = 2 := by
    have hXZ : X * Z = Complex.I • Y := by
      have h := congrArg star hZX
      rw [star_mul, hZ.star_eq, hX.star_eq, star_smul, hY.star_eq, star_neg, Complex.star_def,
        Complex.conj_I, neg_neg] at h
      exact h
    have hcomm : adOp X Z = ((2 : ℂ) * Complex.I) • Y := by
      rw [adOp_apply, hXZ, hZX, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; ring
    have hnormY : ‖Y‖ = 1 := by
      have hsq : ‖Y‖ * ‖Y‖ = 1 := by
        rw [← CStarRing.norm_star_mul_self, hY.star_eq, hYsq, norm_one]
      nlinarith [norm_nonneg Y]
    rw [lipNorm, hcomm, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hnormY,
      mul_one]
  refine ⟨ω, X, P₁, P₂, ρ₁, ρ₂, hω1, hX, hXsq, hP₁, hP₂, hadd, hρ₁_ds, hρ₂_ds,
    by simp only [ρ₁, mul_smul_comm, hP₁.1], by simp only [ρ₂, mul_smul_comm, hP₂.1], ?_⟩
  exact one_le_spectralDist_of_lipNorm_le ω
    (by rw [hlip]; norm_num)
    (by rw [hlip, hdiff, add_mul, hZsq, map_add, hω1]; norm_num)

/-- Every `BoundedSystem` contains a unit-norm isometry `s` with `‖s‖ = 1`, `‖s * s‖ = 1`, and
vanishing `causalDecay s = 0`, contrasting with the positive decay of directed modes in
`exists_dir_causalFocusingDefect_pos`. -/
theorem exists_flat_causal_isometry :
    ∃ s : B.Alg, star s * s = 1 ∧ ‖s‖ = 1 ∧ ‖s * s‖ = 1 ∧ causalDecay s = 0 := by
  rcases B.exists_klein4_dir_splitting with ⟨s₁, _, _, _, h1, _⟩
  have hnorm1 : ‖s₁‖ = 1 := by
    have hsq : ‖s₁‖ * ‖s₁‖ = 1 := by rw [← CStarRing.norm_star_mul_self, h1, norm_one]
    nlinarith [norm_nonneg s₁]
  have hsq_isom : star (s₁ * s₁) * (s₁ * s₁) = 1 := by
    rw [star_mul, mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul, h1]
  have hnorm2 : ‖s₁ * s₁‖ = 1 := by
    have hsq : ‖s₁ * s₁‖ * ‖s₁ * s₁‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, hsq_isom, norm_one]
    nlinarith [norm_nonneg (s₁ * s₁)]
  exact ⟨s₁, h1, hnorm1, hnorm2, causalDecay_eq_zero_of_isometry h1⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a self-adjoint Dirac operator `D`, a
nontrivial centralizer two-sided unitary `U ≠ 1`, an `ω`-preserving `*-algebra` automorphism `Φ`
fixing `D`, orthogonal splitting projections `P₁, P₂` with distinct density states `ρ₁, ρ₂` swapped
by both `U`-conjugation and `Φ`, and disconnected commutant-sector density states `σ₁, σ₂`,
witnessing unitary gauge invariance of `‖·‖`, `ω`, `gnsNormSq`, `hsDistSq`, `projectionEntropy`,
`lipNorm`, and `spectralDist`, automorphism isometry of `spectralDist`, metric separation
`1 ≤ spectralDist ω D ρ₁ ρ₂`, and infinite spectral distance `spectralDist ω D σ₁ σ₂ = ⊤`. -/
theorem exists_unitary_gauge_and_spectral_isometry :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
      (D U P₁ P₂ ρ₁ ρ₂ σ₁ σ₂ : B.Alg),
      ω 1 = 1 ∧
      IsSelfAdjoint D ∧
      U ∈ stateCentralizer ω ∧ star U * U = 1 ∧ U * star U = 1 ∧ U ≠ 1 ∧
      (∀ x : B.Alg, ω (Φ x) = ω x) ∧ Φ D = D ∧
      IsProjection P₁ ∧ IsProjection P₂ ∧ P₁ + P₂ = 1 ∧
      IsDensityState ω ρ₁ ∧ IsDensityState ω ρ₂ ∧ ρ₁ ≠ ρ₂ ∧
      U * P₁ * star U = P₂ ∧ U * ρ₁ * star U = ρ₂ ∧ Φ ρ₁ = ρ₂ ∧
      IsDensityState ω σ₁ ∧ IsDensityState ω σ₂ ∧
      (∀ x : B.Alg, ‖U * x * star U‖ = ‖x‖) ∧
      (∀ x : B.Alg, ω (U * x * star U) = ω x) ∧
      gnsNormSq ω (U * ρ₁ * star U) = gnsNormSq ω ρ₁ ∧
      hsDistSq ω (U * ρ₁ * star U) (U * ρ₂ * star U) = hsDistSq ω ρ₁ ρ₂ ∧
      projectionEntropy ω (U * P₁ * star U) = projectionEntropy ω P₁ ∧
      lipNorm (U * D * star U) (U * ρ₁ * star U) = lipNorm D ρ₁ ∧
      spectralDist ω (U * D * star U) (U * ρ₁ * star U) (U * ρ₂ * star U) =
        spectralDist ω D ρ₁ ρ₂ ∧
      spectralDist ω D (Φ ρ₁) (Φ ρ₂) = spectralDist ω D ρ₁ ρ₂ ∧
      (1 : ENNReal) ≤ spectralDist ω D ρ₁ ρ₂ ∧
      spectralDist ω D σ₁ σ₂ = ⊤ := by
  rcases B.exists_pauli_triple with
    ⟨ω, flipAut, _, X, Y, Z, hω1, hωflip, _, hX_cent, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, hXYanti, _, hflipX, _, hflipZ, _, _, _, hωX, hωY, hωZ⟩
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2s : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
  have mkProj : ∀ W : B.Alg, W ∈ stateCentralizer ω → IsSelfAdjoint W → W * W = 1 → ω W = 0 →
      IsProjection (((2 : ℂ)⁻¹) • (1 + W)) ∧
      IsDensityState ω ((2 : ℂ) • (((2 : ℂ)⁻¹) • (1 + W))) := by
    intro W hW_cent hW_sa hWsq hωW
    have hP : IsProjection (((2 : ℂ)⁻¹) • (1 + W)) :=
      ⟨by
        simp only [smul_mul_smul_comm]
        have h : ((1 : B.Alg) + W) * ((1 : B.Alg) + W) = (2 : ℂ) • ((1 : B.Alg) + W) := by
          simp only [add_mul, mul_add, mul_one, one_mul, hWsq, two_smul]; abel
        rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one],
       by
        change star (((2 : ℂ)⁻¹) • ((1 : B.Alg) + W)) = ((2 : ℂ)⁻¹) • ((1 : B.Alg) + W)
        rw [star_smul, h2s, star_add, star_one, hW_sa.star_eq]⟩
    have hP_cent : ((2 : ℂ)⁻¹) • ((1 : B.Alg) + W) ∈ stateCentralizer ω :=
      SMulMemClass.smul_mem _ (add_mem (one_mem _) hW_cent)
    have hωP : ω (((2 : ℂ)⁻¹) • ((1 : B.Alg) + W)) = (2 : ℂ)⁻¹ := by
      simp only [map_smul, map_add, hω1, hωW, add_zero, smul_eq_mul, mul_one]
    have hds : IsDensityState ω ((2 : ℂ) • (((2 : ℂ)⁻¹) • ((1 : B.Alg) + W))) := by
      refine ⟨SMulMemClass.smul_mem _ hP_cent, ?_, ?_⟩
      · have hnn : (0 : B.Alg) ≤ ((2 : ℂ)⁻¹) • ((1 : B.Alg) + W) := by
          have hsq : star (((2 : ℂ)⁻¹) • ((1 : B.Alg) + W)) *
              (((2 : ℂ)⁻¹) • ((1 : B.Alg) + W)) = ((2 : ℂ)⁻¹) • ((1 : B.Alg) + W) := by
            rw [hP.2.star_eq, hP.1]
          rw [← hsq]; exact star_mul_self_nonneg _
        rw [two_smul]; exact add_nonneg hnn hnn
      · rw [map_smul, hωP, smul_eq_mul, mul_inv_cancel₀ h2ne]
    exact ⟨hP, hds⟩
  let P₁ : B.Alg := ((2 : ℂ)⁻¹) • (1 + Z)
  let P₂ : B.Alg := ((2 : ℂ)⁻¹) • (1 - Z)
  let ρ₁ : B.Alg := (2 : ℂ) • P₁
  let ρ₂ : B.Alg := (2 : ℂ) • P₂
  let Q₁ : B.Alg := ((2 : ℂ)⁻¹) • (1 + X)
  let Q₂ : B.Alg := ((2 : ℂ)⁻¹) • (1 - X)
  let σ₁ : B.Alg := (2 : ℂ) • Q₁
  let σ₂ : B.Alg := (2 : ℂ) • Q₂
  have hP₁_ds := mkProj Z hZ_cent hZ_sa hZsq hωZ
  have hP₂_ds : IsProjection P₂ ∧ IsDensityState ω ρ₂ := by
    have h := mkProj (-Z) (neg_mem hZ_cent)
      (by change star (-Z) = -Z; rw [star_neg, hZ_sa.star_eq])
      (by rw [neg_mul_neg, hZsq])
      (by rw [map_neg, hωZ, neg_zero])
    simpa only [P₂, ρ₂, sub_eq_add_neg] using h
  have hσ₁_ds := (mkProj X hX_cent hX_sa hXsq hωX).2
  have hσ₂_ds : IsDensityState ω σ₂ := by
    have h := (mkProj (-X) (neg_mem hX_cent)
      (by change star (-X) = -X; rw [star_neg, hX_sa.star_eq])
      (by rw [neg_mul_neg, hXsq])
      (by rw [map_neg, hωX, neg_zero])).2
    simpa only [σ₂, Q₂, sub_eq_add_neg] using h
  have hadd : P₁ + P₂ = 1 := by
    simp only [P₁, P₂, ← smul_add]
    have h : ((1 : B.Alg) + Z) + ((1 : B.Alg) - Z) = (2 : ℂ) • (1 : B.Alg) := by
      rw [two_smul]; abel
    rw [h, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hρ₁_eq : ρ₁ = 1 + Z := by
    simp only [ρ₁, P₁, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hρ₂_eq : ρ₂ = 1 - Z := by
    simp only [ρ₂, P₂, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hρ_diff : ρ₁ - ρ₂ = (2 : ℂ) • Z := by
    rw [hρ₁_eq, hρ₂_eq, two_smul]; abel
  have hρ_ne : ρ₁ ≠ ρ₂ := by
    intro heq
    have h0 : (2 : ℂ) • Z = 0 := by rw [← hρ_diff, heq, sub_self]
    have hZ0 : Z = 0 := (smul_eq_zero.mp h0).resolve_left h2ne
    have h1 : Z * Z = 0 := by rw [hZ0, zero_mul]
    rw [hZsq] at h1
    exact one_ne_zero h1
  have hU1 : star Y * Y = 1 := by rw [hY_sa.star_eq, hYsq]
  have hU2 : Y * star Y = 1 := by rw [hY_sa.star_eq, hYsq]
  have hU_ne : Y ≠ 1 := by
    intro h1
    have h := congrArg ω h1
    rw [hωY, hω1] at h
    exact zero_ne_one h
  have hYX : Y * X = -(X * Y) := by
    calc
      Y * X = (X * Y + Y * X) - X * Y := by abel
      _ = -(X * Y) := by rw [hXYanti, zero_sub]
  have hZ_eq : Z = Complex.I • (X * Y) := by
    rw [hXY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hYZY : Y * Z * star Y = -Z := by
    rw [hY_sa.star_eq]
    calc
      Y * Z * Y = Y * (Complex.I • (X * Y)) * Y := by rw [hZ_eq]
      _ = Complex.I • ((Y * X) * (Y * Y)) := by
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = Complex.I • ((-(X * Y)) * 1) := by rw [hYX, hYsq]
      _ = -(Complex.I • (X * Y)) := by rw [mul_one, smul_neg]
      _ = -Z := by rw [← hZ_eq]
  have hUP₁ : Y * P₁ * star Y = P₂ := by
    simp only [P₁, P₂, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, hU2, hYZY,
      sub_eq_add_neg]
  have hUρ₁ : Y * ρ₁ * star Y = ρ₂ := by
    simp only [ρ₁, ρ₂, mul_smul_comm, smul_mul_assoc, hUP₁]
  have hΦρ₁ : flipAut ρ₁ = ρ₂ := by
    rw [hρ₁_eq, hρ₂_eq, map_add, map_one, hflipZ, sub_eq_add_neg]
  have hσ₁_eq : σ₁ = 1 + X := by
    simp only [σ₁, Q₁, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hσ₂_eq : σ₂ = 1 - X := by
    simp only [σ₂, Q₂, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hσ_top : spectralDist ω X σ₁ σ₂ = ⊤ := by
    refine spectralDist_eq_top_of_commute_ne ω X σ₁ σ₂ X (Commute.refl X) ?_
    have hdiff : σ₁ - σ₂ = (2 : ℂ) • X := by
      rw [hσ₁_eq, hσ₂_eq, two_smul]; abel
    rw [hdiff, smul_mul_assoc, hXsq, map_smul, hω1, smul_eq_mul, mul_one]
    exact h2ne
  exact ⟨ω, flipAut, X, Y, P₁, P₂, ρ₁, ρ₂, σ₁, σ₂,
    hω1, hX_sa, hY_cent, hU1, hU2, hU_ne, hωflip, hflipX,
    hP₁_ds.1, hP₂_ds.1, hadd, hP₁_ds.2, hP₂_ds.2, hρ_ne,
    hUP₁, hUρ₁, hΦρ₁, hσ₁_ds, hσ₂_ds,
    norm_unitary_conj hU1,
    posMap_unitary_conj hY_cent hU1,
    gnsNormSq_unitary_conj hY_cent hU1 ρ₁,
    hsDistSq_unitary_conj hY_cent hU1 ρ₁ ρ₂,
    projectionEntropy_unitary_conj hY_cent hU1 P₁,
    lipNorm_unitary_conj hU1 X ρ₁,
    spectralDist_unitary_conj hY_cent hU1 hU2 X ρ₁ ρ₂,
    spectralDist_aut_of_invariant hωflip hflipX ρ₁ ρ₂,
    (by
      have hlip : lipNorm X Z = 2 := by
        have hXZ : X * Z = Complex.I • Y := by
          have h := congrArg star hZX
          rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq, star_neg,
            Complex.star_def, Complex.conj_I, neg_neg] at h
          exact h
        have hcomm : adOp X Z = ((2 : ℂ) * Complex.I) • Y := by
          rw [adOp_apply, hXZ, hZX, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; ring
        have hnormY : ‖Y‖ = 1 := by
          have hsq : ‖Y‖ * ‖Y‖ = 1 := by
            rw [← CStarRing.norm_star_mul_self, hY_sa.star_eq, hYsq, norm_one]
          nlinarith [norm_nonneg Y]
        rw [lipNorm, hcomm, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          hnormY, mul_one]
      exact one_le_spectralDist_of_lipNorm_le ω (by rw [hlip]; norm_num)
        (by rw [hlip, hρ_diff, two_smul, add_mul, hZsq, map_add, hω1]; norm_num)),
    hσ_top⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a nontrivial centralizer horizon projection
`P` with `0 < (ω P).re < 1`, a uniform horizon density state `ρ_unif` supported in `P` saturating
`(ω P).re * gnsNormSq ω ρ_unif = 1` with zero Hilbert–Schmidt defect, and a localized horizon
density state `ρ_loc` supported in `P` with `1 < (ω P).re * gnsNormSq ω ρ_loc` and positive
Hilbert–Schmidt defect. -/
theorem exists_holographic_horizon_capacity_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P ρ_unif ρ_loc : B.Alg),
      ω 1 = 1 ∧
      IsProjection P ∧ P ∈ stateCentralizer ω ∧ P ≠ 0 ∧ P ≠ 1 ∧
      0 < (ω P).re ∧ (ω P).re < 1 ∧
      IsDensityState ω ρ_unif ∧ P * ρ_unif = ρ_unif ∧
      (ω P).re * gnsNormSq ω ρ_unif = 1 ∧
      hsDistSq ω ρ_unif ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = 0 ∧
      IsDensityState ω ρ_loc ∧ P * ρ_loc = ρ_loc ∧
      1 < (ω P).re * gnsNormSq ω ρ_loc ∧
      0 < hsDistSq ω ρ_loc ((((ω P).re⁻¹ : ℝ) : ℂ) • P) := by
  rcases B.exists_faithful_centralizer_subproj with
    ⟨ω, P, Q, hω1, _, hP, hQ, hP_cent, hQ_cent, hPQ, hωQ_pos, hωQ_lt_P, hωP_lt1⟩
  have hωP_pos : 0 < (ω P).re := lt_trans hωQ_pos hωQ_lt_P
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
  have hP_ne1 : P ≠ 1 := fun h1 ↦ by
    rw [h1, hω1, Complex.one_re] at hωP_lt1; exact lt_irrefl 1 hωP_lt1
  have hproj_eq : ∀ {E : B.Alg}, IsProjection E → ω E = ((ω E).re : ℂ) := fun {E} hE ↦ by
    have hnn : (0 : ℂ) ≤ ω E := by
      have h0 : (0 : B.Alg) ≤ star E * E := star_mul_self_nonneg E
      rw [hE.2.star_eq, hE.1] at h0
      exact posMap_nonneg ω h0
    exact Complex.ext rfl (by simp [(Complex.le_def.mp hnn).2.symm])
  have hmk_ds : ∀ {E : B.Alg}, IsProjection E → E ∈ stateCentralizer ω → 0 < (ω E).re →
      IsDensityState ω ((((ω E).re⁻¹ : ℝ) : ℂ) • E) := by
    intro E hE hEc hEpos
    refine ⟨SMulMemClass.smul_mem _ hEc, ?_, ?_⟩
    · let r : ℂ := ((Real.sqrt (ω E).re⁻¹ : ℝ) : ℂ)
      have hrr : star r * r = (((ω E).re⁻¹ : ℝ) : ℂ) := by
        dsimp only [r]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (inv_nonneg.mpr hEpos.le)]
      have heq : ((((ω E).re⁻¹ : ℝ) : ℂ) • E) = star (r • E) * (r • E) := by
        rw [star_smul, smul_mul_smul_comm, hrr, hE.2.star_eq, hE.1]
      rw [heq]; exact star_mul_self_nonneg _
    · rw [map_smul, hproj_eq hE, Complex.ofReal_re, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hEpos.ne', Complex.ofReal_one]
  let ρ_unif : B.Alg := (((ω P).re⁻¹ : ℝ) : ℂ) • P
  let ρ_loc : B.Alg := (((ω Q).re⁻¹ : ℝ) : ℂ) • Q
  have hρu_ds : IsDensityState ω ρ_unif := hmk_ds hP hP_cent hωP_pos
  have hρl_ds : IsDensityState ω ρ_loc := hmk_ds hQ hQ_cent hωQ_pos
  have hρu_supp : P * ρ_unif = ρ_unif := by simp only [ρ_unif, mul_smul_comm, hP.1]
  have hρl_supp : P * ρ_loc = ρ_loc := by simp only [ρ_loc, mul_smul_comm, hPQ]
  have hρu_hs : hsDistSq ω ρ_unif ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = 0 := by
    dsimp only [ρ_unif]; simp [hsDistSq]
  have hρu_sat : (ω P).re * gnsNormSq ω ρ_unif = 1 :=
    (posMap_mul_gnsNormSq_eq_one_iff_hsDistSq_zero hP hωP_pos hρu_ds.isSelfAdjoint
      hρu_ds.2.2 hρu_supp).mpr hρu_hs
  have hρl_pur : gnsNormSq ω ρ_loc = (ω Q).re⁻¹ := by
    unfold gnsNormSq; dsimp only [ρ_loc]
    rw [star_smul, hQ.2.star_eq, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, hQ.1,
      map_smul, hproj_eq hQ, Complex.ofReal_re, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_assoc, inv_mul_cancel₀ hωQ_pos.ne', mul_one]
  have hρl_cap : 1 < (ω P).re * gnsNormSq ω ρ_loc := by
    rw [hρl_pur, ← div_eq_mul_inv, one_lt_div hωQ_pos]
    exact hωQ_lt_P
  have hρl_hs : 0 < hsDistSq ω ρ_loc ((((ω P).re⁻¹ : ℝ) : ℂ) • P) := by
    rw [hsDistSq_uniform_horizon_eq hP hωP_pos hρl_ds.isSelfAdjoint hρl_ds.2.2 hρl_supp, hρl_pur]
    exact sub_pos.mpr (inv_strictAnti₀ hωQ_pos hωQ_lt_P)
  exact ⟨ω, P, ρ_unif, ρ_loc, hω1, hP, hP_cent, hP_ne0, hP_ne1, hωP_pos, hωP_lt1,
    hρu_ds, hρu_supp, hρu_sat, hρu_hs, hρl_ds, hρl_supp, hρl_cap, hρl_hs⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a non-commuting centralizer Hamiltonian
`H`, a nontrivial density state `ρ₀ ≠ 1`, and a zero-mean self-adjoint perturbation `δρ ≠ 0` with
stationarity of `gnsNormSq ω` at `1`, positive first-order `gnsNormSq` response at `ρ₀` along `δρ`
contrasted with zero first-order response along `H`, and unitary invariance
`gnsNormSq ω (H * ρ₀ * star H) = gnsNormSq ω ρ₀`. -/
theorem exists_linearized_gnsNormSq_thermodynamics :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (H ρ₀ δρ : B.Alg),
      ω 1 = 1 ∧
      H ∈ stateCentralizer ω ∧ IsSelfAdjoint H ∧
      IsDensityState ω ρ₀ ∧ ρ₀ ≠ 1 ∧
      IsSelfAdjoint δρ ∧ ω δρ = 0 ∧ δρ ≠ 0 ∧
      innerDeriv H ρ₀ ≠ 0 ∧
      gnsNormSq ω (1 + δρ) = gnsNormSq ω 1 + gnsNormSq ω δρ ∧
      gnsNormSq ω ρ₀ + gnsNormSq ω δρ < gnsNormSq ω (ρ₀ + δρ) ∧
      gnsNormSq ω (ρ₀ + H) = gnsNormSq ω ρ₀ + gnsNormSq ω H ∧
      gnsNormSq ω (H * ρ₀ * star H) = gnsNormSq ω ρ₀ := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, hX_cent, _, hZ_cent, hX_sa, hY_sa, hZ_sa, hXsq, hYsq, hZsq, _,
      hZX, _, _, _, _, _, _, _, _, hωX, hωY, hωZ⟩
  let P : B.Alg := ((2 : ℂ)⁻¹) • (1 + Z)
  let ρ₀ : B.Alg := (2 : ℂ) • P
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2s : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
  have hP : IsProjection P :=
    ⟨by
      simp only [P, smul_mul_smul_comm]
      have h : ((1 : B.Alg) + Z) * ((1 : B.Alg) + Z) = (2 : ℂ) • ((1 : B.Alg) + Z) := by
        simp only [add_mul, mul_add, mul_one, one_mul, hZsq, two_smul]; abel
      rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one],
     by
      change star (((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z)) = ((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z)
      rw [star_smul, h2s, star_add, star_one, hZ_sa.star_eq]⟩
  have hP_cent : P ∈ stateCentralizer ω :=
    SMulMemClass.smul_mem _ (add_mem (one_mem _) hZ_cent)
  have hωP : ω P = (2 : ℂ)⁻¹ := by
    simp only [P, map_smul, map_add, hω1, hωZ, add_zero, smul_eq_mul, mul_one]
  have hρ₀_eq : ρ₀ = 1 + Z := by
    simp only [ρ₀, P, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hρ₀_ds : IsDensityState ω ρ₀ := by
    refine ⟨SMulMemClass.smul_mem _ hP_cent, ?_, ?_⟩
    · have hnn : (0 : B.Alg) ≤ P := by
        have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
        rw [← hsq]; exact star_mul_self_nonneg P
      dsimp only [ρ₀]; rw [two_smul]; exact add_nonneg hnn hnn
    · simp only [ρ₀, map_smul, hωP, smul_eq_mul, mul_inv_cancel₀ h2ne]
  have hZ_ne0 : Z ≠ 0 := by
    intro h0
    have h1 : Z * Z = 0 := by rw [h0, zero_mul]
    rw [hZsq] at h1
    exact one_ne_zero h1
  have hρ₀_ne1 : ρ₀ ≠ 1 := by
    intro h1
    rw [hρ₀_eq] at h1
    exact hZ_ne0 (add_eq_left.mp h1)
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hcomm_XZ : X * Z - Z * X = ((2 : ℂ) * Complex.I) • Y := by
    rw [hXZ, hZX, neg_smul, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  have hY_ne : Y ≠ 0 := by
    intro h0
    have h1 : Y * Y = 0 := by rw [h0, zero_mul]
    rw [hYsq] at h1
    exact one_ne_zero h1
  have hd_ρ₀ : innerDeriv X ρ₀ ≠ 0 := by
    have heq : innerDeriv X ρ₀ = innerDeriv X Z := by
      rw [hρ₀_eq, map_add, innerDeriv_one, zero_add]
    rw [heq]
    intro h0
    rw [innerDeriv_apply, hcomm_XZ, smul_smul] at h0
    have hc : Complex.I * ((2 : ℂ) * Complex.I) = -2 := by
      calc Complex.I * ((2 : ℂ) * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = 2 * (-1) := by rw [Complex.I_mul_I]
        _ = -2 := by ring
    rw [hc] at h0
    exact hY_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hω_ρ₀Z : ω (ρ₀ * Z) = 1 := by
    rw [hρ₀_eq, add_mul, one_mul, hZsq, map_add, hωZ, hω1, zero_add]
  have hω_ρ₀X : ω (ρ₀ * X) = 0 := by
    rw [hρ₀_eq, add_mul, one_mul, hZX, map_add, map_smul, hωX, hωY, smul_zero, add_zero]
  have hX_unit : star X * X = 1 := by rw [hX_sa.star_eq, hXsq]
  have hω_Zρ₀ : ω (Z * ρ₀) = 1 := by
    have hst : star (ρ₀ * Z) = Z * ρ₀ := by
      rw [star_mul, hρ₀_ds.isSelfAdjoint.star_eq, hZ_sa.star_eq]
    rw [← hst, posMap_star ω, hω_ρ₀Z, star_one]
  have hω_Xρ₀ : ω (X * ρ₀) = 0 := by
    have hst : star (ρ₀ * X) = X * ρ₀ := by
      rw [star_mul, hρ₀_ds.isSelfAdjoint.star_eq, hX_sa.star_eq]
    rw [← hst, posMap_star ω, hω_ρ₀X, star_zero]
  have h1Z : gnsNormSq ω (1 + Z) = gnsNormSq ω 1 + gnsNormSq ω Z := by
    simpa [one_mul, mul_one, hωZ] using gnsNormSq_add_eq ω (star_one B.Alg) hZ_sa
  have hρZ : gnsNormSq ω ρ₀ + gnsNormSq ω Z < gnsNormSq ω (ρ₀ + Z) := by
    have h := gnsNormSq_add_eq ω hρ₀_ds.isSelfAdjoint hZ_sa
    rw [hω_ρ₀Z, hω_Zρ₀, Complex.one_re] at h
    linarith
  have hρX : gnsNormSq ω (ρ₀ + X) = gnsNormSq ω ρ₀ + gnsNormSq ω X := by
    simpa [hω_ρ₀X, hω_Xρ₀] using gnsNormSq_add_eq ω hρ₀_ds.isSelfAdjoint hX_sa
  exact ⟨ω, X, ρ₀, Z, hω1, hX_cent, hX_sa, hρ₀_ds, hρ₀_ne1, hZ_sa, hωZ, hZ_ne0, hd_ρ₀,
    h1Z, hρZ, hρX, gnsNormSq_unitary_conj hX_cent hX_unit ρ₀⟩

/-- Every `BoundedSystem` admits an asymmetric RG-fixed state `ω`, an off-fixed-point state `ψ`, and
a depth-2 horizon projection `P` such that the uniform horizon-saturating densities
`ρ₀, ρ₁, ρ₂, ρ_ω` satisfy `(φ P).re * gnsNormSq φ ρ_φ = 1` at each step while `gnsNormSq` runs
upward across two RG coarse-graining steps to the IR fixed-point value. -/
theorem exists_rg_horizon_capacity_flow_witness :
    ∃ (s₁ s₂ P ρ₀ ρ₁ ρ₂ ρ_ω : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ ≠ ψ ∧
      let L := B.weightedCoarseMap s₁ s₂ ω
      let ψ₁ := B.rgPullback L ψ
      let ψ₂ := B.rgPullback L ψ₁
      ψ ρ₀ = 1 ∧ ψ₁ ρ₁ = 1 ∧ ψ₂ ρ₂ = 1 ∧ ω ρ_ω = 1 ∧
      P * ρ₀ = ρ₀ ∧ P * ρ₁ = ρ₁ ∧ P * ρ₂ = ρ₂ ∧ P * ρ_ω = ρ_ω ∧
      (ψ P).re * gnsNormSq ψ ρ₀ = 1 ∧
      (ψ₁ P).re * gnsNormSq ψ₁ ρ₁ = 1 ∧
      (ψ₂ P).re * gnsNormSq ψ₂ ρ₂ = 1 ∧
      (ω P).re * gnsNormSq ω ρ_ω = 1 ∧
      gnsNormSq ψ ρ₀ < gnsNormSq ψ₁ ρ₁ ∧
      gnsNormSq ψ₁ ρ₁ < gnsNormSq ψ₂ ρ₂ ∧
      gnsNormSq ψ₂ ρ₂ = gnsNormSq ω ρ_ω := by
  rcases B.exists_asymmetric_rg_flow_witness with
    ⟨s₁, s₂, P, ω, ψ, h1, h2, hsum, _, hP, hω1, hψ1, _, _, _, hωfix, hψ_ne,
      hωP_pos, hψ2P_eq, hωP_lt_ψ1, hψ1P_lt_ψ⟩
  let L := B.weightedCoarseMap s₁ s₂ ω
  let ψ₁ := B.rgPullback L ψ
  let ψ₂ := B.rgPullback L ψ₁
  have hP_nonneg : (0 : B.Alg) ≤ P := by
    have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
    rw [← hsq]; exact star_mul_self_nonneg P
  have hsat : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), 0 < (φ P).re →
      let ρ : B.Alg := (φ P)⁻¹ • P
      φ ρ = 1 ∧ P * ρ = ρ ∧ gnsNormSq φ ρ = (φ P).re⁻¹ ∧ (φ P).re * gnsNormSq φ ρ = 1 := by
    intro φ hpos
    have hφP_eq : φ P = ((φ P).re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg φ hP_nonneg)).2.symm])
    have hφP_ne : φ P ≠ 0 := by rw [hφP_eq]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hinv_eq : (φ P)⁻¹ = (((φ P).re⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [hφP_eq]
      push_cast; rfl
    have hinv_star : star (φ P)⁻¹ = (φ P)⁻¹ := by
      rw [hinv_eq, Complex.star_def, Complex.conj_ofReal]
    have hφρ : φ ((φ P)⁻¹ • P) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφP_ne]
    have hPρ : P * ((φ P)⁻¹ • P) = (φ P)⁻¹ • P := by
      rw [mul_smul_comm, hP.1]
    have hgns : gnsNormSq φ ((φ P)⁻¹ • P) = (φ P).re⁻¹ := by
      unfold gnsNormSq
      rw [star_smul, hinv_star, smul_mul_smul_comm, hP.2.star_eq, hP.1, map_smul, smul_eq_mul,
        hinv_eq, hφP_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.ofReal_re]
      field_simp [hpos.ne']
    exact ⟨hφρ, hPρ, hgns, by rw [hgns, mul_inv_cancel₀ hpos.ne']⟩
  have hψ2P_pos : 0 < (ψ₂ P).re := by dsimp only [ψ₂, ψ₁, L]; rwa [hψ2P_eq]
  have hψ1P_pos : 0 < (ψ₁ P).re := lt_trans hωP_pos hωP_lt_ψ1
  have hψP_pos : 0 < (ψ P).re := lt_trans hψ1P_pos hψ1P_lt_ψ
  have hs0 := hsat ψ hψP_pos
  have hs1 := hsat ψ₁ hψ1P_pos
  have hs2 := hsat ψ₂ hψ2P_pos
  have hsω := hsat ω hωP_pos
  have hlt01 : gnsNormSq ψ ((ψ P)⁻¹ • P) < gnsNormSq ψ₁ ((ψ₁ P)⁻¹ • P) := by
    rw [hs0.2.2.1, hs1.2.2.1]
    exact inv_strictAnti₀ hψ1P_pos hψ1P_lt_ψ
  have hlt12 : gnsNormSq ψ₁ ((ψ₁ P)⁻¹ • P) < gnsNormSq ψ₂ ((ψ₂ P)⁻¹ • P) := by
    rw [hs1.2.2.1, hs2.2.2.1]
    exact inv_strictAnti₀ hψ2P_pos (by dsimp only [ψ₂, ψ₁, L]; rwa [hψ2P_eq])
  have heq2ω : gnsNormSq ψ₂ ((ψ₂ P)⁻¹ • P) = gnsNormSq ω ((ω P)⁻¹ • P) := by
    rw [hs2.2.2.1, hsω.2.2.1]
    dsimp only [ψ₂, ψ₁, L]; rw [hψ2P_eq]
  exact ⟨s₁, s₂, P, (ψ P)⁻¹ • P, (ψ₁ P)⁻¹ • P, (ψ₂ P)⁻¹ • P, (ω P)⁻¹ • P, ω, ψ,
    h1, h2, hsum, hP, hω1, hψ1, hωfix, hψ_ne,
    hs0.1, hs1.1, hs2.1, hsω.1, hs0.2.1, hs1.2.1, hs2.2.1, hsω.2.1,
    hs0.2.2.2, hs1.2.2.2, hs2.2.2.2, hsω.2.2.2, hlt01, hlt12, heq2ω⟩


/-- Every `BoundedSystem` admits an asymmetric RG-fixed state `ω` and horizon projection `P₁`
simultaneously carrying a diagonal Christensen–Ivan spectral triple `(Q₀, Q₁, Q₂, R_D)` scoped to
the commutative Cantor subspace `H_diag ⊂ ω.GNS` (where `R_D` vanishes on `H_diag⊥`) with positive
spectral dimension `B.spectralDim s₁ s₂ ω`, critical `p`-summability balance, nontrivial Dirac
commutator `B.gnsComm ω R_D P₁ ≠ 0`, and a saturated horizon-capacity state `ρ_ω` with
`(ω P₁).re * gnsNormSq ω ρ_ω = 1` and `1 < gnsNormSq ω ρ_ω`. -/
theorem exists_spectral_geometry_rg_horizon_witness :
    ∃ (s₁ s₂ P₁ ρ_ω : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
      (Q₀ Q₁ Q₂ R_D : ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧
      ω 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      IsSelfAdjoint R_D ∧
      ¬ Function.Surjective R_D ∧
      0 < ‖R_D.comp Q₂‖ ∧
      ‖R_D.comp Q₂‖ < ‖R_D.comp Q₁‖ ∧
      ‖R_D.comp Q₁‖ < ‖R_D.comp Q₀‖ ∧
      ‖R_D.comp Q₀‖ = 1 ∧
      B.gnsComm ω Q₂ P₁ = 0 ∧
      B.gnsComm ω (R_D.comp Q₂) P₁ = 0 ∧
      B.gnsComm ω R_D P₁ ≠ 0 ∧
      0 < B.spectralDim s₁ s₂ ω ∧
      Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) +
        B.spectralDim s₁ s₂ ω * Real.log ‖R_D.comp Q₁‖ = 0 ∧
      ω ρ_ω = 1 ∧
      P₁ * ρ_ω = ρ_ω ∧
      (ω P₁).re * gnsNormSq ω ρ_ω = 1 ∧
      1 < gnsNormSq ω ρ_ω := by
  rcases B.exists_christensen_ivan_spectral_dimension_witness with
    ⟨s₁, s₂, P₁, ω, Q₀, Q₁, Q₂, R_D, h1, h2, hsum, hP₁, hP₁_eq, hω1, hωfix, hw1, hw12,
      _, _, _, _, _, _, _, _, _, hRDs, hnsurj,
      hn2p, hn21, hn10, hn0, _, hcq2, hcrdq2, hcrdne, hd_pos, hcrit, _⟩
  have hP₁_nonneg : (0 : B.Alg) ≤ P₁ := by
    have hsq : star P₁ * P₁ = P₁ := by rw [hP₁.2.star_eq, hP₁.1]
    rw [← hsq]; exact star_mul_self_nonneg P₁
  have hωP₁_pos : 0 < (ω P₁).re := by rw [hP₁_eq]; exact hw1
  have hωP₁_lt1 : (ω P₁).re < 1 := by
    have hs : (ω (s₁ * star s₁)).re + (ω (s₂ * star s₂)).re = 1 := by
      have h := congrArg Complex.re (by rw [← map_add, hsum, hω1] :
        ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1)
      simpa only [Complex.add_re, Complex.one_re] using h
    rw [hP₁_eq]; linarith
  have hωP₁_eq : ω P₁ = ((ω P₁).re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg ω hP₁_nonneg)).2.symm])
  have hωP₁_ne : ω P₁ ≠ 0 := by rw [hωP₁_eq]; exact Complex.ofReal_ne_zero.mpr hωP₁_pos.ne'
  have hinv_eq : (ω P₁)⁻¹ = (((ω P₁).re⁻¹ : ℝ) : ℂ) := by
    conv_lhs => rw [hωP₁_eq]
    push_cast; rfl
  have hinv_star : star (ω P₁)⁻¹ = (ω P₁)⁻¹ := by
    rw [hinv_eq, Complex.star_def, Complex.conj_ofReal]
  let ρ_ω : B.Alg := (ω P₁)⁻¹ • P₁
  have hωρ : ω ρ_ω = 1 := by
    dsimp only [ρ_ω]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hωP₁_ne]
  have hPρ : P₁ * ρ_ω = ρ_ω := by
    dsimp only [ρ_ω]; rw [mul_smul_comm, hP₁.1]
  have hgns : gnsNormSq ω ρ_ω = (ω P₁).re⁻¹ := by
    unfold gnsNormSq
    dsimp only [ρ_ω]
    rw [star_smul, hinv_star, smul_mul_smul_comm, hP₁.2.star_eq, hP₁.1, map_smul, smul_eq_mul,
      hinv_eq, hωP₁_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_re]
    field_simp [hωP₁_pos.ne']
  have hsat : (ω P₁).re * gnsNormSq ω ρ_ω = 1 := by
    rw [hgns, mul_inv_cancel₀ hωP₁_pos.ne']
  have hgt1 : 1 < gnsNormSq ω ρ_ω := by
    rw [hgns]; exact (one_lt_inv₀ hωP₁_pos).mpr hωP₁_lt1
  exact ⟨s₁, s₂, P₁, ρ_ω, ω, Q₀, Q₁, Q₂, R_D, h1, h2, hsum, hP₁, hP₁_eq, hω1, hωfix,
    hRDs, hnsurj, hn2p, hn21, hn10, hn0, hcq2, hcrdq2, hcrdne, hd_pos, hcrit,
    hωρ, hPρ, hsat, hgt1⟩

/-- Whenever a branch weight shifts toward the lighter branch (`0 < ω(P₁) < ψ(P₁) < ψ(P₂)`), the
saturated horizon capacity `gnsNormSq` decreases while `spectralDim` increases and `modularBeta`
decreases. -/
theorem horizon_capacity_spectralDim_anti_of_weight_lt
    {s₁ s₂ ρ_ω ρ_ψ : B.Alg} {ω ψ : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1) (hψ1 : ψ 1 = 1)
    (hw1 : 0 < (ω (s₁ * star s₁)).re)
    (hlt : (ω (s₁ * star s₁)).re < (ψ (s₁ * star s₁)).re)
    (hord : (ψ (s₁ * star s₁)).re < (ψ (s₂ * star s₂)).re)
    (hsat_ω : (ω (s₁ * star s₁)).re * gnsNormSq ω ρ_ω = 1)
    (hsat_ψ : (ψ (s₁ * star s₁)).re * gnsNormSq ψ ρ_ψ = 1) :
    gnsNormSq ψ ρ_ψ < gnsNormSq ω ρ_ω ∧
    B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ ∧
    B.modularBeta s₁ s₂ ψ < B.modularBeta s₁ s₂ ω := by
  have hψ1_pos : 0 < (ψ (s₁ * star s₁)).re := lt_trans hw1 hlt
  have hω_inv : gnsNormSq ω ρ_ω = (ω (s₁ * star s₁)).re⁻¹ := by
    have h := congrArg (fun x ↦ (ω (s₁ * star s₁)).re⁻¹ * x) hsat_ω
    rwa [← mul_assoc, inv_mul_cancel₀ hw1.ne', one_mul, mul_one] at h
  have hψ_inv : gnsNormSq ψ ρ_ψ = (ψ (s₁ * star s₁)).re⁻¹ := by
    have h := congrArg (fun x ↦ (ψ (s₁ * star s₁)).re⁻¹ * x) hsat_ψ
    rwa [← mul_assoc, inv_mul_cancel₀ hψ1_pos.ne', one_mul, mul_one] at h
  refine ⟨?_,
    B.spectralDim_strictMono_of_weight_lt h1 h2 hsum hω1 hψ1 hw1 hlt hord,
    B.modularBeta_strictAnti_of_weight_lt hsum hω1 hψ1 hw1 hlt hord⟩
  rw [hψ_inv, hω_inv]
  exact inv_strictAnti₀ hw1 hlt

/-- Full-GNS Connes inner-fluctuation back-reaction drives a holographic horizon-capacity shift
coupled with spectral-dimension increase, modular-temperature decrease, and a permanent
self-consistent IR moduli shift `ω_A ≠ ω` on a single `BoundedSystem`. -/
theorem exists_full_gns_backreaction_horizon_and_dim_flow_witness :
    ∃ (s₁ s₂ P₁ ρ_ω ρ_ψA ρ_ωA : B.Alg) (ω ψ_A ω_A : B.Alg →ₚ[ℂ] ℂ)
      (R_D R_A A M : ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧
      ω 1 = 1 ∧ ψ_A 1 = 1 ∧ ω_A 1 = 1 ∧
      B.selfConsistentRG s₁ s₂ ω = ω ∧
      B.scaleShiftPullback s₁ s₂ ω = ω ∧
      B.selfConsistentRG s₁ s₂ ω_A = ω_A ∧
      B.scaleShiftPullback s₁ s₂ ω_A = ω_A ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧ ¬ Function.Surjective R_D ∧
      IsSelfAdjoint A ∧ M.comp (1 + A.comp R_D) = 1 ∧ (1 + A.comp R_D).comp M = 1 ∧
      R_A = B.connesFluctResolvent ω R_D A ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      ‖R_D‖ = 1 ∧ ‖R_D‖ < ‖R_A‖ ∧
      ψ_A = B.resolventState ω R_A ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ_A ≠ ψ_A ∧
      ω_A ≠ ω ∧
      ω ρ_ω = 1 ∧ ψ_A ρ_ψA = 1 ∧ ω_A ρ_ωA = 1 ∧
      P₁ * ρ_ω = ρ_ω ∧ P₁ * ρ_ψA = ρ_ψA ∧ P₁ * ρ_ωA = ρ_ωA ∧
      (ω P₁).re * gnsNormSq ω ρ_ω = 1 ∧
      (ψ_A P₁).re * gnsNormSq ψ_A ρ_ψA = 1 ∧
      (ω_A P₁).re * gnsNormSq ω_A ρ_ωA = 1 ∧
      1 < gnsNormSq ψ_A ρ_ψA ∧
      gnsNormSq ψ_A ρ_ψA = gnsNormSq ω_A ρ_ωA ∧
      gnsNormSq ψ_A ρ_ψA < gnsNormSq ω ρ_ω ∧
      0 < B.spectralDim s₁ s₂ ω ∧
      B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ_A ∧
      B.spectralDim s₁ s₂ ω_A = B.spectralDim s₁ s₂ ψ_A ∧
      0 < B.modularBeta s₁ s₂ ω_A ∧
      B.modularBeta s₁ s₂ ω_A = B.modularBeta s₁ s₂ ψ_A ∧
      B.modularBeta s₁ s₂ ψ_A < B.modularBeta s₁ s₂ ω := by
  rcases B.exists_full_gns_inner_fluctuation_backreaction_witness with
    ⟨s₁, s₂, _, _, _, ω, ψ_A, ω_A, _, _, _, _, _, R_D, R_A, _,
      _, _, _, _, _, _, _, A, M,
      h1, h2, hsum, _, hω1, hωsc, hωsh, hw1_pos, _, _,
      hRD_sa, hRD_inj, hRD_not_surj, _, _, hRD_norm,
      _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _,
      hA_sa, hML, hMR, hRA_eq, hRA_sa, hRA_inj, _, _, _, hRD_lt_RA, _, _,
      hψA_eq, hψA1, hψA_p1_gt, hψA_p1_lt_p2, _,
      hdim_ω_pos, hdim_lt, hβ_ψA_pos, hβ_lt, hnot_frozen,
      hωA1, hωA_sc, hωA_sh, hωA_ne, hωA_p1, _, hωA_dim, hωA_β, _, _⟩
  let P₁ : B.Alg := s₁ * star s₁
  have hP₁ : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hP₁_nonneg : (0 : B.Alg) ≤ P₁ := by
    have hsq : star P₁ * P₁ = P₁ := by rw [hP₁.2.star_eq, hP₁.1]
    rw [← hsq]; exact star_mul_self_nonneg P₁
  have hsat : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), 0 < (φ P₁).re →
      let ρ : B.Alg := (φ P₁)⁻¹ • P₁
      φ ρ = 1 ∧ P₁ * ρ = ρ ∧ gnsNormSq φ ρ = (φ P₁).re⁻¹ ∧ (φ P₁).re * gnsNormSq φ ρ = 1 := by
    intro φ hpos
    have hφP_eq : φ P₁ = ((φ P₁).re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg φ hP₁_nonneg)).2.symm])
    have hφP_ne : φ P₁ ≠ 0 := by rw [hφP_eq]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hinv_eq : (φ P₁)⁻¹ = (((φ P₁).re⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [hφP_eq]
      push_cast; rfl
    have hinv_star : star (φ P₁)⁻¹ = (φ P₁)⁻¹ := by
      rw [hinv_eq, Complex.star_def, Complex.conj_ofReal]
    have hφρ : φ ((φ P₁)⁻¹ • P₁) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφP_ne]
    have hPρ : P₁ * ((φ P₁)⁻¹ • P₁) = (φ P₁)⁻¹ • P₁ := by
      rw [mul_smul_comm, hP₁.1]
    have hgns : gnsNormSq φ ((φ P₁)⁻¹ • P₁) = (φ P₁).re⁻¹ := by
      unfold gnsNormSq
      rw [star_smul, hinv_star, smul_mul_smul_comm, hP₁.2.star_eq, hP₁.1, map_smul, smul_eq_mul,
        hinv_eq, hφP_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.ofReal_re]
      field_simp [hpos.ne']
    exact ⟨hφρ, hPρ, hgns, by rw [hgns, mul_inv_cancel₀ hpos.ne']⟩
  have hψA_p1_pos : 0 < (ψ_A P₁).re := lt_trans hw1_pos hψA_p1_gt
  have hωA_p1_pos : 0 < (ω_A P₁).re := by rw [show ω_A P₁ = ψ_A P₁ from hωA_p1]; exact hψA_p1_pos
  have hsω := hsat ω hw1_pos
  have hsψ := hsat ψ_A hψA_p1_pos
  have hsωA := hsat ω_A hωA_p1_pos
  have hψA_p1_lt1 : (ψ_A P₁).re < 1 := by
    have hs : (ψ_A (s₁ * star s₁)).re + (ψ_A (s₂ * star s₂)).re = 1 := by
      have h := congrArg Complex.re (by rw [← map_add, hsum, hψA1] :
        ψ_A (s₁ * star s₁) + ψ_A (s₂ * star s₂) = 1)
      simpa only [Complex.add_re, Complex.one_re] using h
    linarith
  have hgt1 : 1 < gnsNormSq ψ_A ((ψ_A P₁)⁻¹ • P₁) := by
    rw [hsψ.2.2.1]; exact (one_lt_inv₀ hψA_p1_pos).mpr hψA_p1_lt1
  have heq_gns : gnsNormSq ψ_A ((ψ_A P₁)⁻¹ • P₁) = gnsNormSq ω_A ((ω_A P₁)⁻¹ • P₁) := by
    rw [hsψ.2.2.1, hsωA.2.2.1, show ω_A P₁ = ψ_A P₁ from hωA_p1]
  have hmono := B.horizon_capacity_spectralDim_anti_of_weight_lt h1 h2 hsum hω1 hψA1
    hw1_pos hψA_p1_gt hψA_p1_lt_p2 hsω.2.2.2 hsψ.2.2.2
  exact ⟨s₁, s₂, P₁, (ω P₁)⁻¹ • P₁, (ψ_A P₁)⁻¹ • P₁, (ω_A P₁)⁻¹ • P₁, ω, ψ_A, ω_A,
    R_D, R_A, A, M, h1, h2, hsum, hP₁, rfl, hω1, hψA1, hωA1, hωsc, hωsh, hωA_sc, hωA_sh,
    hRD_sa, hRD_inj, hRD_not_surj, hA_sa, hML, hMR, hRA_eq, hRA_sa, hRA_inj,
    hRD_norm, hRD_lt_RA, hψA_eq, hnot_frozen, hωA_ne,
    hsω.1, hsψ.1, hsωA.1, hsω.2.1, hsψ.2.1, hsωA.2.1,
    hsω.2.2.2, hsψ.2.2.2, hsωA.2.2.2, hgt1, heq_gns, hmono.1,
    hdim_ω_pos, hdim_lt, hωA_dim, by rwa [hωA_β], hωA_β, hβ_lt⟩

/-- Along the 3-step weight-free `scaleShiftPullback` flow `ψ → ψ₁ → ψ₂ → ψ₃ = ω`, saturated
horizon capacity runs monotonically in lockstep with `spectralDim` and `modularBeta`. -/
theorem exists_scaleShift_horizon_and_dim_flow_witness :
    ∃ (s₁ s₂ P₁ ρ₀ ρ₁ ρ₂ ρ_ω : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧
      B.selfConsistentRG s₁ s₂ ω = ω ∧
      B.scaleShiftPullback s₁ s₂ ω = ω ∧
      let ψ₁ := B.scaleShiftPullback s₁ s₂ ψ
      let ψ₂ := B.scaleShiftPullback s₁ s₂ ψ₁
      let ψ₃ := B.scaleShiftPullback s₁ s₂ ψ₂
      ψ₃ = ω ∧
      ψ ρ₀ = 1 ∧ ψ₁ ρ₁ = 1 ∧ ψ₂ ρ₂ = 1 ∧ ω ρ_ω = 1 ∧
      P₁ * ρ₀ = ρ₀ ∧ P₁ * ρ₁ = ρ₁ ∧ P₁ * ρ₂ = ρ₂ ∧ P₁ * ρ_ω = ρ_ω ∧
      (ψ P₁).re * gnsNormSq ψ ρ₀ = 1 ∧
      (ψ₁ P₁).re * gnsNormSq ψ₁ ρ₁ = 1 ∧
      (ψ₂ P₁).re * gnsNormSq ψ₂ ρ₂ = 1 ∧
      (ω P₁).re * gnsNormSq ω ρ_ω = 1 ∧
      gnsNormSq ψ ρ₀ < gnsNormSq ψ₁ ρ₁ ∧
      gnsNormSq ψ₁ ρ₁ < gnsNormSq ψ₂ ρ₂ ∧
      gnsNormSq ψ₂ ρ₂ < gnsNormSq ω ρ_ω ∧
      0 < B.spectralDim s₁ s₂ ω ∧
      B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ₂ ∧
      B.spectralDim s₁ s₂ ψ₂ < B.spectralDim s₁ s₂ ψ₁ ∧
      B.spectralDim s₁ s₂ ψ₁ < B.spectralDim s₁ s₂ ψ ∧
      0 < B.modularBeta s₁ s₂ ψ ∧
      B.modularBeta s₁ s₂ ψ < B.modularBeta s₁ s₂ ψ₁ ∧
      B.modularBeta s₁ s₂ ψ₁ < B.modularBeta s₁ s₂ ψ₂ ∧
      B.modularBeta s₁ s₂ ψ₂ < B.modularBeta s₁ s₂ ω := by
  rcases B.exists_scaleShift_branch_flow_witness with
    ⟨s₁, s₂, ω, ψ, h1, h2, hsum, _, hω1, hψ1, hωsc, hωsh, hψ3,
      hw0, h02, h21, h10, h0m, h01', h12', h2ω'⟩
  let P₁ : B.Alg := s₁ * star s₁
  let ψ₁ := B.scaleShiftPullback s₁ s₂ ψ
  let ψ₂ := B.scaleShiftPullback s₁ s₂ ψ₁
  have hψ₁1 : ψ₁ 1 = 1 := B.scaleShiftPullback_one hsum hψ1
  have hψ₂1 : ψ₂ 1 = 1 := B.scaleShiftPullback_one hsum hψ₁1
  have hP₁ : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hP₁_nonneg : (0 : B.Alg) ≤ P₁ := by
    have hsq : star P₁ * P₁ = P₁ := by rw [hP₁.2.star_eq, hP₁.1]
    rw [← hsq]; exact star_mul_self_nonneg P₁
  have hsat : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), 0 < (φ P₁).re →
      let ρ : B.Alg := (φ P₁)⁻¹ • P₁
      φ ρ = 1 ∧ P₁ * ρ = ρ ∧ gnsNormSq φ ρ = (φ P₁).re⁻¹ ∧ (φ P₁).re * gnsNormSq φ ρ = 1 := by
    intro φ hpos
    have hφP_eq : φ P₁ = ((φ P₁).re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg φ hP₁_nonneg)).2.symm])
    have hφP_ne : φ P₁ ≠ 0 := by rw [hφP_eq]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hinv_eq : (φ P₁)⁻¹ = (((φ P₁).re⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [hφP_eq]
      push_cast; rfl
    have hinv_star : star (φ P₁)⁻¹ = (φ P₁)⁻¹ := by
      rw [hinv_eq, Complex.star_def, Complex.conj_ofReal]
    have hφρ : φ ((φ P₁)⁻¹ • P₁) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφP_ne]
    have hPρ : P₁ * ((φ P₁)⁻¹ • P₁) = (φ P₁)⁻¹ • P₁ := by
      rw [mul_smul_comm, hP₁.1]
    have hgns : gnsNormSq φ ((φ P₁)⁻¹ • P₁) = (φ P₁).re⁻¹ := by
      unfold gnsNormSq
      rw [star_smul, hinv_star, smul_mul_smul_comm, hP₁.2.star_eq, hP₁.1, map_smul, smul_eq_mul,
        hinv_eq, hφP_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.ofReal_re]
      field_simp [hpos.ne']
    exact ⟨hφρ, hPρ, hgns, by rw [hgns, mul_inv_cancel₀ hpos.ne']⟩
  have hw2_pos : 0 < (ψ₂ P₁).re := lt_trans hw0 h02
  have hw1_pos : 0 < (ψ₁ P₁).re := lt_trans hw2_pos h21
  have hw_pos : 0 < (ψ P₁).re := lt_trans hw1_pos h10
  have hord2 : (ψ₂ P₁).re < (ψ₂ (s₂ * star s₂)).re :=
    lt_trans (lt_trans h21 h10) (lt_trans h0m (lt_trans h01' h12'))
  have hord1 : (ψ₁ P₁).re < (ψ₁ (s₂ * star s₂)).re := lt_trans h10 (lt_trans h0m h01')
  have hordω : (ω P₁).re < (ω (s₂ * star s₂)).re := lt_trans h02 (lt_trans hord2 h2ω')
  have hs0 := hsat ψ hw_pos
  have hs1 := hsat ψ₁ hw1_pos
  have hs2 := hsat ψ₂ hw2_pos
  have hsω := hsat ω hw0
  have hmω2 := B.horizon_capacity_spectralDim_anti_of_weight_lt h1 h2 hsum hω1 hψ₂1
    hw0 h02 hord2 hsω.2.2.2 hs2.2.2.2
  have hm21 := B.horizon_capacity_spectralDim_anti_of_weight_lt h1 h2 hsum hψ₂1 hψ₁1
    hw2_pos h21 hord1 hs2.2.2.2 hs1.2.2.2
  have hm10 := B.horizon_capacity_spectralDim_anti_of_weight_lt h1 h2 hsum hψ₁1 hψ1
    hw1_pos h10 h0m hs1.2.2.2 hs0.2.2.2
  exact ⟨s₁, s₂, P₁, (ψ P₁)⁻¹ • P₁, (ψ₁ P₁)⁻¹ • P₁, (ψ₂ P₁)⁻¹ • P₁, (ω P₁)⁻¹ • P₁, ω, ψ,
    h1, h2, hsum, hP₁, rfl, hω1, hψ1, hωsc, hωsh, hψ3,
    hs0.1, hs1.1, hs2.1, hsω.1, hs0.2.1, hs1.2.1, hs2.2.1, hsω.2.1,
    hs0.2.2.2, hs1.2.2.2, hs2.2.2.2, hsω.2.2.2,
    hm10.1, hm21.1, hmω2.1,
    B.spectralDim_pos h1 h2 hsum hw0 hordω, hmω2.2.1, hm21.2.1, hm10.2.1,
    B.modularBeta_pos hw_pos h0m, hm10.2.2, hm21.2.2, hmω2.2.2⟩

end BoundedSystem
