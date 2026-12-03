module

public import BoundedSystem.QuantumFieldTheory

/-!
This module derives algebraic spacetime geometry, unitary gauge invariance, causal focusing,
holographic horizon capacity bounds, and linearized purity thermodynamics for any `BoundedSystem`:

- Unitary gauge conjugation `U * x * star U` is isometric for `star U * U = 1` and preserves `ω`,
  `purity ω`, `hsDistSq ω`, and `projectionEntropy ω` for `U ∈ stateCentralizer ω`.
- The commutator Lipschitz seminorm `lipNorm D a = ‖adOp D a‖` obeys the Leibniz rule and unitary
  and automorphism invariance, inducing the Connes spectral pseudometric
  `spectralDist ω D ρ₁ ρ₂ : ENNReal`, symmetric, satisfying the triangle inequality, separating
  states distinguished by `ω`, invariant under centralizer two-sided unitaries and `ω`-preserving
  automorphisms fixing `D`, assigning infinite distance across disconnected commutant sectors, and
  separating splitting slices by at least `1` in normalized states.
- The causal focusing defect `causalFocusingDefect f j r` is non-negative whenever
  `f ^ (j + r) ≠ 0`, vanishes on unit-norm partial-isometry powers, and is strictly positive on a
  directed mode `f ∈ B.Dir`.
- Normalized self-adjoint states `ρ` supported inside a projection `P` with positive weight satisfy
  `1 ≤ (ω P).re * purity ω ρ`, with equality if and only if `hsDistSq ω ρ ((ω P).re⁻¹ • P) = 0`.
- The quadratic expansion and first-order variation of `purity ω` around self-adjoint `ρ₀` equal
  `2 * (ω (ρ₀ * δρ)).re`, vanish at `1` for zero-mean perturbations, and vanish along centralizer
  Schrödinger evolutions.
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
theorem lipNorm_smul_one (D : B.Alg) (c : ℂ) : lipNorm D (c • (1 : B.Alg)) = 0 := by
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

/-- Incremental causal focusing defect
`branchingRate f (j + r) - (branchingRate f j + branchingRate f r)` measuring non-abelian causal
curvature between consecutive causal steps along `f : A`. -/
noncomputable def causalFocusingDefect (f : B.Alg) (j r : ℕ) : ℝ :=
  branchingRate f (j + r) - (branchingRate f j + branchingRate f r)

/-- The causal focusing defect is non-negative whenever `f ^ (j + r) ≠ 0`. -/
theorem causalFocusingDefect_nonneg {f : B.Alg} {j r : ℕ} (hne : f ^ (j + r) ≠ 0) :
    0 ≤ causalFocusingDefect f j r :=
  sub_nonneg.mpr (branchingRate_superadditive hne)

/-- Any unit-norm operator whose powers at `j`, `r`, and `j + r` all have unit norm has zero causal
focusing defect. -/
theorem causalFocusingDefect_eq_zero_of_norm_pow_eq_one {f : B.Alg} {j r : ℕ}
    (h1 : ‖f‖ = 1) (hj : ‖f ^ j‖ = 1) (hr : ‖f ^ r‖ = 1) (hjr : ‖f ^ (j + r)‖ = 1) :
    causalFocusingDefect f j r = 0 := by
  rw [causalFocusingDefect, branchingRate_eq_zero_of_norm_pow_eq_one h1 hjr,
    branchingRate_eq_zero_of_norm_pow_eq_one h1 hj, branchingRate_eq_zero_of_norm_pow_eq_one h1 hr,
    add_zero, sub_self]

/-- For any self-adjoint Pauli triple satisfying `Z * X = (-i) • Y` and `Y * Y = 1` in a nontrivial
C⋆-algebra, `lipNorm X Z = 2`. -/
theorem lipNorm_pauli_eq_two {X Y Z : B.Alg} (hX : IsSelfAdjoint X)
    (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z) (hYsq : Y * Y = 1)
    (hZX : Z * X = (-Complex.I) • Y) :
    lipNorm X Z = 2 := by
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ.star_eq, hX.star_eq, star_smul, hY.star_eq, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg] at h
    exact h
  have hcomm : adOp X Z = ((2 : ℂ) * Complex.I) • Y := by
    rw [adOp_apply, hXZ, hZX, neg_smul, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  have hnormY : ‖Y‖ = 1 := by
    have hsq : ‖Y‖ * ‖Y‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, hY.star_eq, hYsq, norm_one]
    nlinarith [norm_nonneg Y]
  rw [lipNorm, hcomm, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hnormY,
    mul_one]

end GeneralAlgebraicGeometry

section StateCovariantGR

variable {B : BoundedSystem.{u}}

/-- Any positive functional `ω` is invariant under conjugation by any isometry
`U ∈ stateCentralizer ω` with `star U * U = 1`. -/
theorem posMap_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (x : B.Alg) : ω (U * x * star U) = ω x := by
  rw [← (star_mem hU_cent) (U * x), ← mul_assoc, hU, one_mul]

/-- `purity ω` is invariant under conjugation by any centralizer isometry `star U * U = 1`. -/
theorem purity_unitary_conj {ω : B.Alg →ₚ[ℂ] ℂ} {U : B.Alg} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (ρ : B.Alg) : purity ω (U * ρ * star U) = purity ω ρ := by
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
  change purity ω (U * ρ₁ * star U - U * ρ₂ * star U) = purity ω (ρ₁ - ρ₂)
  rw [hsub, purity_unitary_conj hU_cent hU]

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

/-- Lower bound on `spectralDist ω D` from any non-commuting test observable `a`. -/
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

/-- Any observable `a` with `ω ((ρ₁ - ρ₂) * a) ≠ 0` gives `0 < spectralDist ω D ρ₁ ρ₂`. -/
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

/-- State-independent lower bound `1 ≤ spectralDist ω D ρ₁ ρ₂` whenever `ρ₁ - ρ₂ = 2 • Z` for an
involution `Z * Z = 1` with `lipNorm D Z = 2`, valid in every normalized state `ω`. -/
theorem one_le_spectralDist_of_involution_diff {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {D Z ρ₁ ρ₂ :
    B.Alg}
    (hZ : Z * Z = 1) (hdiff : ρ₁ - ρ₂ = (2 : ℂ) • Z) (hlip : lipNorm D Z = 2) :
    (1 : ENNReal) ≤ spectralDist ω D ρ₁ ρ₂ := by
  have hω : ω ((ρ₁ - ρ₂) * Z) = 2 := by
    rw [hdiff, smul_mul_assoc, hZ, map_smul, h1, smul_eq_mul, mul_one]
  have hlb := ofReal_div_lipNorm_le_spectralDist ω D ρ₁ ρ₂ Z (by rw [hlip]; norm_num)
  rw [hω, hlip, Complex.norm_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_one] at hlb
  exact hlb

private theorem hsDistSq_uniform_horizon_eq {ω : B.Alg →ₚ[ℂ] ℂ} {P ρ : B.Alg}
    (hP : IsProjection P) (hP_pos : 0 < (ω P).re) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_ω : ω ρ = 1) (hsupp : P * ρ = ρ) :
    hsDistSq ω ρ ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = purity ω ρ - (ω P).re⁻¹ := by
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
  change (ω (star δ * δ)).re = purity ω ρ - p⁻¹
  rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, hρ_ω, hP_real]
  simp only [smul_eq_mul, mul_one, ← Complex.ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  change purity ω ρ - p⁻¹ - p⁻¹ + p⁻¹ ^ 2 * p = purity ω ρ - p⁻¹
  have hp_ne : p ≠ 0 := hP_pos.ne'
  field_simp
  ring

/-- Every normalized self-adjoint state `ρ` supported inside a projection `P` with positive weight
satisfies the holographic horizon capacity bound `1 ≤ (ω P).re * purity ω ρ`. -/
theorem one_le_posMap_mul_purity_of_supported {ω : B.Alg →ₚ[ℂ] ℂ} {P ρ : B.Alg}
    (hP : IsProjection P) (hP_pos : 0 < (ω P).re) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_ω : ω ρ = 1) (hsupp : P * ρ = ρ) :
    1 ≤ (ω P).re * purity ω ρ := by
  have hnn : 0 ≤ hsDistSq ω ρ ((((ω P).re⁻¹ : ℝ) : ℂ) • P) := hsDistSq_nonneg ω _ _
  rw [hsDistSq_uniform_horizon_eq hP hP_pos hρ_sa hρ_ω hsupp] at hnn
  have hinv : (ω P).re⁻¹ ≤ purity ω ρ := sub_nonneg.mp hnn
  have hmul := mul_le_mul_of_nonneg_left hinv hP_pos.le
  rwa [mul_inv_cancel₀ hP_pos.ne'] at hmul

/-- Equality in the holographic horizon capacity bound holds if and only if `ρ` has zero
Hilbert–Schmidt distance from the uniform horizon state `(ω P).re⁻¹ • P`. -/
theorem posMap_mul_purity_eq_one_iff_hsDistSq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {P ρ : B.Alg}
    (hP : IsProjection P) (hP_pos : 0 < (ω P).re) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_ω : ω ρ = 1) (hsupp : P * ρ = ρ) :
    (ω P).re * purity ω ρ = 1 ↔ hsDistSq ω ρ ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = 0 := by
  rw [hsDistSq_uniform_horizon_eq hP hP_pos hρ_sa hρ_ω hsupp]
  have hp_ne : (ω P).re ≠ 0 := hP_pos.ne'
  constructor
  · intro heq
    have hpur : purity ω ρ = (ω P).re⁻¹ := by
      calc
        purity ω ρ = (ω P).re⁻¹ * ((ω P).re * purity ω ρ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
        _ = (ω P).re⁻¹ := by rw [heq, mul_one]
    rw [hpur, sub_self]
  · intro h0
    have hpur : purity ω ρ = (ω P).re⁻¹ := sub_eq_zero.mp h0
    rw [hpur, mul_inv_cancel₀ hp_ne]

/-- Quadratic expansion of `purity ω` along any self-adjoint perturbation `ρ₀ + t • δρ`. -/
theorem purity_perturb_eq (ω : B.Alg →ₚ[ℂ] ℂ) {ρ₀ δρ : B.Alg} (h0 : IsSelfAdjoint ρ₀)
    (hδ : IsSelfAdjoint δρ) (t : ℝ) :
    purity ω (ρ₀ + (t : ℂ) • δρ) =
      purity ω ρ₀ + (2 * (ω (ρ₀ * δρ)).re) * t + purity ω δρ * t ^ 2 := by
  have hsa : IsSelfAdjoint (ρ₀ + (t : ℂ) • δρ) := by
    change star (ρ₀ + (t : ℂ) • δρ) = ρ₀ + (t : ℂ) • δρ
    rw [star_add, star_smul, h0.star_eq, hδ.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hmul : star (ρ₀ + (t : ℂ) • δρ) * (ρ₀ + (t : ℂ) • δρ) =
      star ρ₀ * ρ₀ + (t : ℂ) • (ρ₀ * δρ) + (t : ℂ) • (δρ * ρ₀) +
        ((t ^ 2 : ℝ) : ℂ) • (star δρ * δρ) := by
    rw [hsa.star_eq, h0.star_eq, hδ.star_eq]
    calc
      (ρ₀ + (t : ℂ) • δρ) * (ρ₀ + (t : ℂ) • δρ)
        = ρ₀ * ρ₀ + (t : ℂ) • (ρ₀ * δρ) + (t : ℂ) • (δρ * ρ₀) +
          ((t : ℂ) * (t : ℂ)) • (δρ * δρ) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
          abel
      _ = ρ₀ * ρ₀ + (t : ℂ) • (ρ₀ * δρ) + (t : ℂ) • (δρ * ρ₀) +
          ((t ^ 2 : ℝ) : ℂ) • (δρ * δρ) := by
          rw [← Complex.ofReal_mul, sq]
  have hcross_re : (ω (δρ * ρ₀)).re = (ω (ρ₀ * δρ)).re := by
    have hst : star (ρ₀ * δρ) = δρ * ρ₀ := by rw [star_mul, h0.star_eq, hδ.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  change (ω (star (ρ₀ + (t : ℂ) • δρ) * (ρ₀ + (t : ℂ) • δρ))).re = _
  rw [hmul, map_add, map_add, map_add]
  simp only [map_smul, smul_eq_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hcross_re]
  change purity ω ρ₀ + t * (ω (ρ₀ * δρ)).re + t * (ω (ρ₀ * δρ)).re + t ^ 2 * purity ω δρ = _
  ring

/-- Linearized first law of purity along any self-adjoint perturbation `ρ₀ + t • δρ`. -/
theorem hasDerivAt_purity_perturb (ω : B.Alg →ₚ[ℂ] ℂ) {ρ₀ δρ : B.Alg} (h0 : IsSelfAdjoint ρ₀)
    (hδ : IsSelfAdjoint δρ) :
    HasDerivAt (fun t : ℝ ↦ purity ω (ρ₀ + (t : ℂ) • δρ)) (2 * (ω (ρ₀ * δρ)).re) 0 := by
  have hfun : (fun t : ℝ ↦ purity ω (ρ₀ + (t : ℂ) • δρ)) =
      fun t : ℝ ↦ purity ω ρ₀ + (2 * (ω (ρ₀ * δρ)).re) * t + purity ω δρ * t ^ 2 := by
    funext t
    exact purity_perturb_eq ω h0 hδ t
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ purity ω ρ₀ + (2 * (ω (ρ₀ * δρ)).re) * t)
      (0 + (2 * (ω (ρ₀ * δρ)).re) * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (purity ω ρ₀)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (ω (ρ₀ * δρ)).re))
  have hd2 : HasDerivAt (fun t : ℝ ↦ purity ω δρ * t ^ 2)
      (purity ω δρ * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_mul (purity ω δρ)
  convert hd1.add hd2 using 1
  ring

/-- At the reference density `1`, every zero-mean self-adjoint perturbation has zero first-order
purity variation. -/
theorem hasDerivAt_purity_reference {ω : B.Alg →ₚ[ℂ] ℂ} {δρ : B.Alg} (hδ : IsSelfAdjoint δρ)
    (hω : ω δρ = 0) :
    HasDerivAt (fun t : ℝ ↦ purity ω (1 + (t : ℂ) • δρ)) 0 0 := by
  have h := hasDerivAt_purity_perturb ω (star_one B.Alg) hδ
  simpa [one_mul, hω] using h

/-- `purity ω` has zero time derivative along every centralizer Schrödinger evolution
`schrodingerEvol H t ρ`. -/
theorem hasDerivAt_purity_schrodingerEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg} (hH_cent :
    H ∈ stateCentralizer ω)
    (hH : IsSelfAdjoint H) (ρ : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ purity ω (schrodingerEvol H s ρ)) 0 t := by
  have hconst : (fun s : ℝ ↦ purity ω (schrodingerEvol H s ρ)) = fun _ ↦ purity ω ρ := by
    funext s
    exact purity_schrodingerEvol hH_cent hH s ρ
  rw [hconst]
  exact hasDerivAt_const t (purity ω ρ)

end StateCovariantGR

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` contains a directed mode `f ∈ B.Dir` with strictly positive causal
focusing defect `0 < causalFocusingDefect f 1 1`. -/
theorem exists_dir_causalFocusingDefect_pos :
    ∃ f : B.Alg, f ∈ B.Dir ∧ f ^ 2 ≠ 0 ∧ 0 < causalFocusingDefect f 1 1 := by
  rcases B.exists_pos_branchingRate_in_dir with ⟨f, hf_dir, hf2, hrate⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ hf2 (by rw [h0, zero_pow (by norm_num)])
  have hr1 : branchingRate f 1 = 0 := by
    rw [branchingRate, survivalRatio_one hf_ne, Real.log_one, neg_zero]
  refine ⟨f, hf_dir, hf2, ?_⟩
  rw [causalFocusingDefect, hr1, add_zero, sub_zero]
  exact hrate

/-- Every `BoundedSystem` contains a self-adjoint Dirac operator `D` and two orthogonal projections
whose scaled slices are separated by Connes spectral distance at least `1` in every normalized
state `ω : B.Alg →ₚ[ℂ] ℂ`. -/
theorem exists_unit_spectralDist_separation :
    ∃ D P₁ P₂ : B.Alg,
      IsSelfAdjoint D ∧ IsProjection P₁ ∧ IsProjection P₂ ∧ P₁ + P₂ = 1 ∧
        ∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 →
          (1 : ENNReal) ≤ spectralDist ω D ((2 : ℂ) • P₁) ((2 : ℂ) • P₂) := by
  rcases B.exists_pauli_triple with
    ⟨_, _, _, X, Y, Z, _, _, _, _, _, _, hX, hY, hZ, _, hYsq, hZsq, _, hZX, _⟩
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
  have hdiff : (2 : ℂ) • P₁ - (2 : ℂ) • P₂ = (2 : ℂ) • Z := by
    simp only [P₁, P₂, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
    rw [two_smul]
    abel
  refine ⟨X, P₁, P₂, hX, hP₁, hP₂, hadd, fun ω h1 ↦ ?_⟩
  exact one_le_spectralDist_of_involution_diff h1 hZsq hdiff
    (lipNorm_pauli_eq_two hX hY hZ hYsq hZX)

/-- Every `BoundedSystem` contains a unit-norm isometry `s` whose powers all have unit norm and
whose causal focusing defect vanishes identically for all `j, r : ℕ`, contrasting with the strictly
positive focusing defect of directed modes in `exists_dir_causalFocusingDefect_pos`. -/
theorem exists_flat_causal_isometry :
    ∃ s : B.Alg,
      star s * s = 1 ∧
      (∀ k : ℕ, ‖s ^ k‖ = 1) ∧
      (∀ j r : ℕ, causalFocusingDefect s j r = 0) := by
  rcases B.exists_klein4_dir_splitting with ⟨s₁, _, _, _, h1, _⟩
  have hpow : ∀ k : ℕ, star (s₁ ^ k) * s₁ ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, star_mul, mul_assoc, ← mul_assoc (star (s₁ ^ k)) (s₁ ^ k), ih, one_mul, h1]
  have hnorm : ∀ k : ℕ, ‖s₁ ^ k‖ = 1 := by
    intro k
    have hsq : ‖s₁ ^ k‖ * ‖s₁ ^ k‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, hpow k, norm_one]
    nlinarith [norm_nonneg (s₁ ^ k)]
  refine ⟨s₁, h1, hnorm, fun j r ↦ ?_⟩
  have h1n : ‖s₁‖ = 1 := by simpa using hnorm 1
  exact causalFocusingDefect_eq_zero_of_norm_pow_eq_one h1n (hnorm j) (hnorm r) (hnorm (j + r))

/-- Every `BoundedSystem` admits a normalized state `ω`, a self-adjoint Dirac operator `D`, a
nontrivial centralizer two-sided unitary `U ≠ 1`, an `ω`-preserving `*-algebra` automorphism `Φ`
fixing `D`, orthogonal splitting projections `P₁, P₂` with distinct density states `ρ₁, ρ₂` swapped
by both `U`-conjugation and `Φ`, and disconnected commutant-sector density states `σ₁, σ₂`,
witnessing unitary gauge invariance of `‖·‖`, `ω`, `purity`, `hsDistSq`, `projectionEntropy`,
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
      purity ω (U * ρ₁ * star U) = purity ω ρ₁ ∧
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
    exact ⟨hP, isDensityState_scaled_proj hP hP_cent (by norm_num) hωP⟩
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
    purity_unitary_conj hY_cent hU1 ρ₁,
    hsDistSq_unitary_conj hY_cent hU1 ρ₁ ρ₂,
    projectionEntropy_unitary_conj hY_cent hU1 P₁,
    lipNorm_unitary_conj hU1 X ρ₁,
    spectralDist_unitary_conj hY_cent hU1 hU2 X ρ₁ ρ₂,
    spectralDist_aut_of_invariant hωflip hflipX ρ₁ ρ₂,
    one_le_spectralDist_of_involution_diff hω1 hZsq hρ_diff
      (lipNorm_pauli_eq_two hX_sa hY_sa hZ_sa hYsq hZX),
    hσ_top⟩

/-- For every `n ≥ 2`, `B` admits a normalized state `ω`, a nontrivial centralizer horizon
projection `P` of weight `(ω P).re = (n : ℝ)⁻¹`, a uniform horizon density state `ρ_unif` supported
in `P` that saturates the holographic horizon capacity bound `(ω P).re * purity ω ρ_unif = 1` with
zero Hilbert–Schmidt defect, and a localized horizon density state `ρ_loc` supported in `P` with
strictly greater capacity product `(ω P).re * purity ω ρ_loc = 2` and strictly positive
Hilbert–Schmidt defect `n`. -/
theorem exists_holographic_horizon_capacity_witness (n : ℕ) (hn : 2 ≤ n) :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P ρ_unif ρ_loc : B.Alg),
      ω 1 = 1 ∧
      IsProjection P ∧ P ∈ stateCentralizer ω ∧ P ≠ 0 ∧ P ≠ 1 ∧
      (ω P).re = (n : ℝ)⁻¹ ∧
      IsDensityState ω ρ_unif ∧ P * ρ_unif = ρ_unif ∧
      (ω P).re * purity ω ρ_unif = 1 ∧
      hsDistSq ω ρ_unif ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = 0 ∧
      IsDensityState ω ρ_loc ∧ P * ρ_loc = ρ_loc ∧
      (ω P).re * purity ω ρ_loc = 2 ∧
      hsDistSq ω ρ_loc ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = (n : ℝ) := by
  rcases B.exists_k_fold_hierarchy (2 * n) (by omega) with
    ⟨ω, V, hω1, hV1, hV2, _, hunit, _, _⟩
  let q : ℕ → B.Alg := fun i ↦ V 1 i * star (V 1 i)
  have hq : ∀ i < 2 * n, IsProjection (q i) := fun i hi ↦
    ⟨by
      change (V 1 i * star (V 1 i)) * (V 1 i * star (V 1 i)) = V 1 i * star (V 1 i)
      calc
        (V 1 i * star (V 1 i)) * (V 1 i * star (V 1 i))
          = V 1 i * (star (V 1 i) * V 1 i) * star (V 1 i) := by simp only [mul_assoc]
        _ = V 1 i * star (V 1 i) := by rw [hV1 1 i (by simpa using hi), mul_one],
     by change star (V 1 i * star (V 1 i)) = V 1 i * star (V 1 i); rw [star_mul, star_star]⟩
  have hq_orth : ∀ i < 2 * n, ∀ j < 2 * n, i ≠ j → q i * q j = 0 := fun i hi j hj hne ↦ by
    change (V 1 i * star (V 1 i)) * (V 1 j * star (V 1 j)) = 0
    calc
      (V 1 i * star (V 1 i)) * (V 1 j * star (V 1 j))
        = V 1 i * (star (V 1 i) * V 1 j) * star (V 1 j) := by simp only [mul_assoc]
      _ = 0 := by rw [hV2 1 i (by simpa using hi) j (by simpa using hj) hne, mul_zero, zero_mul]
  have hq_wt : ∀ i < 2 * n, q i ∈ stateCentralizer ω ∧ ω (q i) = ((2 : ℂ) * (n : ℂ))⁻¹ := by
    intro i hi
    have hi' : i < (2 * n) ^ 1 := by simpa using hi
    have hu := hunit 1 i hi' i hi'
    simpa [q] using hu
  let P : B.Alg := q 0 + q 1
  have h01 : q 0 * q 1 = 0 := hq_orth 0 (by omega) 1 (by omega) (by omega)
  have h10 : q 1 * q 0 = 0 := hq_orth 1 (by omega) 0 (by omega) (by omega)
  have hP : IsProjection P :=
    ⟨by
      change (q 0 + q 1) * (q 0 + q 1) = q 0 + q 1
      rw [add_mul, mul_add, mul_add, (hq 0 (by omega)).1, (hq 1 (by omega)).1, h01, h10,
        add_zero, zero_add],
     by
      change star (q 0 + q 1) = q 0 + q 1
      rw [star_add, (hq 0 (by omega)).2.star_eq, (hq 1 (by omega)).2.star_eq]⟩
  have hP_cent : P ∈ stateCentralizer ω :=
    add_mem (hq_wt 0 (by omega)).1 (hq_wt 1 (by omega)).1
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hωP : ω P = (n : ℂ)⁻¹ := by
    change ω (q 0 + q 1) = (n : ℂ)⁻¹
    rw [map_add, (hq_wt 0 (by omega)).2, (hq_wt 1 (by omega)).2]
    apply mul_left_cancel₀ (mul_ne_zero h2_ne hn_ne)
    rw [mul_add, mul_inv_cancel₀ (mul_ne_zero h2_ne hn_ne), mul_assoc, mul_inv_cancel₀ hn_ne,
      mul_one]
    norm_num
  have hωP_re : (ω P).re = (n : ℝ)⁻¹ := by
    rw [hωP, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hωP_pos : 0 < (ω P).re := by
    rw [hωP_re]
    exact inv_pos.mpr hn_pos
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have h := congrArg ω h0
    rw [hωP, map_zero] at h
    exact inv_ne_zero hn_ne h
  have hP_ne1 : P ≠ 1 := by
    intro h1
    have h := congrArg (fun x ↦ (ω x).re) h1
    rw [hωP_re, hω1, Complex.one_re] at h
    have hn1 : (n : ℝ) = 1 := by
      calc
        (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ = (n : ℝ) * (n : ℝ)⁻¹ := by rw [← h]
        _ = 1 := mul_inv_cancel₀ hn_pos.ne'
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let ρ_unif : B.Alg := (n : ℂ) • P
  let ρ_loc : B.Alg := ((2 : ℂ) * (n : ℂ)) • q 0
  have hρu_ds : IsDensityState ω ρ_unif := by
    have hds := isDensityState_scaled_proj hP hP_cent hn_pos (by simpa using hωP)
    simpa [ρ_unif] using hds
  have hρu_supp : P * ρ_unif = ρ_unif := by
    simp only [ρ_unif, mul_smul_comm, hP.1]
  have hρu_eq : ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = ρ_unif := by
    simp only [hωP_re, inv_inv, Complex.ofReal_natCast, ρ_unif]
  have hρu_hs : hsDistSq ω ρ_unif ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = 0 := by
    rw [hρu_eq]
    simp [hsDistSq]
  have hρu_sat : (ω P).re * purity ω ρ_unif = 1 :=
    (posMap_mul_purity_eq_one_iff_hsDistSq_zero hP hωP_pos hρu_ds.isSelfAdjoint
      hρu_ds.2.2 hρu_supp).mpr hρu_hs
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have h2n_cast : ((2 * (n : ℝ) : ℝ) : ℂ) = (2 : ℂ) * (n : ℂ) := by push_cast; rfl
  have hρl_ds : IsDensityState ω ρ_loc := by
    have hds := isDensityState_scaled_proj (hq 0 (by omega)) (hq_wt 0 (by omega)).1 h2n_pos
      (by rw [h2n_cast]; exact (hq_wt 0 (by omega)).2)
    rwa [h2n_cast] at hds
  have hρl_supp : P * ρ_loc = ρ_loc := by
    simp only [P, ρ_loc, mul_smul_comm, add_mul, (hq 0 (by omega)).1, h10, add_zero]
  have hρl_pur : purity ω ρ_loc = 2 * (n : ℝ) := by
    unfold purity
    dsimp only [ρ_loc]
    have hstar : star ((2 : ℂ) * (n : ℂ)) = ((2 * (n : ℝ) : ℝ) : ℂ) := by
      rw [← h2n_cast, Complex.star_def, Complex.conj_ofReal]
    rw [star_smul, (hq 0 (by omega)).2.star_eq, smul_mul_smul_comm, (hq 0 (by omega)).1,
      map_smul, (hq_wt 0 (by omega)).2, smul_eq_mul, mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero h2_ne hn_ne), mul_one, hstar, Complex.ofReal_re]
  have hρl_cap : (ω P).re * purity ω ρ_loc = 2 := by
    rw [hωP_re, hρl_pur, ← mul_assoc, mul_comm (n : ℝ)⁻¹ 2, mul_assoc, inv_mul_cancel₀ hn_pos.ne',
      mul_one]
  have hρl_hs : hsDistSq ω ρ_loc ((((ω P).re⁻¹ : ℝ) : ℂ) • P) = (n : ℝ) := by
    rw [hsDistSq_uniform_horizon_eq hP hωP_pos hρl_ds.isSelfAdjoint hρl_ds.2.2 hρl_supp,
      hρl_pur, hωP_re, inv_inv]
    ring
  exact ⟨ω, P, ρ_unif, ρ_loc, hω1, hP, hP_cent, hP_ne0, hP_ne1, hωP_re,
    hρu_ds, hρu_supp, hρu_sat, hρu_hs, hρl_ds, hρl_supp, hρl_cap, hρl_hs⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a non-commuting centralizer Hamiltonian
`H`, a nontrivial density state `ρ₀ ≠ 1`, and a zero-mean self-adjoint perturbation `δρ ≠ 0`
exhibiting stationarity of `purity ω` at the reference density `1` with quadratic curvature
`1 + t ^ 2`, strictly nonzero first-order purity response `2` at `ρ₀` along `δρ` contrasted with
zero first-order response along `H`, and zero time derivative of `purity ω` along the non-commuting
Schrödinger evolution `schrodingerEvol H t ρ₀`. -/
theorem exists_linearized_purity_thermodynamics :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (H ρ₀ δρ : B.Alg),
      ω 1 = 1 ∧
      H ∈ stateCentralizer ω ∧ IsSelfAdjoint H ∧
      IsDensityState ω ρ₀ ∧ ρ₀ ≠ 1 ∧
      IsSelfAdjoint δρ ∧ ω δρ = 0 ∧ δρ ≠ 0 ∧
      innerDeriv H ρ₀ ≠ 0 ∧
      HasDerivAt (fun t : ℝ ↦ purity ω (1 + (t : ℂ) • δρ)) 0 0 ∧
      (∀ t : ℝ, purity ω (1 + (t : ℂ) • δρ) = 1 + t ^ 2) ∧
      HasDerivAt (fun t : ℝ ↦ purity ω (ρ₀ + (t : ℂ) • δρ)) 2 0 ∧
      (∀ t : ℝ, purity ω (ρ₀ + (t : ℂ) • δρ) = 2 + 2 * t + t ^ 2) ∧
      HasDerivAt (fun t : ℝ ↦ purity ω (ρ₀ + (t : ℂ) • H)) 0 0 ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ purity ω (schrodingerEvol H s ρ₀)) 0 t) := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, hX_cent, _, hZ_cent, hX_sa, hY_sa, hZ_sa, _, hYsq, hZsq, _,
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
  have hρ₀_ds : IsDensityState ω ρ₀ := isDensityState_scaled_proj hP hP_cent (by norm_num) hωP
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
      calc
        Complex.I * ((2 : ℂ) * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = 2 * (-1) := by rw [Complex.I_mul_I]
        _ = -2 := by ring
    rw [hc] at h0
    exact hY_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hpur_one : purity ω (1 : B.Alg) = 1 := by
    unfold purity
    rw [star_one, mul_one, hω1, Complex.one_re]
  have hpur_Z : purity ω Z = 1 := by
    unfold purity
    rw [hZ_sa.star_eq, hZsq, hω1, Complex.one_re]
  have hpur_ρ₀ : purity ω ρ₀ = 2 := by
    unfold purity
    rw [hρ₀_ds.isSelfAdjoint.star_eq, hρ₀_eq]
    have hsq : (1 + Z) * (1 + Z) = (2 : ℂ) • (1 + Z) := by
      simp only [add_mul, mul_add, mul_one, one_mul, hZsq, two_smul]; abel
    rw [hsq, map_smul, map_add, hω1, hωZ, add_zero, smul_eq_mul, mul_one]
    norm_num
  have hω_ρ₀Z : ω (ρ₀ * Z) = 1 := by
    rw [hρ₀_eq, add_mul, one_mul, hZsq, map_add, hωZ, hω1, zero_add]
  have hω_ρ₀X : ω (ρ₀ * X) = 0 := by
    rw [hρ₀_eq, add_mul, one_mul, hZX, map_add, map_smul, hωX, hωY, smul_zero, add_zero]
  refine ⟨ω, X, ρ₀, Z, hω1, hX_cent, hX_sa, hρ₀_ds, hρ₀_ne1, hZ_sa, hωZ, hZ_ne0, hd_ρ₀,
    hasDerivAt_purity_reference hZ_sa hωZ,
    fun t ↦ by
      rw [purity_perturb_eq ω (star_one B.Alg) hZ_sa t, hpur_one, hpur_Z, one_mul, hωZ]
      simp,
    by simpa [hω_ρ₀Z] using hasDerivAt_purity_perturb ω hρ₀_ds.isSelfAdjoint hZ_sa,
    fun t ↦ by
      rw [purity_perturb_eq ω hρ₀_ds.isSelfAdjoint hZ_sa t, hpur_ρ₀, hpur_Z, hω_ρ₀Z, Complex.one_re]
      ring,
    by simpa [hω_ρ₀X] using hasDerivAt_purity_perturb ω hρ₀_ds.isSelfAdjoint hX_sa,
    fun t ↦ hasDerivAt_purity_schrodingerEvol hX_cent hX_sa ρ₀ t⟩

end BoundedSystem
