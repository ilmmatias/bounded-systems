module

public import BoundedSystem.QuantumFieldTheory

/-!
This module derives algebraic spacetime geometry, unitary gauge invariance, causal focusing,
holographic horizon capacity bounds, and linearized purity thermodynamics:

- Unitary gauge conjugation `U * x * star U` is isometric for `star U * U = 1` and preserves `ω`,
  `purity ω`, `hsDistSq ω`, and `projectionEntropy ω` for `U ∈ stateCentralizer ω`.
- The commutator Lipschitz seminorm `lipNorm D a = ‖adOp D a‖` obeys the Leibniz rule and unitary
  and automorphism invariance, inducing the Connes spectral pseudometric
  `spectralDist ω D ρ₁ ρ₂ : ENNReal`, symmetric, satisfying the triangle inequality, separating
  states distinguished by `ω`, invariant under centralizer two-sided unitaries and `ω`-preserving
  automorphisms fixing `D`, assigning infinite distance across disconnected commutant sectors, and
  separating splitting slices by at least `1` in normalized states.
- The causal focusing defect `causalFocusingDefect f j r` is non-negative whenever
  `f ^ (j + r) ≠ 0`, vanishes on `kAryChain k t m`, and is strictly positive on a directed mode
  `f ∈ B.Dir`, while `k`-ary slab volumes
  `kAryHorizonVolume ω k t m l - kAryHorizonVolume ω k t m j` equal
  `(ω (kAryRegionProj k t m (Finset.Ico j l))).re`.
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

variable {A : Type*} [CStarAlgebra A]

/-- Left multiplication by an isometry `star U * U = 1` preserves the C⋆-norm on `A`. -/
theorem norm_unitary_mul {U : A} (hU : star U * U = 1) (x : A) : ‖U * x‖ = ‖x‖ := by
  have hsq : ‖U * x‖ * ‖U * x‖ = ‖x‖ * ‖x‖ := by
    rw [← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self, star_mul, mul_assoc,
      ← mul_assoc (star U) U, hU, one_mul]
  nlinarith [norm_nonneg (U * x), norm_nonneg x]

/-- Conjugation `U * x * star U` by an isometry `star U * U = 1` is an isometry of `A`. -/
theorem norm_unitary_conj {U : A} (hU : star U * U = 1) (x : A) : ‖U * x * star U‖ = ‖x‖ := by
  have h1 : ‖U * x * star U‖ = ‖star (U * x * star U)‖ := (norm_star _).symm
  rw [h1, star_mul, star_mul, star_star, norm_unitary_mul hU, ← star_mul, norm_star,
    norm_unitary_mul hU]

/-- Commutator Lipschitz seminorm `‖[D, a]‖` induced by a Dirac operator `D : A`. -/
noncomputable def lipNorm (D a : A) : ℝ :=
  ‖adOp D a‖

theorem lipNorm_nonneg (D a : A) : 0 ≤ lipNorm D a :=
  norm_nonneg _

@[simp]
theorem lipNorm_zero (D : A) : lipNorm D 0 = 0 := by
  simp [lipNorm]

@[simp]
theorem lipNorm_smul_one (D : A) (c : ℂ) : lipNorm D (c • (1 : A)) = 0 := by
  simp [lipNorm, adOp_apply]

theorem lipNorm_add_le (D a b : A) : lipNorm D (a + b) ≤ lipNorm D a + lipNorm D b := by
  simp only [lipNorm, map_add]
  exact norm_add_le _ _

theorem lipNorm_neg (D a : A) : lipNorm D (-a) = lipNorm D a := by
  simp only [lipNorm, map_neg, norm_neg]

theorem lipNorm_star {D : A} (hD : IsSelfAdjoint D) (a : A) :
    lipNorm D (star a) = lipNorm D a := by
  have h : adOp D (star a) = -star (adOp D a) := by
    simp only [adOp_apply, star_sub, star_mul, hD.star_eq, neg_sub]
  rw [lipNorm, h, norm_neg, norm_star]
  rfl

/-- Leibniz inequality for the commutator Lipschitz seminorm `lipNorm D`. -/
theorem lipNorm_mul_le (D a b : A) :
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
theorem lipNorm_unitary_conj {U : A} (hU : star U * U = 1) (D a : A) :
    lipNorm (U * D * star U) (U * a * star U) = lipNorm D a := by
  have had : adOp (U * D * star U) (U * a * star U) = U * adOp D a * star U := by
    simp only [adOp_apply, mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
    noncomm_ring
  rw [lipNorm, had, norm_unitary_conj hU]
  rfl

/-- The commutator Lipschitz seminorm is invariant under every `*-algebra` automorphism. -/
theorem lipNorm_aut (Φ : A ≃⋆ₐ[ℂ] A) (D a : A) : lipNorm (Φ D) (Φ a) = lipNorm D a := by
  have had : adOp (Φ D) (Φ a) = Φ (adOp D a) := by
    simp [adOp_apply, map_sub, map_mul]
  rw [lipNorm, had, StarAlgEquiv.norm_map, lipNorm]

/-- Incremental causal focusing defect
`branchingRate f (j + r) - (branchingRate f j + branchingRate f r)` measuring non-abelian
causal curvature between consecutive causal steps along `f : A`. -/
noncomputable def causalFocusingDefect (f : A) (j r : ℕ) : ℝ :=
  branchingRate f (j + r) - (branchingRate f j + branchingRate f r)

/-- The causal focusing defect is non-negative whenever `f ^ (j + r) ≠ 0`. -/
theorem causalFocusingDefect_nonneg [Nontrivial A] {f : A} {j r : ℕ} (hne : f ^ (j + r) ≠ 0) :
    0 ≤ causalFocusingDefect f j r :=
  sub_nonneg.mpr (branchingRate_superadditive hne)

/-- On `kAryChain k t m`, the causal focusing defect vanishes inside the horizon `j + r < k ^ m`. -/
theorem kAryChain_causalFocusingDefect_eq_zero [Nontrivial A] {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) {m j r : ℕ} (hjr : j + r < k ^ m) :
    causalFocusingDefect (kAryChain k t m) j r = 0 := by
  rw [causalFocusingDefect, kAryChain_branchingRate ht hjr,
    kAryChain_branchingRate ht (by omega), kAryChain_branchingRate ht (by omega), add_zero,
    sub_self]

end GeneralAlgebraicGeometry

section StateCovariantGR

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Any positive functional `ω` is invariant under conjugation by any isometry
`U ∈ stateCentralizer ω` with `star U * U = 1`. -/
theorem posMap_unitary_conj {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (x : A) : ω (U * x * star U) = ω x := by
  rw [← (star_mem hU_cent) (U * x), ← mul_assoc, hU, one_mul]

/-- `purity ω` is invariant under conjugation by any centralizer isometry `star U * U = 1`. -/
theorem purity_unitary_conj {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (ρ : A) : purity ω (U * ρ * star U) = purity ω ρ := by
  have hmul : star (U * ρ * star U) * (U * ρ * star U) = U * (star ρ * ρ) * star U := by
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul]
  change (ω (star (U * ρ * star U) * (U * ρ * star U))).re = _
  rw [hmul, posMap_unitary_conj hU_cent hU]
  rfl

/-- `hsDistSq ω` is invariant under centralizer isometric conjugation. -/
theorem hsDistSq_unitary_conj {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (ρ₁ ρ₂ : A) :
    hsDistSq ω (U * ρ₁ * star U) (U * ρ₂ * star U) = hsDistSq ω ρ₁ ρ₂ := by
  have hsub : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by noncomm_ring
  change purity ω (U * ρ₁ * star U - U * ρ₂ * star U) = purity ω (ρ₁ - ρ₂)
  rw [hsub, purity_unitary_conj hU_cent hU]

/-- `projectionEntropy ω` is invariant under centralizer isometric conjugation. -/
theorem projectionEntropy_unitary_conj {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (P : A) :
    projectionEntropy ω (U * P * star U) = projectionEntropy ω P := by
  simp only [projectionEntropy, posMap_unitary_conj hU_cent hU]

/-- State-covariant Connes spectral distance between internal states `ρ₁, ρ₂ : A` relative to a
Dirac operator `D : A` and positive functional `ω : A →ₚ[ℂ] ℂ`, valued in `ENNReal`. -/
noncomputable def spectralDist (ω : A →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ : A) : ENNReal :=
  ⨆ (a : A) (_ : lipNorm D a ≤ 1), ENNReal.ofReal ‖ω ((ρ₁ - ρ₂) * a)‖

omit [StarOrderedRing A] in
@[simp]
theorem spectralDist_self (ω : A →ₚ[ℂ] ℂ) (D ρ : A) : spectralDist ω D ρ ρ = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup₂_le fun a _ ↦ ?_
  simp

omit [StarOrderedRing A] in
theorem spectralDist_symm (ω : A →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ : A) :
    spectralDist ω D ρ₁ ρ₂ = spectralDist ω D ρ₂ ρ₁ := by
  have hneg : ∀ a : A, ‖ω ((ρ₁ - ρ₂) * a)‖ = ‖ω ((ρ₂ - ρ₁) * a)‖ := by
    intro a
    rw [← neg_sub ρ₂ ρ₁, neg_mul, map_neg, norm_neg]
  simp only [spectralDist, hneg]

omit [StarOrderedRing A] in
/-- Triangle inequality for the Connes spectral distance `spectralDist ω D`. -/
theorem spectralDist_triangle (ω : A →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ ρ₃ : A) :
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

omit [StarOrderedRing A] in
/-- Lower bound on `spectralDist ω D` from any non-commuting test observable `a`. -/
theorem ofReal_div_lipNorm_le_spectralDist (ω : A →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ a : A) (ha : lipNorm D a ≠ 0) :
    ENNReal.ofReal (‖ω ((ρ₁ - ρ₂) * a)‖ / lipNorm D a) ≤ spectralDist ω D ρ₁ ρ₂ := by
  have hpos : 0 < lipNorm D a := lt_of_le_of_ne (lipNorm_nonneg D a) (Ne.symm ha)
  let c : ℝ := lipNorm D a
  have hc_pos : 0 < c := hpos
  let a' : A := ((c⁻¹ : ℝ) : ℂ) • a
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

omit [StarOrderedRing A] in
/-- If `a` commutes with `D` and distinguishes `ρ₁` from `ρ₂`, then `spectralDist ω D ρ₁ ρ₂ = ⊤`. -/
theorem spectralDist_eq_top_of_commute_ne (ω : A →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ a : A)
    (hcomm : Commute D a) (hne : ω ((ρ₁ - ρ₂) * a) ≠ 0) :
    spectralDist ω D ρ₁ ρ₂ = ⊤ := by
  rw [eq_top_iff]
  have hpos : 0 < ‖ω ((ρ₁ - ρ₂) * a)‖ := norm_pos_iff.mpr hne
  have hle : ∀ r : ℝ, ENNReal.ofReal r ≤ spectralDist ω D ρ₁ ρ₂ := by
    intro r
    let t : ℝ := max r 0 / ‖ω ((ρ₁ - ρ₂) * a)‖
    have ht0 : 0 ≤ t := div_nonneg (le_max_right r 0) hpos.le
    let b : A := (t : ℂ) • a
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

omit [StarOrderedRing A] in
/-- Any observable `a` with `ω ((ρ₁ - ρ₂) * a) ≠ 0` gives `0 < spectralDist ω D ρ₁ ρ₂`. -/
theorem spectralDist_pos_of_posMap_ne (ω : A →ₚ[ℂ] ℂ) (D ρ₁ ρ₂ a : A)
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
theorem spectralDist_unitary_conj {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU1 : star U * U = 1) (hU2 : U * star U = 1) (D ρ₁ ρ₂ : A) :
    spectralDist ω (U * D * star U) (U * ρ₁ * star U) (U * ρ₂ * star U) =
      spectralDist ω D ρ₁ ρ₂ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a ha ↦ ?_
    let b : A := star U * a * U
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
    let b : A := U * a * star U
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

omit [StarOrderedRing A] in
/-- Any `ω`-preserving `*-algebra` automorphism fixing `D` is an isometry of `spectralDist ω D`. -/
theorem spectralDist_aut_of_invariant {ω : A →ₚ[ℂ] ℂ} {Φ : A ≃⋆ₐ[ℂ] A}
    (hinv : ∀ x : A, ω (Φ x) = ω x) {D : A} (hD : Φ D = D) (ρ₁ ρ₂ : A) :
    spectralDist ω D (Φ ρ₁) (Φ ρ₂) = spectralDist ω D ρ₁ ρ₂ := by
  have hlip : ∀ a : A, lipNorm D (Φ a) = lipNorm D a := fun a ↦ by
    conv_lhs => rw [← hD]
    exact lipNorm_aut Φ D a
  have hlip_symm : ∀ a : A, lipNorm D (Φ.symm a) = lipNorm D a := fun a ↦ by
    rw [← hlip (Φ.symm a), Φ.apply_symm_apply]
  have hvac : ∀ a : A, ω ((Φ ρ₁ - Φ ρ₂) * Φ a) = ω ((ρ₁ - ρ₂) * a) := fun a ↦ by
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

omit [StarOrderedRing A] in
/-- State-independent lower bound `1 ≤ spectralDist ω D ρ₁ ρ₂` whenever `ρ₁ - ρ₂ = 2 • Z` for an
involution `Z * Z = 1` with `lipNorm D Z = 2`, valid in every normalized state `ω`. -/
theorem one_le_spectralDist_of_involution_diff {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {D Z ρ₁ ρ₂ : A}
    (hZ : Z * Z = 1) (hdiff : ρ₁ - ρ₂ = (2 : ℂ) • Z) (hlip : lipNorm D Z = 2) :
    (1 : ENNReal) ≤ spectralDist ω D ρ₁ ρ₂ := by
  have hω : ω ((ρ₁ - ρ₂) * Z) = 2 := by
    rw [hdiff, smul_mul_assoc, hZ, map_smul, h1, smul_eq_mul, mul_one]
  have hlb := ofReal_div_lipNorm_le_spectralDist ω D ρ₁ ρ₂ Z (by rw [hlip]; norm_num)
  rw [hω, hlip, Complex.norm_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_one] at hlb
  exact hlb

theorem kAryHorizonVolume_nonneg (ω : A →ₚ[ℂ] ℂ) {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m j : ℕ) : 0 ≤ kAryHorizonVolume ω k t m j :=
  posMap_proj_re_nonneg ω (isProjection_kAryRegionProj ht m (Finset.range j))

theorem kAryHorizonVolume_le_one {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (m j : ℕ) : kAryHorizonVolume ω k t m j ≤ 1 :=
  posMap_proj_re_le_one h1 (isProjection_kAryRegionProj ht m (Finset.range j))

omit [StarOrderedRing A] in
/-- The causal volume of a `k`-ary slab `[j, l)` at level `m` equals the state measure of the slab
projection `kAryRegionProj k t m (Finset.Ico j l)`. -/
theorem kAryHorizonVolume_sub_eq_posMap_kAryRegionProj (ω : A →ₚ[ℂ] ℂ) (k : ℕ) (t : ℕ → A)
    (m : ℕ) {j l : ℕ} (hjl : j ≤ l) :
    kAryHorizonVolume ω k t m l - kAryHorizonVolume ω k t m j =
      (ω (kAryRegionProj k t m (Finset.Ico j l))).re := by
  have hdisj : Disjoint (Finset.range j ∩ Finset.range (k ^ m))
      (Finset.Ico j l ∩ Finset.range (k ^ m)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have h1 := Finset.mem_range.mp (Finset.mem_inter.mp ha).1
    have h2 := (Finset.mem_Ico.mp (Finset.mem_inter.mp hb).1).1
    omega
  have hunion : Finset.range l ∩ Finset.range (k ^ m) =
      (Finset.range j ∩ Finset.range (k ^ m)) ∪ (Finset.Ico j l ∩ Finset.range (k ^ m)) := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hadd : kAryRegionProj k t m (Finset.range l) =
      kAryRegionProj k t m (Finset.range j) + kAryRegionProj k t m (Finset.Ico j l) := by
    unfold kAryRegionProj
    rw [hunion, Finset.sum_union hdisj]
  unfold kAryHorizonVolume
  rw [hadd, map_add, Complex.add_re]
  ring

omit [StarOrderedRing A] in
/-- In a normalized `k`-fold invariant state `ω`, any region `I` meeting `Finset.range (k ^ m)` has
strictly positive weight. -/
theorem kFold_kAryRegionProj_re_pos {ω : A →ₚ[ℂ] ℂ} {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    (m : ℕ) {I : Finset ℕ} (hne : (I ∩ Finset.range (k ^ m)).Nonempty) :
    0 < (ω (kAryRegionProj k t m I)).re := by
  rw [kFold_kAryRegionProj ht h1 hω]
  have hnt : Nontrivial A := ⟨⟨1, 0, fun h10 ↦ by
    have h0 : ω 1 = 0 := by rw [h10, map_zero]
    rw [h1] at h0
    exact one_ne_zero h0⟩⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr ht.one_le
  have hcast : ((I ∩ Finset.range (k ^ m)).card : ℂ) * ((k : ℂ) ^ m)⁻¹ =
      ((((I ∩ Finset.range (k ^ m)).card : ℝ) / ((k : ℝ) ^ m) : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv]
  rw [hcast, Complex.ofReal_re]
  exact div_pos (Nat.cast_pos.mpr hne.card_pos) (pow_pos hk_pos m)

private theorem hsDistSq_uniform_horizon_eq {ω : A →ₚ[ℂ] ℂ} {P ρ : A}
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
  let δ : A := ρ - ((p⁻¹ : ℝ) : ℂ) • P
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
theorem one_le_posMap_mul_purity_of_supported {ω : A →ₚ[ℂ] ℂ} {P ρ : A}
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
theorem posMap_mul_purity_eq_one_iff_hsDistSq_zero {ω : A →ₚ[ℂ] ℂ} {P ρ : A}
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
theorem purity_perturb_eq (ω : A →ₚ[ℂ] ℂ) {ρ₀ δρ : A} (h0 : IsSelfAdjoint ρ₀)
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
theorem hasDerivAt_purity_perturb (ω : A →ₚ[ℂ] ℂ) {ρ₀ δρ : A} (h0 : IsSelfAdjoint ρ₀)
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
theorem hasDerivAt_purity_reference {ω : A →ₚ[ℂ] ℂ} {δρ : A} (hδ : IsSelfAdjoint δρ)
    (hω : ω δρ = 0) :
    HasDerivAt (fun t : ℝ ↦ purity ω (1 + (t : ℂ) • δρ)) 0 0 := by
  have h := hasDerivAt_purity_perturb ω (star_one A) hδ
  simpa [one_mul, hω] using h

/-- `purity ω` has zero time derivative along every centralizer Schrödinger evolution
`schrodingerEvol H t ρ`. -/
theorem hasDerivAt_purity_schrodingerEvol {ω : A →ₚ[ℂ] ℂ} {H : A} (hH_cent : H ∈ stateCentralizer ω)
    (hH : IsSelfAdjoint H) (ρ : A) (t : ℝ) :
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

/-- `B.flipAut` is an isometry of the `B.pauliX s₁ s₂` spectral geometry in `splittingVacuum hs`. -/
theorem spectralDist_flipAut_pauliX {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂)
    (ρ₁ ρ₂ : B.Alg) :
    spectralDist (splittingVacuum hs) (B.pauliX s₁ s₂) (B.flipAut ρ₁) (B.flipAut ρ₂) =
      spectralDist (splittingVacuum hs) (B.pauliX s₁ s₂) ρ₁ ρ₂ :=
  spectralDist_aut_of_invariant (splittingVacuum_flipAut hs) (flipAut_pauliX hs) ρ₁ ρ₂

/-- Commutator Lipschitz norm of `B.pauliZ s₁ s₂` with respect to `B.pauliX s₁ s₂` equals `2`. -/
theorem lipNorm_pauliX_pauliZ {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) :
    lipNorm (B.pauliX s₁ s₂) (B.pauliZ s₁ s₂) = 2 := by
  have hcomm : adOp (B.pauliX s₁ s₂) (B.pauliZ s₁ s₂) = ((2 : ℂ) * Complex.I) • B.pauliY s₁ s₂ := by
    have hzx := pauliZ_mul_pauliX hs
    have hxz : B.pauliX s₁ s₂ * B.pauliZ s₁ s₂ = Complex.I • B.pauliY s₁ s₂ := by
      have h := congrArg star hzx
      rw [star_mul, (isSelfAdjoint_pauliZ s₁ s₂).star_eq, (isSelfAdjoint_pauliX s₁ s₂).star_eq,
        star_smul, (isSelfAdjoint_pauliY s₁ s₂).star_eq, star_neg, Complex.star_def,
        Complex.conj_I, neg_neg] at h
      exact h
    rw [adOp_apply, hxz, hzx, neg_smul, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  have hnormY : ‖B.pauliY s₁ s₂‖ = 1 := by
    have hsq : ‖B.pauliY s₁ s₂‖ * ‖B.pauliY s₁ s₂‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, (isSelfAdjoint_pauliY s₁ s₂).star_eq,
        pauliY_mul_self hs, norm_one]
    nlinarith [norm_nonneg (B.pauliY s₁ s₂)]
  rw [lipNorm, hcomm, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hnormY,
    mul_one]

/-- The two splitting density slices have `B.pauliX s₁ s₂` spectral distance at least `1` in
`splittingVacuum hs`. -/
theorem one_le_spectralDist_pauliX_splitSlices {s₁ s₂ : B.Alg}
    (hs : B.IsRecursiveSplitting s₁ s₂) :
    (1 : ENNReal) ≤
      spectralDist (splittingVacuum hs) (B.pauliX s₁ s₂)
        ((2 : ℂ) • (s₁ * star s₁)) ((2 : ℂ) • (s₂ * star s₂)) :=
  one_le_spectralDist_of_involution_diff (splittingVacuum_one hs) (pauliZ_mul_self hs)
    (by rw [← smul_sub, pauliZ]) (B.lipNorm_pauliX_pauliZ hs)

/-- Every `BoundedSystem` contains a self-adjoint Dirac operator `D` and two orthogonal projections
whose scaled slices are separated by Connes spectral distance at least `1` in every normalized
state `ω : B.Alg →ₚ[ℂ] ℂ`. -/
theorem exists_unit_spectralDist_separation :
    ∃ D P₁ P₂ : B.Alg,
      IsSelfAdjoint D ∧ IsProjection P₁ ∧ IsProjection P₂ ∧ P₁ + P₂ = 1 ∧
        ∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 →
          (1 : ENNReal) ≤ spectralDist ω D ((2 : ℂ) • P₁) ((2 : ℂ) • P₂) := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  refine ⟨B.pauliX s₁ s₂, s₁ * star s₁, s₂ * star s₂, isSelfAdjoint_pauliX s₁ s₂,
    hs.isProjection_left, hs.isProjection_right, hs.range_add, fun ω h1 ↦ ?_⟩
  exact one_le_spectralDist_of_involution_diff h1 (pauliZ_mul_self hs)
    (by rw [← smul_sub, pauliZ]) (B.lipNorm_pauliX_pauliZ hs)

end BoundedSystem
