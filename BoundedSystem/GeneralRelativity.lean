module

public import BoundedSystem.QuantumFieldTheory

/-!
This module derives algebraic spacetime geometry, unitary gauge invariance, causal focusing,
holographic horizon capacity bounds, and linearized purity thermodynamics inside any `BoundedSystem`
`B`:

- Unitary gauge conjugation `U * x * star U` is isometric for every `star U * U = 1` and preserves
  `B.vacuum`, `B.purity`, `B.hsDistSq`, and `B.projectionEntropy` for every core unitary
  `U ∈ B.dyadicCore`.
- The commutator Lipschitz seminorm `B.lipNorm D a = ‖adOp D a‖` obeys the Leibniz rule and unitary
  invariance, inducing the Connes spectral extended pseudometric `B.spectralDist D ρ₁ ρ₂ : ENNReal`,
  which is symmetric, satisfies the triangle inequality, separates states distinguished by
  `B.vacuum`, is invariant under core two-sided unitaries and `flipAut`/`signAut`-even Dirac
  operators, assigns infinite distance across disconnected commutant sectors, and satisfies
  `1 ≤ B.spectralDist B.pauliX ρ₁ ρ₂` on the splitting slices.
- The causal focusing defect `B.causalFocusingDefect f j m` is non-negative whenever
  `f ^ (j + m) ≠ 0`, vanishes identically on `B.dyadicChain k`, is strictly positive on a directed
  mode `f ∈ B.Dir`, and slab volumes `B.horizonVolume k l - B.horizonVolume k j` equal
  `(B.vacuum (B.dyadicRegionProj k (Finset.Ico j l))).re`.
- Every normalized self-adjoint state `ρ` supported inside a projection `P` with positive vacuum
  weight satisfies `1 ≤ (B.vacuum P).re * B.purity ρ`, with equality if and only if
  `B.hsDistSq ρ ((B.vacuum P).re⁻¹ • P) = 0`.
- The quadratic expansion and first-order variation of `B.purity` around any self-adjoint `ρ₀` equal
  `2 * (B.vacuum (ρ₀ * δρ)).re`, vanish at the vacuum density `1` for zero-mean perturbations, and
  vanish identically along core Schrödinger evolutions.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Left multiplication by an isometry `star U * U = 1` preserves the C⋆-norm on `B.Alg`. -/
theorem norm_unitary_mul {U : B.Alg} (hU : star U * U = 1) (x : B.Alg) : ‖U * x‖ = ‖x‖ := by
  have hsq : ‖U * x‖ * ‖U * x‖ = ‖x‖ * ‖x‖ := by
    rw [← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self, star_mul, mul_assoc,
      ← mul_assoc (star U) U, hU, one_mul]
  nlinarith [norm_nonneg (U * x), norm_nonneg x]

/-- Conjugation `U * x * star U` by an isometry `star U * U = 1` is an isometry of `B.Alg`. -/
theorem norm_unitary_conj {U : B.Alg} (hU : star U * U = 1) (x : B.Alg) :
    ‖U * x * star U‖ = ‖x‖ := by
  have h1 : ‖U * x * star U‖ = ‖star (U * x * star U)‖ := (norm_star _).symm
  rw [h1, star_mul, star_mul, star_star, B.norm_unitary_mul hU, ← star_mul, norm_star,
    B.norm_unitary_mul hU]

/-- `B.vacuum` is invariant under conjugation by any core isometry `U ∈ B.dyadicCore` with
`star U * U = 1`. -/
theorem vacuum_unitary_conj {U : B.Alg} (hU_core : U ∈ B.dyadicCore) (hU : star U * U = 1)
    (x : B.Alg) : B.vacuum (U * x * star U) = B.vacuum x := by
  rw [← B.vacuum_mul_comm_of_mem_dyadicCore (star_mem hU_core), ← mul_assoc, hU, one_mul]

/-- `B.purity` is invariant under conjugation by any core isometry `U ∈ B.dyadicCore` with
`star U * U = 1`. -/
theorem purity_unitary_conj {U : B.Alg} (hU_core : U ∈ B.dyadicCore) (hU : star U * U = 1)
    (ρ : B.Alg) : B.purity (U * ρ * star U) = B.purity ρ := by
  have hmul : star (U * ρ * star U) * (U * ρ * star U) = U * (star ρ * ρ) * star U := by
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul]
  change (B.vacuum (star (U * ρ * star U) * (U * ρ * star U))).re = _
  rw [hmul, B.vacuum_unitary_conj hU_core hU]
  rfl

/-- Hilbert–Schmidt squared distance `B.hsDistSq` is invariant under core isometric conjugation. -/
theorem hsDistSq_unitary_conj {U : B.Alg} (hU_core : U ∈ B.dyadicCore) (hU : star U * U = 1)
    (ρ₁ ρ₂ : B.Alg) : B.hsDistSq (U * ρ₁ * star U) (U * ρ₂ * star U) = B.hsDistSq ρ₁ ρ₂ := by
  have hsub : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by noncomm_ring
  change B.purity (U * ρ₁ * star U - U * ρ₂ * star U) = B.purity (ρ₁ - ρ₂)
  rw [hsub, B.purity_unitary_conj hU_core hU]

/-- `B.projectionEntropy` is invariant under core isometric conjugation. -/
theorem projectionEntropy_unitary_conj {U : B.Alg} (hU_core : U ∈ B.dyadicCore)
    (hU : star U * U = 1) (P : B.Alg) :
    B.projectionEntropy (U * P * star U) = B.projectionEntropy P := by
  simp only [projectionEntropy, B.vacuum_unitary_conj hU_core hU]

/-- Commutator Lipschitz seminorm `‖[D, a]‖` induced by a Dirac operator `D : B.Alg`. -/
noncomputable def lipNorm (D a : B.Alg) : ℝ :=
  ‖adOp D a‖

theorem lipNorm_nonneg (D a : B.Alg) : 0 ≤ B.lipNorm D a :=
  norm_nonneg _

@[simp]
theorem lipNorm_zero (D : B.Alg) : B.lipNorm D 0 = 0 := by
  simp [lipNorm]

@[simp]
theorem lipNorm_smul_one (D : B.Alg) (c : ℂ) : B.lipNorm D (c • (1 : B.Alg)) = 0 := by
  simp [lipNorm, adOp_apply]

theorem lipNorm_add_le (D a b : B.Alg) : B.lipNorm D (a + b) ≤ B.lipNorm D a + B.lipNorm D b := by
  simp only [lipNorm, map_add]
  exact norm_add_le _ _

theorem lipNorm_neg (D a : B.Alg) : B.lipNorm D (-a) = B.lipNorm D a := by
  simp only [lipNorm, map_neg, norm_neg]

theorem lipNorm_star {D : B.Alg} (hD : IsSelfAdjoint D) (a : B.Alg) :
    B.lipNorm D (star a) = B.lipNorm D a := by
  have h : adOp D (star a) = -star (adOp D a) := by
    simp only [adOp_apply, star_sub, star_mul, hD.star_eq, neg_sub]
  rw [lipNorm, h, norm_neg, norm_star]
  rfl

/-- Leibniz inequality for the commutator Lipschitz seminorm `B.lipNorm D`. -/
theorem lipNorm_mul_le (D a b : B.Alg) :
    B.lipNorm D (a * b) ≤ B.lipNorm D a * ‖b‖ + ‖a‖ * B.lipNorm D b := by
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
    B.lipNorm (U * D * star U) (U * a * star U) = B.lipNorm D a := by
  have had : adOp (U * D * star U) (U * a * star U) = U * adOp D a * star U := by
    simp only [adOp_apply, mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
    noncomm_ring
  rw [lipNorm, had, B.norm_unitary_conj hU]
  rfl

/-- Connes spectral distance between internal states `ρ₁, ρ₂ : B.Alg` with respect to a Dirac
operator `D : B.Alg`, valued in `ENNReal`. -/
noncomputable def spectralDist (D ρ₁ ρ₂ : B.Alg) : ENNReal :=
  ⨆ (a : B.Alg) (_ : B.lipNorm D a ≤ 1), ENNReal.ofReal ‖B.vacuum ((ρ₁ - ρ₂) * a)‖

@[simp]
theorem spectralDist_self (D ρ : B.Alg) : B.spectralDist D ρ ρ = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup₂_le fun a _ ↦ ?_
  simp

theorem spectralDist_symm (D ρ₁ ρ₂ : B.Alg) :
    B.spectralDist D ρ₁ ρ₂ = B.spectralDist D ρ₂ ρ₁ := by
  have hneg : ∀ a : B.Alg, ‖B.vacuum ((ρ₁ - ρ₂) * a)‖ = ‖B.vacuum ((ρ₂ - ρ₁) * a)‖ := by
    intro a
    rw [← neg_sub ρ₂ ρ₁, neg_mul, map_neg, norm_neg]
  simp only [spectralDist, hneg]

/-- Triangle inequality for the Connes spectral distance `B.spectralDist D`. -/
theorem spectralDist_triangle (D ρ₁ ρ₂ ρ₃ : B.Alg) :
    B.spectralDist D ρ₁ ρ₃ ≤ B.spectralDist D ρ₁ ρ₂ + B.spectralDist D ρ₂ ρ₃ := by
  refine iSup₂_le fun a ha ↦ ?_
  have hsplit : (ρ₁ - ρ₃) * a = (ρ₁ - ρ₂) * a + (ρ₂ - ρ₃) * a := by noncomm_ring
  have hnorm : ‖B.vacuum ((ρ₁ - ρ₃) * a)‖ ≤
      ‖B.vacuum ((ρ₁ - ρ₂) * a)‖ + ‖B.vacuum ((ρ₂ - ρ₃) * a)‖ := by
    rw [hsplit, map_add]
    exact norm_add_le _ _
  calc
    ENNReal.ofReal ‖B.vacuum ((ρ₁ - ρ₃) * a)‖
      ≤ ENNReal.ofReal (‖B.vacuum ((ρ₁ - ρ₂) * a)‖ + ‖B.vacuum ((ρ₂ - ρ₃) * a)‖) :=
        ENNReal.ofReal_le_ofReal hnorm
    _ = ENNReal.ofReal ‖B.vacuum ((ρ₁ - ρ₂) * a)‖ +
        ENNReal.ofReal ‖B.vacuum ((ρ₂ - ρ₃) * a)‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ B.spectralDist D ρ₁ ρ₂ + B.spectralDist D ρ₂ ρ₃ :=
        add_le_add (le_iSup₂_of_le a ha le_rfl) (le_iSup₂_of_le a ha le_rfl)

/-- Lower bound on `B.spectralDist D` from any non-commuting test observable `a`. -/
theorem ofReal_div_lipNorm_le_spectralDist (D ρ₁ ρ₂ a : B.Alg) (ha : B.lipNorm D a ≠ 0) :
    ENNReal.ofReal (‖B.vacuum ((ρ₁ - ρ₂) * a)‖ / B.lipNorm D a) ≤ B.spectralDist D ρ₁ ρ₂ := by
  have hpos : 0 < B.lipNorm D a := lt_of_le_of_ne (B.lipNorm_nonneg D a) (Ne.symm ha)
  let c : ℝ := B.lipNorm D a
  have hc_pos : 0 < c := hpos
  let a' : B.Alg := ((c⁻¹ : ℝ) : ℂ) • a
  have ha'_lip : B.lipNorm D a' ≤ 1 := by
    have hscale : B.lipNorm D a' = c⁻¹ * c := by
      simp only [lipNorm, a', map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hc_pos)]
      rfl
    rw [hscale, inv_mul_cancel₀ hpos.ne']
  have hval : ‖B.vacuum ((ρ₁ - ρ₂) * a')‖ = ‖B.vacuum ((ρ₁ - ρ₂) * a)‖ / B.lipNorm D a := by
    simp only [a', mul_smul_comm, map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), div_eq_inv_mul]
    rfl
  rw [← hval]
  exact le_iSup₂_of_le a' ha'_lip le_rfl

/-- If `a` commutes with `D` and distinguishes `ρ₁` from `ρ₂`, then `B.spectralDist D ρ₁ ρ₂ = ⊤`. -/
theorem spectralDist_eq_top_of_commute_ne (D ρ₁ ρ₂ a : B.Alg)
    (hcomm : Commute D a) (hne : B.vacuum ((ρ₁ - ρ₂) * a) ≠ 0) :
    B.spectralDist D ρ₁ ρ₂ = ⊤ := by
  rw [eq_top_iff]
  have hpos : 0 < ‖B.vacuum ((ρ₁ - ρ₂) * a)‖ := norm_pos_iff.mpr hne
  have hle : ∀ r : ℝ, ENNReal.ofReal r ≤ B.spectralDist D ρ₁ ρ₂ := by
    intro r
    let t : ℝ := max r 0 / ‖B.vacuum ((ρ₁ - ρ₂) * a)‖
    have ht0 : 0 ≤ t := div_nonneg (le_max_right r 0) hpos.le
    let b : B.Alg := (t : ℂ) • a
    have hb_lip : B.lipNorm D b ≤ 1 := by
      have h0 : adOp D b = 0 := by
        simp only [b, map_smul, adOp_apply, hcomm.eq, sub_self, smul_zero]
      rw [lipNorm, h0, norm_zero]
      norm_num
    have hval : ‖B.vacuum ((ρ₁ - ρ₂) * b)‖ = max r 0 := by
      simp only [b, mul_smul_comm, map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht0]
      exact div_mul_cancel₀ (max r 0) hpos.ne'
    calc
      ENNReal.ofReal r ≤ ENNReal.ofReal (max r 0) := ENNReal.ofReal_le_ofReal (le_max_left r 0)
      _ = ENNReal.ofReal ‖B.vacuum ((ρ₁ - ρ₂) * b)‖ := by rw [hval]
      _ ≤ B.spectralDist D ρ₁ ρ₂ := le_iSup₂_of_le b hb_lip le_rfl
  by_contra hlt
  have hfin : B.spectralDist D ρ₁ ρ₂ ≠ ⊤ := fun htop ↦ hlt (by rw [htop])
  have hbound := hle ((B.spectralDist D ρ₁ ρ₂).toReal + 1)
  have hlt' : B.spectralDist D ρ₁ ρ₂ < ENNReal.ofReal ((B.spectralDist D ρ₁ ρ₂).toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hfin one_ne_zero
  exact not_le_of_gt hlt' hbound

/-- Any observable `a` with `B.vacuum ((ρ₁ - ρ₂) * a) ≠ 0` gives `0 < B.spectralDist D ρ₁ ρ₂`. -/
theorem spectralDist_pos_of_vacuum_ne (D ρ₁ ρ₂ a : B.Alg) (hne : B.vacuum ((ρ₁ - ρ₂) * a) ≠ 0) :
    0 < B.spectralDist D ρ₁ ρ₂ := by
  by_cases ha : B.lipNorm D a = 0
  · have hcomm : Commute D a := by
      have h0 : adOp D a = 0 := norm_eq_zero.mp ha
      exact sub_eq_zero.mp h0
    rw [B.spectralDist_eq_top_of_commute_ne D ρ₁ ρ₂ a hcomm hne]
    exact bot_lt_top
  · have hpos_num : 0 < ‖B.vacuum ((ρ₁ - ρ₂) * a)‖ := norm_pos_iff.mpr hne
    have hpos_den : 0 < B.lipNorm D a := lt_of_le_of_ne (B.lipNorm_nonneg D a) (Ne.symm ha)
    have hdiv : 0 < ‖B.vacuum ((ρ₁ - ρ₂) * a)‖ / B.lipNorm D a := div_pos hpos_num hpos_den
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hdiv)
      (B.ofReal_div_lipNorm_le_spectralDist D ρ₁ ρ₂ a ha)

/-- Core two-sided unitary gauge invariance of `B.spectralDist D`. -/
theorem spectralDist_unitary_conj {U : B.Alg} (hU_core : U ∈ B.dyadicCore) (hU1 : star U * U = 1)
    (hU2 : U * star U = 1) (D ρ₁ ρ₂ : B.Alg) :
    B.spectralDist (U * D * star U) (U * ρ₁ * star U) (U * ρ₂ * star U) =
      B.spectralDist D ρ₁ ρ₂ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a ha ↦ ?_
    let b : B.Alg := star U * a * U
    have hUb : U * b * star U = a := by
      simp only [b, mul_assoc]
      rw [← mul_assoc U (star U), hU2, one_mul, mul_one]
    have hb_lip : B.lipNorm D b ≤ 1 := by
      rw [← B.lipNorm_unitary_conj hU1 D b, hUb]
      exact ha
    have hvac : B.vacuum ((U * ρ₁ * star U - U * ρ₂ * star U) * a) =
        B.vacuum ((ρ₁ - ρ₂) * b) := by
      rw [← hUb]
      have hmul : (U * ρ₁ * star U - U * ρ₂ * star U) * (U * b * star U) =
          U * ((ρ₁ - ρ₂) * b) * star U := by
        have h1 : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by noncomm_ring
        rw [h1]
        simp only [mul_assoc]
        rw [← mul_assoc (star U) U, hU1, one_mul]
      rw [hmul, B.vacuum_unitary_conj hU_core hU1]
    rw [hvac]
    exact le_iSup₂_of_le b hb_lip le_rfl
  · refine iSup₂_le fun a ha ↦ ?_
    let b : B.Alg := U * a * star U
    have hb_lip : B.lipNorm (U * D * star U) b ≤ 1 := by
      rw [B.lipNorm_unitary_conj hU1 D a]
      exact ha
    have hvac : B.vacuum ((U * ρ₁ * star U - U * ρ₂ * star U) * b) =
        B.vacuum ((ρ₁ - ρ₂) * a) := by
      have hmul : (U * ρ₁ * star U - U * ρ₂ * star U) * (U * a * star U) =
          U * ((ρ₁ - ρ₂) * a) * star U := by
        have h1 : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by noncomm_ring
        rw [h1]
        simp only [mul_assoc]
        rw [← mul_assoc (star U) U, hU1, one_mul]
      rw [hmul, B.vacuum_unitary_conj hU_core hU1]
    rw [← hvac]
    exact le_iSup₂_of_le b hb_lip le_rfl

/-- Causal reversal `B.flipAut` is an isometry of `B.spectralDist D` for every `flipAut`-even Dirac
operator `D`. -/
theorem spectralDist_flipAut {D : B.Alg} (hD : B.flipAut D = D) (ρ₁ ρ₂ : B.Alg) :
    B.spectralDist D (B.flipAut ρ₁) (B.flipAut ρ₂) = B.spectralDist D ρ₁ ρ₂ := by
  have hlip : ∀ a : B.Alg, B.lipNorm D (B.flipAut a) = B.lipNorm D a := by
    intro a
    unfold lipNorm
    conv_lhs => rw [← hD]
    rw [← B.flipAut_adOp, B.flipAut_norm]
  have hvac : ∀ a : B.Alg,
      B.vacuum ((B.flipAut ρ₁ - B.flipAut ρ₂) * B.flipAut a) = B.vacuum ((ρ₁ - ρ₂) * a) := by
    intro a
    rw [← map_sub B.flipAut, ← map_mul B.flipAut, B.vacuum_flipAut]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a ha ↦ ?_
    have hb : B.lipNorm D (B.flipAut a) ≤ 1 := by rwa [hlip]
    have hvac' : B.vacuum ((B.flipAut ρ₁ - B.flipAut ρ₂) * a) =
        B.vacuum ((ρ₁ - ρ₂) * B.flipAut a) := by
      have h := hvac (B.flipAut a)
      rwa [B.flipAut_flipAut] at h
    rw [hvac']
    exact le_iSup₂_of_le (B.flipAut a) hb le_rfl
  · refine iSup₂_le fun a ha ↦ ?_
    have hb : B.lipNorm D (B.flipAut a) ≤ 1 := by rwa [hlip]
    rw [← hvac a]
    exact le_iSup₂_of_le (B.flipAut a) hb le_rfl

/-- `B.flipAut` is an isometry of the `B.pauliX` spectral geometry. -/
theorem spectralDist_flipAut_pauliX (ρ₁ ρ₂ : B.Alg) :
    B.spectralDist B.pauliX (B.flipAut ρ₁) (B.flipAut ρ₂) =
      B.spectralDist B.pauliX ρ₁ ρ₂ :=
  B.spectralDist_flipAut B.flipAut_pauliX ρ₁ ρ₂

/-- `B.signAut` is an isometry of `B.spectralDist D` for every `signAut`-even Dirac operator `D`. -/
theorem spectralDist_signAut {D : B.Alg} (hD : B.signAut D = D) (ρ₁ ρ₂ : B.Alg) :
    B.spectralDist D (B.signAut ρ₁) (B.signAut ρ₂) = B.spectralDist D ρ₁ ρ₂ := by
  have hlip : ∀ a : B.Alg, B.lipNorm D (B.signAut a) = B.lipNorm D a := by
    intro a
    unfold lipNorm
    conv_lhs => rw [← hD]
    rw [← B.signAut_adOp, B.signAut_norm]
  have hvac : ∀ a : B.Alg,
      B.vacuum ((B.signAut ρ₁ - B.signAut ρ₂) * B.signAut a) = B.vacuum ((ρ₁ - ρ₂) * a) := by
    intro a
    rw [← map_sub B.signAut, ← map_mul B.signAut, B.vacuum_signAut]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a ha ↦ ?_
    have hb : B.lipNorm D (B.signAut a) ≤ 1 := by rwa [hlip]
    have hvac' : B.vacuum ((B.signAut ρ₁ - B.signAut ρ₂) * a) =
        B.vacuum ((ρ₁ - ρ₂) * B.signAut a) := by
      have h := hvac (B.signAut a)
      rwa [B.signAut_signAut] at h
    rw [hvac']
    exact le_iSup₂_of_le (B.signAut a) hb le_rfl
  · refine iSup₂_le fun a ha ↦ ?_
    have hb : B.lipNorm D (B.signAut a) ≤ 1 := by rwa [hlip]
    rw [← hvac a]
    exact le_iSup₂_of_le (B.signAut a) hb le_rfl

/-- The two splitting density slices have `B.pauliX` spectral distance at least `1`. -/
theorem one_le_spectralDist_pauliX_splitSlices :
    (1 : ENNReal) ≤
      B.spectralDist B.pauliX
        ((2 : ℂ) • (B.splitLeft * star B.splitLeft))
        ((2 : ℂ) • (B.splitRight * star B.splitRight)) := by
  have hdiff : (2 : ℂ) • (B.splitLeft * star B.splitLeft) -
      (2 : ℂ) • (B.splitRight * star B.splitRight) = (2 : ℂ) • B.pauliZ := by
    rw [← smul_sub, pauliZ]
  have hvac : B.vacuum (((2 : ℂ) • (B.splitLeft * star B.splitLeft) -
      (2 : ℂ) • (B.splitRight * star B.splitRight)) * B.pauliZ) = 2 := by
    rw [hdiff, smul_mul_assoc, B.pauliZ_mul_self, map_smul, B.vacuum_one, smul_eq_mul, mul_one]
  have hcomm : adOp B.pauliX B.pauliZ = ((2 : ℂ) * Complex.I) • B.pauliY := by
    have hzx := B.pauliZ_mul_pauliX
    have hxz : B.pauliX * B.pauliZ = Complex.I • B.pauliY := by
      have h := congrArg star hzx
      rw [star_mul, B.isSelfAdjoint_pauliZ.star_eq, B.isSelfAdjoint_pauliX.star_eq, star_smul,
        B.isSelfAdjoint_pauliY.star_eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at h
      exact h
    rw [adOp_apply, hxz, hzx, neg_smul, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  have hnormY : ‖B.pauliY‖ = 1 := by
    have hsq : ‖B.pauliY‖ * ‖B.pauliY‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, B.isSelfAdjoint_pauliY.star_eq, B.pauliY_mul_self,
        norm_one]
    nlinarith [norm_nonneg B.pauliY]
  have hlip : B.lipNorm B.pauliX B.pauliZ = 2 := by
    rw [lipNorm, hcomm, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hnormY,
      mul_one]
  have hlb := B.ofReal_div_lipNorm_le_spectralDist B.pauliX
    ((2 : ℂ) • (B.splitLeft * star B.splitLeft))
    ((2 : ℂ) • (B.splitRight * star B.splitRight)) B.pauliZ (by rw [hlip]; norm_num)
  rw [hvac, hlip, Complex.norm_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.ofReal_one] at hlb
  exact hlb

/-- Incremental causal focusing defect
`B.branchingRate f (j + m) - (B.branchingRate f j + B.branchingRate f m)` measuring non-abelian
causal curvature between consecutive causal steps along `f : B.Alg`. -/
noncomputable def causalFocusingDefect (f : B.Alg) (j m : ℕ) : ℝ :=
  B.branchingRate f (j + m) - (B.branchingRate f j + B.branchingRate f m)

/-- The causal focusing defect is non-negative whenever `f ^ (j + m) ≠ 0`. -/
theorem causalFocusingDefect_nonneg {f : B.Alg} {j m : ℕ} (hne : f ^ (j + m) ≠ 0) :
    0 ≤ B.causalFocusingDefect f j m :=
  sub_nonneg.mpr (B.branchingRate_superadditive hne)

/-- On every dyadic chain `B.dyadicChain k`, the causal focusing defect vanishes identically inside
the horizon `j + m < 2 ^ k` (flat 1D geodesic). -/
theorem dyadicChain_causalFocusingDefect_eq_zero {k j m : ℕ} (hjm : j + m < 2 ^ k) :
    B.causalFocusingDefect (B.dyadicChain k) j m = 0 := by
  rw [causalFocusingDefect, B.dyadicChain_branchingRate hjm,
    B.dyadicChain_branchingRate (by omega), B.dyadicChain_branchingRate (by omega), add_zero,
    sub_self]

/-- Every `BoundedSystem` contains a directed mode `f ∈ B.Dir` with strictly positive causal
focusing defect `0 < B.causalFocusingDefect f 1 1`. -/
theorem exists_dir_causalFocusingDefect_pos :
    ∃ f : B.Alg, f ∈ B.Dir ∧ f ^ 2 ≠ 0 ∧ 0 < B.causalFocusingDefect f 1 1 := by
  rcases B.exists_pos_branchingRate_in_dir with ⟨f, hf_dir, hf2, hrate⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ hf2 (by rw [h0, zero_pow (by norm_num)])
  have hr1 : B.branchingRate f 1 = 0 := by
    rw [branchingRate, B.survivalRatio_one hf_ne, Real.log_one, neg_zero]
  refine ⟨f, hf_dir, hf2, ?_⟩
  rw [causalFocusingDefect, hr1, add_zero, sub_zero]
  exact hrate

theorem horizonVolume_nonneg (k j : ℕ) : 0 ≤ B.horizonVolume k j := by
  have h := B.horizonVolume_mono k (Nat.zero_le j)
  rwa [B.horizonVolume_zero] at h

theorem horizonVolume_le_one (k j : ℕ) : B.horizonVolume k j ≤ 1 :=
  B.vacuum_proj_re_le_one (B.isProjection_dyadicRegionProj k (Finset.range j))

/-- The causal volume of a dyadic slab `[j, l)` at scale `k` equals the vacuum measure of the slab
projection `B.dyadicRegionProj k (Finset.Ico j l)`. -/
theorem horizonVolume_sub_eq_vacuum_dyadicRegionProj (k : ℕ) {j l : ℕ} (hjl : j ≤ l) :
    B.horizonVolume k l - B.horizonVolume k j =
      (B.vacuum (B.dyadicRegionProj k (Finset.Ico j l))).re := by
  have hdisj : Disjoint (Finset.range j ∩ Finset.range (2 ^ k))
      (Finset.Ico j l ∩ Finset.range (2 ^ k)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have h1 := Finset.mem_range.mp (Finset.mem_inter.mp ha).1
    have h2 := (Finset.mem_Ico.mp (Finset.mem_inter.mp hb).1).1
    omega
  have hunion : Finset.range l ∩ Finset.range (2 ^ k) =
      (Finset.range j ∩ Finset.range (2 ^ k)) ∪ (Finset.Ico j l ∩ Finset.range (2 ^ k)) := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hadd : B.dyadicRegionProj k (Finset.range l) =
      B.dyadicRegionProj k (Finset.range j) + B.dyadicRegionProj k (Finset.Ico j l) := by
    unfold dyadicRegionProj
    rw [hunion, Finset.sum_union hdisj]
  unfold horizonVolume
  rw [hadd, map_add, Complex.add_re]
  ring

/-- Vacuum weight of a dyadic region projection is strictly positive whenever `I` meets
`Finset.range (2 ^ k)`. -/
theorem vacuum_dyadicRegionProj_re_pos (k : ℕ) {I : Finset ℕ}
    (hne : (I ∩ Finset.range (2 ^ k)).Nonempty) :
    0 < (B.vacuum (B.dyadicRegionProj k I)).re := by
  rw [B.vacuum_dyadicRegionProj]
  have hcast : ((I ∩ Finset.range (2 ^ k)).card : ℂ) * ((2 : ℂ) ^ k)⁻¹ =
      ((((I ∩ Finset.range (2 ^ k)).card : ℝ) / ((2 : ℝ) ^ k) : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv]
  rw [hcast, Complex.ofReal_re]
  exact div_pos (Nat.cast_pos.mpr hne.card_pos) (by positivity)

private theorem hsDistSq_uniform_horizon_eq {P ρ : B.Alg}
    (hP : IsProjection P) (hP_pos : 0 < (B.vacuum P).re) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_vac : B.vacuum ρ = 1) (hsupp : P * ρ = ρ) :
    B.hsDistSq ρ ((((B.vacuum P).re⁻¹ : ℝ) : ℂ) • P) =
      B.purity ρ - (B.vacuum P).re⁻¹ := by
  let p : ℝ := (B.vacuum P).re
  have hP_im : (B.vacuum P).im = 0 := by
    have hnn : (0 : ℂ) ≤ B.vacuum P := by
      have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
      rw [← hsq]
      exact B.vacuum_nonneg (star_mul_self_nonneg P)
    exact (Complex.le_def.mp hnn).2.symm
  have hP_real : B.vacuum P = (p : ℂ) := Complex.ext rfl hP_im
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
  change (B.vacuum (star δ * δ)).re = B.purity ρ - p⁻¹
  rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, hρ_vac, hP_real]
  simp only [smul_eq_mul, mul_one, ← Complex.ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  change B.purity ρ - p⁻¹ - p⁻¹ + p⁻¹ ^ 2 * p = B.purity ρ - p⁻¹
  have hp_ne : p ≠ 0 := hP_pos.ne'
  field_simp
  ring

/-- Every normalized self-adjoint state `ρ` supported inside a projection `P` with positive vacuum
weight satisfies the holographic horizon capacity bound `1 ≤ (B.vacuum P).re * B.purity ρ`. -/
theorem one_le_vacuum_mul_purity_of_supported {P ρ : B.Alg}
    (hP : IsProjection P) (hP_pos : 0 < (B.vacuum P).re) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_vac : B.vacuum ρ = 1) (hsupp : P * ρ = ρ) :
    1 ≤ (B.vacuum P).re * B.purity ρ := by
  have hnn : 0 ≤ B.hsDistSq ρ ((((B.vacuum P).re⁻¹ : ℝ) : ℂ) • P) := B.hsDistSq_nonneg _ _
  rw [B.hsDistSq_uniform_horizon_eq hP hP_pos hρ_sa hρ_vac hsupp] at hnn
  have hinv : (B.vacuum P).re⁻¹ ≤ B.purity ρ := sub_nonneg.mp hnn
  have hmul := mul_le_mul_of_nonneg_left hinv hP_pos.le
  rwa [mul_inv_cancel₀ hP_pos.ne'] at hmul

/-- Equality in the holographic horizon capacity bound holds if and only if `ρ` has zero
Hilbert–Schmidt distance from the uniform horizon state `(B.vacuum P).re⁻¹ • P`. -/
theorem vacuum_mul_purity_eq_one_iff_hsDistSq_zero {P ρ : B.Alg}
    (hP : IsProjection P) (hP_pos : 0 < (B.vacuum P).re) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_vac : B.vacuum ρ = 1) (hsupp : P * ρ = ρ) :
    (B.vacuum P).re * B.purity ρ = 1 ↔
      B.hsDistSq ρ ((((B.vacuum P).re⁻¹ : ℝ) : ℂ) • P) = 0 := by
  rw [B.hsDistSq_uniform_horizon_eq hP hP_pos hρ_sa hρ_vac hsupp]
  have hp_ne : (B.vacuum P).re ≠ 0 := hP_pos.ne'
  constructor
  · intro heq
    have hpur : B.purity ρ = (B.vacuum P).re⁻¹ := by
      calc
        B.purity ρ = (B.vacuum P).re⁻¹ * ((B.vacuum P).re * B.purity ρ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
        _ = (B.vacuum P).re⁻¹ := by rw [heq, mul_one]
    rw [hpur, sub_self]
  · intro h0
    have hpur : B.purity ρ = (B.vacuum P).re⁻¹ := sub_eq_zero.mp h0
    rw [hpur, mul_inv_cancel₀ hp_ne]

/-- Quadratic expansion of `B.purity` along any self-adjoint perturbation `ρ₀ + t • δρ`. -/
theorem purity_perturb_eq {ρ₀ δρ : B.Alg} (h0 : IsSelfAdjoint ρ₀) (hδ : IsSelfAdjoint δρ)
    (t : ℝ) :
    B.purity (ρ₀ + (t : ℂ) • δρ) =
      B.purity ρ₀ + (2 * (B.vacuum (ρ₀ * δρ)).re) * t + B.purity δρ * t ^ 2 := by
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
  have hcross_re : (B.vacuum (δρ * ρ₀)).re = (B.vacuum (ρ₀ * δρ)).re := by
    have hst : star (ρ₀ * δρ) = δρ * ρ₀ := by rw [star_mul, h0.star_eq, hδ.star_eq]
    rw [← hst, B.vacuum_star, Complex.star_def, Complex.conj_re]
  change (B.vacuum (star (ρ₀ + (t : ℂ) • δρ) * (ρ₀ + (t : ℂ) • δρ))).re = _
  rw [hmul, map_add, map_add, map_add]
  simp only [map_smul, smul_eq_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hcross_re]
  change B.purity ρ₀ + t * (B.vacuum (ρ₀ * δρ)).re + t * (B.vacuum (ρ₀ * δρ)).re +
      t ^ 2 * B.purity δρ = _
  ring

/-- Linearized first law of purity along any self-adjoint perturbation `ρ₀ + t • δρ`. -/
theorem hasDerivAt_purity_perturb {ρ₀ δρ : B.Alg} (h0 : IsSelfAdjoint ρ₀) (hδ : IsSelfAdjoint δρ) :
    HasDerivAt (fun t : ℝ ↦ B.purity (ρ₀ + (t : ℂ) • δρ))
      (2 * (B.vacuum (ρ₀ * δρ)).re) 0 := by
  have hfun : (fun t : ℝ ↦ B.purity (ρ₀ + (t : ℂ) • δρ)) =
      fun t : ℝ ↦ B.purity ρ₀ + (2 * (B.vacuum (ρ₀ * δρ)).re) * t + B.purity δρ * t ^ 2 := by
    funext t
    exact B.purity_perturb_eq h0 hδ t
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ B.purity ρ₀ + (2 * (B.vacuum (ρ₀ * δρ)).re) * t)
      (0 + (2 * (B.vacuum (ρ₀ * δρ)).re) * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (B.purity ρ₀)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (B.vacuum (ρ₀ * δρ)).re))
  have hd2 : HasDerivAt (fun t : ℝ ↦ B.purity δρ * t ^ 2)
      (B.purity δρ * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_mul (B.purity δρ)
  convert hd1.add hd2 using 1
  ring

/-- At the vacuum density `1`, every zero-mean self-adjoint perturbation has zero first-order purity
variation. -/
theorem hasDerivAt_purity_vacuum {δρ : B.Alg} (hδ : IsSelfAdjoint δρ) (hvac : B.vacuum δρ = 0) :
    HasDerivAt (fun t : ℝ ↦ B.purity (1 + (t : ℂ) • δρ)) 0 0 := by
  have h := B.hasDerivAt_purity_perturb (star_one (B.Alg)) hδ
  simpa [one_mul, hvac] using h

/-- `B.purity` has zero time derivative along every core Schrödinger evolution
`B.schrodingerEvol H t ρ`. -/
theorem hasDerivAt_purity_schrodingerEvol {H : B.Alg} (hH_core : H ∈ B.dyadicCore)
    (hH : IsSelfAdjoint H) (ρ : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B.purity (B.schrodingerEvol H s ρ)) 0 t := by
  have hconst : (fun s : ℝ ↦ B.purity (B.schrodingerEvol H s ρ)) = fun _ ↦ B.purity ρ := by
    funext s
    exact B.purity_schrodingerEvol hH_core hH s ρ
  rw [hconst]
  exact hasDerivAt_const t (B.purity ρ)

end BoundedSystem
