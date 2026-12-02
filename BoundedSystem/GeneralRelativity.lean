module

public import BoundedSystem.QuantumFieldTheory

/-!
This module derives dimension-independent algebraic spacetime geometry, gauge invariance, causal
focusing, holographic horizon capacity bounds, and linearized horizon thermodynamics inside any
`BoundedSystem` `B`:

- Every left-unitary `U` (`star U * U = 1`) is two-sided unitary, norm-preserving under conjugation
  `U * x * star U`, and leaves `B.tracial`, `B.purity`, `B.hsDistSq`, and `B.projectionEntropy`
  invariant.
- The commutator Lipschitz seminorm `B.lipNorm D a = ‖adOp D a‖` obeys the Leibniz rule and unitary
  gauge invariance, inducing an extended metric `B.spectralDist D ρ₁ ρ₂ : ENNReal` on self-adjoint
  states that is symmetric, satisfies the triangle inequality, separates distinct self-adjoint
  states (`= 0 ↔ ρ₁ = ρ₂`), is invariant under unitary gauge transformations and time-reversal
  `flipAut` (for `D = B.symGen`), and assigns infinite distance across disconnected commutant
  sectors.
- The causal focusing defect
  `B.causalFocusingDefect j k = B.branchingRate (j + k) - (B.branchingRate j + B.branchingRate k)`
  is non-negative (discrete Raychaudhuri monotonicity), vanishes under commuting causal projections
  and identically on flat 1D geodesics (`chainModel`), and causal slab volumes
  `B.horizonVolume k - B.horizonVolume j` equal
  `(B.tracial (B.pastRegionProj (Finset.Ico j k))).re`.
- Every normalized self-adjoint state `ρ` supported inside a non-zero horizon projection `P`
  satisfies `1 ≤ (B.tracial P).re * B.purity ρ`, with equality if and only if `ρ` is the uniform
  horizon state `(B.tracial P).re⁻¹ • P`.
- The first-order purity variation around `B.propagatorDensity` (the `β = 1` KMS state of
  `B.modularAutomorphism`) equals `2 * (B.propagatorState δρ).re`, vanishes identically at the
  tracial vacuum `1` with positive second-order stability, is strictly positive along
  `B.propagatorDensity - 1` if and only if `B.Alg` is non-commutative, and vanishes identically
  along reversible Schrödinger evolutions (adiabaticity).
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- In finite-dimensional `B.Alg`, every left-unitary `U` (`star U * U = 1`) is two-sided unitary
(`U * star U = 1`). -/
theorem unitary_mul_star_eq_one {U : B.Alg} (hU : star U * U = 1) : U * star U = 1 := by
  have hinj : Function.Injective (Algebra.lmul ℂ B.Alg U) := by
    intro x y hxy
    have h : star U * (U * x) = star U * (U * y) := congrArg (star U * ·) hxy
    simpa [← mul_assoc, hU] using h
  have hsurj : Function.Surjective (Algebra.lmul ℂ B.Alg U) :=
    LinearMap.injective_iff_surjective.mp hinj
  rcases hsurj 1 with ⟨V, hV⟩
  have hUV : U * V = 1 := hV
  have hV_eq : V = star U := by
    calc
      V = (star U * U) * V := by rw [hU, one_mul]
      _ = star U * (U * V) := by rw [mul_assoc]
      _ = star U := by rw [hUV, mul_one]
  rwa [← hV_eq]

/-- Left multiplication by a unitary preserves the C⋆-norm on `B.Alg`. -/
theorem norm_unitary_mul {U : B.Alg} (hU : star U * U = 1) (x : B.Alg) : ‖U * x‖ = ‖x‖ := by
  have hsq : ‖U * x‖ * ‖U * x‖ = ‖x‖ * ‖x‖ := by
    rw [← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self, star_mul, mul_assoc,
      ← mul_assoc (star U) U, hU, one_mul]
  nlinarith [norm_nonneg (U * x), norm_nonneg x]

/-- Unitary gauge conjugation `U * x * star U` is an isometry of `B.Alg`. -/
theorem norm_unitary_conj {U : B.Alg} (hU : star U * U = 1) (x : B.Alg) :
    ‖U * x * star U‖ = ‖x‖ := by
  have h1 : ‖U * x * star U‖ = ‖star (U * x * star U)‖ := (norm_star _).symm
  rw [h1, star_mul, star_mul, star_star, B.norm_unitary_mul hU, ← star_mul, norm_star,
    B.norm_unitary_mul hU]

/-- `B.tracial` is invariant under every unitary gauge transformation `U * x * star U`. -/
theorem tracial_unitary_conj {U : B.Alg} (hU : star U * U = 1) (x : B.Alg) :
    B.tracial (U * x * star U) = B.tracial x := by
  rw [B.tracial_mul_comm, ← mul_assoc, hU, one_mul]

/-- `B.purity` is invariant under every unitary gauge transformation. -/
theorem purity_unitary_conj {U : B.Alg} (hU : star U * U = 1) (ρ : B.Alg) :
    B.purity (U * ρ * star U) = B.purity ρ := by
  have hUs : U * star U = 1 := B.unitary_mul_star_eq_one hU
  have hmul : star (U * ρ * star U) * (U * ρ * star U) = U * (star ρ * ρ) * star U := by
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul]
  change (B.tracial (star (U * ρ * star U) * (U * ρ * star U))).re = _
  rw [hmul, B.tracial_unitary_conj hU]
  rfl

/-- The Hilbert–Schmidt state-space metric `B.hsDistSq` is gauge-invariant. -/
theorem hsDistSq_unitary_conj {U : B.Alg} (hU : star U * U = 1) (ρ₁ ρ₂ : B.Alg) :
    B.hsDistSq (U * ρ₁ * star U) (U * ρ₂ * star U) = B.hsDistSq ρ₁ ρ₂ := by
  have hsub : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by noncomm_ring
  change B.purity (U * ρ₁ * star U - U * ρ₂ * star U) = B.purity (ρ₁ - ρ₂)
  rw [hsub, B.purity_unitary_conj hU]

/-- `B.projectionEntropy` is invariant under every unitary gauge transformation. -/
theorem projectionEntropy_unitary_conj {U : B.Alg} (hU : star U * U = 1) (P : B.Alg) :
    B.projectionEntropy (U * P * star U) = B.projectionEntropy P := by
  simp only [projectionEntropy, B.tracial_unitary_conj hU]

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

/-- The commutator Lipschitz seminorm is invariant under unitary gauge transformations. -/
theorem lipNorm_unitary_conj {U : B.Alg} (hU : star U * U = 1) (D a : B.Alg) :
    B.lipNorm (U * D * star U) (U * a * star U) = B.lipNorm D a := by
  have hUs : U * star U = 1 := B.unitary_mul_star_eq_one hU
  have had : adOp (U * D * star U) (U * a * star U) = U * adOp D a * star U := by
    simp only [adOp_apply, mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul, ← mul_assoc (star U) U, hU, one_mul]
    noncomm_ring
  rw [lipNorm, had, B.norm_unitary_conj hU]
  rfl

/-- Connes spectral distance between internal states `ρ₁, ρ₂ : B.Alg` with respect to an intrinsic
Dirac operator `D : B.Alg`, valued in `ENNReal`. -/
noncomputable def spectralDist (D ρ₁ ρ₂ : B.Alg) : ENNReal :=
  ⨆ (a : B.Alg) (_ : B.lipNorm D a ≤ 1), ENNReal.ofReal ‖B.tracial ((ρ₁ - ρ₂) * a)‖

@[simp]
theorem spectralDist_self (D ρ : B.Alg) : B.spectralDist D ρ ρ = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup₂_le fun a _ ↦ ?_
  simp

theorem spectralDist_symm (D ρ₁ ρ₂ : B.Alg) :
    B.spectralDist D ρ₁ ρ₂ = B.spectralDist D ρ₂ ρ₁ := by
  have hneg : ∀ a : B.Alg, ‖B.tracial ((ρ₁ - ρ₂) * a)‖ = ‖B.tracial ((ρ₂ - ρ₁) * a)‖ := by
    intro a
    rw [← neg_sub ρ₂ ρ₁, neg_mul, map_neg, norm_neg]
  simp only [spectralDist, hneg]

/-- Triangle inequality for the Connes spectral distance `B.spectralDist D`. -/
theorem spectralDist_triangle (D ρ₁ ρ₂ ρ₃ : B.Alg) :
    B.spectralDist D ρ₁ ρ₃ ≤ B.spectralDist D ρ₁ ρ₂ + B.spectralDist D ρ₂ ρ₃ := by
  refine iSup₂_le fun a ha ↦ ?_
  have hsplit : (ρ₁ - ρ₃) * a = (ρ₁ - ρ₂) * a + (ρ₂ - ρ₃) * a := by noncomm_ring
  have hnorm : ‖B.tracial ((ρ₁ - ρ₃) * a)‖ ≤
      ‖B.tracial ((ρ₁ - ρ₂) * a)‖ + ‖B.tracial ((ρ₂ - ρ₃) * a)‖ := by
    rw [hsplit, map_add]
    exact norm_add_le _ _
  calc
    ENNReal.ofReal ‖B.tracial ((ρ₁ - ρ₃) * a)‖
      ≤ ENNReal.ofReal (‖B.tracial ((ρ₁ - ρ₂) * a)‖ + ‖B.tracial ((ρ₂ - ρ₃) * a)‖) :=
        ENNReal.ofReal_le_ofReal hnorm
    _ = ENNReal.ofReal ‖B.tracial ((ρ₁ - ρ₂) * a)‖ +
        ENNReal.ofReal ‖B.tracial ((ρ₂ - ρ₃) * a)‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ B.spectralDist D ρ₁ ρ₂ + B.spectralDist D ρ₂ ρ₃ :=
        add_le_add (le_iSup₂_of_le a ha le_rfl) (le_iSup₂_of_le a ha le_rfl)

/-- `B.spectralDist D ρ₁ ρ₂ = 0` holds if and only if `ρ₁ = ρ₂` for all self-adjoint
`ρ₁, ρ₂ : B.Alg`. -/
theorem spectralDist_eq_zero_iff (D : B.Alg) {ρ₁ ρ₂ : B.Alg}
    (h1 : IsSelfAdjoint ρ₁) (h2 : IsSelfAdjoint ρ₂) :
    B.spectralDist D ρ₁ ρ₂ = 0 ↔ ρ₁ = ρ₂ := by
  constructor
  · intro h0
    let δ : B.Alg := ρ₁ - ρ₂
    have hδ_sa : IsSelfAdjoint δ := by
      change star (ρ₁ - ρ₂) = ρ₁ - ρ₂
      rw [star_sub, h1.star_eq, h2.star_eq]
    have htr0 : B.tracial (star δ * δ) = 0 := by
      by_cases had : B.lipNorm D δ = 0
      · have hle : ENNReal.ofReal ‖B.tracial (δ * δ)‖ ≤ 0 := by
          rw [← h0]
          exact le_iSup₂_of_le δ (by rw [had]; norm_num) le_rfl
        have hnorm0 : ‖B.tracial (δ * δ)‖ = 0 := by
          have hle' := ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)
          exact le_antisymm hle' (norm_nonneg _)
        rw [hδ_sa.star_eq]
        exact norm_eq_zero.mp hnorm0
      · have hpos : 0 < B.lipNorm D δ := lt_of_le_of_ne (B.lipNorm_nonneg D δ) (Ne.symm had)
        let c : ℝ := B.lipNorm D δ
        have hc_pos : 0 < c := hpos
        let a : B.Alg := ((c⁻¹ : ℝ) : ℂ) • δ
        have ha_lip : B.lipNorm D a ≤ 1 := by
          have hscale : B.lipNorm D a = c⁻¹ * c := by
            simp only [lipNorm, a, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hc_pos)]
            rfl
          rw [hscale, inv_mul_cancel₀ hpos.ne']
        have hle : ENNReal.ofReal ‖B.tracial (δ * a)‖ ≤ 0 := by
          rw [← h0]
          exact le_iSup₂_of_le a ha_lip le_rfl
        have hnorm0 : ‖B.tracial (δ * a)‖ = 0 := by
          have hle' := ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)
          exact le_antisymm hle' (norm_nonneg _)
        have hmul0 : ((c⁻¹ : ℝ) : ℂ) * B.tracial (δ * δ) = 0 := by
          have htr := norm_eq_zero.mp hnorm0
          simpa [a, mul_smul_comm, map_smul, smul_eq_mul] using htr
        have hc_ne : ((c⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
        rw [hδ_sa.star_eq]
        exact (mul_eq_zero.mp hmul0).resolve_left hc_ne
    exact sub_eq_zero.mp (B.tracial_faithful δ htr0)
  · rintro rfl
    exact B.spectralDist_self D ρ₁

/-- Explicit lower bound on `B.spectralDist D` from any non-commuting test observable `a`. -/
theorem ofReal_div_lipNorm_le_spectralDist (D ρ₁ ρ₂ a : B.Alg) (ha : B.lipNorm D a ≠ 0) :
    ENNReal.ofReal (‖B.tracial ((ρ₁ - ρ₂) * a)‖ / B.lipNorm D a) ≤ B.spectralDist D ρ₁ ρ₂ := by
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
  have hval : ‖B.tracial ((ρ₁ - ρ₂) * a')‖ = ‖B.tracial ((ρ₁ - ρ₂) * a)‖ / B.lipNorm D a := by
    simp only [a', mul_smul_comm, map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), div_eq_inv_mul]
    rfl
  rw [← hval]
  exact le_iSup₂_of_le a' ha'_lip le_rfl

/-- Unitary gauge (active diffeomorphism) invariance of the Connes spectral distance. -/
theorem spectralDist_unitary_conj {U : B.Alg} (hU : star U * U = 1) (D ρ₁ ρ₂ : B.Alg) :
    B.spectralDist (U * D * star U) (U * ρ₁ * star U) (U * ρ₂ * star U) =
      B.spectralDist D ρ₁ ρ₂ := by
  have hUs : U * star U = 1 := B.unitary_mul_star_eq_one hU
  have hUs' : star (star U) * star U = 1 := by rwa [star_star]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a ha ↦ ?_
    let b : B.Alg := star U * a * U
    have hUb : U * b * star U = a := by
      simp only [b, mul_assoc]
      rw [← mul_assoc U (star U), hUs, one_mul, mul_one]
    have hb_lip : B.lipNorm D b ≤ 1 := by
      rw [← B.lipNorm_unitary_conj hU D b, hUb]
      exact ha
    have htr : B.tracial ((U * ρ₁ * star U - U * ρ₂ * star U) * a) =
        B.tracial ((ρ₁ - ρ₂) * b) := by
      rw [← hUb]
      have hmul : (U * ρ₁ * star U - U * ρ₂ * star U) * (U * b * star U) =
          U * ((ρ₁ - ρ₂) * b) * star U := by
        have h1 : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by noncomm_ring
        rw [h1]
        simp only [mul_assoc]
        rw [← mul_assoc (star U) U, hU, one_mul]
      rw [hmul, B.tracial_unitary_conj hU]
    rw [htr]
    exact le_iSup₂_of_le b hb_lip le_rfl
  · refine iSup₂_le fun a ha ↦ ?_
    let b : B.Alg := U * a * star U
    have hb_lip : B.lipNorm (U * D * star U) b ≤ 1 := by
      rw [B.lipNorm_unitary_conj hU D a]
      exact ha
    have htr : B.tracial ((U * ρ₁ * star U - U * ρ₂ * star U) * b) =
        B.tracial ((ρ₁ - ρ₂) * a) := by
      have hmul : (U * ρ₁ * star U - U * ρ₂ * star U) * (U * a * star U) =
          U * ((ρ₁ - ρ₂) * a) * star U := by
        have h1 : U * ρ₁ * star U - U * ρ₂ * star U = U * (ρ₁ - ρ₂) * star U := by noncomm_ring
        rw [h1]
        simp only [mul_assoc]
        rw [← mul_assoc (star U) U, hU, one_mul]
      rw [hmul, B.tracial_unitary_conj hU]
    rw [← htr]
    exact le_iSup₂_of_le b hb_lip le_rfl

/-- Time-reversal `B.flipAut` is an isometry of the `B.symGen` spectral geometry. -/
theorem spectralDist_flipAut_symGen (ρ₁ ρ₂ : B.Alg) :
    B.spectralDist B.symGen (B.flipAut ρ₁) (B.flipAut ρ₂) =
      B.spectralDist B.symGen ρ₁ ρ₂ := by
  have hlip : ∀ a : B.Alg, B.lipNorm B.symGen (B.flipAut a) = B.lipNorm B.symGen a := by
    intro a
    rw [lipNorm, ← B.flipAut_adOp_symGen a, B.flipAut_norm]
    rfl
  have htr : ∀ a : B.Alg,
      B.tracial ((B.flipAut ρ₁ - B.flipAut ρ₂) * B.flipAut a) = B.tracial ((ρ₁ - ρ₂) * a) := by
    intro a
    rw [← map_sub B.flipAut, ← map_mul B.flipAut, B.tracial_flipAut]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a ha ↦ ?_
    have hb : B.lipNorm B.symGen (B.flipAut a) ≤ 1 := by rwa [hlip]
    have htr' : B.tracial ((B.flipAut ρ₁ - B.flipAut ρ₂) * a) =
        B.tracial ((ρ₁ - ρ₂) * B.flipAut a) := by
      have h := htr (B.flipAut a)
      rwa [B.flipAut_flipAut] at h
    rw [htr']
    exact le_iSup₂_of_le (B.flipAut a) hb le_rfl
  · refine iSup₂_le fun a ha ↦ ?_
    have hb : B.lipNorm B.symGen (B.flipAut a) ≤ 1 := by rwa [hlip]
    rw [← htr a]
    exact le_iSup₂_of_le (B.flipAut a) hb le_rfl

/-- If `a` commutes with `D` and distinguishes `ρ₁` from `ρ₂`, then `B.spectralDist D ρ₁ ρ₂ = ⊤`. -/
theorem spectralDist_eq_top_of_commute_ne (D ρ₁ ρ₂ a : B.Alg)
    (hcomm : Commute D a) (hne : B.tracial ((ρ₁ - ρ₂) * a) ≠ 0) :
    B.spectralDist D ρ₁ ρ₂ = ⊤ := by
  rw [eq_top_iff]
  have hpos : 0 < ‖B.tracial ((ρ₁ - ρ₂) * a)‖ := norm_pos_iff.mpr hne
  have hle : ∀ r : ℝ, ENNReal.ofReal r ≤ B.spectralDist D ρ₁ ρ₂ := by
    intro r
    let t : ℝ := max r 0 / ‖B.tracial ((ρ₁ - ρ₂) * a)‖
    have ht0 : 0 ≤ t := div_nonneg (le_max_right r 0) hpos.le
    let b : B.Alg := (t : ℂ) • a
    have hb_lip : B.lipNorm D b ≤ 1 := by
      have h0 : adOp D b = 0 := by
        simp only [b, map_smul, adOp_apply, hcomm.eq, sub_self, smul_zero]
      rw [lipNorm, h0, norm_zero]
      norm_num
    have hval : ‖B.tracial ((ρ₁ - ρ₂) * b)‖ = max r 0 := by
      simp only [b, mul_smul_comm, map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht0]
      exact div_mul_cancel₀ (max r 0) hpos.ne'
    calc
      ENNReal.ofReal r ≤ ENNReal.ofReal (max r 0) := ENNReal.ofReal_le_ofReal (le_max_left r 0)
      _ = ENNReal.ofReal ‖B.tracial ((ρ₁ - ρ₂) * b)‖ := by rw [hval]
      _ ≤ B.spectralDist D ρ₁ ρ₂ := le_iSup₂_of_le b hb_lip le_rfl
  by_contra hlt
  have hfin : B.spectralDist D ρ₁ ρ₂ ≠ ⊤ := fun htop ↦ hlt (by rw [htop])
  have hbound := hle ((B.spectralDist D ρ₁ ρ₂).toReal + 1)
  have hlt' : B.spectralDist D ρ₁ ρ₂ < ENNReal.ofReal ((B.spectralDist D ρ₁ ρ₂).toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hfin one_ne_zero
  exact not_le_of_gt hlt' hbound

/-- Incremental causal focusing defect `branchingRate (j + k) - (branchingRate j + branchingRate k)`
measuring non-abelian causal curvature between consecutive causal steps. -/
noncomputable def causalFocusingDefect (j k : ℕ) : ℝ :=
  B.branchingRate (j + k) - (B.branchingRate j + B.branchingRate k)

/-- The causal focusing defect is non-negative within the causal horizon. -/
theorem causalFocusingDefect_nonneg {j k : ℕ} (hjk : j + k < B.causalDepth) :
    0 ≤ B.causalFocusingDefect j k :=
  sub_nonneg.mpr (B.branchingRate_superadditive hjk)

/-- When the `j`-step target and `k`-step source projections commute, the causal focusing defect
vanishes identically. -/
theorem causalFocusingDefect_eq_zero_of_commute_proj {j k : ℕ} (hjk : j + k < B.causalDepth)
    (hcomm : Commute (B.sourceProj j) (B.targetProj k)) :
    B.causalFocusingDefect j k = 0 := by
  rw [causalFocusingDefect, B.branchingRate_add_eq_of_commute_proj hjk hcomm, sub_self]

/-- On `chainModel n`, the causal focusing defect vanishes identically (flat 1D geodesic). -/
theorem chainModel_causalFocusingDefect_eq_zero {n j k : ℕ} [NeZero n] (hjk : j + k < n) :
    (chainModel n).causalFocusingDefect j k = 0 := by
  have hj : j < n := by omega
  have hk : k < n := by omega
  simp only [causalFocusingDefect, branchingRate, chainModel_survivalRatio hjk,
    chainModel_survivalRatio hj, chainModel_survivalRatio hk, Real.log_one, neg_zero, add_zero,
    sub_self]

/-- Causal horizon volume is bounded in `[0, 1]` globally. -/
theorem horizonVolume_nonneg (k : ℕ) : 0 ≤ B.horizonVolume k := by
  have h := B.horizonVolume_mono (Nat.zero_le k)
  rwa [B.horizonVolume_zero] at h

theorem horizonVolume_le_one (k : ℕ) : B.horizonVolume k ≤ 1 := by
  by_cases hk : k ≤ B.causalDepth
  · calc
      B.horizonVolume k ≤ B.horizonVolume B.causalDepth := B.horizonVolume_mono hk
      _ = 1 := B.horizonVolume_causalDepth
  · have hge : B.causalDepth ≤ k := by omega
    have hconst : ∀ m : ℕ, B.causalDepth ≤ m → B.horizonVolume m = 1 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hpos : 0 < B.causalDepth :=
          Nat.pos_of_ne_zero fun h0 ↦
            (one_ne_zero : (1 : B.Alg) ≠ 0) (by simpa [h0] using B.fwd_pow_causalDepth)
        omega
      | succ m ih =>
        intro hm
        by_cases hlt : B.causalDepth ≤ m
        · rw [B.horizonVolume_succ, ih hlt]
          have h0 : B.pastLayerProj m = 0 := by
            rw [pastLayerProj, B.sourceProj_eq_zero_of_causalDepth_le hlt,
              B.sourceProj_eq_zero_of_causalDepth_le (by omega), sub_zero]
          simp [h0]
        · have heq : m + 1 = B.causalDepth := by omega
          rw [heq, B.horizonVolume_causalDepth]
    exact le_of_eq (hconst k hge)

/-- The causal volume of a foliation slab `[j, k)` equals the tracial measure of the slab projection
`B.pastRegionProj (Finset.Ico j k)`. -/
theorem horizonVolume_sub_eq_tracial_pastRegionProj {j k : ℕ} (hjk : j ≤ k) :
    B.horizonVolume k - B.horizonVolume j = (B.tracial (B.pastRegionProj (Finset.Ico j k))).re := by
  have hhv : ∀ m : ℕ, B.horizonVolume m = (B.tracial (B.pastRegionProj (Finset.range m))).re := by
    intro m
    induction m with
    | zero => simp [pastRegionProj_empty]
    | succ m ih =>
      rw [B.horizonVolume_succ, ih, Finset.range_add_one]
      have hnot : m ∉ Finset.range m := Finset.notMem_range_self
      simp only [pastRegionProj]
      rw [Finset.sum_insert hnot, map_add, Complex.add_re, add_comm]
  rw [hhv k, hhv j]
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j k) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have h1 := Finset.mem_range.mp ha
    have h2 := (Finset.mem_Ico.mp hb).1
    omega
  have hunion : Finset.range k = Finset.range j ∪ Finset.Ico j k := by
    ext a
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hunion, pastRegionProj, Finset.sum_union hdisj, map_add, Complex.add_re]
  change (B.tracial (B.pastRegionProj (Finset.range j))).re +
      (B.tracial (B.pastRegionProj (Finset.Ico j k))).re -
      (B.tracial (B.pastRegionProj (Finset.range j))).re = _
  ring

/-- Every normalized self-adjoint state `ρ` supported inside a non-zero horizon projection `P`
satisfies `1 ≤ (B.tracial P).re * B.purity ρ`. -/
theorem one_le_tracial_mul_purity_of_supported {P ρ : B.Alg}
    (hP : IsProjection P) (hP0 : P ≠ 0) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_tr : B.tracial ρ = 1) (hsupp : P * ρ = ρ) :
    1 ≤ (B.tracial P).re * B.purity ρ := by
  have hp_pos : 0 < (B.tracial P).re := B.tracial_proj_re_pos hP hP0
  let p : ℝ := (B.tracial P).re
  have hP_im : (B.tracial P).im = 0 := by
    have hnn : (0 : ℂ) ≤ B.tracial P := by
      have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
      rw [← hsq]
      exact B.tracial.map_nonneg (star_mul_self_nonneg P)
    exact (Complex.le_def.mp hnn).2.symm
  have hP_real : B.tracial P = (p : ℂ) := Complex.ext rfl hP_im
  have hρP : ρ * P = ρ := by
    have h := congrArg star hsupp
    simpa [star_mul, hP.2.star_eq, hρ_sa.star_eq] using h
  let δ : B.Alg := ρ - ((p⁻¹ : ℝ) : ℂ) • P
  have hδ_sa : IsSelfAdjoint δ := by
    change star (ρ - ((p⁻¹ : ℝ) : ℂ) • P) = ρ - ((p⁻¹ : ℝ) : ℂ) • P
    rw [star_sub, star_smul, hρ_sa.star_eq, hP.2.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hnn : 0 ≤ (B.tracial (star δ * δ)).re :=
    (Complex.le_def.mp (B.tracial.map_nonneg (star_mul_self_nonneg δ))).1
  have hcalc : (B.tracial (star δ * δ)).re = B.purity ρ - p⁻¹ := by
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
    rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, hρ_tr, hP_real]
    simp only [smul_eq_mul, mul_one, ← Complex.ofReal_mul]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    change B.purity ρ - p⁻¹ - p⁻¹ + p⁻¹ ^ 2 * p = B.purity ρ - p⁻¹
    have hp_ne : p ≠ 0 := hp_pos.ne'
    field_simp
    ring
  rw [hcalc] at hnn
  have hinv : p⁻¹ ≤ B.purity ρ := sub_nonneg.mp hnn
  have hmul := mul_le_mul_of_nonneg_left hinv hp_pos.le
  rwa [mul_inv_cancel₀ hp_pos.ne'] at hmul

/-- Equality in the holographic horizon bound holds if and only if `ρ` is the uniform horizon state
`(B.tracial P).re⁻¹ • P`. -/
theorem tracial_mul_purity_eq_one_iff_of_supported {P ρ : B.Alg}
    (hP : IsProjection P) (hP0 : P ≠ 0) (hρ_sa : IsSelfAdjoint ρ)
    (hρ_tr : B.tracial ρ = 1) (hsupp : P * ρ = ρ) :
    (B.tracial P).re * B.purity ρ = 1 ↔ ρ = (((B.tracial P).re⁻¹ : ℝ) : ℂ) • P := by
  have hp_pos : 0 < (B.tracial P).re := B.tracial_proj_re_pos hP hP0
  let p : ℝ := (B.tracial P).re
  have hP_im : (B.tracial P).im = 0 := by
    have hnn : (0 : ℂ) ≤ B.tracial P := by
      have hsq : star P * P = P := by rw [hP.2.star_eq, hP.1]
      rw [← hsq]
      exact B.tracial.map_nonneg (star_mul_self_nonneg P)
    exact (Complex.le_def.mp hnn).2.symm
  have hP_real : B.tracial P = (p : ℂ) := Complex.ext rfl hP_im
  have hρP : ρ * P = ρ := by
    have h := congrArg star hsupp
    simpa [star_mul, hP.2.star_eq, hρ_sa.star_eq] using h
  let δ : B.Alg := ρ - ((p⁻¹ : ℝ) : ℂ) • P
  have hδ_sa : IsSelfAdjoint δ := by
    change star (ρ - ((p⁻¹ : ℝ) : ℂ) • P) = ρ - ((p⁻¹ : ℝ) : ℂ) • P
    rw [star_sub, star_smul, hρ_sa.star_eq, hP.2.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hcalc : (B.tracial (star δ * δ)).re = B.purity ρ - p⁻¹ := by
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
    rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, hρ_tr, hP_real]
    simp only [smul_eq_mul, mul_one, ← Complex.ofReal_mul]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    change B.purity ρ - p⁻¹ - p⁻¹ + p⁻¹ ^ 2 * p = B.purity ρ - p⁻¹
    have hp_ne : p ≠ 0 := hp_pos.ne'
    field_simp
    ring
  constructor
  · intro heq
    have hre0 : (B.tracial (star δ * δ)).re = 0 := by
      rw [hcalc]
      have hp_ne : p ≠ 0 := hp_pos.ne'
      have hpur : B.purity ρ = p⁻¹ := by
        calc
          B.purity ρ = p⁻¹ * (p * B.purity ρ) := by rw [← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
          _ = p⁻¹ := by rw [heq, mul_one]
      rw [hpur, sub_self]
    have him0 : (B.tracial (star δ * δ)).im = 0 :=
      (Complex.le_def.mp (B.tracial.map_nonneg (star_mul_self_nonneg δ))).2.symm
    have hδ0 : δ = 0 := B.tracial_faithful δ (Complex.ext hre0 him0)
    exact sub_eq_zero.mp hδ0
  · intro hρ_eq
    have hδ0 : δ = 0 := sub_eq_zero.mpr hρ_eq
    have h0 : B.purity ρ - p⁻¹ = 0 := by
      rw [← hcalc, hδ0, mul_zero, map_zero, Complex.zero_re]
    have hpur : B.purity ρ = p⁻¹ := sub_eq_zero.mp h0
    rw [hpur, mul_inv_cancel₀ hp_pos.ne']

/-- Quadratic expansion of `B.purity` along any self-adjoint perturbation `ρ₀ + t • δρ`. -/
theorem purity_perturb_eq {ρ₀ δρ : B.Alg} (h0 : IsSelfAdjoint ρ₀) (hδ : IsSelfAdjoint δρ)
    (t : ℝ) :
    B.purity (ρ₀ + (t : ℂ) • δρ) =
      B.purity ρ₀ + (2 * (B.tracial (ρ₀ * δρ)).re) * t + B.purity δρ * t ^ 2 := by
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
  change (B.tracial (star (ρ₀ + (t : ℂ) • δρ) * (ρ₀ + (t : ℂ) • δρ))).re = _
  rw [hmul, map_add, map_add, map_add]
  simp only [map_smul, smul_eq_mul]
  rw [B.tracial_mul_comm δρ ρ₀]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  change B.purity ρ₀ + t * (B.tracial (ρ₀ * δρ)).re + t * (B.tracial (ρ₀ * δρ)).re +
      t ^ 2 * B.purity δρ = _
  ring

/-- Linearized First Law of purity / quadratic entropy along any self-adjoint perturbation
`ρ₀ + t • δρ`. -/
theorem hasDerivAt_purity_perturb {ρ₀ δρ : B.Alg} (h0 : IsSelfAdjoint ρ₀) (hδ : IsSelfAdjoint δρ) :
    HasDerivAt (fun t : ℝ ↦ B.purity (ρ₀ + (t : ℂ) • δρ))
      (2 * (B.tracial (ρ₀ * δρ)).re) 0 := by
  have hfun : (fun t : ℝ ↦ B.purity (ρ₀ + (t : ℂ) • δρ)) =
      fun t : ℝ ↦ B.purity ρ₀ + (2 * (B.tracial (ρ₀ * δρ)).re) * t + B.purity δρ * t ^ 2 := by
    funext t
    exact B.purity_perturb_eq h0 hδ t
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ B.purity ρ₀ + (2 * (B.tracial (ρ₀ * δρ)).re) * t)
      (0 + (2 * (B.tracial (ρ₀ * δρ)).re) * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (B.purity ρ₀)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (B.tracial (ρ₀ * δρ)).re))
  have hd2 : HasDerivAt (fun t : ℝ ↦ B.purity δρ * t ^ 2)
      (B.purity δρ * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_mul (B.purity δρ)
  convert hd1.add hd2 using 1
  ring

/-- At the `β = 1` KMS state `B.propagatorDensity`, the first-order purity variation equals
twice the KMS expectation value of the perturbation `δρ`. -/
theorem hasDerivAt_purity_propagatorDensity {δρ : B.Alg} (hδ : IsSelfAdjoint δρ) :
    HasDerivAt (fun t : ℝ ↦ B.purity (B.propagatorDensity + (t : ℂ) • δρ))
      (2 * (B.propagatorState δρ).re) 0 := by
  rw [B.propagatorState_apply]
  exact B.hasDerivAt_purity_perturb B.isSelfAdjoint_propagatorDensity hδ

/-- At the maximally mixed tracial state `1`, every traceless self-adjoint perturbation has zero
first-order purity variation. -/
theorem hasDerivAt_purity_vacuum {δρ : B.Alg} (hδ : IsSelfAdjoint δρ)
    (htr : B.tracial δρ = 0) :
    HasDerivAt (fun t : ℝ ↦ B.purity (1 + (t : ℂ) • δρ)) 0 0 := by
  have h := B.hasDerivAt_purity_perturb (star_one (B.Alg)) hδ
  simpa [one_mul, htr] using h

/-- Along the canonical traceless perturbation `B.propagatorDensity - 1`, the first-order modular
variation is strictly positive if and only if `B.Alg` is non-commutative. -/
theorem propagatorState_arrow_perturbation_pos_iff :
    0 < (B.propagatorState (B.propagatorDensity - 1)).re ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  have hval : (B.propagatorState (B.propagatorDensity - 1)).re = B.causalAsymmetry := by
    rw [B.propagatorState_apply, mul_sub, mul_one, map_sub, B.tracial_propagatorDensity,
      Complex.sub_re, Complex.one_re]
    have hsq : star B.propagatorDensity * B.propagatorDensity =
        B.propagatorDensity * B.propagatorDensity := by
      rw [B.isSelfAdjoint_propagatorDensity.star_eq]
    rw [causalAsymmetry, purity, hsq]
  rw [hval]
  exact B.arrow_of_time_asymmetry_iff

/-- `B.purity` has zero time derivative along every Schrödinger evolution
`B.schrodingerEvol H t ρ`. -/
theorem hasDerivAt_purity_schrodingerEvol {H : B.Alg} (hH : IsSelfAdjoint H)
    (ρ : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B.purity (B.schrodingerEvol H s ρ)) 0 t := by
  have hconst : (fun s : ℝ ↦ B.purity (B.schrodingerEvol H s ρ)) = fun _ ↦ B.purity ρ := by
    funext s
    exact B.purity_schrodingerEvol hH s ρ
  rw [hconst]
  exact hasDerivAt_const t (B.purity ρ)

end BoundedSystem
