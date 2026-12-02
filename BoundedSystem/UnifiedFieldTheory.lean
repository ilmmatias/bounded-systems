module

public import BoundedSystem.YangMills

/-!
This module combines `QuantumMechanics`, `QuantumFieldTheory`, `GeneralRelativity`, and `YangMills`
into coupled cross-domain equations and global consistency constraints inside any single closed
`BoundedSystem` `B`:

- Coupled matter–gauge action
  `B.unifiedAction g ρ X Y = B.ymAction X Y + g * (B.expectation ρ Y).re`, invariant under core
  unitary gauge transformations and conserved along coupled core Schrödinger–Heisenberg evolutions,
  together with coupled spectral-distance isometry.
- Variational sourced Yang–Mills–matter field equation (`hasDerivAt_unifiedAction_field` and
  `purity_sourced_ym_eq_zero_iff_stationary`), yielding `B.ymCurrent X Y + (g : ℂ) • ρ = 0`.
- Closed-universe Gauss's law (`gauss_law_closed_universe` and `no_monopole_density_source`),
  showing that for `X ∈ B.dyadicCore` and `g ≠ 0` any source `J` solving
  `B.ymCurrent X Y + (g : ℂ) • J = 0` must have `B.vacuum J = 0`, ruling out unscreened core density
  states `B.IsDensityState ρ`.
- Spacelike decoupling of local gauge fields on `B.dyadicNet k` (`fieldStrength_mem_dyadicNet`,
  `ymCurrent_mem_dyadicNet`, `fieldStrength_eq_zero_of_disjoint_dyadicNet`,
  `ymAction_eq_zero_of_disjoint_dyadicNet`) and holographic capacity bounds on dyadic regions.
- Cross-domain bounds linking non-abelian field strength directly to Robertson–Heisenberg
  uncertainty and Connes spectral distance, plus `unified_nontriviality` showing all four pillars
  are simultaneously active on every `BoundedSystem`.
- Covariant Ward identities (`vacuum_adOp_skew`, `vacuum_fieldStrength_mul_ymCurrent`,
  `expectation_fieldStrength_eq_zero_of_sourced_ym`), Chamseddine–Connes spectral action
  `B.spectralAction c₂ c₄ D`, coupled spectral–matter backreaction
  `B.spectralMatterAction c₂ c₄ g ρ D`, Mexican-hat Higgs vacua realized on `B.pauliX`, `B.pauliY`,
  and `B.pauliZ`, Goldstone vs Higgs mass splitting, Klein-4 source selection rules, on-shell virial
  elimination, Proca mass generation for broken gauge modes, identification of the unbroken sector
  with `B.binaryPinch (B.higgsPosProj v Φ)`, and the coupled `B.ymHiggsAction` BPS bound and field
  equation.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

private theorem vacuum_mul_eq_zero_of_purity_zero {R : B.Alg} (hR : IsSelfAdjoint R)
    (hpur : B.purity R = 0) (δ : B.Alg) : B.vacuum (R * δ) = 0 := by
  have hcs := gns_cauchy_schwarz B.vacuum R δ
  rw [hR.star_eq] at hcs
  have hp : (B.vacuum (R * R)).re = B.purity R := by
    unfold purity
    rw [hR.star_eq]
  rw [hp, hpur, zero_mul] at hcs
  have hnorm0 : ‖B.vacuum (R * δ)‖ = 0 := by
    nlinarith [sq_nonneg ‖B.vacuum (R * δ)‖, norm_nonneg (B.vacuum (R * δ))]
  exact norm_eq_zero.mp hnorm0

/-- Coupled matter–gauge action `B.ymAction X Y + g * (B.expectation ρ Y).re` uniting Yang–Mills
curvature with quantum matter expectation. -/
noncomputable def unifiedAction (g : ℝ) (ρ X Y : B.Alg) : ℝ :=
  B.ymAction X Y + g * (B.expectation ρ Y).re

/-- Simultaneous core unitary gauge invariance of `B.unifiedAction`. -/
theorem unifiedAction_unitary_conj {U : B.Alg} (hU_core : U ∈ B.dyadicCore) (hU : star U * U = 1)
    (g : ℝ) (ρ X Y : B.Alg) :
    B.unifiedAction g (U * ρ * star U) (U * X * star U) (U * Y * star U) =
      B.unifiedAction g ρ X Y := by
  have hexp : B.expectation (U * ρ * star U) (U * Y * star U) = B.expectation ρ Y := by
    change B.vacuum ((U * ρ * star U) * (U * Y * star U)) = B.vacuum (ρ * Y)
    have hmul : (U * ρ * star U) * (U * Y * star U) = U * (ρ * Y) * star U := by
      simp only [mul_assoc]
      rw [← mul_assoc (star U) U, hU, one_mul]
    rw [hmul, B.vacuum_unitary_conj hU_core hU]
  simp only [unifiedAction, B.ymAction_unitary_conj hU_core hU, hexp]

/-- Simultaneous core gauge invariance of `B.unifiedAction` under inhomogeneous connection
transformations `B.gaugeTransform`. -/
theorem unifiedAction_gaugeTransform {U : B.Alg} (hU_core : U ∈ B.dyadicCore)
    (hU : star U * U = 1) (g : ℝ) (ρ D₁ D₂ A₁ A₂ : B.Alg) :
    B.unifiedAction g (U * ρ * star U)
      (D₁ + B.gaugeTransform D₁ U A₁) (D₂ + B.gaugeTransform D₂ U A₂) =
      B.unifiedAction g ρ (D₁ + A₁) (D₂ + A₂) := by
  rw [B.add_gaugeTransform, B.add_gaugeTransform, B.unifiedAction_unitary_conj hU_core hU]

/-- Dynamical conservation of `B.unifiedAction` along coupled core Schrödinger matter evolution and
Heisenberg field evolution. -/
theorem unifiedAction_heisenberg_schrodinger {H : B.Alg} (hH_core : H ∈ B.dyadicCore)
    (hH : IsSelfAdjoint H) (t : ℝ) (g : ℝ) (ρ X Y : B.Alg) :
    B.unifiedAction g (B.schrodingerEvol H (-t) ρ)
      (B.heisenbergEvol H hH t X) (B.heisenbergEvol H hH t Y) =
      B.unifiedAction g ρ X Y := by
  have hU_core : B.unitaryEvol H t ∈ B.dyadicCore := B.unitaryEvol_mem_dyadicCore hH_core t
  have hU : star (B.unitaryEvol H t) * B.unitaryEvol H t = 1 := B.star_unitaryEvol_mul_self hH t
  have hρ : B.schrodingerEvol H (-t) ρ = B.unitaryEvol H t * ρ * star (B.unitaryEvol H t) := by
    rw [schrodingerEvol, neg_neg, B.star_unitaryEvol hH]
  have hX : B.heisenbergEvol H hH t X = B.unitaryEvol H t * X * star (B.unitaryEvol H t) := by
    rw [B.heisenbergEvol_apply, B.star_unitaryEvol hH]
  have hY : B.heisenbergEvol H hH t Y = B.unitaryEvol H t * Y * star (B.unitaryEvol H t) := by
    rw [B.heisenbergEvol_apply, B.star_unitaryEvol hH]
  rw [hρ, hX, hY, B.unifiedAction_unitary_conj hU_core hU]

/-- Differential conservation of `B.unifiedAction` along coupled core Schrödinger–Heisenberg
evolution. -/
theorem hasDerivAt_unifiedAction_coupledEvol {H : B.Alg} (hH_core : H ∈ B.dyadicCore)
    (hH : IsSelfAdjoint H) (g : ℝ) (ρ X Y : B.Alg) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ B.unifiedAction g (B.schrodingerEvol H (-s) ρ)
        (B.heisenbergEvol H hH s X) (B.heisenbergEvol H hH s Y)) 0 t := by
  have hconst :
      (fun s : ℝ ↦ B.unifiedAction g (B.schrodingerEvol H (-s) ρ)
        (B.heisenbergEvol H hH s X) (B.heisenbergEvol H hH s Y)) =
        fun _ ↦ B.unifiedAction g ρ X Y := by
    funext s
    exact B.unifiedAction_heisenberg_schrodinger hH_core hH s g ρ X Y
  rw [hconst]
  exact hasDerivAt_const t (B.unifiedAction g ρ X Y)

/-- Isometry of the Connes spectral distance along coupled core Heisenberg–Schrödinger evolution. -/
theorem spectralDist_coupledEvol {H : B.Alg} (hH_core : H ∈ B.dyadicCore)
    (hH : IsSelfAdjoint H) (t : ℝ) (D ρ₁ ρ₂ : B.Alg) :
    B.spectralDist (B.heisenbergEvol H hH t D)
      (B.schrodingerEvol H (-t) ρ₁) (B.schrodingerEvol H (-t) ρ₂) =
      B.spectralDist D ρ₁ ρ₂ := by
  have hU_core : B.unitaryEvol H t ∈ B.dyadicCore := B.unitaryEvol_mem_dyadicCore hH_core t
  have hU1 : star (B.unitaryEvol H t) * B.unitaryEvol H t = 1 := B.star_unitaryEvol_mul_self hH t
  have hU2 : B.unitaryEvol H t * star (B.unitaryEvol H t) = 1 := B.unitaryEvol_mul_star_self hH t
  have hD : B.heisenbergEvol H hH t D = B.unitaryEvol H t * D * star (B.unitaryEvol H t) := by
    rw [B.heisenbergEvol_apply, B.star_unitaryEvol hH]
  have h1 : B.schrodingerEvol H (-t) ρ₁ = B.unitaryEvol H t * ρ₁ * star (B.unitaryEvol H t) := by
    rw [schrodingerEvol, neg_neg, B.star_unitaryEvol hH]
  have h2 : B.schrodingerEvol H (-t) ρ₂ = B.unitaryEvol H t * ρ₂ * star (B.unitaryEvol H t) := by
    rw [schrodingerEvol, neg_neg, B.star_unitaryEvol hH]
  rw [hD, h1, h2, B.spectralDist_unitary_conj hU_core hU1 hU2]

/-- First variation of `B.unifiedAction g ρ X (Y + t • δA)` at `t = 0` for `X ∈ B.dyadicCore`. -/
theorem hasDerivAt_unifiedAction_field (g : ℝ) {ρ X Y δA : B.Alg} (hX_core : X ∈ B.dyadicCore)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hδ : IsSelfAdjoint δA) :
    HasDerivAt (fun t : ℝ ↦ B.unifiedAction g ρ X (Y + (t : ℂ) • δA))
      (B.vacuum ((B.ymCurrent X Y + (g : ℂ) • ρ) * δA)).re 0 := by
  have hlin : ∀ t : ℝ,
      (B.expectation ρ (Y + (t : ℂ) • δA)).re =
        (B.expectation ρ Y).re + t * (B.vacuum (ρ * δA)).re := by
    intro t
    change (B.vacuum (ρ * (Y + (t : ℂ) • δA))).re = _
    rw [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  have hfun : (fun t : ℝ ↦ B.unifiedAction g ρ X (Y + (t : ℂ) • δA)) =
      fun t : ℝ ↦ B.ymAction X (Y + (t : ℂ) • δA) +
        (g * (B.expectation ρ Y).re + (g * (B.vacuum (ρ * δA)).re) * t) := by
    funext t
    simp only [unifiedAction, hlin]
    ring
  rw [hfun]
  have hd_ym := B.hasDerivAt_ymAction_right hX_core hX hY hδ
  have hd_mat : HasDerivAt
      (fun t : ℝ ↦ g * (B.expectation ρ Y).re + (g * (B.vacuum (ρ * δA)).re) * t)
      (0 + (g * (B.vacuum (ρ * δA)).re) * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (g * (B.expectation ρ Y).re)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (g * (B.vacuum (ρ * δA)).re))
  have hderiv_eq : (B.vacuum (B.ymCurrent X Y * δA)).re +
      (0 + g * (B.vacuum (ρ * δA)).re * 1) =
      (B.vacuum ((B.ymCurrent X Y + (g : ℂ) • ρ) * δA)).re := by
    rw [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  convert hd_ym.add hd_mat using 1
  exact hderiv_eq.symm

/-- For `X ∈ B.dyadicCore`, `B.purity (B.ymCurrent X Y + (g : ℂ) • ρ) = 0` holds if and only if
`B.unifiedAction g ρ X (Y + t • δA)` is stationary at `t = 0` under every self-adjoint `δA`. -/
theorem purity_sourced_ym_eq_zero_iff_stationary (g : ℝ) {ρ X Y : B.Alg}
    (hX_core : X ∈ B.dyadicCore) (hρ : IsSelfAdjoint ρ) (hX : IsSelfAdjoint X)
    (hY : IsSelfAdjoint Y) :
    B.purity (B.ymCurrent X Y + (g : ℂ) • ρ) = 0 ↔
      ∀ δA : B.Alg, IsSelfAdjoint δA →
        HasDerivAt (fun t : ℝ ↦ B.unifiedAction g ρ X (Y + (t : ℂ) • δA)) 0 0 := by
  let R : B.Alg := B.ymCurrent X Y + (g : ℂ) • ρ
  have hR_sa : IsSelfAdjoint R := by
    change star (B.ymCurrent X Y + (g : ℂ) • ρ) = B.ymCurrent X Y + (g : ℂ) • ρ
    rw [star_add, star_smul, (B.isSelfAdjoint_ymCurrent hX hY).star_eq, hρ.star_eq,
      Complex.star_def, Complex.conj_ofReal]
  constructor
  · intro hpur0 δA hδ
    have hd := B.hasDerivAt_unifiedAction_field g (ρ := ρ) hX_core hX hY hδ
    have hvac0 : B.vacuum (R * δA) = 0 := B.vacuum_mul_eq_zero_of_purity_zero hR_sa hpur0 δA
    change HasDerivAt (fun t : ℝ ↦ B.unifiedAction g ρ X (Y + (t : ℂ) • δA))
      (B.vacuum (R * δA)).re 0 at hd
    rwa [hvac0, Complex.zero_re] at hd
  · intro hstat
    have hd1 := B.hasDerivAt_unifiedAction_field g (ρ := ρ) hX_core hX hY hR_sa
    have hd2 := hstat R hR_sa
    have hre0 : (B.vacuum (R * R)).re = 0 := hd1.unique hd2
    unfold purity
    rwa [hR_sa.star_eq]

/-- In any closed `BoundedSystem`, every source `J` satisfying `B.ymCurrent X Y + (g : ℂ) • J = 0`
with `X ∈ B.dyadicCore` and `g ≠ 0` must have zero net charge `B.vacuum J = 0`. -/
theorem gauss_law_closed_universe {g : ℝ} (hg : g ≠ 0) {J X Y : B.Alg}
    (hX_core : X ∈ B.dyadicCore) (hsol : B.ymCurrent X Y + (g : ℂ) • J = 0) :
    B.vacuum J = 0 := by
  have hvac := congrArg B.vacuum hsol
  rw [map_add, B.vacuum_ymCurrent hX_core, zero_add, map_smul, smul_eq_mul, map_zero] at hvac
  exact (mul_eq_zero.mp hvac).resolve_left (Complex.ofReal_ne_zero.mpr hg)

/-- No internal core density state `B.IsDensityState ρ` can act as an unscreened monopole source for
`B.ymCurrent X Y + (g : ℂ) • ρ = 0` with `X ∈ B.dyadicCore` and `g ≠ 0`. -/
theorem no_monopole_density_source {g : ℝ} (hg : g ≠ 0) {ρ X : B.Alg}
    (hX_core : X ∈ B.dyadicCore) (hρ : B.IsDensityState ρ) (Y : B.Alg) :
    B.ymCurrent X Y + (g : ℂ) • ρ ≠ 0 := by
  intro hsol
  have h0 : B.vacuum ρ = 0 := B.gauss_law_closed_universe hg hX_core hsol
  rw [hρ.vacuum_eq_one] at h0
  exact one_ne_zero h0

/-- The splitting density fluctuation `2 • (s₁ * s₁*) - 1 = B.pauliZ` is self-adjoint, lies in
`B.dyadicCore`, and satisfies closed-universe Gauss neutrality. -/
theorem splitSlice_sub_one_neutral :
    IsSelfAdjoint ((2 : ℂ) • (B.splitLeft * star B.splitLeft) - 1) ∧
    (2 : ℂ) • (B.splitLeft * star B.splitLeft) - 1 ∈ B.dyadicCore ∧
    B.vacuum ((2 : ℂ) • (B.splitLeft * star B.splitLeft) - 1) = 0 := by
  have heq : (2 : ℂ) • (B.splitLeft * star B.splitLeft) - 1 = B.pauliZ := by
    have hs := B.isRecursiveSplitting_split
    rw [pauliZ, two_smul, ← hs.range_add]
    abel
  rw [heq]
  exact ⟨B.isSelfAdjoint_pauliZ, B.pauliZ_mem_dyadicCore, B.vacuum_pauliZ⟩

/-- Local gauge transformations preserve membership in every dyadic local algebra
`(B.dyadicNet k).region I`. -/
theorem gaugeTransform_mem_dyadicNet (k : ℕ) {I : Finset ℕ} {D U A : B.Alg}
    (hD : D ∈ (B.dyadicNet k).region I) (hU : U ∈ (B.dyadicNet k).region I)
    (hA : A ∈ (B.dyadicNet k).region I) :
    B.gaugeTransform D U A ∈ (B.dyadicNet k).region I := by
  unfold gaugeTransform
  exact sub_mem (mul_mem (mul_mem hU (add_mem hD hA)) (star_mem hU)) hD

/-- Local field strength `B.fieldStrength X Y` remains inside `(B.dyadicNet k).region I`. -/
theorem fieldStrength_mem_dyadicNet (k : ℕ) {I : Finset ℕ} {X Y : B.Alg}
    (hX : X ∈ (B.dyadicNet k).region I) (hY : Y ∈ (B.dyadicNet k).region I) :
    B.fieldStrength X Y ∈ (B.dyadicNet k).region I := by
  unfold fieldStrength
  rw [adOp_apply]
  exact SMulMemClass.smul_mem Complex.I (sub_mem (mul_mem hX hY) (mul_mem hY hX))

/-- Local Yang–Mills current `B.ymCurrent X Y` remains inside `(B.dyadicNet k).region I`. -/
theorem ymCurrent_mem_dyadicNet (k : ℕ) {I : Finset ℕ} {X Y : B.Alg}
    (hX : X ∈ (B.dyadicNet k).region I) (hY : Y ∈ (B.dyadicNet k).region I) :
    B.ymCurrent X Y ∈ (B.dyadicNet k).region I := by
  unfold ymCurrent
  have hF := B.fieldStrength_mem_dyadicNet k hX hY
  rw [adOp_apply]
  exact SMulMemClass.smul_mem (-Complex.I) (sub_mem (mul_mem hX hF) (mul_mem hF hX))

/-- Spacelike-separated local gauge fields have identically zero mutual field strength. -/
theorem fieldStrength_eq_zero_of_disjoint_dyadicNet (k : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J)
    {X Y : B.Alg} (hX : X ∈ (B.dyadicNet k).region I) (hY : Y ∈ (B.dyadicNet k).region J) :
    B.fieldStrength X Y = 0 := by
  rw [B.fieldStrength_eq_zero_iff]
  exact (B.dyadicNet_isEinsteinLocal k hdisj hX Y hY).symm

/-- Spacelike-separated local gauge fields have identically zero mutual Yang–Mills action. -/
theorem ymAction_eq_zero_of_disjoint_dyadicNet (k : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J)
    {X Y : B.Alg} (hX : X ∈ (B.dyadicNet k).region I) (hY : Y ∈ (B.dyadicNet k).region J) :
    B.ymAction X Y = 0 :=
  B.ymAction_eq_zero_of_commute (B.dyadicNet_isEinsteinLocal k hdisj hX Y hY).symm

/-- Spacelike-separated local gauge fields exert zero Yang–Mills current on one another. -/
theorem ymCurrent_eq_zero_of_disjoint_dyadicNet (k : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J)
    {X Y : B.Alg} (hX : X ∈ (B.dyadicNet k).region I) (hY : Y ∈ (B.dyadicNet k).region J) :
    B.ymCurrent X Y = 0 := by
  rw [ymCurrent, B.fieldStrength_eq_zero_of_disjoint_dyadicNet k hdisj hX hY, map_zero, smul_zero]

/-- Every normalized self-adjoint state `ρ` supported on a nonempty scale-`k` dyadic region `I`
satisfies `1 ≤ (B.vacuum (B.dyadicRegionProj k I)).re * B.purity ρ`. -/
theorem holographic_bound_dyadicRegion (k : ℕ) {I : Finset ℕ}
    (hne : (I ∩ Finset.range (2 ^ k)).Nonempty) {ρ : B.Alg} (hρ_sa : IsSelfAdjoint ρ)
    (hρ_vac : B.vacuum ρ = 1) (hsupp : B.dyadicRegionProj k I * ρ = ρ) :
    1 ≤ (B.vacuum (B.dyadicRegionProj k I)).re * B.purity ρ :=
  B.one_le_vacuum_mul_purity_of_supported (B.isProjection_dyadicRegionProj k I)
    (B.vacuum_dyadicRegionProj_re_pos k hne) hρ_sa hρ_vac hsupp

/-- Non-abelian Yang–Mills field strength directly lower-bounds Robertson–Heisenberg quantum
uncertainty in every positive core density state `ρ ∈ B.dyadicCore`. -/
theorem uncertainty_lower_bound_by_fieldStrength {ρ X Y : B.Alg} (hρ_core : ρ ∈ B.dyadicCore)
    (hρ : 0 ≤ ρ) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    ‖B.expectation ρ (B.fieldStrength X Y)‖ ^ 2 ≤
      4 * stateVariance (B.densityPosMap ρ hρ_core hρ) X *
        stateVariance (B.densityPosMap ρ hρ_core hρ) Y := by
  have hnorm : ‖B.expectation ρ (B.fieldStrength X Y)‖ = ‖B.expectation ρ (X * Y - Y * X)‖ := by
    change ‖B.vacuum (ρ * (Complex.I • (X * Y - Y * X)))‖ = ‖B.vacuum (ρ * (X * Y - Y * X))‖
    rw [mul_smul_comm, map_smul, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
  rw [hnorm]
  exact B.density_robertson_heisenberg_uncertainty hρ_core hρ hX hY

/-- Any non-commuting pair `(X, Y)` lower-bounds the Connes spectral distance `B.spectralDist X`
inversely by its non-abelian field-strength norm `‖B.fieldStrength X Y‖`. -/
theorem spectralDist_lower_bound_by_fieldStrength (X Y ρ₁ ρ₂ : B.Alg)
    (hF : B.fieldStrength X Y ≠ 0) :
    ENNReal.ofReal (‖B.vacuum ((ρ₁ - ρ₂) * Y)‖ / ‖B.fieldStrength X Y‖) ≤
      B.spectralDist X ρ₁ ρ₂ := by
  have hnorm : ‖B.fieldStrength X Y‖ = B.lipNorm X Y := by
    simp only [fieldStrength, lipNorm, norm_smul, Complex.norm_I, one_mul]
  have hlip : B.lipNorm X Y ≠ 0 := by
    rw [← hnorm]
    exact norm_ne_zero_iff.mpr hF
  rw [hnorm]
  exact B.ofReal_div_lipNorm_le_spectralDist X ρ₁ ρ₂ Y hlip

/-- Skew-adjointness of `adOp X` under `B.vacuum` whenever `X ∈ B.dyadicCore`. -/
theorem vacuum_adOp_skew {X : B.Alg} (hX_core : X ∈ B.dyadicCore) (Y Z : B.Alg) :
    B.vacuum (Z * adOp X Y) + B.vacuum (adOp X Z * Y) = 0 := by
  simp only [adOp_apply, mul_sub, sub_mul, map_sub]
  have h1 : B.vacuum (Z * (X * Y)) = B.vacuum ((Z * X) * Y) := by rw [mul_assoc]
  have h2 : B.vacuum (Z * (Y * X)) = B.vacuum ((X * Z) * Y) := by
    rw [← mul_assoc, ← B.vacuum_mul_comm_of_mem_dyadicCore hX_core (Z * Y), ← mul_assoc]
  rw [h1, h2]
  abel

/-- For `X, Y ∈ B.dyadicCore`, `B.ymCurrent X Y` is vacuum-orthogonal to `B.fieldStrength X Y`. -/
theorem vacuum_fieldStrength_mul_ymCurrent {X Y : B.Alg} (hX_core : X ∈ B.dyadicCore)
    (hY_core : Y ∈ B.dyadicCore) :
    B.vacuum (B.fieldStrength X Y * B.ymCurrent X Y) = 0 := by
  let F : B.Alg := B.fieldStrength X Y
  have hF_core : F ∈ B.dyadicCore :=
    SMulMemClass.smul_mem Complex.I (sub_mem (mul_mem hX_core hY_core) (mul_mem hY_core hX_core))
  change B.vacuum (F * ((-Complex.I) • (X * F - F * X))) = 0
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_sub, map_sub, ← mul_assoc,
    ← B.vacuum_mul_comm_of_mem_dyadicCore hF_core (F * X), ← mul_assoc, sub_self, mul_zero]

/-- For any solution of `B.ymCurrent X Y + (g : ℂ) • ρ = 0` with `X, Y ∈ B.dyadicCore` and `g ≠ 0`,
the matter expectation of `B.fieldStrength X Y` vanishes (on-shell Ward identity). -/
theorem expectation_fieldStrength_eq_zero_of_sourced_ym {g : ℝ} (hg : g ≠ 0) {ρ X Y : B.Alg}
    (hX_core : X ∈ B.dyadicCore) (hY_core : Y ∈ B.dyadicCore)
    (hsol : B.ymCurrent X Y + (g : ℂ) • ρ = 0) :
    B.expectation ρ (B.fieldStrength X Y) = 0 := by
  have hF_core : B.fieldStrength X Y ∈ B.dyadicCore :=
    SMulMemClass.smul_mem Complex.I (sub_mem (mul_mem hX_core hY_core) (mul_mem hY_core hX_core))
  have hρ : (g : ℂ) • ρ = -B.ymCurrent X Y := eq_neg_of_add_eq_zero_right hsol
  have hmul : (g : ℂ) * B.vacuum (ρ * B.fieldStrength X Y) = 0 := by
    calc
      (g : ℂ) * B.vacuum (ρ * B.fieldStrength X Y)
        = B.vacuum (((g : ℂ) • ρ) * B.fieldStrength X Y) := by
          rw [smul_mul_assoc, map_smul, smul_eq_mul]
      _ = -B.vacuum (B.fieldStrength X Y * B.ymCurrent X Y) := by
          rw [hρ, neg_mul, map_neg,
            ← B.vacuum_mul_comm_of_mem_dyadicCore hF_core (B.ymCurrent X Y)]
      _ = 0 := by rw [B.vacuum_fieldStrength_mul_ymCurrent hX_core hY_core, neg_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hg)

/-- Yang–Mills action expressed as the difference between product purity and quartic vacuum overlap
for self-adjoint core operators `X, Y ∈ B.dyadicCore`. -/
theorem ymAction_eq_purity_sub_quartic {X Y : B.Alg} (hX_core : X ∈ B.dyadicCore)
    (hY_core : Y ∈ B.dyadicCore) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    B.ymAction X Y = B.purity (X * Y) - (B.vacuum (X * Y * X * Y)).re := by
  have hF : B.purity (B.fieldStrength X Y) =
      2 * (B.purity (X * Y) - (B.vacuum (X * Y * X * Y)).re) := by
    have hsq : star (B.fieldStrength X Y) * B.fieldStrength X Y =
        -(X * Y - Y * X) * (X * Y - Y * X) := by
      rw [(B.isSelfAdjoint_fieldStrength hX hY).star_eq, fieldStrength, adOp_apply, smul_mul_assoc,
        mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, neg_mul]
    have hexp : -(X * Y - Y * X) * (X * Y - Y * X) =
        X * (Y * Y) * X + Y * (X * X) * Y - X * Y * X * Y - Y * X * Y * X := by
      noncomm_ring
    have hvac1 : B.vacuum (X * (Y * Y) * X) = B.vacuum (star (X * Y) * (X * Y)) := by
      rw [star_mul, hX.star_eq, hY.star_eq, ← mul_assoc X Y Y, mul_assoc (X * Y) Y X,
        B.vacuum_mul_comm_of_mem_dyadicCore (mul_mem hX_core hY_core) (Y * X)]
    have hvac2 : B.vacuum (Y * (X * X) * Y) = B.vacuum (star (X * Y) * (X * Y)) := by
      rw [star_mul, hX.star_eq, hY.star_eq, ← mul_assoc Y X X, mul_assoc (Y * X) X Y]
    have hvac3 : B.vacuum (Y * X * Y * X) = B.vacuum (X * Y * X * Y) := by
      rw [← B.vacuum_mul_comm_of_mem_dyadicCore hX_core (Y * X * Y), ← mul_assoc, ← mul_assoc]
    have hvac_eq : B.vacuum (star (B.fieldStrength X Y) * B.fieldStrength X Y) =
        2 * B.vacuum (star (X * Y) * (X * Y)) - 2 * B.vacuum (X * Y * X * Y) := by
      rw [hsq, hexp, map_sub, map_sub, map_add, hvac1, hvac2, hvac3]
      ring
    change (B.vacuum (star (B.fieldStrength X Y) * B.fieldStrength X Y)).re = _
    rw [hvac_eq, Complex.sub_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    change 2 * B.purity (X * Y) - 2 * (B.vacuum (X * Y * X * Y)).re = _
    ring
  rw [ymAction, hF]
  ring

/-- Chamseddine–Connes quartic spectral action `c₂ * B.purity D + c₄ * B.purity (D ^ 2)` on an Dirac
operator `D : B.Alg`. -/
noncomputable def spectralAction (c₂ c₄ : ℝ) (D : B.Alg) : ℝ :=
  c₂ * B.purity D + c₄ * B.purity (D ^ 2)

/-- Core unitary gauge invariance of `B.spectralAction`. -/
theorem spectralAction_unitary_conj {U : B.Alg} (hU_core : U ∈ B.dyadicCore) (hU : star U * U = 1)
    (c₂ c₄ : ℝ) (D : B.Alg) :
    B.spectralAction c₂ c₄ (U * D * star U) = B.spectralAction c₂ c₄ D := by
  have hsq : (U * D * star U) ^ 2 = U * (D ^ 2) * star U := by
    rw [sq, sq]
    simp only [mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul]
  simp only [spectralAction, B.purity_unitary_conj hU_core hU, hsq]

/-- Core inhomogeneous gauge invariance of `B.spectralAction` under `B.gaugeTransform`. -/
theorem spectralAction_gaugeTransform {U : B.Alg} (hU_core : U ∈ B.dyadicCore)
    (hU : star U * U = 1) (c₂ c₄ : ℝ) (D A : B.Alg) :
    B.spectralAction c₂ c₄ (D + B.gaugeTransform D U A) = B.spectralAction c₂ c₄ (D + A) := by
  rw [B.add_gaugeTransform, B.spectralAction_unitary_conj hU_core hU]

/-- Dynamical conservation of `B.spectralAction` along any core Heisenberg evolution. -/
theorem spectralAction_heisenbergEvol {H : B.Alg} (hH_core : H ∈ B.dyadicCore)
    (hH : IsSelfAdjoint H) (c₂ c₄ : ℝ) (t : ℝ) (D : B.Alg) :
    B.spectralAction c₂ c₄ (B.heisenbergEvol H hH t D) = B.spectralAction c₂ c₄ D := by
  have hU_core : B.unitaryEvol H t ∈ B.dyadicCore := B.unitaryEvol_mem_dyadicCore hH_core t
  have hU : star (B.unitaryEvol H t) * B.unitaryEvol H t = 1 := B.star_unitaryEvol_mul_self hH t
  have hD : B.heisenbergEvol H hH t D = B.unitaryEvol H t * D * star (B.unitaryEvol H t) := by
    rw [B.heisenbergEvol_apply, B.star_unitaryEvol hH]
  rw [hD, B.spectralAction_unitary_conj hU_core hU]

/-- First variation of the quartic term `B.purity ((D + t • δD) ^ 2)` at `t = 0` for
`D ∈ B.dyadicCore`. -/
theorem hasDerivAt_purity_sq_perturb {D δD : B.Alg} (hD_core : D ∈ B.dyadicCore)
    (hD : IsSelfAdjoint D) (hδ : IsSelfAdjoint δD) :
    HasDerivAt (fun t : ℝ ↦ B.purity ((D + (t : ℂ) • δD) ^ 2))
      (4 * (B.vacuum (D ^ 3 * δD)).re) 0 := by
  let K : B.Alg := D * δD + δD * D
  have hK_sa : IsSelfAdjoint K := by
    change star (D * δD + δD * D) = D * δD + δD * D
    rw [star_add, star_mul, star_mul, hD.star_eq, hδ.star_eq, add_comm]
  have hD2_sa : IsSelfAdjoint (D ^ 2) := hD.pow 2
  have hδ2_sa : IsSelfAdjoint (δD ^ 2) := hδ.pow 2
  have hsq_exp : ∀ t : ℝ,
      (D + (t : ℂ) • δD) ^ 2 =
        D ^ 2 + (t : ℂ) • K + ((t ^ 2 : ℝ) : ℂ) • (δD ^ 2) := by
    intro t
    simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, K, smul_add,
      ← Complex.ofReal_mul]
    abel
  have hpoly : ∀ t : ℝ,
      B.purity ((D + (t : ℂ) • δD) ^ 2) =
        B.purity (D ^ 2 + (t : ℂ) • K) +
          (2 * (B.vacuum ((D ^ 2 + (t : ℂ) • K) * δD ^ 2)).re) * t ^ 2 +
          B.purity (δD ^ 2) * (t ^ 2) ^ 2 := by
    intro t
    have hsa_lin : IsSelfAdjoint (D ^ 2 + (t : ℂ) • K) := by
      change star (D ^ 2 + (t : ℂ) • K) = D ^ 2 + (t : ℂ) • K
      rw [star_add, star_smul, hD2_sa.star_eq, hK_sa.star_eq, Complex.star_def, Complex.conj_ofReal]
    rw [hsq_exp t, B.purity_perturb_eq hsa_lin hδ2_sa (t ^ 2)]
  have hfun : (fun t : ℝ ↦ B.purity ((D + (t : ℂ) • δD) ^ 2)) =
      fun t : ℝ ↦
        B.purity (D ^ 2 + (t : ℂ) • K) +
          ((2 * (B.vacuum (D ^ 2 * δD ^ 2)).re) * t ^ 2 +
            (2 * (B.vacuum (K * δD ^ 2)).re) * t ^ 3 +
            B.purity (δD ^ 2) * t ^ 4) := by
    funext t
    rw [hpoly t, add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hfun]
  have hd_lin := B.hasDerivAt_purity_perturb hD2_sa hK_sa
  have hvac_K : B.vacuum (D ^ 2 * K) = 2 * B.vacuum (D ^ 3 * δD) := by
    have hD3 : D ^ 2 * (D * δD) = D ^ 3 * δD := by rw [← mul_assoc, ← pow_succ]
    have hD2δD : B.vacuum (D ^ 2 * (δD * D)) = B.vacuum (D ^ 3 * δD) := by
      rw [← mul_assoc, ← B.vacuum_mul_comm_of_mem_dyadicCore hD_core (D ^ 2 * δD), ← mul_assoc,
        ← pow_succ']
    dsimp only [K]
    rw [mul_add, map_add, hD3, hD2δD, two_mul]
  have hd_lin' : HasDerivAt (fun t : ℝ ↦ B.purity (D ^ 2 + (t : ℂ) • K))
      (4 * (B.vacuum (D ^ 3 * δD)).re) 0 := by
    rw [hvac_K, Complex.mul_re] at hd_lin
    refine hd_lin.congr_deriv ?_
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    ring
  have hd_t2 : HasDerivAt (fun t : ℝ ↦ (2 * (B.vacuum (D ^ 2 * δD ^ 2)).re) * t ^ 2)
      ((2 * (B.vacuum (D ^ 2 * δD ^ 2)).re) * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_mul _
  have hd_t3 : HasDerivAt (fun t : ℝ ↦ (2 * (B.vacuum (K * δD ^ 2)).re) * t ^ 3)
      ((2 * (B.vacuum (K * δD ^ 2)).re) * (3 * (0 : ℝ) ^ (3 - 1))) 0 :=
    (hasDerivAt_pow 3 (0 : ℝ)).const_mul _
  have hd_t4 : HasDerivAt (fun t : ℝ ↦ B.purity (δD ^ 2) * t ^ 4)
      (B.purity (δD ^ 2) * (4 * (0 : ℝ) ^ (4 - 1))) 0 :=
    (hasDerivAt_pow 4 (0 : ℝ)).const_mul _
  have hd_tail := (hd_t2.add hd_t3).add hd_t4
  convert hd_lin'.add hd_tail using 1
  simp

/-- First variation of `B.spectralAction c₂ c₄ (D + t • δD)` at `t = 0` for `D ∈ B.dyadicCore`. -/
theorem hasDerivAt_spectralAction (c₂ c₄ : ℝ) {D δD : B.Alg} (hD_core : D ∈ B.dyadicCore)
    (hD : IsSelfAdjoint D) (hδ : IsSelfAdjoint δD) :
    HasDerivAt (fun t : ℝ ↦ B.spectralAction c₂ c₄ (D + (t : ℂ) • δD))
      (B.vacuum (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) * δD)).re 0 := by
  have hd1 := (B.hasDerivAt_purity_perturb hD hδ).const_mul c₂
  have hd2 := (B.hasDerivAt_purity_sq_perturb hD_core hD hδ).const_mul c₄
  have hsum : HasDerivAt (fun t : ℝ ↦ B.spectralAction c₂ c₄ (D + (t : ℂ) • δD))
      (c₂ * (2 * (B.vacuum (D * δD)).re) + c₄ * (4 * (B.vacuum (D ^ 3 * δD)).re)) 0 :=
    hd1.add hd2
  have hderiv : c₂ * (2 * (B.vacuum (D * δD)).re) + c₄ * (4 * (B.vacuum (D ^ 3 * δD)).re) =
      (B.vacuum (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) * δD)).re := by
    have h2c : (2 * c₂ : ℂ) = ((2 * c₂ : ℝ) : ℂ) := by push_cast; rfl
    have h4c : (4 * c₄ : ℂ) = ((4 * c₄ : ℝ) : ℂ) := by push_cast; rfl
    rw [h2c, h4c, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  exact hsum.congr_deriv hderiv

/-- For `D ∈ B.dyadicCore`, `D` is stationary for `B.spectralAction c₂ c₄` under all self-adjoint
variations `δD` if and only if `B.purity ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) = 0`. -/
theorem purity_spectralAction_grad_eq_zero_iff_stationary (c₂ c₄ : ℝ) {D : B.Alg}
    (hD_core : D ∈ B.dyadicCore) (hD : IsSelfAdjoint D) :
    B.purity ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) = 0 ↔
      ∀ δD : B.Alg, IsSelfAdjoint δD →
        HasDerivAt (fun t : ℝ ↦ B.spectralAction c₂ c₄ (D + (t : ℂ) • δD)) 0 0 := by
  let R : B.Alg := (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3
  have hD3 : IsSelfAdjoint (D ^ 3) := hD.pow 3
  have hR_sa : IsSelfAdjoint R := by
    change star ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) =
      (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3
    rw [star_add, star_smul, star_smul, hD.star_eq, hD3.star_eq, Complex.star_def]
    have h1 : (starRingEnd ℂ) (2 * c₂ : ℂ) = (2 * c₂ : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.conj_ofReal]
    have h2 : (starRingEnd ℂ) (4 * c₄ : ℂ) = (4 * c₄ : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.conj_ofReal]
    rw [h1, h2]
  constructor
  · intro hpur0 δD hδ
    have hd := B.hasDerivAt_spectralAction c₂ c₄ hD_core hD hδ
    have hvac0 : B.vacuum (R * δD) = 0 := B.vacuum_mul_eq_zero_of_purity_zero hR_sa hpur0 δD
    change HasDerivAt (fun t : ℝ ↦ B.spectralAction c₂ c₄ (D + (t : ℂ) • δD))
      (B.vacuum (R * δD)).re 0 at hd
    rwa [hvac0, Complex.zero_re] at hd
  · intro hstat
    have hd1 := B.hasDerivAt_spectralAction c₂ c₄ hD_core hD hR_sa
    have hd2 := hstat R hR_sa
    have hre0 : (B.vacuum (R * R)).re = 0 := hd1.unique hd2
    unfold purity
    rwa [hR_sa.star_eq]

/-- Coupled Chamseddine–Connes spectral and matter action
`B.spectralAction c₂ c₄ D + g * (B.expectation ρ D).re`. -/
noncomputable def spectralMatterAction (c₂ c₄ g : ℝ) (ρ D : B.Alg) : ℝ :=
  B.spectralAction c₂ c₄ D + g * (B.expectation ρ D).re

/-- For `D ∈ B.dyadicCore`, `D` is stationary for the coupled spectral-matter action
`B.spectralMatterAction c₂ c₄ g ρ` under all self-adjoint variations `δD` if and only if
`B.purity ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) = 0`. -/
theorem purity_spectralMatter_grad_eq_zero_iff_stationary (c₂ c₄ g : ℝ) {ρ D : B.Alg}
    (hD_core : D ∈ B.dyadicCore) (hρ : IsSelfAdjoint ρ) (hD : IsSelfAdjoint D) :
    B.purity ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) = 0 ↔
      ∀ δD : B.Alg, IsSelfAdjoint δD →
        HasDerivAt (fun t : ℝ ↦ B.spectralMatterAction c₂ c₄ g ρ (D + (t : ℂ) • δD)) 0 0 := by
  have hvar : ∀ δD : B.Alg, IsSelfAdjoint δD →
      HasDerivAt (fun t : ℝ ↦ B.spectralMatterAction c₂ c₄ g ρ (D + (t : ℂ) • δD))
        (B.vacuum (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) * δD)).re 0 := by
    intro δD hδ
    have hlin : ∀ t : ℝ,
        (B.expectation ρ (D + (t : ℂ) • δD)).re =
          (B.expectation ρ D).re + t * (B.vacuum (ρ * δD)).re := by
      intro t
      change (B.vacuum (ρ * (D + (t : ℂ) • δD))).re = _
      rw [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    have hfun : (fun t : ℝ ↦ B.spectralMatterAction c₂ c₄ g ρ (D + (t : ℂ) • δD)) =
        fun t : ℝ ↦ B.spectralAction c₂ c₄ (D + (t : ℂ) • δD) +
          (g * (B.expectation ρ D).re + (g * (B.vacuum (ρ * δD)).re) * t) := by
      funext t
      simp only [spectralMatterAction, hlin]
      ring
    rw [hfun]
    have hd1 := B.hasDerivAt_spectralAction c₂ c₄ hD_core hD hδ
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ g * (B.expectation ρ D).re + (g * (B.vacuum (ρ * δD)).re) * t)
        (0 + (g * (B.vacuum (ρ * δD)).re) * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (g * (B.expectation ρ D).re)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (g * (B.vacuum (ρ * δD)).re))
    have hderiv_eq :
        (B.vacuum (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) * δD)).re +
          (0 + g * (B.vacuum (ρ * δD)).re * 1) =
        (B.vacuum (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) * δD)).re := by
      conv_rhs =>
        rw [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, Complex.add_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    convert hd1.add hd2 using 1
    exact hderiv_eq.symm
  let R : B.Alg := (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ
  have hD3 : IsSelfAdjoint (D ^ 3) := hD.pow 3
  have hR_sa : IsSelfAdjoint R := by
    change star ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) =
      (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ
    rw [star_add, star_add, star_smul, star_smul, star_smul, hD.star_eq, hD3.star_eq, hρ.star_eq,
      Complex.star_def]
    have h1 : (starRingEnd ℂ) (2 * c₂ : ℂ) = (2 * c₂ : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.conj_ofReal]
    have h2 : (starRingEnd ℂ) (4 * c₄ : ℂ) = (4 * c₄ : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.conj_ofReal]
    rw [h1, h2, Complex.conj_ofReal]
  constructor
  · intro hpur0 δD hδ
    have hd := hvar δD hδ
    have hvac0 : B.vacuum (R * δD) = 0 := B.vacuum_mul_eq_zero_of_purity_zero hR_sa hpur0 δD
    change HasDerivAt (fun t : ℝ ↦ B.spectralMatterAction c₂ c₄ g ρ (D + (t : ℂ) • δD))
      (B.vacuum (R * δD)).re 0 at hd
    rwa [hvac0, Complex.zero_re] at hd
  · intro hstat
    have hd1 := hvar R hR_sa
    have hd2 := hstat R hR_sa
    have hre0 : (B.vacuum (R * R)).re = 0 := hd1.unique hd2
    unfold purity
    rwa [hR_sa.star_eq]

/-- In the unbroken phase (`0 < c₂`, `0 ≤ c₄`), every self-adjoint solution of
`(2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 = 0` has `B.purity D = 0`. -/
theorem purity_eq_zero_of_spectralAction_stationary_pos {c₂ c₄ : ℝ} (hc₂ : 0 < c₂) (hc₄ : 0 ≤ c₄)
    {D : B.Alg} (hD : IsSelfAdjoint D)
    (hstat : (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 = 0) : B.purity D = 0 := by
  have hmul : ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) * D = 0 := by rw [hstat, zero_mul]
  have hvac : (B.vacuum (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) * D)).re = 0 := by
    rw [hmul, map_zero, Complex.zero_re]
  have hD2_sq : star (D ^ 2) * (D ^ 2) = D ^ 3 * D := by
    rw [(hD.pow 2).star_eq, ← pow_add, ← pow_succ]
  have hD_sq : star D * D = D * D := by rw [hD.star_eq]
  have h2c : (2 * c₂ : ℂ) = ((2 * c₂ : ℝ) : ℂ) := by push_cast; rfl
  have h4c : (4 * c₄ : ℂ) = ((4 * c₄ : ℝ) : ℂ) := by push_cast; rfl
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, ← hD_sq, ← hD2_sq, h2c, h4c, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im] at hvac
  have hlin : 2 * c₂ * B.purity D + 4 * c₄ * B.purity (D ^ 2) = 0 := by
    change 2 * c₂ * (B.vacuum (star D * D)).re - 0 * _ +
      (4 * c₄ * (B.vacuum (star (D ^ 2) * (D ^ 2))).re - 0 * _) = 0 at hvac
    simpa [purity] using hvac
  have hp1 : 0 ≤ B.purity D := B.purity_nonneg D
  have hp2 : 0 ≤ B.purity (D ^ 2) := B.purity_nonneg (D ^ 2)
  nlinarith

/-- Mexican-hat identity completing the square for `B.spectralAction (-2 * c₄ * v ^ 2) c₄`. -/
theorem spectralAction_mexicanHat_eq (c₄ v : ℝ) {D : B.Alg} (hD : IsSelfAdjoint D) :
    B.spectralAction (-2 * c₄ * v ^ 2) c₄ D =
      c₄ * B.purity (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) - c₄ * v ^ 4 := by
  have hD2 : IsSelfAdjoint (D ^ 2) := hD.pow 2
  have hsub_sa : IsSelfAdjoint (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) := by
    change star (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) =
      D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)
    rw [star_sub, star_smul, hD2.star_eq, star_one, Complex.star_def, Complex.conj_ofReal]
  have hpur : B.purity (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) =
      B.purity (D ^ 2) - 2 * v ^ 2 * B.purity D + v ^ 4 := by
    have hsq : star (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) *
        (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) =
        star (D ^ 2) * (D ^ 2) - ((v ^ 2 : ℝ) : ℂ) • (star D * D) -
          ((v ^ 2 : ℝ) : ℂ) • (star D * D) + ((v ^ 4 : ℝ) : ℂ) • (1 : B.Alg) := by
      rw [hsub_sa.star_eq, hD2.star_eq, hD.star_eq]
      have h1 : (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) *
          (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) =
          D ^ 2 * D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • D ^ 2 +
            (((v ^ 2 : ℝ) : ℂ) * ((v ^ 2 : ℝ) : ℂ)) • (1 : B.Alg) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub,
          smul_smul]
        abel
      rw [h1, ← Complex.ofReal_mul, show v ^ 2 * v ^ 2 = v ^ 4 from by ring, sq]
    change (B.vacuum (star (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) *
      (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)))).re = _
    rw [hsq, map_add, map_sub, map_sub]
    simp only [map_smul, smul_eq_mul, B.vacuum_one, mul_one]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    change B.purity (D ^ 2) - v ^ 2 * B.purity D - v ^ 2 * B.purity D + v ^ 4 = _
    ring
  rw [spectralAction, hpur]
  ring

/-- Global lower bound `-c₄ * v ^ 4` for the Mexican-hat spectral action when `0 ≤ c₄`. -/
theorem spectralAction_mexicanHat_ge {c₄ : ℝ} (hc₄ : 0 ≤ c₄) (v : ℝ)
    {D : B.Alg} (hD : IsSelfAdjoint D) :
    -c₄ * v ^ 4 ≤ B.spectralAction (-2 * c₄ * v ^ 2) c₄ D := by
  rw [B.spectralAction_mexicanHat_eq c₄ v hD]
  have hp : 0 ≤ B.purity (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) := B.purity_nonneg _
  nlinarith

/-- Global vacua of the Mexican-hat spectral action (`0 < c₄`) are characterized by vanishing purity
of `D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • 1`. -/
theorem spectralAction_mexicanHat_eq_min_iff_purity_zero {c₄ : ℝ} (hc₄ : 0 < c₄) (v : ℝ)
    {D : B.Alg} (hD : IsSelfAdjoint D) :
    B.spectralAction (-2 * c₄ * v ^ 2) c₄ D = -c₄ * v ^ 4 ↔
      B.purity (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) = 0 := by
  rw [B.spectralAction_mexicanHat_eq c₄ v hD]
  constructor
  · intro heq; nlinarith
  · intro hp0; rw [hp0]; ring

/-- Every self-adjoint involution `D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` achieves the global minimum
`-c₄ * v ^ 4` of the Mexican-hat spectral action. -/
theorem spectralAction_mexicanHat_eq_min_of_sq (c₄ v : ℝ) {D : B.Alg} (hD : IsSelfAdjoint D)
    (hsq : D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) :
    B.spectralAction (-2 * c₄ * v ^ 2) c₄ D = -c₄ * v ^ 4 := by
  rw [B.spectralAction_mexicanHat_eq c₄ v hD, hsq, sub_self, purity, mul_zero, map_zero,
    Complex.zero_re, mul_zero, zero_sub]
  ring

/-- `B.pauliX` attains the global minimum `-c₄` of the Mexican-hat spectral action at `v = 1`. -/
theorem pauliX_is_higgs_vacuum (c₄ : ℝ) :
    B.spectralAction (-2 * c₄) c₄ B.pauliX = -c₄ := by
  have h := B.spectralAction_mexicanHat_eq_min_of_sq c₄ 1 B.isSelfAdjoint_pauliX (by
    rw [B.pauliX_sq]; simp)
  simpa using h

/-- `B.pauliY` attains the global minimum `-c₄` of the Mexican-hat spectral action at `v = 1`. -/
theorem pauliY_is_higgs_vacuum (c₄ : ℝ) :
    B.spectralAction (-2 * c₄) c₄ B.pauliY = -c₄ := by
  have h := B.spectralAction_mexicanHat_eq_min_of_sq c₄ 1 B.isSelfAdjoint_pauliY (by
    rw [B.pauliY_sq]; simp)
  simpa using h

/-- `B.pauliZ` attains the global minimum `-c₄` of the Mexican-hat spectral action at `v = 1`. -/
theorem pauliZ_is_higgs_vacuum (c₄ : ℝ) :
    B.spectralAction (-2 * c₄) c₄ B.pauliZ = -c₄ := by
  have h := B.spectralAction_mexicanHat_eq_min_of_sq c₄ 1 B.isSelfAdjoint_pauliZ (by
    rw [B.pauliZ_sq]; simp)
  simpa using h

/-- Fluctuation expansion of the Mexican-hat spectral action around any vacuum
`D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1`. -/
theorem spectralAction_vacuum_fluctuation_eq (c₄ v : ℝ) {D δD : B.Alg}
    (hD : IsSelfAdjoint D) (hδ : IsSelfAdjoint δD)
    (hvac : D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) (t : ℝ) :
    B.spectralAction (-2 * c₄ * v ^ 2) c₄ (D + (t : ℂ) • δD) =
      -c₄ * v ^ 4 +
        c₄ * B.purity ((t : ℂ) • (D * δD + δD * D) + ((t ^ 2 : ℝ) : ℂ) • (δD ^ 2)) := by
  have hsa : IsSelfAdjoint (D + (t : ℂ) • δD) := by
    change star (D + (t : ℂ) • δD) = D + (t : ℂ) • δD
    rw [star_add, star_smul, hD.star_eq, hδ.star_eq, Complex.star_def, Complex.conj_ofReal]
  rw [B.spectralAction_mexicanHat_eq c₄ v hsa]
  have hsq : (D + (t : ℂ) • δD) ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg) =
      (t : ℂ) • (D * δD + δD * D) + ((t ^ 2 : ℝ) : ℂ) • (δD ^ 2) := by
    have hexp : (D + (t : ℂ) • δD) ^ 2 =
        D ^ 2 + (t : ℂ) • (D * δD + δD * D) + ((t ^ 2 : ℝ) : ℂ) • (δD ^ 2) := by
      simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
        ← Complex.ofReal_mul]
      abel
    rw [hexp, hvac]
    abel
  rw [hsq]
  ring

/-- Every infinitesimal unitary gauge mode `Complex.I • adOp H D` anticommutes with any vacuum Dirac
operator `D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` (massless Goldstone direction). -/
theorem goldstone_gauge_mode_anticommute (v : ℝ) {D : B.Alg}
    (hvac : D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) (H : B.Alg) :
    D * (Complex.I • adOp H D) + (Complex.I • adOp H D) * D = 0 := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, adOp_apply]
  have h0 : D * (H * D - D * H) + (H * D - D * H) * D = H * D ^ 2 - D ^ 2 * H := by
    rw [sq]
    noncomm_ring
  rw [h0, hvac, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self, smul_zero]

/-- Any anticommuting fluctuation (`D * δD + δD * D = 0`, including every infinitesimal gauge mode)
has identically zero quadratic mass term around a Higgs vacuum. -/
theorem goldstone_mode_quartic_only (c₄ v : ℝ) {D δD : B.Alg}
    (hD : IsSelfAdjoint D) (hδ : IsSelfAdjoint δD)
    (hvac : D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg))
    (hanti : D * δD + δD * D = 0) (t : ℝ) :
    B.spectralAction (-2 * c₄ * v ^ 2) c₄ (D + (t : ℂ) • δD) =
      -c₄ * v ^ 4 + c₄ * B.purity (δD ^ 2) * t ^ 4 := by
  rw [B.spectralAction_vacuum_fluctuation_eq c₄ v hD hδ hvac t, hanti, smul_zero, zero_add]
  have hp : B.purity (((t ^ 2 : ℝ) : ℂ) • (δD ^ 2)) = B.purity (δD ^ 2) * t ^ 4 := by
    change (B.vacuum (star (((t ^ 2 : ℝ) : ℂ) • (δD ^ 2)) *
      (((t ^ 2 : ℝ) : ℂ) • (δD ^ 2)))).re = _
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, map_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (t ^ 2 * t ^ 2) * B.purity (δD ^ 2) = _
    ring
  rw [hp]
  ring

/-- Any commuting radial fluctuation (`Commute D δD`) around a Higgs vacuum
`D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` acquires quadratic Higgs mass `4 * v ^ 2 * B.purity δD`. -/
theorem higgs_commuting_mode_mass (v : ℝ) {D δD : B.Alg}
    (hD : IsSelfAdjoint D) (hvac : D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg))
    (hcomm : Commute D δD) :
    B.purity (D * δD + δD * D) = 4 * v ^ 2 * B.purity δD := by
  have hsum : D * δD + δD * D = (2 : ℂ) • (D * δD) := by
    rw [← hcomm.eq, two_smul]
  rw [hsum]
  change (B.vacuum (star ((2 : ℂ) • (D * δD)) * ((2 : ℂ) • (D * δD)))).re = _
  have h2 : star (2 : ℂ) = (2 : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
  have hsq : star ((2 : ℂ) • (D * δD)) * ((2 : ℂ) • (D * δD)) =
      ((4 * v ^ 2 : ℝ) : ℂ) • (star δD * δD) := by
    rw [star_smul, h2, smul_mul_assoc, mul_smul_comm, smul_smul, star_mul, hD.star_eq,
      mul_assoc, ← mul_assoc D D, ← sq D, hvac, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]
    congr 1
    push_cast
    ring
  rw [hsq, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rfl

/-- Any matter source `ρ` coupled to a `signAut`-odd Dirac operator `D` in the spectral-matter
equation (`g ≠ 0`) is forced to be `signAut`-odd and zero-mean in `B.vacuum`. -/
theorem signAut_odd_source_of_spectralMatter {c₂ c₄ g : ℝ} (hg : g ≠ 0) {ρ D : B.Alg}
    (hodd : B.signAut D = -D)
    (hsol : (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ = 0) :
    B.signAut ρ = -ρ ∧ B.vacuum ρ = 0 := by
  have hodd3 : B.signAut (D ^ 3) = -D ^ 3 := by
    rw [map_pow, hodd]
    noncomm_ring
  have hmap := congrArg B.signAut hsol
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, hodd, hodd3] at hmap
  have hadd : (g : ℂ) • (B.signAut ρ + ρ) = 0 := by
    calc
      (g : ℂ) • (B.signAut ρ + ρ)
        = ((2 * c₂ : ℂ) • (-D) + (4 * c₄ : ℂ) • (-D ^ 3) + (g : ℂ) • B.signAut ρ) +
            ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) := by
          simp only [smul_neg, smul_add]
          abel
      _ = 0 := by rw [hmap, hsol, add_zero]
  have hρ_odd : B.signAut ρ = -ρ :=
    eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hadd).resolve_left (Complex.ofReal_ne_zero.mpr hg))
  exact ⟨hρ_odd, B.vacuum_eq_zero_of_signAut_odd hρ_odd⟩

/-- Any matter source `ρ` coupled to a `flipAut`-odd Dirac operator `D` in the spectral-matter
equation (`g ≠ 0`) is forced to be `flipAut`-odd and zero-mean in `B.vacuum`. -/
theorem flipAut_odd_source_of_spectralMatter {c₂ c₄ g : ℝ} (hg : g ≠ 0) {ρ D : B.Alg}
    (hodd : B.flipAut D = -D)
    (hsol : (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ = 0) :
    B.flipAut ρ = -ρ ∧ B.vacuum ρ = 0 := by
  have hodd3 : B.flipAut (D ^ 3) = -D ^ 3 := by
    rw [map_pow, hodd]
    noncomm_ring
  have hmap := congrArg B.flipAut hsol
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, hodd, hodd3] at hmap
  have hadd : (g : ℂ) • (B.flipAut ρ + ρ) = 0 := by
    calc
      (g : ℂ) • (B.flipAut ρ + ρ)
        = ((2 * c₂ : ℂ) • (-D) + (4 * c₄ : ℂ) • (-D ^ 3) + (g : ℂ) • B.flipAut ρ) +
            ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) := by
          simp only [smul_neg, smul_add]
          abel
      _ = 0 := by rw [hmap, hsol, add_zero]
  have hρ_odd : B.flipAut ρ = -ρ :=
    eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hadd).resolve_left (Complex.ofReal_ne_zero.mpr hg))
  exact ⟨hρ_odd, B.vacuum_eq_zero_of_flipAut_odd hρ_odd⟩

/-- Any source `ρ` coupled to two `signAut`-odd gauge operators `(X, Y)` in
`B.ymCurrent X Y + (g : ℂ) • ρ = 0` (`g ≠ 0`) is forced to be `signAut`-odd. -/
theorem signAut_odd_source_of_sourced_ym {g : ℝ} (hg : g ≠ 0) {ρ X Y : B.Alg}
    (hX : B.signAut X = -X) (hY : B.signAut Y = -Y)
    (hsol : B.ymCurrent X Y + (g : ℂ) • ρ = 0) :
    B.signAut ρ = -ρ := by
  have hF_even : B.signAut (B.fieldStrength X Y) = B.fieldStrength X Y := by
    rw [fieldStrength, map_smul, B.signAut_adOp, hX, hY]
    simp only [adOp_apply, neg_mul, mul_neg, neg_neg]
  have hJ_odd : B.signAut (B.ymCurrent X Y) = -B.ymCurrent X Y := by
    rw [ymCurrent, map_smul, B.signAut_adOp, hX, hF_even]
    rw [adOp_apply, adOp_apply, ← smul_neg]
    congr 1
    noncomm_ring
  have hmap := congrArg B.signAut hsol
  rw [map_add, map_smul, map_zero, hJ_odd] at hmap
  have hadd : (g : ℂ) • (B.signAut ρ + ρ) = 0 := by
    calc
      (g : ℂ) • (B.signAut ρ + ρ)
        = (-B.ymCurrent X Y + (g : ℂ) • B.signAut ρ) + (B.ymCurrent X Y + (g : ℂ) • ρ) := by
          rw [smul_add]; abel
      _ = 0 := by rw [hmap, hsol, add_zero]
  exact eq_neg_of_add_eq_zero_left
    ((smul_eq_zero.mp hadd).resolve_left (Complex.ofReal_ne_zero.mpr hg))

/-- Multiplying `(2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ = 0` by `D` and taking
`B.vacuum` relates `B.purity D`, `B.purity (D ^ 2)`, and the matter energy
`g * (B.expectation ρ D).re`. -/
theorem virial_spectralMatterAction (c₂ c₄ g : ℝ) {ρ D : B.Alg} (hD : IsSelfAdjoint D)
    (hsol : (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ = 0) :
    2 * c₂ * B.purity D + 4 * c₄ * B.purity (D ^ 2) + g * (B.expectation ρ D).re = 0 := by
  have hmul : ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) * D = 0 := by
    rw [hsol, zero_mul]
  have hvac : (B.vacuum (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) * D)).re = 0 := by
    rw [hmul, map_zero, Complex.zero_re]
  have hD2_sq : star (D ^ 2) * (D ^ 2) = D ^ 3 * D := by
    rw [(hD.pow 2).star_eq, ← pow_add, ← pow_succ]
  have hD_sq : star D * D = D * D := by rw [hD.star_eq]
  have h2c : (2 * c₂ : ℂ) = ((2 * c₂ : ℝ) : ℂ) := by push_cast; rfl
  have h4c : (4 * c₄ : ℂ) = ((4 * c₄ : ℝ) : ℂ) := by push_cast; rfl
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ← hD_sq, ← hD2_sq,
    h2c, h4c, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.ofReal_im] at hvac
  change 2 * c₂ * B.purity D - 0 * _ + (4 * c₄ * B.purity (D ^ 2) - 0 * _) +
    (g * (B.expectation ρ D).re - 0 * _) = 0 at hvac
  linarith

/-- On-shell value of `B.spectralMatterAction`, eliminating the matter-coupling term in favor of
pure spectral invariants. -/
theorem onShell_spectralMatterAction_eq (c₂ c₄ g : ℝ) {ρ D : B.Alg} (hD : IsSelfAdjoint D)
    (hsol : (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ = 0) :
    B.spectralMatterAction c₂ c₄ g ρ D = -c₂ * B.purity D - 3 * c₄ * B.purity (D ^ 2) := by
  have hvir := B.virial_spectralMatterAction c₂ c₄ g hD hsol
  rw [spectralMatterAction, spectralAction]
  linarith

/-- Any gauge mode `Y` anticommuting with a Higgs field `Φ` (`Φ * Y + Y * Φ = 0`) has field strength
`(2 * Complex.I) • (Φ * Y)`. -/
theorem higgs_broken_mode_fieldStrength {Φ Y : B.Alg} (hanti : Φ * Y + Y * Φ = 0) :
    B.fieldStrength Φ Y = (2 * Complex.I) • (Φ * Y) := by
  have hYF : Y * Φ = -(Φ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [fieldStrength, adOp_apply, hYF, sub_neg_eq_add, ← two_smul ℂ (Φ * Y), smul_smul,
    mul_comm Complex.I 2]

/-- Any gauge mode `Y` anticommuting with a Higgs vacuum `Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` acquires
Higgs kinetic mass `B.ymAction Φ Y = 2 * v ^ 2 * B.purity Y`. -/
theorem higgs_broken_mode_ymAction (v : ℝ) {Φ Y : B.Alg} (hΦ : IsSelfAdjoint Φ)
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) (hanti : Φ * Y + Y * Φ = 0) :
    B.ymAction Φ Y = 2 * v ^ 2 * B.purity Y := by
  rw [ymAction, B.higgs_broken_mode_fieldStrength hanti]
  have hstar : star (2 * Complex.I) = -(2 * Complex.I) := by
    rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.ofReal_ofNat,
      Complex.conj_ofReal]
    ring
  have hsq : star ((2 * Complex.I) • (Φ * Y)) * ((2 * Complex.I) • (Φ * Y)) =
      ((4 * v ^ 2 : ℝ) : ℂ) • (star Y * Y) := by
    rw [star_smul, hstar, smul_mul_assoc, mul_smul_comm, smul_smul, star_mul, hΦ.star_eq,
      mul_assoc, ← mul_assoc Φ Φ, ← sq Φ, hvac, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]
    congr 1
    have hi : (-(2 * Complex.I)) * (2 * Complex.I) = 4 := by
      calc
        (-(2 * Complex.I)) * (2 * Complex.I) = -4 * (Complex.I * Complex.I) := by ring
        _ = -4 * (-1) := by rw [Complex.I_mul_I]
        _ = 4 := by ring
    rw [hi]
    push_cast
    ring
  change (1 / 2 : ℝ) * (B.vacuum (star ((2 * Complex.I) • (Φ * Y)) *
    ((2 * Complex.I) • (Φ * Y)))).re = _
  rw [hsq, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  change (1 / 2 : ℝ) * (4 * v ^ 2 * B.purity Y) = _
  ring

/-- Any gauge mode `Y` anticommuting with a Higgs vacuum `Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` produces a
Proca mass current `B.ymCurrent Φ Y = ((4 * v ^ 2 : ℝ) : ℂ) • Y`. -/
theorem higgs_broken_mode_ymCurrent (v : ℝ) {Φ Y : B.Alg}
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) (hanti : Φ * Y + Y * Φ = 0) :
    B.ymCurrent Φ Y = ((4 * v ^ 2 : ℝ) : ℂ) • Y := by
  have hYF : Y * Φ = -(Φ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [ymCurrent, B.higgs_broken_mode_fieldStrength hanti, adOp_apply, mul_smul_comm,
    smul_mul_assoc, ← smul_sub, smul_smul]
  have hcoeff : (-Complex.I) * (2 * Complex.I) = 2 := by
    calc
      (-Complex.I) * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
      _ = -2 * (-1) := by rw [Complex.I_mul_I]
      _ = 2 := by ring
  have hcomm : Φ * (Φ * Y) - (Φ * Y) * Φ = ((2 * v ^ 2 : ℝ) : ℂ) • Y := by
    calc
      Φ * (Φ * Y) - (Φ * Y) * Φ = Φ * (Φ * Y) - Φ * (Y * Φ) := by rw [mul_assoc]
      _ = Φ * (Φ * Y) + Φ * (Φ * Y) := by rw [hYF, mul_neg, sub_neg_eq_add]
      _ = (Φ ^ 2) * Y + (Φ ^ 2) * Y := by rw [sq, mul_assoc]
      _ = ((v ^ 2 : ℝ) : ℂ) • Y + ((v ^ 2 : ℝ) : ℂ) • Y := by
        rw [hvac, smul_mul_assoc, one_mul]
      _ = ((2 * v ^ 2 : ℝ) : ℂ) • Y := by
        rw [← add_smul]
        congr 1
        push_cast
        ring
  rw [hcoeff, hcomm, smul_smul]
  congr 1
  push_cast
  ring

/-- Proca mass current `B.ymCurrent B.pauliX B.pauliY = (4 : ℂ) • B.pauliY` realized on every
`BoundedSystem`. -/
theorem ymCurrent_pauliX_pauliY :
    B.ymCurrent B.pauliX B.pauliY = (4 : ℂ) • B.pauliY := by
  have h := B.higgs_broken_mode_ymCurrent 1 (by rw [B.pauliX_sq]; simp) B.pauliX_anticommute_pauliY
  simpa using h

/-- Unbroken (commuting) gauge component of `Y` relative to a Higgs vacuum `Φ` at scale `v`. -/
noncomputable def higgsEvenPart (v : ℝ) (Φ Y : B.Alg) : B.Alg :=
  (2⁻¹ : ℂ) • (Y + (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ))

/-- Broken (anticommuting) gauge component of `Y` relative to a Higgs vacuum `Φ` at scale `v`. -/
noncomputable def higgsOddPart (v : ℝ) (Φ Y : B.Alg) : B.Alg :=
  (2⁻¹ : ℂ) • (Y - (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ))

theorem higgsEvenPart_add_oddPart (v : ℝ) (Φ Y : B.Alg) :
    B.higgsEvenPart v Φ Y + B.higgsOddPart v Φ Y = Y := by
  simp only [higgsEvenPart, higgsOddPart, ← smul_add]
  have h : Y + (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ) +
      (Y - (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ)) = (2 : ℂ) • Y := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

theorem commute_higgsEvenPart {v : ℝ} (hv : v ≠ 0) {Φ : B.Alg}
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) (Y : B.Alg) :
    Commute Φ (B.higgsEvenPart v Φ Y) := by
  change Φ * B.higgsEvenPart v Φ Y = B.higgsEvenPart v Φ Y * Φ
  have hv2 : (v ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hv
  have hinv : (((v ^ 2)⁻¹ : ℝ) : ℂ) * ((v ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hv2, Complex.ofReal_one]
  have hL : Φ * ((((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ)) = Y * Φ := by
    rw [mul_smul_comm, ← mul_assoc Φ (Φ * Y) Φ, ← mul_assoc Φ Φ Y, ← sq Φ, hvac,
      smul_mul_assoc, one_mul, smul_mul_assoc, smul_smul, hinv, one_smul]
  have hR : ((((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ)) * Φ = Φ * Y := by
    rw [smul_mul_assoc, mul_assoc (Φ * Y), ← sq Φ, hvac, mul_smul_comm, mul_one, smul_smul,
      hinv, one_smul]
  simp only [higgsEvenPart, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hL, hR, add_comm]

theorem anticommute_higgsOddPart {v : ℝ} (hv : v ≠ 0) {Φ : B.Alg}
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) (Y : B.Alg) :
    Φ * B.higgsOddPart v Φ Y + B.higgsOddPart v Φ Y * Φ = 0 := by
  have hv2 : (v ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hv
  have hinv : (((v ^ 2)⁻¹ : ℝ) : ℂ) * ((v ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hv2, Complex.ofReal_one]
  have hL : Φ * ((((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ)) = Y * Φ := by
    rw [mul_smul_comm, ← mul_assoc Φ (Φ * Y) Φ, ← mul_assoc Φ Φ Y, ← sq Φ, hvac,
      smul_mul_assoc, one_mul, smul_mul_assoc, smul_smul, hinv, one_smul]
  have hR : ((((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ)) * Φ = Φ * Y := by
    rw [smul_mul_assoc, mul_assoc (Φ * Y), ← sq Φ, hvac, mul_smul_comm, mul_one, smul_smul,
      hinv, one_smul]
  simp only [higgsOddPart, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hL, hR, ← smul_add]
  have h0 : Φ * Y - Y * Φ + (Y * Φ - Φ * Y) = 0 := by abel
  rw [h0, smul_zero]

/-- Around any Higgs vacuum `Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` (`v ≠ 0`), the covariant Higgs kinetic
action `B.ymAction Φ Y` kills the unbroken component `B.higgsEvenPart v Φ Y` and assigns mass
`2 * v ^ 2` to the broken component `B.higgsOddPart v Φ Y`. -/
theorem ymAction_eq_broken_mass {v : ℝ} (hv : v ≠ 0) {Φ : B.Alg} (hΦ : IsSelfAdjoint Φ)
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) (Y : B.Alg) :
    B.ymAction Φ Y = 2 * v ^ 2 * B.purity (B.higgsOddPart v Φ Y) := by
  have hF : B.fieldStrength Φ Y = B.fieldStrength Φ (B.higgsOddPart v Φ Y) := by
    have hsplit : B.fieldStrength Φ Y =
        B.fieldStrength Φ (B.higgsEvenPart v Φ Y) + B.fieldStrength Φ (B.higgsOddPart v Φ Y) := by
      conv_lhs => rw [← B.higgsEvenPart_add_oddPart v Φ Y]
      simp only [fieldStrength, map_add, smul_add]
    have h0 : B.fieldStrength Φ (B.higgsEvenPart v Φ Y) = 0 :=
      (B.fieldStrength_eq_zero_iff _ _).mpr (B.commute_higgsEvenPart hv hvac Y)
    rw [hsplit, h0, zero_add]
  have hact : B.ymAction Φ Y = B.ymAction Φ (B.higgsOddPart v Φ Y) := by
    rw [ymAction, ymAction, hF]
  rw [hact, B.higgs_broken_mode_ymAction v hΦ hvac (B.anticommute_higgsOddPart hv hvac Y)]

/-- Positive-chirality spectral projection `(1 + v⁻¹ • Φ) / 2` of a Higgs vacuum `Φ`. -/
noncomputable def higgsPosProj (v : ℝ) (Φ : B.Alg) : B.Alg :=
  (2⁻¹ : ℂ) • (1 + ((v⁻¹ : ℝ) : ℂ) • Φ)

/-- Negative-chirality spectral projection `(1 - v⁻¹ • Φ) / 2` of a Higgs vacuum `Φ`. -/
noncomputable def higgsNegProj (v : ℝ) (Φ : B.Alg) : B.Alg :=
  (2⁻¹ : ℂ) • (1 - ((v⁻¹ : ℝ) : ℂ) • Φ)

theorem higgsPosProj_add_negProj (v : ℝ) (Φ : B.Alg) :
    B.higgsPosProj v Φ + B.higgsNegProj v Φ = 1 := by
  simp only [higgsPosProj, higgsNegProj, ← smul_add]
  have h : (1 : B.Alg) + ((v⁻¹ : ℝ) : ℂ) • Φ + (1 - ((v⁻¹ : ℝ) : ℂ) • Φ) = (2 : ℂ) • 1 := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

theorem isProjection_higgsPosProj {v : ℝ} (hv : v ≠ 0) {Φ : B.Alg} (hΦ : IsSelfAdjoint Φ)
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) :
    IsProjection (B.higgsPosProj v Φ) := by
  have hv2 : (v ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hv
  refine ⟨?_, ?_⟩
  · simp only [higgsPosProj, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) * (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) =
        (2 : ℂ) • (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) := by
      have hsq : (((v⁻¹ : ℝ) : ℂ) • Φ) * (((v⁻¹ : ℝ) : ℂ) • Φ) = 1 := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq Φ, hvac, smul_smul,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, ← sq, inv_mul_cancel₀ hv2,
          Complex.ofReal_one, one_smul]
      calc
        (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) * (1 + ((v⁻¹ : ℝ) : ℂ) • Φ)
          = 1 + ((v⁻¹ : ℝ) : ℂ) • Φ + ((v⁻¹ : ℝ) : ℂ) • Φ +
              (((v⁻¹ : ℝ) : ℂ) • Φ) * (((v⁻¹ : ℝ) : ℂ) • Φ) := by
          simp only [add_mul, mul_add, one_mul, mul_one]
          abel
        _ = 1 + ((v⁻¹ : ℝ) : ℂ) • Φ + ((v⁻¹ : ℝ) : ℂ) • Φ + 1 := by rw [hsq]
        _ = (2 : ℂ) • (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) := by rw [two_smul]; abel
    rw [hmul, smul_smul]
    congr 1
    norm_num
  · change star ((2⁻¹ : ℂ) • (1 + ((v⁻¹ : ℝ) : ℂ) • Φ)) = (2⁻¹ : ℂ) • (1 + ((v⁻¹ : ℝ) : ℂ) • Φ)
    have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
      rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
    rw [star_smul, h2, star_add, star_one, star_smul, hΦ.star_eq, Complex.star_def,
      Complex.conj_ofReal]

theorem higgsPosProj_mul_negProj {v : ℝ} (hv : v ≠ 0) {Φ : B.Alg}
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) :
    B.higgsPosProj v Φ * B.higgsNegProj v Φ = 0 := by
  have hv2 : (v ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hv
  simp only [higgsPosProj, higgsNegProj, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hsq : (((v⁻¹ : ℝ) : ℂ) • Φ) * (((v⁻¹ : ℝ) : ℂ) • Φ) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq Φ, hvac, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, ← sq, inv_mul_cancel₀ hv2,
      Complex.ofReal_one, one_smul]
  have hmul : (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) * (1 - ((v⁻¹ : ℝ) : ℂ) • Φ) = 0 := by
    calc
      (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) * (1 - ((v⁻¹ : ℝ) : ℂ) • Φ)
        = 1 - (((v⁻¹ : ℝ) : ℂ) • Φ) * (((v⁻¹ : ℝ) : ℂ) • Φ) := by
          simp only [add_mul, mul_sub, one_mul, mul_one]
          abel
      _ = 0 := by rw [hsq, sub_self]
  rw [hmul, smul_zero]

/-- The unbroken gauge component `B.higgsEvenPart v Φ Y` coincides identically with the binary Kraus
projective pinch `B.binaryPinch (B.higgsPosProj v Φ) Y`. -/
theorem higgsEvenPart_eq_binaryPinch (v : ℝ) (Φ Y : B.Alg) :
    B.higgsEvenPart v Φ Y = B.binaryPinch (B.higgsPosProj v Φ) Y := by
  have hcomp : 1 - B.higgsPosProj v Φ = B.higgsNegProj v Φ := by
    rw [← B.higgsPosProj_add_negProj v Φ, add_sub_cancel_left]
  rw [binaryPinch, hcomp]
  simp only [higgsPosProj, higgsNegProj, higgsEvenPart, smul_mul_assoc, mul_smul_comm, smul_smul]
  have h1 : (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) * Y * (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) +
      (1 - ((v⁻¹ : ℝ) : ℂ) • Φ) * Y * (1 - ((v⁻¹ : ℝ) : ℂ) • Φ) =
      (2 : ℂ) • (Y + (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ)) := by
    have hsq : (((v⁻¹ : ℝ) : ℂ) * ((v⁻¹ : ℝ) : ℂ)) = (((v ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, ← sq]
    have hA : (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) * Y * (1 + ((v⁻¹ : ℝ) : ℂ) • Φ) =
        Y + ((v⁻¹ : ℝ) : ℂ) • (Y * Φ) + ((v⁻¹ : ℝ) : ℂ) • (Φ * Y) +
          (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_smul, hsq]
      abel
    have hB : (1 - ((v⁻¹ : ℝ) : ℂ) • Φ) * Y * (1 - ((v⁻¹ : ℝ) : ℂ) • Φ) =
        Y - ((v⁻¹ : ℝ) : ℂ) • (Y * Φ) - ((v⁻¹ : ℝ) : ℂ) • (Φ * Y) +
          (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
        smul_smul, hsq]
      abel
    rw [hA, hB, two_smul]
    abel
  rw [← smul_add, h1, smul_smul]
  congr 1
  norm_num

/-- Coupled Yang–Mills–Higgs action uniting gauge curvature `B.ymAction X Y`, covariant Higgs
kinetic terms `B.ymAction Φ X + B.ymAction Φ Y`, and the Mexican-hat Higgs potential. -/
noncomputable def ymHiggsAction (c₄ v : ℝ) (X Y Φ : B.Alg) : ℝ :=
  B.ymAction X Y + B.ymAction Φ X + B.ymAction Φ Y + B.spectralAction (-2 * c₄ * v ^ 2) c₄ Φ

/-- Core unitary gauge invariance of `B.ymHiggsAction`. -/
theorem ymHiggsAction_unitary_conj {U : B.Alg} (hU_core : U ∈ B.dyadicCore) (hU : star U * U = 1)
    (c₄ v : ℝ) (X Y Φ : B.Alg) :
    B.ymHiggsAction c₄ v (U * X * star U) (U * Y * star U) (U * Φ * star U) =
      B.ymHiggsAction c₄ v X Y Φ := by
  simp only [ymHiggsAction, B.ymAction_unitary_conj hU_core hU,
    B.spectralAction_unitary_conj hU_core hU]

/-- Global BPS lower bound `-c₄ * v ^ 4` for `B.ymHiggsAction` when `0 ≤ c₄`. -/
theorem ymHiggsAction_ge {c₄ : ℝ} (hc₄ : 0 ≤ c₄) (v : ℝ) (X Y : B.Alg)
    {Φ : B.Alg} (hΦ : IsSelfAdjoint Φ) :
    -c₄ * v ^ 4 ≤ B.ymHiggsAction c₄ v X Y Φ := by
  have h1 := B.ymAction_nonneg X Y
  have h2 := B.ymAction_nonneg Φ X
  have h3 := B.ymAction_nonneg Φ Y
  have h4 := B.spectralAction_mexicanHat_ge hc₄ v hΦ
  rw [ymHiggsAction]
  linarith

/-- Global vacua of `B.ymHiggsAction` (`0 < c₄`) are characterized by vanishing gauge and Higgs
kinetic actions together with `B.purity (Φ ^ 2 - ((v ^ 2 : ℝ) : ℂ) • 1) = 0`. -/
theorem ymHiggsAction_eq_min_iff_purity_zero {c₄ : ℝ} (hc₄ : 0 < c₄) (v : ℝ) (X Y : B.Alg)
    {Φ : B.Alg} (hΦ : IsSelfAdjoint Φ) :
    B.ymHiggsAction c₄ v X Y Φ = -c₄ * v ^ 4 ↔
      B.ymAction X Y = 0 ∧ B.ymAction Φ X = 0 ∧ B.ymAction Φ Y = 0 ∧
        B.purity (Φ ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) = 0 := by
  constructor
  · intro heq
    have h1 := B.ymAction_nonneg X Y
    have h2 := B.ymAction_nonneg Φ X
    have h3 := B.ymAction_nonneg Φ Y
    have h4 := B.spectralAction_mexicanHat_ge hc₄.le v hΦ
    rw [ymHiggsAction] at heq
    have hz1 : B.ymAction X Y = 0 := by linarith
    have hz2 : B.ymAction Φ X = 0 := by linarith
    have hz3 : B.ymAction Φ Y = 0 := by linarith
    have hz4 : B.spectralAction (-2 * c₄ * v ^ 2) c₄ Φ = -c₄ * v ^ 4 := by linarith
    exact ⟨hz1, hz2, hz3, (B.spectralAction_mexicanHat_eq_min_iff_purity_zero hc₄ v hΦ).mp hz4⟩
  · rintro ⟨hz1, hz2, hz3, hpur⟩
    rw [ymHiggsAction, hz1, hz2, hz3,
      (B.spectralAction_mexicanHat_eq_min_iff_purity_zero hc₄ v hΦ).mpr hpur]
    ring

/-- Every flat unbroken gauge configuration (`Commute X Y`, `Commute Φ X`, `Commute Φ Y`) with
`Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` achieves the BPS minimum `-c₄ * v ^ 4` of `B.ymHiggsAction`. -/
theorem ymHiggsAction_eq_min_of_flat_unbroken (c₄ v : ℝ) {X Y Φ : B.Alg} (hΦ : IsSelfAdjoint Φ)
    (hXY : Commute X Y) (hΦX : Commute Φ X) (hΦY : Commute Φ Y)
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) :
    B.ymHiggsAction c₄ v X Y Φ = -c₄ * v ^ 4 := by
  rw [ymHiggsAction, B.ymAction_eq_zero_of_commute hXY, B.ymAction_eq_zero_of_commute hΦX,
    B.ymAction_eq_zero_of_commute hΦY, B.spectralAction_mexicanHat_eq_min_of_sq c₄ v hΦ hvac]
  ring

/-- First variation of `B.ymHiggsAction c₄ v X (Y + t • δA) Φ` at `t = 0` for
`X, Φ ∈ B.dyadicCore`. -/
theorem hasDerivAt_ymHiggsAction_Y (c₄ v : ℝ) {X Y Φ δA : B.Alg} (hX_core : X ∈ B.dyadicCore)
    (hΦ_core : Φ ∈ B.dyadicCore) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hΦ : IsSelfAdjoint Φ) (hδ : IsSelfAdjoint δA) :
    HasDerivAt (fun t : ℝ ↦ B.ymHiggsAction c₄ v X (Y + (t : ℂ) • δA) Φ)
      (B.vacuum ((B.ymCurrent X Y + B.ymCurrent Φ Y) * δA)).re 0 := by
  have hd1 := B.hasDerivAt_ymAction_right hX_core hX hY hδ
  have hd2 := hasDerivAt_const (0 : ℝ) (B.ymAction Φ X)
  have hd3 := B.hasDerivAt_ymAction_right hΦ_core hΦ hY hδ
  have hd4 := hasDerivAt_const (0 : ℝ) (B.spectralAction (-2 * c₄ * v ^ 2) c₄ Φ)
  have hsum : HasDerivAt (fun t : ℝ ↦ B.ymHiggsAction c₄ v X (Y + (t : ℂ) • δA) Φ)
      (((B.vacuum (B.ymCurrent X Y * δA)).re + 0) +
        (B.vacuum (B.ymCurrent Φ Y * δA)).re + 0) 0 :=
    ((hd1.add hd2).add hd3).add hd4
  refine hsum.congr_deriv ?_
  rw [add_mul, map_add, Complex.add_re]
  ring

/-- For `X, Φ ∈ B.dyadicCore`, `B.purity (B.ymCurrent X Y + B.ymCurrent Φ Y) = 0` holds if and only
if `B.ymHiggsAction` is stationary under every self-adjoint variation `δA` of `Y`. -/
theorem purity_ymHiggs_grad_eq_zero_iff_stationary (c₄ v : ℝ) {X Y Φ : B.Alg}
    (hX_core : X ∈ B.dyadicCore) (hΦ_core : Φ ∈ B.dyadicCore) (hX : IsSelfAdjoint X)
    (hY : IsSelfAdjoint Y) (hΦ : IsSelfAdjoint Φ) :
    B.purity (B.ymCurrent X Y + B.ymCurrent Φ Y) = 0 ↔
      ∀ δA : B.Alg, IsSelfAdjoint δA →
        HasDerivAt (fun t : ℝ ↦ B.ymHiggsAction c₄ v X (Y + (t : ℂ) • δA) Φ) 0 0 := by
  let R : B.Alg := B.ymCurrent X Y + B.ymCurrent Φ Y
  have hR_sa : IsSelfAdjoint R := by
    change star (B.ymCurrent X Y + B.ymCurrent Φ Y) = B.ymCurrent X Y + B.ymCurrent Φ Y
    rw [star_add, (B.isSelfAdjoint_ymCurrent hX hY).star_eq,
      (B.isSelfAdjoint_ymCurrent hΦ hY).star_eq]
  constructor
  · intro hpur0 δA hδ
    have hd := B.hasDerivAt_ymHiggsAction_Y c₄ v hX_core hΦ_core hX hY hΦ hδ
    have hvac0 : B.vacuum (R * δA) = 0 := B.vacuum_mul_eq_zero_of_purity_zero hR_sa hpur0 δA
    change HasDerivAt (fun t : ℝ ↦ B.ymHiggsAction c₄ v X (Y + (t : ℂ) • δA) Φ)
      (B.vacuum (R * δA)).re 0 at hd
    rwa [hvac0, Complex.zero_re] at hd
  · intro hstat
    have hd1 := B.hasDerivAt_ymHiggsAction_Y c₄ v hX_core hΦ_core hX hY hΦ hR_sa
    have hd2 := hstat R hR_sa
    have hre0 : (B.vacuum (R * R)).re = 0 := hd1.unique hd2
    unfold purity
    rwa [hR_sa.star_eq]

/-- Every `BoundedSystem` simultaneously realizes all four physical pillars non-trivially:
non-commutativity and thermal non-traciality, saturated Robertson–Heisenberg uncertainty, positive
Connes spectral distance, non-vanishing Yang–Mills curvature and Proca mass, and a global
Mexican-hat Higgs vacuum. -/
theorem unified_nontriviality :
    (∃ x y : B.Alg, ¬ Commute x y) ∧
    (¬ ∀ x y : B.Alg, B.vacuum (x * y) = B.vacuum (y * x)) ∧
    B.ymAction B.pauliX B.pauliY = 2 ∧
    B.ymCurrent B.pauliX B.pauliY = (4 : ℂ) • B.pauliY ∧
    (1 : ENNReal) ≤
      B.spectralDist B.pauliX
        ((2 : ℂ) • (B.splitLeft * star B.splitLeft))
        ((2 : ℂ) • (B.splitRight * star B.splitRight)) ∧
    B.spectralAction (-2) 1 B.pauliX = -1 := by
  refine ⟨B.exists_not_commute, B.vacuum_not_tracial, B.ymAction_pauliX_pauliY,
    B.ymCurrent_pauliX_pauliY, B.one_le_spectralDist_pauliX_splitSlices, ?_⟩
  simpa using B.pauliX_is_higgs_vacuum 1

end BoundedSystem
