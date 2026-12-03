module

public import BoundedSystem.YangMills

/-!
This module combines `QuantumMechanics`, `QuantumFieldTheory`, `GeneralRelativity`, and `YangMills`
into coupled cross-domain equations and global consistency constraints for any `BoundedSystem`:

- Coupled matter–gauge action
  `unifiedAction ω g ρ X Y = ymAction ω X Y + g * (expectation ω ρ Y).re` is invariant under
  centralizer unitary gauge transformations and conserved along coupled centralizer
  Schrödinger–Heisenberg evolutions, together with coupled spectral-distance isometry.
- Variational sourced Yang–Mills–matter field equation (`hasDerivAt_unifiedAction_field` and
  `purity_sourced_ym_eq_zero_iff_stationary`), yielding `ymCurrent X Y + (g : ℂ) • ρ = 0`.
- Closed-universe Gauss's law (`gauss_law_closed_universe` and `no_monopole_density_source`),
  showing that for `X ∈ stateCentralizer ω` and `g ≠ 0` any source `J` solving
  `ymCurrent X Y + (g : ℂ) • J = 0` satisfies `ω J = 0`, ruling out unscreened density states
  `IsDensityState ω ρ`.
- Spacelike decoupling of local gauge fields on orthogonal localized subalgebras (`P * Q = 0`).
- Cross-domain bounds linking non-abelian field strength to Robertson–Heisenberg uncertainty and
  Connes spectral distance.
- Covariant Ward identities (`posMap_adOp_skew`, `posMap_fieldStrength_mul_ymCurrent`,
  `expectation_fieldStrength_eq_zero_of_sourced_ym`), Chamseddine–Connes spectral action
  `spectralAction ω c₂ c₄ D`, coupled spectral–matter backreaction
  `spectralMatterAction ω c₂ c₄ g ρ D`, Mexican-hat Higgs vacua, Goldstone vs Higgs mass splitting,
  automorphism source selection rules, on-shell virial elimination, Proca mass generation for broken
  gauge modes, identification of the unbroken sector with `binaryPinch (higgsPosProj v Φ)`, and the
  coupled `ymHiggsAction ω` BPS bound and field equation.
- Automorphism covariance of `gaugeTransform`, `fieldStrength`, and `ymCurrent`, invariance of
  `ymAction`, `unifiedAction`, `spectralAction`, `spectralMatterAction`, and `ymHiggsAction` under
  `ω`-preserving `*-algebra` automorphisms, and combined spacelike gauge and causal-propagator
  decoupling (`spacelike_gauge_and_causal_decoupling`).
- `BoundedSystem` realizations witnessing all pillars non-vacuously, with neutral fluctuations
  (`exists_neutral_centralizer_fluctuation`), simultaneous four-pillar nontriviality
  (`exists_unified_nontriviality`), coupled matter–gauge dynamics and no-monopole obstruction
  (`exists_coupled_matter_gauge_dynamics`), spacelike gauge decoupling
  (`exists_spacelike_gauge_decoupling`), Mexican-hat Goldstone/Higgs splitting and virial
  elimination (`exists_spectral_action_higgs_and_goldstone_witness`), Yang–Mills–Higgs BPS vacua
  and Proca mass (`exists_ym_higgs_bps_and_proca_mass_witness`), Klein-4 CPT-like unified symmetry
  (`exists_klein4_cpt_unified_symmetry`), multi-scale holographic gauge nets
  (`exists_multiscale_holographic_gauge_net`), universal strict properness of every normalized
  state's centralizer (`exists_state_and_forall_stateCentralizer_lt_top`), Bogoliubov
  `U(2) → U(1) × U(1)` causal-direction rigidity (`exists_bogoliubov_dir_rigidity`), higher-Clifford
  `spinBivector` `so(d)` / chirality algebra, multi-direction Yang–Mills `D = 4` scale-invariance
  rigidity (`scaled_multiYmAction_eq_iff_dim_four`), and closed-universe unimodularity
  (`hasDerivAt_posMap_unitaryEvol_zero_of_sourced_ym`, `exists_spin3_and_dim4_ym_scaling_witness`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralUnifiedAlgebra

variable {A : Type*} [CStarAlgebra A]

/-- Local gauge transformations preserve membership in `localizedSubalgebra P hP`. -/
theorem gaugeTransform_mem_localizedSubalgebra {P D U a : A} (hP : IsProjection P)
    (hD : D ∈ localizedSubalgebra P hP) (hU : U ∈ localizedSubalgebra P hP)
    (ha : a ∈ localizedSubalgebra P hP) :
    gaugeTransform D U a ∈ localizedSubalgebra P hP := by
  unfold gaugeTransform
  exact sub_mem (mul_mem (mul_mem hU (add_mem hD ha)) (star_mem hU)) hD

/-- Local field strength `fieldStrength X Y` remains inside `localizedSubalgebra P hP`. -/
theorem fieldStrength_mem_localizedSubalgebra {P X Y : A} (hP : IsProjection P)
    (hX : X ∈ localizedSubalgebra P hP) (hY : Y ∈ localizedSubalgebra P hP) :
    fieldStrength X Y ∈ localizedSubalgebra P hP := by
  unfold fieldStrength
  rw [adOp_apply]
  exact SMulMemClass.smul_mem Complex.I (sub_mem (mul_mem hX hY) (mul_mem hY hX))

/-- Local Yang–Mills current `ymCurrent X Y` remains inside `localizedSubalgebra P hP`. -/
theorem ymCurrent_mem_localizedSubalgebra {P X Y : A} (hP : IsProjection P)
    (hX : X ∈ localizedSubalgebra P hP) (hY : Y ∈ localizedSubalgebra P hP) :
    ymCurrent X Y ∈ localizedSubalgebra P hP := by
  unfold ymCurrent
  have hF := fieldStrength_mem_localizedSubalgebra hP hX hY
  rw [adOp_apply]
  exact SMulMemClass.smul_mem (-Complex.I) (sub_mem (mul_mem hX hF) (mul_mem hF hX))

/-- Local gauge fields supported on orthogonal projections (`P * Q = 0`) have zero mutual field
strength. -/
theorem fieldStrength_eq_zero_of_orthogonal_proj {P Q X Y : A}
    (hP : IsProjection P) (hQ : IsProjection Q) (horth : P * Q = 0)
    (hX : X ∈ localizedSubalgebra P hP) (hY : Y ∈ localizedSubalgebra Q hQ) :
    fieldStrength X Y = 0 := by
  rw [fieldStrength_eq_zero_iff]
  exact (localizedSubalgebra_subset_algComplement hP hQ horth hX Y hY).symm

/-- Local gauge fields supported on orthogonal projections (`P * Q = 0`) exert zero Yang–Mills
current on one another. -/
theorem ymCurrent_eq_zero_of_orthogonal_proj {P Q X Y : A}
    (hP : IsProjection P) (hQ : IsProjection Q) (horth : P * Q = 0)
    (hX : X ∈ localizedSubalgebra P hP) (hY : Y ∈ localizedSubalgebra Q hQ) :
    ymCurrent X Y = 0 := by
  rw [ymCurrent, fieldStrength_eq_zero_of_orthogonal_proj hP hQ horth hX hY, map_zero, smul_zero]

/-- Every infinitesimal unitary gauge mode `Complex.I • adOp H D` anticommutes with any vacuum Dirac
operator `D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1`. -/
theorem goldstone_gauge_mode_anticommute (v : ℝ) {D : A}
    (hvac : D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) (H : A) :
    D * (Complex.I • adOp H D) + (Complex.I • adOp H D) * D = 0 := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, adOp_apply]
  have h0 : D * (H * D - D * H) + (H * D - D * H) * D = H * D ^ 2 - D ^ 2 * H := by
    rw [sq]
    noncomm_ring
  rw [h0, hvac, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self, smul_zero]

/-- Any matter source `ρ` coupled to an automorphism-odd Dirac operator `Ψ D = -D` in the
spectral-matter equation (`g ≠ 0`) is forced to satisfy `Ψ ρ = -ρ`. -/
theorem aut_odd_source_of_spectralMatter {Ψ : A ≃⋆ₐ[ℂ] A} {c₂ c₄ g : ℝ} (hg : g ≠ 0) {ρ D : A}
    (hodd : Ψ D = -D)
    (hsol : (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ = 0) :
    Ψ ρ = -ρ := by
  have hodd3 : Ψ (D ^ 3) = -D ^ 3 := by
    rw [map_pow, hodd]
    noncomm_ring
  have hmap := congrArg Ψ hsol
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, hodd, hodd3] at hmap
  have hadd : (g : ℂ) • (Ψ ρ + ρ) = 0 := by
    calc
      (g : ℂ) • (Ψ ρ + ρ)
        = ((2 * c₂ : ℂ) • (-D) + (4 * c₄ : ℂ) • (-D ^ 3) + (g : ℂ) • Ψ ρ) +
            ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) := by
          simp only [smul_neg, smul_add]
          abel
      _ = 0 := by rw [hmap, hsol, add_zero]
  exact eq_neg_of_add_eq_zero_left
    ((smul_eq_zero.mp hadd).resolve_left (Complex.ofReal_ne_zero.mpr hg))

/-- Any source `ρ` coupled to two automorphism-odd gauge operators `(X, Y)` in
`ymCurrent X Y + (g : ℂ) • ρ = 0` (`g ≠ 0`) is forced to satisfy `Ψ ρ = -ρ`. -/
theorem aut_odd_source_of_sourced_ym {Ψ : A ≃⋆ₐ[ℂ] A} {g : ℝ} (hg : g ≠ 0) {ρ X Y : A}
    (hX : Ψ X = -X) (hY : Ψ Y = -Y) (hsol : ymCurrent X Y + (g : ℂ) • ρ = 0) :
    Ψ ρ = -ρ := by
  have hF_even : Ψ (fieldStrength X Y) = fieldStrength X Y := by
    simp only [fieldStrength, adOp_apply, map_smul, map_sub, map_mul, hX, hY, neg_mul, mul_neg,
      neg_neg]
  have hJ_odd : Ψ (ymCurrent X Y) = -ymCurrent X Y := by
    rw [ymCurrent, map_smul, adOp_apply, map_sub, map_mul, map_mul, hX, hF_even, ← smul_neg]
    congr 1
    noncomm_ring
  have hmap := congrArg Ψ hsol
  rw [map_add, map_smul, map_zero, hJ_odd] at hmap
  have hadd : (g : ℂ) • (Ψ ρ + ρ) = 0 := by
    calc
      (g : ℂ) • (Ψ ρ + ρ)
        = (-ymCurrent X Y + (g : ℂ) • Ψ ρ) + (ymCurrent X Y + (g : ℂ) • ρ) := by
          rw [smul_add]; abel
      _ = 0 := by rw [hmap, hsol, add_zero]
  exact eq_neg_of_add_eq_zero_left
    ((smul_eq_zero.mp hadd).resolve_left (Complex.ofReal_ne_zero.mpr hg))

/-- Any gauge mode `Y` anticommuting with a Higgs field `Φ` (`Φ * Y + Y * Φ = 0`) has field strength
`(2 * Complex.I) • (Φ * Y)`. -/
theorem higgs_broken_mode_fieldStrength {Φ Y : A} (hanti : Φ * Y + Y * Φ = 0) :
    fieldStrength Φ Y = (2 * Complex.I) • (Φ * Y) := by
  have hYF : Y * Φ = -(Φ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [fieldStrength, adOp_apply, hYF, sub_neg_eq_add, ← two_smul ℂ (Φ * Y), smul_smul,
    mul_comm Complex.I 2]

/-- Any gauge mode `Y` anticommuting with a Higgs vacuum `Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` produces a
Proca mass current `ymCurrent Φ Y = ((4 * v ^ 2 : ℝ) : ℂ) • Y`. -/
theorem higgs_broken_mode_ymCurrent (v : ℝ) {Φ Y : A}
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) (hanti : Φ * Y + Y * Φ = 0) :
    ymCurrent Φ Y = ((4 * v ^ 2 : ℝ) : ℂ) • Y := by
  have hYF : Y * Φ = -(Φ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [ymCurrent, higgs_broken_mode_fieldStrength hanti, adOp_apply, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, smul_smul]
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

/-- Unbroken (commuting) gauge component of `Y` relative to a Higgs vacuum `Φ` at scale `v`. -/
noncomputable def higgsEvenPart (v : ℝ) (Φ Y : A) : A :=
  (2⁻¹ : ℂ) • (Y + (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ))

/-- Broken (anticommuting) gauge component of `Y` relative to a Higgs vacuum `Φ` at scale `v`. -/
noncomputable def higgsOddPart (v : ℝ) (Φ Y : A) : A :=
  (2⁻¹ : ℂ) • (Y - (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ))

theorem higgsEvenPart_add_oddPart (v : ℝ) (Φ Y : A) :
    higgsEvenPart v Φ Y + higgsOddPart v Φ Y = Y := by
  simp only [higgsEvenPart, higgsOddPart, ← smul_add]
  have h : Y + (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ) +
      (Y - (((v ^ 2)⁻¹ : ℝ) : ℂ) • (Φ * Y * Φ)) = (2 : ℂ) • Y := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

theorem commute_higgsEvenPart {v : ℝ} (hv : v ≠ 0) {Φ : A}
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) (Y : A) :
    Commute Φ (higgsEvenPart v Φ Y) := by
  change Φ * higgsEvenPart v Φ Y = higgsEvenPart v Φ Y * Φ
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

theorem anticommute_higgsOddPart {v : ℝ} (hv : v ≠ 0) {Φ : A}
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) (Y : A) :
    Φ * higgsOddPart v Φ Y + higgsOddPart v Φ Y * Φ = 0 := by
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

/-- Positive-chirality spectral projection `(1 + v⁻¹ • Φ) / 2` of a Higgs vacuum `Φ`. -/
noncomputable def higgsPosProj (v : ℝ) (Φ : A) : A :=
  (2⁻¹ : ℂ) • (1 + ((v⁻¹ : ℝ) : ℂ) • Φ)

/-- Negative-chirality spectral projection `(1 - v⁻¹ • Φ) / 2` of a Higgs vacuum `Φ`. -/
noncomputable def higgsNegProj (v : ℝ) (Φ : A) : A :=
  (2⁻¹ : ℂ) • (1 - ((v⁻¹ : ℝ) : ℂ) • Φ)

theorem higgsPosProj_add_negProj (v : ℝ) (Φ : A) :
    higgsPosProj v Φ + higgsNegProj v Φ = 1 := by
  simp only [higgsPosProj, higgsNegProj, ← smul_add]
  have h : (1 : A) + ((v⁻¹ : ℝ) : ℂ) • Φ + (1 - ((v⁻¹ : ℝ) : ℂ) • Φ) = (2 : ℂ) • 1 := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

theorem isProjection_higgsPosProj {v : ℝ} (hv : v ≠ 0) {Φ : A} (hΦ : IsSelfAdjoint Φ)
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) :
    IsProjection (higgsPosProj v Φ) := by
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

theorem higgsPosProj_mul_negProj {v : ℝ} (hv : v ≠ 0) {Φ : A}
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) :
    higgsPosProj v Φ * higgsNegProj v Φ = 0 := by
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

/-- The unbroken gauge component `higgsEvenPart v Φ Y` coincides with the binary projective pinch
`binaryPinch (higgsPosProj v Φ) Y`. -/
theorem higgsEvenPart_eq_binaryPinch (v : ℝ) (Φ Y : A) :
    higgsEvenPart v Φ Y = binaryPinch (higgsPosProj v Φ) Y := by
  have hcomp : 1 - higgsPosProj v Φ = higgsNegProj v Φ := by
    rw [← higgsPosProj_add_negProj v Φ, add_sub_cancel_left]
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

/-- Any `*-algebra` automorphism `Φ` is covariant on `gaugeTransform`. -/
theorem aut_gaugeTransform (Φ : A ≃⋆ₐ[ℂ] A) (D U a : A) :
    Φ (gaugeTransform D U a) = gaugeTransform (Φ D) (Φ U) (Φ a) := by
  simp [gaugeTransform, map_sub, map_mul, map_add, map_star]

/-- Any `*-algebra` automorphism `Φ` is covariant on `fieldStrength`. -/
theorem aut_fieldStrength (Φ : A ≃⋆ₐ[ℂ] A) (X Y : A) :
    Φ (fieldStrength X Y) = fieldStrength (Φ X) (Φ Y) := by
  simp [fieldStrength, adOp_apply, map_smul, map_sub, map_mul]

/-- Any `*-algebra` automorphism `Φ` is covariant on `ymCurrent`. -/
theorem aut_ymCurrent (Φ : A ≃⋆ₐ[ℂ] A) (X Y : A) :
    Φ (ymCurrent X Y) = ymCurrent (Φ X) (Φ Y) := by
  simp [ymCurrent, aut_fieldStrength, adOp_apply, map_smul, map_sub, map_mul]

/-- Any Bogoliubov `*-automorphism` acting linearly on a Cuntz pair `(s₁, s₂)` that preserves the
upper-triangular causal block condition `s₂* Φ(s₁ s₂*) s₁ = 0` is forced into the diagonal
`U(1) × U(1)` torus (`u₁₂ = u₂₁ = 0`, `|u₁₁| = |u₂₂| = 1`). -/
theorem bogoliubov_dir_preserving_diagonal [Nontrivial A] {s₁ s₂ : A}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (h12 : star s₁ * s₂ = 0) (h21 : star s₂ * s₁ = 0)
    (Φ : A ≃⋆ₐ[ℂ] A) {u₁₁ u₁₂ u₂₁ u₂₂ : ℂ}
    (hΦ1 : Φ s₁ = u₁₁ • s₁ + u₂₁ • s₂) (hΦ2 : Φ s₂ = u₁₂ • s₁ + u₂₂ • s₂)
    (hupper : star s₂ * Φ (s₁ * star s₂) * s₁ = 0) :
    u₁₂ = 0 ∧ u₂₁ = 0 ∧ star u₁₁ * u₁₁ = 1 ∧ star u₂₂ * u₂₂ = 1 := by
  have hscalar_one : ∀ c : ℂ, c • (1 : A) = (1 : A) → c = 1 := fun c hc ↦ by
    have h0 : (c - 1) • (1 : A) = 0 := by rw [sub_smul, one_smul, hc, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right one_ne_zero)
  have hscalar_zero : ∀ c : ℂ, c • (1 : A) = (0 : A) → c = 0 := fun c hc ↦
    (smul_eq_zero.mp hc).resolve_right one_ne_zero
  have hu1 : star u₁₁ * u₁₁ + star u₂₁ * u₂₁ = 1 := by
    apply hscalar_one
    have hΦ11 : star (Φ s₁) * Φ s₁ = 1 := by
      rw [← map_star Φ, ← map_mul Φ, h1, map_one]
    rw [hΦ1, star_add, star_smul, star_smul, add_mul, mul_add, mul_add,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      smul_smul, smul_smul, smul_smul, smul_smul,
      h1, h2, h12, h21, smul_zero, smul_zero, add_zero, zero_add, ← add_smul] at hΦ11
    exact hΦ11
  have hu2 : star u₁₂ * u₁₂ + star u₂₂ * u₂₂ = 1 := by
    apply hscalar_one
    have hΦ22 : star (Φ s₂) * Φ s₂ = 1 := by
      rw [← map_star Φ, ← map_mul Φ, h2, map_one]
    rw [hΦ2, star_add, star_smul, star_smul, add_mul, mul_add, mul_add,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      smul_smul, smul_smul, smul_smul, smul_smul,
      h1, h2, h12, h21, smul_zero, smul_zero, add_zero, zero_add, ← add_smul] at hΦ22
    exact hΦ22
  have hu12 : star u₁₁ * u₁₂ + star u₂₁ * u₂₂ = 0 := by
    apply hscalar_zero
    have hΦ12 : star (Φ s₁) * Φ s₂ = 0 := by
      rw [← map_star Φ, ← map_mul Φ, h12, map_zero]
    rw [hΦ1, hΦ2, star_add, star_smul, star_smul, add_mul, mul_add, mul_add,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      smul_smul, smul_smul, smul_smul, smul_smul,
      h1, h2, h12, h21, smul_zero, smul_zero, add_zero, zero_add, ← add_smul] at hΦ12
    exact hΦ12
  have hprod : u₂₁ * star u₁₂ = 0 := by
    apply hscalar_zero
    have hL : star s₂ * Φ s₁ = u₂₁ • (1 : A) := by
      rw [hΦ1, mul_add, mul_smul_comm, mul_smul_comm, h21, h2, smul_zero, zero_add]
    have hR : star (Φ s₂) * s₁ = star u₁₂ • (1 : A) := by
      rw [hΦ2, star_add, star_smul, star_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
        h1, h21, smul_zero, add_zero]
    have hmul : star s₂ * Φ (s₁ * star s₂) * s₁ = (u₂₁ * star u₁₂) • (1 : A) := by
      rw [map_mul, map_star, ← mul_assoc, mul_assoc (star s₂ * Φ s₁), hL, hR,
        smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    rw [← hmul]
    exact hupper
  rcases mul_eq_zero.mp hprod with h21z | h12sz
  · have h11 : star u₁₁ * u₁₁ = 1 := by
      rw [h21z, star_zero, zero_mul, add_zero] at hu1
      exact hu1
    have h11ne : star u₁₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h11; exact zero_ne_one h11
    have h12z : u₁₂ = 0 := by
      rw [h21z, star_zero, zero_mul, add_zero] at hu12
      exact (mul_eq_zero.mp hu12).resolve_left h11ne
    have h22 : star u₂₂ * u₂₂ = 1 := by
      rw [h12z, star_zero, zero_mul, zero_add] at hu2
      exact hu2
    exact ⟨h12z, h21z, h11, h22⟩
  · have h12z : u₁₂ = 0 := by
      have h := congrArg star h12sz
      rwa [star_star, star_zero] at h
    have h22 : star u₂₂ * u₂₂ = 1 := by
      rw [h12z, star_zero, zero_mul, zero_add] at hu2
      exact hu2
    have h22ne : u₂₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h22; exact zero_ne_one h22
    have h21sz : star u₂₁ = 0 := by
      rw [h12z, mul_zero, zero_add] at hu12
      exact (mul_eq_zero.mp hu12).resolve_right h22ne
    have h21z : u₂₁ = 0 := by
      have h := congrArg star h21sz
      rwa [star_star, star_zero] at h
    have h11 : star u₁₁ * u₁₁ = 1 := by
      rw [h21z, star_zero, zero_mul, add_zero] at hu1
      exact hu1
    exact ⟨h12z, h21z, h11, h22⟩

/-- Any Bogoliubov `*-automorphism` acting linearly on a Cuntz pair `(s₁, s₂)` that reverses the
upper-triangular causal block (`s₂* (Φ(s₁ s₂*))* s₁ = 0`) is forced into the anti-diagonal
`U(1) × U(1)` swap sector (`u₁₁ = u₂₂ = 0`, `|u₁₂| = |u₂₁| = 1`). -/
theorem bogoliubov_dir_reversing_antidiagonal [Nontrivial A] {s₁ s₂ : A}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (h12 : star s₁ * s₂ = 0) (h21 : star s₂ * s₁ = 0)
    (Φ : A ≃⋆ₐ[ℂ] A) {u₁₁ u₁₂ u₂₁ u₂₂ : ℂ}
    (hΦ1 : Φ s₁ = u₁₁ • s₁ + u₂₁ • s₂) (hΦ2 : Φ s₂ = u₁₂ • s₁ + u₂₂ • s₂)
    (hrev : star s₂ * star (Φ (s₁ * star s₂)) * s₁ = 0) :
    u₁₁ = 0 ∧ u₂₂ = 0 ∧ star u₁₂ * u₁₂ = 1 ∧ star u₂₁ * u₂₁ = 1 := by
  have hscalar_one : ∀ c : ℂ, c • (1 : A) = (1 : A) → c = 1 := fun c hc ↦ by
    have h0 : (c - 1) • (1 : A) = 0 := by rw [sub_smul, one_smul, hc, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right one_ne_zero)
  have hscalar_zero : ∀ c : ℂ, c • (1 : A) = (0 : A) → c = 0 := fun c hc ↦
    (smul_eq_zero.mp hc).resolve_right one_ne_zero
  have hu1 : star u₁₁ * u₁₁ + star u₂₁ * u₂₁ = 1 := by
    apply hscalar_one
    have hΦ11 : star (Φ s₁) * Φ s₁ = 1 := by
      rw [← map_star Φ, ← map_mul Φ, h1, map_one]
    rw [hΦ1, star_add, star_smul, star_smul, add_mul, mul_add, mul_add,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      smul_smul, smul_smul, smul_smul, smul_smul,
      h1, h2, h12, h21, smul_zero, smul_zero, add_zero, zero_add, ← add_smul] at hΦ11
    exact hΦ11
  have hu2 : star u₁₂ * u₁₂ + star u₂₂ * u₂₂ = 1 := by
    apply hscalar_one
    have hΦ22 : star (Φ s₂) * Φ s₂ = 1 := by
      rw [← map_star Φ, ← map_mul Φ, h2, map_one]
    rw [hΦ2, star_add, star_smul, star_smul, add_mul, mul_add, mul_add,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      smul_smul, smul_smul, smul_smul, smul_smul,
      h1, h2, h12, h21, smul_zero, smul_zero, add_zero, zero_add, ← add_smul] at hΦ22
    exact hΦ22
  have hu12 : star u₁₁ * u₁₂ + star u₂₁ * u₂₂ = 0 := by
    apply hscalar_zero
    have hΦ12 : star (Φ s₁) * Φ s₂ = 0 := by
      rw [← map_star Φ, ← map_mul Φ, h12, map_zero]
    rw [hΦ1, hΦ2, star_add, star_smul, star_smul, add_mul, mul_add, mul_add,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      smul_smul, smul_smul, smul_smul, smul_smul,
      h1, h2, h12, h21, smul_zero, smul_zero, add_zero, zero_add, ← add_smul] at hΦ12
    exact hΦ12
  have hprod : u₂₂ * star u₁₁ = 0 := by
    apply hscalar_zero
    have hL : star s₂ * Φ s₂ = u₂₂ • (1 : A) := by
      rw [hΦ2, mul_add, mul_smul_comm, mul_smul_comm, h21, h2, smul_zero, zero_add]
    have hR : star (Φ s₁) * s₁ = star u₁₁ • (1 : A) := by
      rw [hΦ1, star_add, star_smul, star_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
        h1, h21, smul_zero, add_zero]
    have hmul : star s₂ * star (Φ (s₁ * star s₂)) * s₁ = (u₂₂ * star u₁₁) • (1 : A) := by
      rw [map_mul, map_star, star_mul, star_star, ← mul_assoc, mul_assoc (star s₂ * Φ s₂), hL, hR,
        smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    rw [← hmul]
    exact hrev
  rcases mul_eq_zero.mp hprod with h22z | h11sz
  · have h12u : star u₁₂ * u₁₂ = 1 := by
      rw [h22z, star_zero, zero_mul, add_zero] at hu2
      exact hu2
    have h12ne : u₁₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h12u; exact zero_ne_one h12u
    have h11sz : star u₁₁ = 0 := by
      rw [h22z, mul_zero, add_zero] at hu12
      exact (mul_eq_zero.mp hu12).resolve_right h12ne
    have h11z : u₁₁ = 0 := by
      have h := congrArg star h11sz
      rwa [star_star, star_zero] at h
    have h21u : star u₂₁ * u₂₁ = 1 := by
      rw [h11z, star_zero, zero_mul, zero_add] at hu1
      exact hu1
    exact ⟨h11z, h22z, h12u, h21u⟩
  · have h11z : u₁₁ = 0 := by
      have h := congrArg star h11sz
      rwa [star_star, star_zero] at h
    have h21u : star u₂₁ * u₂₁ = 1 := by
      rw [h11z, star_zero, zero_mul, zero_add] at hu1
      exact hu1
    have h21ne : star u₂₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h21u; exact zero_ne_one h21u
    have h22z : u₂₂ = 0 := by
      rw [h11z, star_zero, zero_mul, zero_add] at hu12
      exact (mul_eq_zero.mp hu12).resolve_left h21ne
    have h12u : star u₁₂ * u₁₂ = 1 := by
      rw [h22z, star_zero, zero_mul, add_zero] at hu2
      exact hu2
    exact ⟨h11z, h22z, h12u, h21u⟩

/-- Clifford/Spin bivector generator `(i / 2) • (E₁ * E₂)` for anticommuting involutions. -/
noncomputable def spinBivector (E₁ E₂ : A) : A :=
  ((2 : ℂ)⁻¹ * Complex.I) • (E₁ * E₂)

/-- Even-Clifford chirality grading `(-i) • (E₁ * E₂)` for a pair of anticommuting involutions. -/
noncomputable def chiralGrading (E₁ E₂ : A) : A :=
  (-Complex.I) • (E₁ * E₂)

theorem isSelfAdjoint_spinBivector {E₁ E₂ : A} (hE₁ : IsSelfAdjoint E₁) (hE₂ : IsSelfAdjoint E₂)
    (hanti : E₁ * E₂ + E₂ * E₁ = 0) : IsSelfAdjoint (spinBivector E₁ E₂) := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  have h2s : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
  change star (((2 : ℂ)⁻¹ * Complex.I) • (E₁ * E₂)) = ((2 : ℂ)⁻¹ * Complex.I) • (E₁ * E₂)
  rw [star_smul, star_mul, h2s, Complex.star_def, Complex.conj_I, star_mul, hE₁.star_eq,
    hE₂.star_eq, h21, smul_neg, ← neg_smul]
  congr 1
  ring

theorem spinBivector_sq {E₁ E₂ : A} (h1 : E₁ * E₁ = 1) (h2 : E₂ * E₂ = 1)
    (hanti : E₁ * E₂ + E₂ * E₁ = 0) :
    spinBivector E₁ E₂ * spinBivector E₁ E₂ = ((4 : ℂ)⁻¹) • (1 : A) := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  have hprod : (E₁ * E₂) * (E₁ * E₂) = -(1 : A) := by
    calc
      (E₁ * E₂) * (E₁ * E₂) = E₁ * (E₂ * E₁) * E₂ := by simp only [mul_assoc]
      _ = E₁ * (-(E₁ * E₂)) * E₂ := by rw [h21]
      _ = -((E₁ * E₁) * (E₂ * E₂)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(1 : A) := by rw [h1, h2, mul_one]
  simp only [spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul, hprod, smul_neg]
  rw [← neg_smul]
  congr 1
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -(((2 : ℂ)⁻¹ * Complex.I) * ((2 : ℂ)⁻¹ * Complex.I))
      = -((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (Complex.I * Complex.I)) := by ring
    _ = (4 : ℂ)⁻¹ := by rw [hi]; norm_num

/-- Shared-index `so(d)` / `spin(d)` Lie bracket `[S₁₂, S₂₃] = i • S₁₃` for three pairwise
anticommuting involutions. -/
theorem spinBivector_comm_shared {E₁ E₂ E₃ : A} (h2 : E₂ * E₂ = 1)
    (h12 : E₁ * E₂ + E₂ * E₁ = 0) (h23 : E₂ * E₃ + E₃ * E₂ = 0) (h13 : E₁ * E₃ + E₃ * E₁ = 0) :
    adOp (spinBivector E₁ E₂) (spinBivector E₂ E₃) = Complex.I • spinBivector E₁ E₃ := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right h12
  have h32 : E₃ * E₂ = -(E₂ * E₃) := eq_neg_of_add_eq_zero_right h23
  have h31 : E₃ * E₁ = -(E₁ * E₃) := eq_neg_of_add_eq_zero_right h13
  have hL : (E₁ * E₂) * (E₂ * E₃) = E₁ * E₃ := by
    calc
      (E₁ * E₂) * (E₂ * E₃) = E₁ * (E₂ * E₂) * E₃ := by simp only [mul_assoc]
      _ = E₁ * E₃ := by rw [h2, mul_one]
  have hR : (E₂ * E₃) * (E₁ * E₂) = -(E₁ * E₃) := by
    calc
      (E₂ * E₃) * (E₁ * E₂) = E₂ * (E₃ * E₁) * E₂ := by simp only [mul_assoc]
      _ = -(E₂ * E₁ * E₃ * E₂) := by rw [h31]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = E₁ * E₂ * (E₃ * E₂) := by rw [h21]; simp only [neg_mul, neg_neg, mul_assoc]
      _ = -(E₁ * (E₂ * E₂) * E₃) := by rw [h32]; simp only [mul_neg, mul_assoc]
      _ = -(E₁ * E₃) := by rw [h2, mul_one]
  rw [adOp_apply]
  simp only [spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul, hL, hR, smul_neg,
    sub_neg_eq_add, ← add_smul]
  congr 1
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    ((2 : ℂ)⁻¹ * Complex.I) * ((2 : ℂ)⁻¹ * Complex.I) +
        ((2 : ℂ)⁻¹ * Complex.I) * ((2 : ℂ)⁻¹ * Complex.I)
      = (2 : ℂ) * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) * (Complex.I * Complex.I) := by ring
    _ = Complex.I * ((2 : ℂ)⁻¹ * Complex.I) := by
      have h1 : Complex.I * ((2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ * (Complex.I * Complex.I) := by
        ring
      rw [h1, hi]
      norm_num

/-- Disjoint-index `so(d)` / `spin(d)` commutativity `[S₁₂, S₃₄] = 0` for four pairwise
anticommuting Clifford generators. -/
theorem spinBivector_comm_disjoint {E₁ E₂ E₃ E₄ : A}
    (h13 : E₁ * E₃ + E₃ * E₁ = 0) (h14 : E₁ * E₄ + E₄ * E₁ = 0)
    (h23 : E₂ * E₃ + E₃ * E₂ = 0) (h24 : E₂ * E₄ + E₄ * E₂ = 0) :
    Commute (spinBivector E₁ E₂) (spinBivector E₃ E₄) := by
  have h31 : E₃ * E₁ = -(E₁ * E₃) := eq_neg_of_add_eq_zero_right h13
  have h41 : E₄ * E₁ = -(E₁ * E₄) := eq_neg_of_add_eq_zero_right h14
  have h32 : E₃ * E₂ = -(E₂ * E₃) := eq_neg_of_add_eq_zero_right h23
  have h42 : E₄ * E₂ = -(E₂ * E₄) := eq_neg_of_add_eq_zero_right h24
  have hcomm : (E₃ * E₄) * (E₁ * E₂) = (E₁ * E₂) * (E₃ * E₄) := by
    calc
      (E₃ * E₄) * (E₁ * E₂) = E₃ * (E₄ * E₁) * E₂ := by simp only [mul_assoc]
      _ = -(E₃ * E₁ * (E₄ * E₂)) := by rw [h41]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = E₃ * E₁ * (E₂ * E₄) := by rw [h42]; simp only [mul_neg, neg_neg, mul_assoc]
      _ = -(E₁ * (E₃ * E₂) * E₄) := by rw [h31]; simp only [neg_mul, mul_assoc]
      _ = (E₁ * E₂) * (E₃ * E₄) := by rw [h32]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  change spinBivector E₁ E₂ * spinBivector E₃ E₄ = spinBivector E₃ E₄ * spinBivector E₁ E₂
  simp only [spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul, hcomm]

theorem isSelfAdjoint_chiralGrading {E₁ E₂ : A} (hE₁ : IsSelfAdjoint E₁) (hE₂ : IsSelfAdjoint E₂)
    (hanti : E₁ * E₂ + E₂ * E₁ = 0) : IsSelfAdjoint (chiralGrading E₁ E₂) := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  change star ((-Complex.I) • (E₁ * E₂)) = (-Complex.I) • (E₁ * E₂)
  rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_mul, hE₁.star_eq,
    hE₂.star_eq, h21, smul_neg, ← neg_smul]

theorem chiralGrading_sq {E₁ E₂ : A} (h1 : E₁ * E₁ = 1) (h2 : E₂ * E₂ = 1)
    (hanti : E₁ * E₂ + E₂ * E₁ = 0) : chiralGrading E₁ E₂ * chiralGrading E₁ E₂ = 1 := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  have hprod : (E₁ * E₂) * (E₁ * E₂) = -(1 : A) := by
    calc
      (E₁ * E₂) * (E₁ * E₂) = E₁ * (E₂ * E₁) * E₂ := by simp only [mul_assoc]
      _ = E₁ * (-(E₁ * E₂)) * E₂ := by rw [h21]
      _ = -((E₁ * E₁) * (E₂ * E₂)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(1 : A) := by rw [h1, h2, mul_one]
  simp only [chiralGrading, smul_mul_assoc, mul_smul_comm, smul_smul, hprod, smul_neg, neg_mul,
    mul_neg, neg_neg, Complex.I_mul_I, neg_one_smul, neg_neg]

theorem chiralGrading_anticommute_left {E₁ E₂ : A} (hanti : E₁ * E₂ + E₂ * E₁ = 0) :
    chiralGrading E₁ E₂ * E₁ + E₁ * chiralGrading E₁ E₂ = 0 := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  simp only [chiralGrading, smul_mul_assoc, mul_smul_comm, ← smul_add]
  have h0 : E₁ * E₂ * E₁ + E₁ * (E₁ * E₂) = 0 := by
    rw [mul_assoc E₁ E₂ E₁, h21, mul_neg, ← mul_assoc, neg_add_cancel]
  rw [h0, smul_zero]

theorem chiralGrading_anticommute_right {E₁ E₂ : A} (hanti : E₁ * E₂ + E₂ * E₁ = 0) :
    chiralGrading E₁ E₂ * E₂ + E₂ * chiralGrading E₁ E₂ = 0 := by
  have h21 : E₂ * E₁ = -(E₁ * E₂) := eq_neg_of_add_eq_zero_right hanti
  simp only [chiralGrading, smul_mul_assoc, mul_smul_comm, ← smul_add]
  have h0 : E₁ * E₂ * E₂ + E₂ * (E₁ * E₂) = 0 := by
    rw [← mul_assoc E₂ E₁ E₂, h21, neg_mul, add_neg_cancel]
  rw [h0, smul_zero]

theorem commute_chiralGrading_spinBivector (E₁ E₂ : A) :
    Commute (chiralGrading E₁ E₂) (spinBivector E₁ E₂) := by
  change chiralGrading E₁ E₂ * spinBivector E₁ E₂ = spinBivector E₁ E₂ * chiralGrading E₁ E₂
  simp only [chiralGrading, spinBivector, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

end GeneralUnifiedAlgebra

section StateCovariantUnifiedFieldTheory

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem posMap_mul_eq_zero_of_purity_zero {ω : A →ₚ[ℂ] ℂ} {R : A} (hR : IsSelfAdjoint R)
    (hpur : purity ω R = 0) (δ : A) : ω (R * δ) = 0 := by
  have hcs := gns_cauchy_schwarz ω R δ
  rw [hR.star_eq] at hcs
  have hp : (ω (R * R)).re = purity ω R := by
    unfold purity
    rw [hR.star_eq]
  rw [hp, hpur, zero_mul] at hcs
  have hnorm0 : ‖ω (R * δ)‖ = 0 := by
    nlinarith [sq_nonneg ‖ω (R * δ)‖, norm_nonneg (ω (R * δ))]
  exact norm_eq_zero.mp hnorm0

/-- State-covariant coupled matter–gauge action `ymAction ω X Y + g * (expectation ω ρ Y).re`. -/
noncomputable def unifiedAction (ω : A →ₚ[ℂ] ℂ) (g : ℝ) (ρ X Y : A) : ℝ :=
  ymAction ω X Y + g * (expectation ω ρ Y).re

/-- Simultaneous centralizer unitary gauge invariance of `unifiedAction ω`. -/
theorem unifiedAction_unitary_conj {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (g : ℝ) (ρ X Y : A) :
    unifiedAction ω g (U * ρ * star U) (U * X * star U) (U * Y * star U) =
      unifiedAction ω g ρ X Y := by
  have hexp : expectation ω (U * ρ * star U) (U * Y * star U) = expectation ω ρ Y := by
    change ω ((U * ρ * star U) * (U * Y * star U)) = ω (ρ * Y)
    have hmul : (U * ρ * star U) * (U * Y * star U) = U * (ρ * Y) * star U := by
      simp only [mul_assoc]
      rw [← mul_assoc (star U) U, hU, one_mul]
    rw [hmul, posMap_unitary_conj hU_cent hU]
  simp only [unifiedAction, ymAction_unitary_conj hU_cent hU, hexp]

/-- Simultaneous centralizer gauge invariance of `unifiedAction ω` under inhomogeneous connection
transformations `gaugeTransform`. -/
theorem unifiedAction_gaugeTransform {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (g : ℝ) (ρ D₁ D₂ a₁ a₂ : A) :
    unifiedAction ω g (U * ρ * star U)
      (D₁ + gaugeTransform D₁ U a₁) (D₂ + gaugeTransform D₂ U a₂) =
      unifiedAction ω g ρ (D₁ + a₁) (D₂ + a₂) := by
  rw [add_gaugeTransform, add_gaugeTransform, unifiedAction_unitary_conj hU_cent hU]

/-- Dynamical conservation of `unifiedAction ω` along coupled centralizer Schrödinger matter
evolution and Heisenberg field evolution. -/
theorem unifiedAction_heisenberg_schrodinger {ω : A →ₚ[ℂ] ℂ} {H : A}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (t : ℝ) (g : ℝ) (ρ X Y : A) :
    unifiedAction ω g (schrodingerEvol H (-t) ρ)
      (heisenbergEvol H hH t X) (heisenbergEvol H hH t Y) =
      unifiedAction ω g ρ X Y := by
  have hU_cent : unitaryEvol H t ∈ stateCentralizer ω := unitaryEvol_mem_stateCentralizer hH_cent t
  have hU : star (unitaryEvol H t) * unitaryEvol H t = 1 := star_unitaryEvol_mul_self hH t
  have hρ : schrodingerEvol H (-t) ρ = unitaryEvol H t * ρ * star (unitaryEvol H t) := by
    rw [schrodingerEvol, neg_neg, star_unitaryEvol hH]
  have hX : heisenbergEvol H hH t X = unitaryEvol H t * X * star (unitaryEvol H t) := by
    rw [heisenbergEvol_apply, star_unitaryEvol hH]
  have hY : heisenbergEvol H hH t Y = unitaryEvol H t * Y * star (unitaryEvol H t) := by
    rw [heisenbergEvol_apply, star_unitaryEvol hH]
  rw [hρ, hX, hY, unifiedAction_unitary_conj hU_cent hU]

/-- Differential conservation of `unifiedAction ω` along coupled centralizer Schrödinger–Heisenberg
evolution. -/
theorem hasDerivAt_unifiedAction_coupledEvol {ω : A →ₚ[ℂ] ℂ} {H : A}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (g : ℝ) (ρ X Y : A) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ unifiedAction ω g (schrodingerEvol H (-s) ρ)
        (heisenbergEvol H hH s X) (heisenbergEvol H hH s Y)) 0 t := by
  have hconst :
      (fun s : ℝ ↦ unifiedAction ω g (schrodingerEvol H (-s) ρ)
        (heisenbergEvol H hH s X) (heisenbergEvol H hH s Y)) =
        fun _ ↦ unifiedAction ω g ρ X Y := by
    funext s
    exact unifiedAction_heisenberg_schrodinger hH_cent hH s g ρ X Y
  rw [hconst]
  exact hasDerivAt_const t (unifiedAction ω g ρ X Y)

/-- Isometry of `spectralDist ω` along coupled centralizer Heisenberg–Schrödinger evolution. -/
theorem spectralDist_coupledEvol {ω : A →ₚ[ℂ] ℂ} {H : A} (hH_cent : H ∈ stateCentralizer ω)
    (hH : IsSelfAdjoint H) (t : ℝ) (D ρ₁ ρ₂ : A) :
    spectralDist ω (heisenbergEvol H hH t D)
      (schrodingerEvol H (-t) ρ₁) (schrodingerEvol H (-t) ρ₂) =
      spectralDist ω D ρ₁ ρ₂ := by
  have hU_cent : unitaryEvol H t ∈ stateCentralizer ω := unitaryEvol_mem_stateCentralizer hH_cent t
  have hU1 : star (unitaryEvol H t) * unitaryEvol H t = 1 := star_unitaryEvol_mul_self hH t
  have hU2 : unitaryEvol H t * star (unitaryEvol H t) = 1 := unitaryEvol_mul_star_self hH t
  have hD : heisenbergEvol H hH t D = unitaryEvol H t * D * star (unitaryEvol H t) := by
    rw [heisenbergEvol_apply, star_unitaryEvol hH]
  have h1 : schrodingerEvol H (-t) ρ₁ = unitaryEvol H t * ρ₁ * star (unitaryEvol H t) := by
    rw [schrodingerEvol, neg_neg, star_unitaryEvol hH]
  have h2 : schrodingerEvol H (-t) ρ₂ = unitaryEvol H t * ρ₂ * star (unitaryEvol H t) := by
    rw [schrodingerEvol, neg_neg, star_unitaryEvol hH]
  rw [hD, h1, h2, spectralDist_unitary_conj hU_cent hU1 hU2]

/-- First variation of `unifiedAction ω g ρ X (Y + t • δa)` at `t = 0` for
`X ∈ stateCentralizer ω`. -/
theorem hasDerivAt_unifiedAction_field {ω : A →ₚ[ℂ] ℂ} (g : ℝ) {ρ X Y δa : A}
    (hX_cent : X ∈ stateCentralizer ω) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hδ : IsSelfAdjoint δa) :
    HasDerivAt (fun t : ℝ ↦ unifiedAction ω g ρ X (Y + (t : ℂ) • δa))
      (ω ((ymCurrent X Y + (g : ℂ) • ρ) * δa)).re 0 := by
  have hlin : ∀ t : ℝ,
      (expectation ω ρ (Y + (t : ℂ) • δa)).re = (expectation ω ρ Y).re + t * (ω (ρ * δa)).re := by
    intro t
    change (ω (ρ * (Y + (t : ℂ) • δa))).re = _
    rw [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  have hfun : (fun t : ℝ ↦ unifiedAction ω g ρ X (Y + (t : ℂ) • δa)) =
      fun t : ℝ ↦ ymAction ω X (Y + (t : ℂ) • δa) +
        (g * (expectation ω ρ Y).re + (g * (ω (ρ * δa)).re) * t) := by
    funext t
    simp only [unifiedAction, hlin]
    ring
  rw [hfun]
  have hd_ym := hasDerivAt_ymAction_right hX_cent hX hY hδ
  have hd_mat : HasDerivAt
      (fun t : ℝ ↦ g * (expectation ω ρ Y).re + (g * (ω (ρ * δa)).re) * t)
      (0 + (g * (ω (ρ * δa)).re) * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (g * (expectation ω ρ Y).re)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (g * (ω (ρ * δa)).re))
  have hderiv_eq : (ω (ymCurrent X Y * δa)).re + (0 + g * (ω (ρ * δa)).re * 1) =
      (ω ((ymCurrent X Y + (g : ℂ) • ρ) * δa)).re := by
    rw [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  convert hd_ym.add hd_mat using 1
  exact hderiv_eq.symm

/-- For `X ∈ stateCentralizer ω`, `purity ω (ymCurrent X Y + (g : ℂ) • ρ) = 0` holds if and only if
`unifiedAction ω g ρ X (Y + t • δa)` is stationary at `t = 0` under every self-adjoint `δa`. -/
theorem purity_sourced_ym_eq_zero_iff_stationary {ω : A →ₚ[ℂ] ℂ} (g : ℝ) {ρ X Y : A}
    (hX_cent : X ∈ stateCentralizer ω) (hρ : IsSelfAdjoint ρ) (hX : IsSelfAdjoint X)
    (hY : IsSelfAdjoint Y) :
    purity ω (ymCurrent X Y + (g : ℂ) • ρ) = 0 ↔
      ∀ δa : A, IsSelfAdjoint δa →
        HasDerivAt (fun t : ℝ ↦ unifiedAction ω g ρ X (Y + (t : ℂ) • δa)) 0 0 := by
  let R : A := ymCurrent X Y + (g : ℂ) • ρ
  have hR_sa : IsSelfAdjoint R := by
    change star (ymCurrent X Y + (g : ℂ) • ρ) = ymCurrent X Y + (g : ℂ) • ρ
    rw [star_add, star_smul, (isSelfAdjoint_ymCurrent hX hY).star_eq, hρ.star_eq,
      Complex.star_def, Complex.conj_ofReal]
  constructor
  · intro hpur0 δa hδ
    have hd := hasDerivAt_unifiedAction_field g (ρ := ρ) hX_cent hX hY hδ
    have hvac0 : ω (R * δa) = 0 := posMap_mul_eq_zero_of_purity_zero hR_sa hpur0 δa
    change HasDerivAt (fun t : ℝ ↦ unifiedAction ω g ρ X (Y + (t : ℂ) • δa)) (ω (R * δa)).re 0 at hd
    rwa [hvac0, Complex.zero_re] at hd
  · intro hstat
    have hd1 := hasDerivAt_unifiedAction_field g (ρ := ρ) hX_cent hX hY hR_sa
    have hd2 := hstat R hR_sa
    have hre0 : (ω (R * R)).re = 0 := hd1.unique hd2
    unfold purity
    rwa [hR_sa.star_eq]

/-- Every source `J` solving `ymCurrent X Y + (g : ℂ) • J = 0` with `X ∈ stateCentralizer ω` and
`g ≠ 0` must have zero net charge `ω J = 0` (closed-universe Gauss's law). -/
theorem gauss_law_closed_universe {ω : A →ₚ[ℂ] ℂ} {g : ℝ} (hg : g ≠ 0) {J X Y : A}
    (hX_cent : X ∈ stateCentralizer ω) (hsol : ymCurrent X Y + (g : ℂ) • J = 0) :
    ω J = 0 := by
  have hω := congrArg ω hsol
  rw [map_add, posMap_ymCurrent hX_cent, zero_add, map_smul, smul_eq_mul, map_zero] at hω
  exact (mul_eq_zero.mp hω).resolve_left (Complex.ofReal_ne_zero.mpr hg)

/-- No density state `IsDensityState ω ρ` can act as an unscreened monopole source for
`ymCurrent X Y + (g : ℂ) • ρ = 0` with `X ∈ stateCentralizer ω` and `g ≠ 0`. -/
theorem no_monopole_density_source {ω : A →ₚ[ℂ] ℂ} {g : ℝ} (hg : g ≠ 0) {ρ X : A}
    (hX_cent : X ∈ stateCentralizer ω) (hρ : IsDensityState ω ρ) (Y : A) :
    ymCurrent X Y + (g : ℂ) • ρ ≠ 0 := by
  intro hsol
  have h0 : ω ρ = 0 := gauss_law_closed_universe hg hX_cent hsol
  rw [hρ.posMap_eq_one] at h0
  exact one_ne_zero h0

omit [StarOrderedRing A] in
/-- Local gauge fields supported on orthogonal projections (`P * Q = 0`) have zero mutual
Yang–Mills action. -/
theorem ymAction_eq_zero_of_orthogonal_proj (ω : A →ₚ[ℂ] ℂ) {P Q X Y : A}
    (hP : IsProjection P) (hQ : IsProjection Q) (horth : P * Q = 0)
    (hX : X ∈ localizedSubalgebra P hP) (hY : Y ∈ localizedSubalgebra Q hQ) :
    ymAction ω X Y = 0 :=
  ymAction_eq_zero_of_commute ω (localizedSubalgebra_subset_algComplement hP hQ horth hX Y hY).symm

/-- Non-abelian Yang–Mills field strength directly lower-bounds Robertson–Heisenberg quantum
uncertainty in every positive centralizer density state `ρ ∈ stateCentralizer ω`. -/
theorem uncertainty_lower_bound_by_fieldStrength {ω : A →ₚ[ℂ] ℂ} {ρ X Y : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    ‖expectation ω ρ (fieldStrength X Y)‖ ^ 2 ≤
      4 * stateVariance (densityPosMap ω ρ hρ_cent hρ) X *
        stateVariance (densityPosMap ω ρ hρ_cent hρ) Y := by
  have hnorm : ‖expectation ω ρ (fieldStrength X Y)‖ = ‖expectation ω ρ (X * Y - Y * X)‖ := by
    change ‖ω (ρ * (Complex.I • (X * Y - Y * X)))‖ = ‖ω (ρ * (X * Y - Y * X))‖
    rw [mul_smul_comm, map_smul, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
  rw [hnorm]
  exact density_robertson_heisenberg_uncertainty hρ_cent hρ hX hY

omit [StarOrderedRing A] in
/-- Any non-commuting pair `(X, Y)` lower-bounds `spectralDist ω X` inversely by its non-abelian
field-strength norm `‖fieldStrength X Y‖`. -/
theorem spectralDist_lower_bound_by_fieldStrength (ω : A →ₚ[ℂ] ℂ) (X Y ρ₁ ρ₂ : A)
    (hF : fieldStrength X Y ≠ 0) :
    ENNReal.ofReal (‖ω ((ρ₁ - ρ₂) * Y)‖ / ‖fieldStrength X Y‖) ≤ spectralDist ω X ρ₁ ρ₂ := by
  have hnorm : ‖fieldStrength X Y‖ = lipNorm X Y := by
    simp only [fieldStrength, lipNorm, norm_smul, Complex.norm_I, one_mul]
  have hlip : lipNorm X Y ≠ 0 := by
    rw [← hnorm]
    exact norm_ne_zero_iff.mpr hF
  rw [hnorm]
  exact ofReal_div_lipNorm_le_spectralDist ω X ρ₁ ρ₂ Y hlip

/-- Skew-adjointness of `adOp X` under `ω` whenever `X ∈ stateCentralizer ω`. -/
theorem posMap_adOp_skew {ω : A →ₚ[ℂ] ℂ} {X : A} (hX_cent : X ∈ stateCentralizer ω) (Y Z : A) :
    ω (Z * adOp X Y) + ω (adOp X Z * Y) = 0 := by
  simp only [adOp_apply, mul_sub, sub_mul, map_sub]
  have h1 : ω (Z * (X * Y)) = ω ((Z * X) * Y) := by rw [mul_assoc]
  have h2 : ω (Z * (Y * X)) = ω ((X * Z) * Y) := by
    rw [← mul_assoc, ← hX_cent (Z * Y), ← mul_assoc]
  rw [h1, h2]
  abel

/-- For `X, Y ∈ stateCentralizer ω`, `ymCurrent X Y` is `ω`-orthogonal to `fieldStrength X Y`. -/
theorem posMap_fieldStrength_mul_ymCurrent {ω : A →ₚ[ℂ] ℂ} {X Y : A}
    (hX_cent : X ∈ stateCentralizer ω) (hY_cent : Y ∈ stateCentralizer ω) :
    ω (fieldStrength X Y * ymCurrent X Y) = 0 := by
  let F : A := fieldStrength X Y
  have hF_cent : F ∈ stateCentralizer ω :=
    SMulMemClass.smul_mem Complex.I (sub_mem (mul_mem hX_cent hY_cent) (mul_mem hY_cent hX_cent))
  change ω (F * ((-Complex.I) • (X * F - F * X))) = 0
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_sub, map_sub, ← mul_assoc,
    ← hF_cent (F * X), ← mul_assoc, sub_self, mul_zero]

/-- For any solution of `ymCurrent X Y + (g : ℂ) • ρ = 0` with `X, Y ∈ stateCentralizer ω` and
`g ≠ 0`, `expectation ω ρ (fieldStrength X Y) = 0` (on-shell Ward identity). -/
theorem expectation_fieldStrength_eq_zero_of_sourced_ym {ω : A →ₚ[ℂ] ℂ} {g : ℝ} (hg : g ≠ 0)
    {ρ X Y : A} (hX_cent : X ∈ stateCentralizer ω) (hY_cent : Y ∈ stateCentralizer ω)
    (hsol : ymCurrent X Y + (g : ℂ) • ρ = 0) :
    expectation ω ρ (fieldStrength X Y) = 0 := by
  have hF_cent : fieldStrength X Y ∈ stateCentralizer ω :=
    SMulMemClass.smul_mem Complex.I (sub_mem (mul_mem hX_cent hY_cent) (mul_mem hY_cent hX_cent))
  have hρ : (g : ℂ) • ρ = -ymCurrent X Y := eq_neg_of_add_eq_zero_right hsol
  have hmul : (g : ℂ) * ω (ρ * fieldStrength X Y) = 0 := by
    calc
      (g : ℂ) * ω (ρ * fieldStrength X Y)
        = ω (((g : ℂ) • ρ) * fieldStrength X Y) := by
          rw [smul_mul_assoc, map_smul, smul_eq_mul]
      _ = -ω (fieldStrength X Y * ymCurrent X Y) := by
          rw [hρ, neg_mul, map_neg, ← hF_cent (ymCurrent X Y)]
      _ = 0 := by rw [posMap_fieldStrength_mul_ymCurrent hX_cent hY_cent, neg_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hg)

/-- Yang–Mills action expressed as the difference between product purity and quartic overlap for
self-adjoint centralizer operators `X, Y ∈ stateCentralizer ω`. -/
theorem ymAction_eq_purity_sub_quartic {ω : A →ₚ[ℂ] ℂ} {X Y : A}
    (hX_cent : X ∈ stateCentralizer ω) (hY_cent : Y ∈ stateCentralizer ω)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    ymAction ω X Y = purity ω (X * Y) - (ω (X * Y * X * Y)).re := by
  have hF : purity ω (fieldStrength X Y) =
      2 * (purity ω (X * Y) - (ω (X * Y * X * Y)).re) := by
    have hsq : star (fieldStrength X Y) * fieldStrength X Y =
        -(X * Y - Y * X) * (X * Y - Y * X) := by
      rw [(isSelfAdjoint_fieldStrength hX hY).star_eq, fieldStrength, adOp_apply, smul_mul_assoc,
        mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, neg_mul]
    have hexp : -(X * Y - Y * X) * (X * Y - Y * X) =
        X * (Y * Y) * X + Y * (X * X) * Y - X * Y * X * Y - Y * X * Y * X := by
      noncomm_ring
    have hω1 : ω (X * (Y * Y) * X) = ω (star (X * Y) * (X * Y)) := by
      rw [star_mul, hX.star_eq, hY.star_eq, ← mul_assoc X Y Y, mul_assoc (X * Y) Y X,
        (mul_mem hX_cent hY_cent) (Y * X)]
    have hω2 : ω (Y * (X * X) * Y) = ω (star (X * Y) * (X * Y)) := by
      rw [star_mul, hX.star_eq, hY.star_eq, ← mul_assoc Y X X, mul_assoc (Y * X) X Y]
    have hω3 : ω (Y * X * Y * X) = ω (X * Y * X * Y) := by
      rw [← hX_cent (Y * X * Y), ← mul_assoc, ← mul_assoc]
    have hω_eq : ω (star (fieldStrength X Y) * fieldStrength X Y) =
        2 * ω (star (X * Y) * (X * Y)) - 2 * ω (X * Y * X * Y) := by
      rw [hsq, hexp, map_sub, map_sub, map_add, hω1, hω2, hω3]
      ring
    change (ω (star (fieldStrength X Y) * fieldStrength X Y)).re = _
    rw [hω_eq, Complex.sub_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    change 2 * purity ω (X * Y) - 2 * (ω (X * Y * X * Y)).re = _
    ring
  rw [ymAction, hF]
  ring

/-- State-covariant Chamseddine–Connes quartic spectral action
`c₂ * purity ω D + c₄ * purity ω (D ^ 2)` on a Dirac operator `D : A`. -/
noncomputable def spectralAction (ω : A →ₚ[ℂ] ℂ) (c₂ c₄ : ℝ) (D : A) : ℝ :=
  c₂ * purity ω D + c₄ * purity ω (D ^ 2)

/-- Centralizer unitary gauge invariance of `spectralAction ω`. -/
theorem spectralAction_unitary_conj {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (c₂ c₄ : ℝ) (D : A) :
    spectralAction ω c₂ c₄ (U * D * star U) = spectralAction ω c₂ c₄ D := by
  have hsq : (U * D * star U) ^ 2 = U * (D ^ 2) * star U := by
    rw [sq, sq]
    simp only [mul_assoc]
    rw [← mul_assoc (star U) U, hU, one_mul]
  simp only [spectralAction, purity_unitary_conj hU_cent hU, hsq]

/-- Centralizer inhomogeneous gauge invariance of `spectralAction ω` under `gaugeTransform`. -/
theorem spectralAction_gaugeTransform {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (c₂ c₄ : ℝ) (D a : A) :
    spectralAction ω c₂ c₄ (D + gaugeTransform D U a) = spectralAction ω c₂ c₄ (D + a) := by
  rw [add_gaugeTransform, spectralAction_unitary_conj hU_cent hU]

/-- Dynamical conservation of `spectralAction ω` along any centralizer Heisenberg evolution. -/
theorem spectralAction_heisenbergEvol {ω : A →ₚ[ℂ] ℂ} {H : A} (hH_cent : H ∈ stateCentralizer ω)
    (hH : IsSelfAdjoint H) (c₂ c₄ : ℝ) (t : ℝ) (D : A) :
    spectralAction ω c₂ c₄ (heisenbergEvol H hH t D) = spectralAction ω c₂ c₄ D := by
  have hU_cent : unitaryEvol H t ∈ stateCentralizer ω := unitaryEvol_mem_stateCentralizer hH_cent t
  have hU : star (unitaryEvol H t) * unitaryEvol H t = 1 := star_unitaryEvol_mul_self hH t
  have hD : heisenbergEvol H hH t D = unitaryEvol H t * D * star (unitaryEvol H t) := by
    rw [heisenbergEvol_apply, star_unitaryEvol hH]
  rw [hD, spectralAction_unitary_conj hU_cent hU]

/-- First variation of the quartic term `purity ω ((D + t • δD) ^ 2)` at `t = 0` for
`D ∈ stateCentralizer ω`. -/
theorem hasDerivAt_purity_sq_perturb {ω : A →ₚ[ℂ] ℂ} {D δD : A} (hD_cent : D ∈ stateCentralizer ω)
    (hD : IsSelfAdjoint D) (hδ : IsSelfAdjoint δD) :
    HasDerivAt (fun t : ℝ ↦ purity ω ((D + (t : ℂ) • δD) ^ 2)) (4 * (ω (D ^ 3 * δD)).re) 0 := by
  let K : A := D * δD + δD * D
  have hK_sa : IsSelfAdjoint K := by
    change star (D * δD + δD * D) = D * δD + δD * D
    rw [star_add, star_mul, star_mul, hD.star_eq, hδ.star_eq, add_comm]
  have hD2_sa : IsSelfAdjoint (D ^ 2) := hD.pow 2
  have hδ2_sa : IsSelfAdjoint (δD ^ 2) := hδ.pow 2
  have hsq_exp : ∀ t : ℝ,
      (D + (t : ℂ) • δD) ^ 2 = D ^ 2 + (t : ℂ) • K + ((t ^ 2 : ℝ) : ℂ) • (δD ^ 2) := by
    intro t
    simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, K, smul_add,
      ← Complex.ofReal_mul]
    abel
  have hpoly : ∀ t : ℝ,
      purity ω ((D + (t : ℂ) • δD) ^ 2) =
        purity ω (D ^ 2 + (t : ℂ) • K) +
          (2 * (ω ((D ^ 2 + (t : ℂ) • K) * δD ^ 2)).re) * t ^ 2 +
          purity ω (δD ^ 2) * (t ^ 2) ^ 2 := by
    intro t
    have hsa_lin : IsSelfAdjoint (D ^ 2 + (t : ℂ) • K) := by
      change star (D ^ 2 + (t : ℂ) • K) = D ^ 2 + (t : ℂ) • K
      rw [star_add, star_smul, hD2_sa.star_eq, hK_sa.star_eq, Complex.star_def, Complex.conj_ofReal]
    rw [hsq_exp t, purity_perturb_eq ω hsa_lin hδ2_sa (t ^ 2)]
  have hfun : (fun t : ℝ ↦ purity ω ((D + (t : ℂ) • δD) ^ 2)) =
      fun t : ℝ ↦
        purity ω (D ^ 2 + (t : ℂ) • K) +
          ((2 * (ω (D ^ 2 * δD ^ 2)).re) * t ^ 2 +
            (2 * (ω (K * δD ^ 2)).re) * t ^ 3 +
            purity ω (δD ^ 2) * t ^ 4) := by
    funext t
    rw [hpoly t, add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hfun]
  have hd_lin := hasDerivAt_purity_perturb ω hD2_sa hK_sa
  have hω_K : ω (D ^ 2 * K) = 2 * ω (D ^ 3 * δD) := by
    have hD3 : D ^ 2 * (D * δD) = D ^ 3 * δD := by rw [← mul_assoc, ← pow_succ]
    have hD2δD : ω (D ^ 2 * (δD * D)) = ω (D ^ 3 * δD) := by
      rw [← mul_assoc, ← hD_cent (D ^ 2 * δD), ← mul_assoc, ← pow_succ']
    dsimp only [K]
    rw [mul_add, map_add, hD3, hD2δD, two_mul]
  have hd_lin' : HasDerivAt (fun t : ℝ ↦ purity ω (D ^ 2 + (t : ℂ) • K))
      (4 * (ω (D ^ 3 * δD)).re) 0 := by
    rw [hω_K, Complex.mul_re] at hd_lin
    refine hd_lin.congr_deriv ?_
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    ring
  have hd_t2 : HasDerivAt (fun t : ℝ ↦ (2 * (ω (D ^ 2 * δD ^ 2)).re) * t ^ 2)
      ((2 * (ω (D ^ 2 * δD ^ 2)).re) * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_mul _
  have hd_t3 : HasDerivAt (fun t : ℝ ↦ (2 * (ω (K * δD ^ 2)).re) * t ^ 3)
      ((2 * (ω (K * δD ^ 2)).re) * (3 * (0 : ℝ) ^ (3 - 1))) 0 :=
    (hasDerivAt_pow 3 (0 : ℝ)).const_mul _
  have hd_t4 : HasDerivAt (fun t : ℝ ↦ purity ω (δD ^ 2) * t ^ 4)
      (purity ω (δD ^ 2) * (4 * (0 : ℝ) ^ (4 - 1))) 0 :=
    (hasDerivAt_pow 4 (0 : ℝ)).const_mul _
  have hd_tail := (hd_t2.add hd_t3).add hd_t4
  convert hd_lin'.add hd_tail using 1
  simp

/-- First variation of `spectralAction ω c₂ c₄ (D + t • δD)` at `t = 0` for
`D ∈ stateCentralizer ω`. -/
theorem hasDerivAt_spectralAction {ω : A →ₚ[ℂ] ℂ} (c₂ c₄ : ℝ) {D δD : A}
    (hD_cent : D ∈ stateCentralizer ω) (hD : IsSelfAdjoint D) (hδ : IsSelfAdjoint δD) :
    HasDerivAt (fun t : ℝ ↦ spectralAction ω c₂ c₄ (D + (t : ℂ) • δD))
      (ω (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) * δD)).re 0 := by
  have hd1 := (hasDerivAt_purity_perturb ω hD hδ).const_mul c₂
  have hd2 := (hasDerivAt_purity_sq_perturb hD_cent hD hδ).const_mul c₄
  have hsum : HasDerivAt (fun t : ℝ ↦ spectralAction ω c₂ c₄ (D + (t : ℂ) • δD))
      (c₂ * (2 * (ω (D * δD)).re) + c₄ * (4 * (ω (D ^ 3 * δD)).re)) 0 :=
    hd1.add hd2
  have hderiv : c₂ * (2 * (ω (D * δD)).re) + c₄ * (4 * (ω (D ^ 3 * δD)).re) =
      (ω (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) * δD)).re := by
    have h2c : (2 * c₂ : ℂ) = ((2 * c₂ : ℝ) : ℂ) := by push_cast; rfl
    have h4c : (4 * c₄ : ℂ) = ((4 * c₄ : ℝ) : ℂ) := by push_cast; rfl
    rw [h2c, h4c, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  exact hsum.congr_deriv hderiv

/-- For `D ∈ stateCentralizer ω`, `D` is stationary for `spectralAction ω c₂ c₄` under all
self-adjoint variations `δD` if and only if
`purity ω ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) = 0`. -/
theorem purity_spectralAction_grad_eq_zero_iff_stationary {ω : A →ₚ[ℂ] ℂ} (c₂ c₄ : ℝ) {D : A}
    (hD_cent : D ∈ stateCentralizer ω) (hD : IsSelfAdjoint D) :
    purity ω ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) = 0 ↔
      ∀ δD : A, IsSelfAdjoint δD →
        HasDerivAt (fun t : ℝ ↦ spectralAction ω c₂ c₄ (D + (t : ℂ) • δD)) 0 0 := by
  let R : A := (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3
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
    have hd := hasDerivAt_spectralAction c₂ c₄ hD_cent hD hδ
    have hω0 : ω (R * δD) = 0 := posMap_mul_eq_zero_of_purity_zero hR_sa hpur0 δD
    change HasDerivAt (fun t : ℝ ↦ spectralAction ω c₂ c₄ (D + (t : ℂ) • δD)) (ω (R * δD)).re 0
      at hd
    rwa [hω0, Complex.zero_re] at hd
  · intro hstat
    have hd1 := hasDerivAt_spectralAction c₂ c₄ hD_cent hD hR_sa
    have hd2 := hstat R hR_sa
    have hre0 : (ω (R * R)).re = 0 := hd1.unique hd2
    unfold purity
    rwa [hR_sa.star_eq]

/-- Coupled Chamseddine–Connes spectral and matter action
`spectralAction ω c₂ c₄ D + g * (expectation ω ρ D).re`. -/
noncomputable def spectralMatterAction (ω : A →ₚ[ℂ] ℂ) (c₂ c₄ g : ℝ) (ρ D : A) : ℝ :=
  spectralAction ω c₂ c₄ D + g * (expectation ω ρ D).re

/-- For `D ∈ stateCentralizer ω`, `D` is stationary for `spectralMatterAction ω c₂ c₄ g ρ` under all
self-adjoint variations `δD` if and only if
`purity ω ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) = 0`. -/
theorem purity_spectralMatter_grad_eq_zero_iff_stationary {ω : A →ₚ[ℂ] ℂ} (c₂ c₄ g : ℝ) {ρ D : A}
    (hD_cent : D ∈ stateCentralizer ω) (hρ : IsSelfAdjoint ρ) (hD : IsSelfAdjoint D) :
    purity ω ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) = 0 ↔
      ∀ δD : A, IsSelfAdjoint δD →
        HasDerivAt (fun t : ℝ ↦ spectralMatterAction ω c₂ c₄ g ρ (D + (t : ℂ) • δD)) 0 0 := by
  have hvar : ∀ δD : A, IsSelfAdjoint δD →
      HasDerivAt (fun t : ℝ ↦ spectralMatterAction ω c₂ c₄ g ρ (D + (t : ℂ) • δD))
        (ω (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) * δD)).re 0 := by
    intro δD hδ
    have hlin : ∀ t : ℝ,
        (expectation ω ρ (D + (t : ℂ) • δD)).re =
          (expectation ω ρ D).re + t * (ω (ρ * δD)).re := by
      intro t
      change (ω (ρ * (D + (t : ℂ) • δD))).re = _
      rw [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    have hfun : (fun t : ℝ ↦ spectralMatterAction ω c₂ c₄ g ρ (D + (t : ℂ) • δD)) =
        fun t : ℝ ↦ spectralAction ω c₂ c₄ (D + (t : ℂ) • δD) +
          (g * (expectation ω ρ D).re + (g * (ω (ρ * δD)).re) * t) := by
      funext t
      simp only [spectralMatterAction, hlin]
      ring
    rw [hfun]
    have hd1 := hasDerivAt_spectralAction c₂ c₄ hD_cent hD hδ
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ g * (expectation ω ρ D).re + (g * (ω (ρ * δD)).re) * t)
        (0 + (g * (ω (ρ * δD)).re) * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (g * (expectation ω ρ D).re)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (g * (ω (ρ * δD)).re))
    have hderiv_eq :
        (ω (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) * δD)).re +
          (0 + g * (ω (ρ * δD)).re * 1) =
        (ω (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) * δD)).re := by
      conv_rhs =>
        rw [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, Complex.add_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    convert hd1.add hd2 using 1
    exact hderiv_eq.symm
  let R : A := (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ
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
    have hω0 : ω (R * δD) = 0 := posMap_mul_eq_zero_of_purity_zero hR_sa hpur0 δD
    change HasDerivAt (fun t : ℝ ↦ spectralMatterAction ω c₂ c₄ g ρ (D + (t : ℂ) • δD))
      (ω (R * δD)).re 0 at hd
    rwa [hω0, Complex.zero_re] at hd
  · intro hstat
    have hd1 := hvar R hR_sa
    have hd2 := hstat R hR_sa
    have hre0 : (ω (R * R)).re = 0 := hd1.unique hd2
    unfold purity
    rwa [hR_sa.star_eq]

/-- In the unbroken phase (`0 < c₂`, `0 ≤ c₄`), every self-adjoint solution of
`(2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 = 0` has `purity ω D = 0`. -/
theorem purity_eq_zero_of_spectralAction_stationary_pos (ω : A →ₚ[ℂ] ℂ) {c₂ c₄ : ℝ} (hc₂ : 0 < c₂)
    (hc₄ : 0 ≤ c₄) {D : A} (hD : IsSelfAdjoint D)
    (hstat : (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 = 0) : purity ω D = 0 := by
  have hmul : ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) * D = 0 := by rw [hstat, zero_mul]
  have hω : (ω (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3) * D)).re = 0 := by
    rw [hmul, map_zero, Complex.zero_re]
  have hD2_sq : star (D ^ 2) * (D ^ 2) = D ^ 3 * D := by
    rw [(hD.pow 2).star_eq, ← pow_add, ← pow_succ]
  have hD_sq : star D * D = D * D := by rw [hD.star_eq]
  have h2c : (2 * c₂ : ℂ) = ((2 * c₂ : ℝ) : ℂ) := by push_cast; rfl
  have h4c : (4 * c₄ : ℂ) = ((4 * c₄ : ℝ) : ℂ) := by push_cast; rfl
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, ← hD_sq, ← hD2_sq, h2c, h4c, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im] at hω
  have hlin : 2 * c₂ * purity ω D + 4 * c₄ * purity ω (D ^ 2) = 0 := by
    change 2 * c₂ * (ω (star D * D)).re - 0 * _ +
      (4 * c₄ * (ω (star (D ^ 2) * (D ^ 2))).re - 0 * _) = 0 at hω
    simpa [purity] using hω
  have hp1 : 0 ≤ purity ω D := purity_nonneg ω D
  have hp2 : 0 ≤ purity ω (D ^ 2) := purity_nonneg ω (D ^ 2)
  nlinarith

omit [StarOrderedRing A] in
/-- Mexican-hat identity completing the square for `spectralAction ω (-2 * c₄ * v ^ 2) c₄` in any
normalized state `ω`. -/
theorem spectralAction_mexicanHat_eq {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (c₄ v : ℝ) {D : A}
    (hD : IsSelfAdjoint D) :
    spectralAction ω (-2 * c₄ * v ^ 2) c₄ D =
      c₄ * purity ω (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) - c₄ * v ^ 4 := by
  have hD2 : IsSelfAdjoint (D ^ 2) := hD.pow 2
  have hsub_sa : IsSelfAdjoint (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) := by
    change star (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) = D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)
    rw [star_sub, star_smul, hD2.star_eq, star_one, Complex.star_def, Complex.conj_ofReal]
  have hpur : purity ω (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) =
      purity ω (D ^ 2) - 2 * v ^ 2 * purity ω D + v ^ 4 := by
    have hsq : star (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) *
        (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) =
        star (D ^ 2) * (D ^ 2) - ((v ^ 2 : ℝ) : ℂ) • (star D * D) -
          ((v ^ 2 : ℝ) : ℂ) • (star D * D) + ((v ^ 4 : ℝ) : ℂ) • (1 : A) := by
      rw [hsub_sa.star_eq, hD2.star_eq, hD.star_eq]
      have hmul : (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) *
          (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) =
          D ^ 2 * D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • D ^ 2 +
            (((v ^ 2 : ℝ) : ℂ) * ((v ^ 2 : ℝ) : ℂ)) • (1 : A) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub,
          smul_smul]
        abel
      rw [hmul, ← Complex.ofReal_mul, show v ^ 2 * v ^ 2 = v ^ 4 from by ring, sq]
    change (ω (star (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) *
      (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)))).re = _
    rw [hsq, map_add, map_sub, map_sub]
    simp only [map_smul, smul_eq_mul, h1, mul_one]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    change purity ω (D ^ 2) - v ^ 2 * purity ω D - v ^ 2 * purity ω D + v ^ 4 = _
    ring
  rw [spectralAction, hpur]
  ring

/-- Global lower bound `-c₄ * v ^ 4` for the Mexican-hat spectral action when `0 ≤ c₄`. -/
theorem spectralAction_mexicanHat_ge {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {c₄ : ℝ} (hc₄ : 0 ≤ c₄)
    (v : ℝ) {D : A} (hD : IsSelfAdjoint D) :
    -c₄ * v ^ 4 ≤ spectralAction ω (-2 * c₄ * v ^ 2) c₄ D := by
  rw [spectralAction_mexicanHat_eq h1 c₄ v hD]
  have hp : 0 ≤ purity ω (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) := purity_nonneg ω _
  nlinarith

omit [StarOrderedRing A] in
/-- Global vacua of the Mexican-hat spectral action (`0 < c₄`) are characterized by vanishing purity
of `D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • 1`. -/
theorem spectralAction_mexicanHat_eq_min_iff_purity_zero {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {c₄ : ℝ} (hc₄ : 0 < c₄) (v : ℝ) {D : A} (hD : IsSelfAdjoint D) :
    spectralAction ω (-2 * c₄ * v ^ 2) c₄ D = -c₄ * v ^ 4 ↔
      purity ω (D ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) = 0 := by
  rw [spectralAction_mexicanHat_eq h1 c₄ v hD]
  constructor
  · intro heq; nlinarith
  · intro hp0; rw [hp0]; ring

omit [StarOrderedRing A] in
/-- Every self-adjoint involution `D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` achieves the global minimum
`-c₄ * v ^ 4` of the Mexican-hat spectral action in every normalized state `ω`. -/
theorem spectralAction_mexicanHat_eq_min_of_sq {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (c₄ v : ℝ)
    {D : A} (hD : IsSelfAdjoint D) (hsq : D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) :
    spectralAction ω (-2 * c₄ * v ^ 2) c₄ D = -c₄ * v ^ 4 := by
  rw [spectralAction_mexicanHat_eq h1 c₄ v hD, hsq, sub_self, purity, mul_zero, map_zero,
    Complex.zero_re, mul_zero, zero_sub]
  ring

omit [StarOrderedRing A] in
/-- Fluctuation expansion of the Mexican-hat spectral action around any vacuum
`D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1`. -/
theorem spectralAction_vacuum_fluctuation_eq {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (c₄ v : ℝ)
    {D δD : A} (hD : IsSelfAdjoint D) (hδ : IsSelfAdjoint δD)
    (hvac : D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) (t : ℝ) :
    spectralAction ω (-2 * c₄ * v ^ 2) c₄ (D + (t : ℂ) • δD) =
      -c₄ * v ^ 4 +
        c₄ * purity ω ((t : ℂ) • (D * δD + δD * D) + ((t ^ 2 : ℝ) : ℂ) • (δD ^ 2)) := by
  have hsa : IsSelfAdjoint (D + (t : ℂ) • δD) := by
    change star (D + (t : ℂ) • δD) = D + (t : ℂ) • δD
    rw [star_add, star_smul, hD.star_eq, hδ.star_eq, Complex.star_def, Complex.conj_ofReal]
  rw [spectralAction_mexicanHat_eq h1 c₄ v hsa]
  have hsq : (D + (t : ℂ) • δD) ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A) =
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

omit [StarOrderedRing A] in
/-- Any anticommuting fluctuation (`D * δD + δD * D = 0`, including every infinitesimal gauge mode)
has zero quadratic mass term around a Higgs vacuum. -/
theorem goldstone_mode_quartic_only {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (c₄ v : ℝ) {D δD : A}
    (hD : IsSelfAdjoint D) (hδ : IsSelfAdjoint δD)
    (hvac : D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) (hanti : D * δD + δD * D = 0) (t : ℝ) :
    spectralAction ω (-2 * c₄ * v ^ 2) c₄ (D + (t : ℂ) • δD) =
      -c₄ * v ^ 4 + c₄ * purity ω (δD ^ 2) * t ^ 4 := by
  rw [spectralAction_vacuum_fluctuation_eq h1 c₄ v hD hδ hvac t, hanti, smul_zero, zero_add]
  have hp : purity ω (((t ^ 2 : ℝ) : ℂ) • (δD ^ 2)) = purity ω (δD ^ 2) * t ^ 4 := by
    change (ω (star (((t ^ 2 : ℝ) : ℂ) • (δD ^ 2)) * (((t ^ 2 : ℝ) : ℂ) • (δD ^ 2)))).re = _
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, map_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (t ^ 2 * t ^ 2) * purity ω (δD ^ 2) = _
    ring
  rw [hp]
  ring

omit [StarOrderedRing A] in
/-- Any commuting radial fluctuation (`Commute D δD`) around a Higgs vacuum
`D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` acquires quadratic Higgs mass `4 * v ^ 2 * purity ω δD`. -/
theorem higgs_commuting_mode_mass (ω : A →ₚ[ℂ] ℂ) (v : ℝ) {D δD : A}
    (hD : IsSelfAdjoint D) (hvac : D ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) (hcomm : Commute D δD) :
    purity ω (D * δD + δD * D) = 4 * v ^ 2 * purity ω δD := by
  have hsum : D * δD + δD * D = (2 : ℂ) • (D * δD) := by
    rw [← hcomm.eq, two_smul]
  rw [hsum]
  change (ω (star ((2 : ℂ) • (D * δD)) * ((2 : ℂ) • (D * δD)))).re = _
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

omit [StarOrderedRing A] in
/-- Any matter source `ρ` coupled to a `Ψ`-odd Dirac operator `D` in the spectral-matter equation
(`g ≠ 0`) is `Ψ`-odd and zero-mean in every `Ψ`-invariant state `ω`. -/
theorem aut_odd_source_posMap_eq_zero_of_spectralMatter {ω : A →ₚ[ℂ] ℂ} {Ψ : A ≃⋆ₐ[ℂ] A}
    (hinv : ∀ x : A, ω (Ψ x) = ω x) {c₂ c₄ g : ℝ} (hg : g ≠ 0) {ρ D : A} (hodd : Ψ D = -D)
    (hsol : (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ = 0) :
    Ψ ρ = -ρ ∧ ω ρ = 0 := by
  have hρ := aut_odd_source_of_spectralMatter hg hodd hsol
  exact ⟨hρ, posMap_eq_zero_of_aut_odd hinv hρ⟩

omit [StarOrderedRing A] in
/-- Multiplying `(2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ = 0` by `D` and applying `ω`
relates `purity ω D`, `purity ω (D ^ 2)`, and the matter energy `g * (expectation ω ρ D).re`. -/
theorem virial_spectralMatterAction (ω : A →ₚ[ℂ] ℂ) (c₂ c₄ g : ℝ) {ρ D : A} (hD : IsSelfAdjoint D)
    (hsol : (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ = 0) :
    2 * c₂ * purity ω D + 4 * c₄ * purity ω (D ^ 2) + g * (expectation ω ρ D).re = 0 := by
  have hmul : ((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) * D = 0 := by
    rw [hsol, zero_mul]
  have hω : (ω (((2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ) * D)).re = 0 := by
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
    Complex.ofReal_re, Complex.ofReal_im] at hω
  change 2 * c₂ * purity ω D - 0 * _ + (4 * c₄ * purity ω (D ^ 2) - 0 * _) +
    (g * (expectation ω ρ D).re - 0 * _) = 0 at hω
  linarith

omit [StarOrderedRing A] in
/-- On-shell value of `spectralMatterAction ω`, eliminating the matter-coupling term in favor of
pure spectral invariants. -/
theorem onShell_spectralMatterAction_eq (ω : A →ₚ[ℂ] ℂ) (c₂ c₄ g : ℝ) {ρ D : A}
    (hD : IsSelfAdjoint D) (hsol : (2 * c₂ : ℂ) • D + (4 * c₄ : ℂ) • D ^ 3 + (g : ℂ) • ρ = 0) :
    spectralMatterAction ω c₂ c₄ g ρ D = -c₂ * purity ω D - 3 * c₄ * purity ω (D ^ 2) := by
  have hvir := virial_spectralMatterAction ω c₂ c₄ g hD hsol
  rw [spectralMatterAction, spectralAction]
  linarith

omit [StarOrderedRing A] in
/-- Any gauge mode `Y` anticommuting with a Higgs vacuum `Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` acquires
Higgs kinetic mass `ymAction ω Φ Y = 2 * v ^ 2 * purity ω Y`. -/
theorem higgs_broken_mode_ymAction (ω : A →ₚ[ℂ] ℂ) (v : ℝ) {Φ Y : A} (hΦ : IsSelfAdjoint Φ)
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) (hanti : Φ * Y + Y * Φ = 0) :
    ymAction ω Φ Y = 2 * v ^ 2 * purity ω Y := by
  rw [ymAction, higgs_broken_mode_fieldStrength hanti]
  have hstar : star (2 * Complex.I) = -(2 * Complex.I) := by
    rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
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
  change (1 / 2 : ℝ) * (ω (star ((2 * Complex.I) • (Φ * Y)) * ((2 * Complex.I) • (Φ * Y)))).re = _
  rw [hsq, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  change (1 / 2 : ℝ) * (4 * v ^ 2 * purity ω Y) = _
  ring

omit [StarOrderedRing A] in
/-- Around any Higgs vacuum `Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` (`v ≠ 0`), the covariant Higgs kinetic
action `ymAction ω Φ Y` kills the unbroken component `higgsEvenPart v Φ Y` and assigns mass
`2 * v ^ 2` to the broken component `higgsOddPart v Φ Y`. -/
theorem ymAction_eq_broken_mass (ω : A →ₚ[ℂ] ℂ) {v : ℝ} (hv : v ≠ 0) {Φ : A} (hΦ : IsSelfAdjoint Φ)
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) (Y : A) :
    ymAction ω Φ Y = 2 * v ^ 2 * purity ω (higgsOddPart v Φ Y) := by
  have hF : fieldStrength Φ Y = fieldStrength Φ (higgsOddPart v Φ Y) := by
    have hsplit : fieldStrength Φ Y =
        fieldStrength Φ (higgsEvenPart v Φ Y) + fieldStrength Φ (higgsOddPart v Φ Y) := by
      conv_lhs => rw [← higgsEvenPart_add_oddPart v Φ Y]
      simp only [fieldStrength, map_add, smul_add]
    have h0 : fieldStrength Φ (higgsEvenPart v Φ Y) = 0 :=
      (fieldStrength_eq_zero_iff _ _).mpr (commute_higgsEvenPart hv hvac Y)
    rw [hsplit, h0, zero_add]
  have hact : ymAction ω Φ Y = ymAction ω Φ (higgsOddPart v Φ Y) := by
    rw [ymAction, ymAction, hF]
  rw [hact, higgs_broken_mode_ymAction ω v hΦ hvac (anticommute_higgsOddPart hv hvac Y)]

/-- State-covariant coupled Yang–Mills–Higgs action uniting gauge curvature `ymAction ω X Y`,
covariant Higgs kinetic terms `ymAction ω Φ X + ymAction ω Φ Y`, and the Mexican-hat Higgs
potential. -/
noncomputable def ymHiggsAction (ω : A →ₚ[ℂ] ℂ) (c₄ v : ℝ) (X Y Φ : A) : ℝ :=
  ymAction ω X Y + ymAction ω Φ X + ymAction ω Φ Y + spectralAction ω (-2 * c₄ * v ^ 2) c₄ Φ

/-- Centralizer unitary gauge invariance of `ymHiggsAction ω`. -/
theorem ymHiggsAction_unitary_conj {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (c₄ v : ℝ) (X Y Φ : A) :
    ymHiggsAction ω c₄ v (U * X * star U) (U * Y * star U) (U * Φ * star U) =
      ymHiggsAction ω c₄ v X Y Φ := by
  simp only [ymHiggsAction, ymAction_unitary_conj hU_cent hU,
    spectralAction_unitary_conj hU_cent hU]

/-- Global BPS lower bound `-c₄ * v ^ 4` for `ymHiggsAction ω` when `0 ≤ c₄`. -/
theorem ymHiggsAction_ge {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {c₄ : ℝ} (hc₄ : 0 ≤ c₄) (v : ℝ)
    (X Y : A) {Φ : A} (hΦ : IsSelfAdjoint Φ) :
    -c₄ * v ^ 4 ≤ ymHiggsAction ω c₄ v X Y Φ := by
  have h1' := ymAction_nonneg ω X Y
  have h2 := ymAction_nonneg ω Φ X
  have h3 := ymAction_nonneg ω Φ Y
  have h4 := spectralAction_mexicanHat_ge h1 hc₄ v hΦ
  rw [ymHiggsAction]
  linarith

/-- Global vacua of `ymHiggsAction ω` (`0 < c₄`) are characterized by vanishing gauge and Higgs
kinetic actions together with `purity ω (Φ ^ 2 - ((v ^ 2 : ℝ) : ℂ) • 1) = 0`. -/
theorem ymHiggsAction_eq_min_iff_purity_zero {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {c₄ : ℝ} (hc₄ : 0 < c₄)
    (v : ℝ) (X Y : A) {Φ : A} (hΦ : IsSelfAdjoint Φ) :
    ymHiggsAction ω c₄ v X Y Φ = -c₄ * v ^ 4 ↔
      ymAction ω X Y = 0 ∧ ymAction ω Φ X = 0 ∧ ymAction ω Φ Y = 0 ∧
        purity ω (Φ ^ 2 - ((v ^ 2 : ℝ) : ℂ) • (1 : A)) = 0 := by
  constructor
  · intro heq
    have h1' := ymAction_nonneg ω X Y
    have h2 := ymAction_nonneg ω Φ X
    have h3 := ymAction_nonneg ω Φ Y
    have h4 := spectralAction_mexicanHat_ge h1 hc₄.le v hΦ
    rw [ymHiggsAction] at heq
    have hz1 : ymAction ω X Y = 0 := by linarith
    have hz2 : ymAction ω Φ X = 0 := by linarith
    have hz3 : ymAction ω Φ Y = 0 := by linarith
    have hz4 : spectralAction ω (-2 * c₄ * v ^ 2) c₄ Φ = -c₄ * v ^ 4 := by linarith
    exact ⟨hz1, hz2, hz3, (spectralAction_mexicanHat_eq_min_iff_purity_zero h1 hc₄ v hΦ).mp hz4⟩
  · rintro ⟨hz1, hz2, hz3, hpur⟩
    rw [ymHiggsAction, hz1, hz2, hz3,
      (spectralAction_mexicanHat_eq_min_iff_purity_zero h1 hc₄ v hΦ).mpr hpur]
    ring

omit [StarOrderedRing A] in
/-- Every flat unbroken gauge configuration (`Commute X Y`, `Commute Φ X`, `Commute Φ Y`) with
`Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • 1` achieves the BPS minimum `-c₄ * v ^ 4` of `ymHiggsAction ω`. -/
theorem ymHiggsAction_eq_min_of_flat_unbroken {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (c₄ v : ℝ)
    {X Y Φ : A} (hΦ : IsSelfAdjoint Φ) (hXY : Commute X Y) (hΦX : Commute Φ X) (hΦY : Commute Φ Y)
    (hvac : Φ ^ 2 = ((v ^ 2 : ℝ) : ℂ) • (1 : A)) :
    ymHiggsAction ω c₄ v X Y Φ = -c₄ * v ^ 4 := by
  rw [ymHiggsAction, ymAction_eq_zero_of_commute ω hXY, ymAction_eq_zero_of_commute ω hΦX,
    ymAction_eq_zero_of_commute ω hΦY, spectralAction_mexicanHat_eq_min_of_sq h1 c₄ v hΦ hvac]
  ring

/-- First variation of `ymHiggsAction ω c₄ v X (Y + t • δa) Φ` at `t = 0` for
`X, Φ ∈ stateCentralizer ω`. -/
theorem hasDerivAt_ymHiggsAction_Y {ω : A →ₚ[ℂ] ℂ} (c₄ v : ℝ) {X Y Φ δa : A}
    (hX_cent : X ∈ stateCentralizer ω) (hΦ_cent : Φ ∈ stateCentralizer ω) (hX : IsSelfAdjoint X)
    (hY : IsSelfAdjoint Y) (hΦ : IsSelfAdjoint Φ) (hδ : IsSelfAdjoint δa) :
    HasDerivAt (fun t : ℝ ↦ ymHiggsAction ω c₄ v X (Y + (t : ℂ) • δa) Φ)
      (ω ((ymCurrent X Y + ymCurrent Φ Y) * δa)).re 0 := by
  have hd1 := hasDerivAt_ymAction_right hX_cent hX hY hδ
  have hd2 := hasDerivAt_const (0 : ℝ) (ymAction ω Φ X)
  have hd3 := hasDerivAt_ymAction_right hΦ_cent hΦ hY hδ
  have hd4 := hasDerivAt_const (0 : ℝ) (spectralAction ω (-2 * c₄ * v ^ 2) c₄ Φ)
  have hsum : HasDerivAt (fun t : ℝ ↦ ymHiggsAction ω c₄ v X (Y + (t : ℂ) • δa) Φ)
      (((ω (ymCurrent X Y * δa)).re + 0) + (ω (ymCurrent Φ Y * δa)).re + 0) 0 :=
    ((hd1.add hd2).add hd3).add hd4
  refine hsum.congr_deriv ?_
  rw [add_mul, map_add, Complex.add_re]
  ring

/-- For `X, Φ ∈ stateCentralizer ω`, `purity ω (ymCurrent X Y + ymCurrent Φ Y) = 0` holds if and
only if `ymHiggsAction ω` is stationary under every self-adjoint variation `δa` of `Y`. -/
theorem purity_ymHiggs_grad_eq_zero_iff_stationary {ω : A →ₚ[ℂ] ℂ} (c₄ v : ℝ) {X Y Φ : A}
    (hX_cent : X ∈ stateCentralizer ω) (hΦ_cent : Φ ∈ stateCentralizer ω) (hX : IsSelfAdjoint X)
    (hY : IsSelfAdjoint Y) (hΦ : IsSelfAdjoint Φ) :
    purity ω (ymCurrent X Y + ymCurrent Φ Y) = 0 ↔
      ∀ δa : A, IsSelfAdjoint δa →
        HasDerivAt (fun t : ℝ ↦ ymHiggsAction ω c₄ v X (Y + (t : ℂ) • δa) Φ) 0 0 := by
  let R : A := ymCurrent X Y + ymCurrent Φ Y
  have hR_sa : IsSelfAdjoint R := by
    change star (ymCurrent X Y + ymCurrent Φ Y) = ymCurrent X Y + ymCurrent Φ Y
    rw [star_add, (isSelfAdjoint_ymCurrent hX hY).star_eq, (isSelfAdjoint_ymCurrent hΦ hY).star_eq]
  constructor
  · intro hpur0 δa hδ
    have hd := hasDerivAt_ymHiggsAction_Y c₄ v hX_cent hΦ_cent hX hY hΦ hδ
    have hω0 : ω (R * δa) = 0 := posMap_mul_eq_zero_of_purity_zero hR_sa hpur0 δa
    change HasDerivAt (fun t : ℝ ↦ ymHiggsAction ω c₄ v X (Y + (t : ℂ) • δa) Φ)
      (ω (R * δa)).re 0 at hd
    rwa [hω0, Complex.zero_re] at hd
  · intro hstat
    have hd1 := hasDerivAt_ymHiggsAction_Y c₄ v hX_cent hΦ_cent hX hY hΦ hR_sa
    have hd2 := hstat R hR_sa
    have hre0 : (ω (R * R)).re = 0 := hd1.unique hd2
    unfold purity
    rwa [hR_sa.star_eq]

omit [StarOrderedRing A] in
/-- Any `ω`-preserving `*-algebra` automorphism preserves `ymAction ω`. -/
theorem ymAction_aut_of_invariant {ω : A →ₚ[ℂ] ℂ} {Φ : A ≃⋆ₐ[ℂ] A}
    (hinv : ∀ x : A, ω (Φ x) = ω x) (X Y : A) :
    ymAction ω (Φ X) (Φ Y) = ymAction ω X Y := by
  rw [ymAction, ymAction, ← aut_fieldStrength, purity_aut_of_invariant hinv]

omit [StarOrderedRing A] in
/-- Any `ω`-preserving `*-algebra` automorphism preserves `unifiedAction ω`. -/
theorem unifiedAction_aut_of_invariant {ω : A →ₚ[ℂ] ℂ} {Φ : A ≃⋆ₐ[ℂ] A}
    (hinv : ∀ x : A, ω (Φ x) = ω x) (g : ℝ) (ρ X Y : A) :
    unifiedAction ω g (Φ ρ) (Φ X) (Φ Y) = unifiedAction ω g ρ X Y := by
  have hexp : expectation ω (Φ ρ) (Φ Y) = expectation ω ρ Y := by
    change ω (Φ ρ * Φ Y) = ω (ρ * Y)
    rw [← map_mul Φ, hinv]
  rw [unifiedAction, unifiedAction, ymAction_aut_of_invariant hinv, hexp]

omit [StarOrderedRing A] in
/-- Any `ω`-preserving `*-algebra` automorphism preserves `spectralAction ω`. -/
theorem spectralAction_aut_of_invariant {ω : A →ₚ[ℂ] ℂ} {Φ : A ≃⋆ₐ[ℂ] A}
    (hinv : ∀ x : A, ω (Φ x) = ω x) (c₂ c₄ : ℝ) (D : A) :
    spectralAction ω c₂ c₄ (Φ D) = spectralAction ω c₂ c₄ D := by
  have hD2 : Φ (D ^ 2) = (Φ D) ^ 2 := map_pow Φ D 2
  rw [spectralAction, spectralAction, purity_aut_of_invariant hinv, ← hD2,
    purity_aut_of_invariant hinv]

omit [StarOrderedRing A] in
/-- Any `ω`-preserving `*-algebra` automorphism preserves `spectralMatterAction ω`. -/
theorem spectralMatterAction_aut_of_invariant {ω : A →ₚ[ℂ] ℂ} {Φ : A ≃⋆ₐ[ℂ] A}
    (hinv : ∀ x : A, ω (Φ x) = ω x) (c₂ c₄ g : ℝ) (ρ D : A) :
    spectralMatterAction ω c₂ c₄ g (Φ ρ) (Φ D) = spectralMatterAction ω c₂ c₄ g ρ D := by
  have hexp : expectation ω (Φ ρ) (Φ D) = expectation ω ρ D := by
    change ω (Φ ρ * Φ D) = ω (ρ * D)
    rw [← map_mul Φ, hinv]
  rw [spectralMatterAction, spectralMatterAction, spectralAction_aut_of_invariant hinv, hexp]

omit [StarOrderedRing A] in
/-- Any `ω`-preserving `*-algebra` automorphism preserves `ymHiggsAction ω`. -/
theorem ymHiggsAction_aut_of_invariant {ω : A →ₚ[ℂ] ℂ} {Φ : A ≃⋆ₐ[ℂ] A}
    (hinv : ∀ x : A, ω (Φ x) = ω x) (c₄ v : ℝ) (X Y H : A) :
    ymHiggsAction ω c₄ v (Φ X) (Φ Y) (Φ H) = ymHiggsAction ω c₄ v X Y H := by
  rw [ymHiggsAction, ymHiggsAction, ymAction_aut_of_invariant hinv,
    ymAction_aut_of_invariant hinv, ymAction_aut_of_invariant hinv,
    spectralAction_aut_of_invariant hinv]

omit [StarOrderedRing A] in
/-- If `P` and `Q` are orthogonal projections (`P * Q = 0`) that are mutually uncoupled below `m`
steps of a causal mode `c` (`Φ c = star c`), then any corner-supported observables `P * a * P = a`
and `Q * b * Q = b` have vanishing `fieldStrength`, `ymCurrent`, `ymAction`, and
`causalPropagator Φ c m z` coupling. -/
theorem spacelike_gauge_and_causal_decoupling (ω : A →ₚ[ℂ] ℂ) (Φ : A ≃⋆ₐ[ℂ] A)
    {P Q c a b : A} (hP : IsProjection P) (hQ : IsProjection Q) (horth : P * Q = 0)
    (hc_flip : Φ c = star c) {m : ℕ}
    (hPQ : ∀ r < m, P * c ^ r * Q = 0) (hQP : ∀ r < m, Q * c ^ r * P = 0)
    (ha : P * a * P = a) (hb : Q * b * Q = b) (z : ℂ) :
    fieldStrength a b = 0 ∧
      ymCurrent a b = 0 ∧
      ymAction ω a b = 0 ∧
      a * causalPropagator Φ c m z * b = 0 := by
  have ha_loc : a ∈ localizedSubalgebra P hP := by
    rw [← ha]; exact corner_mem_localizedSubalgebra hP a
  have hb_loc : b ∈ localizedSubalgebra Q hQ := by
    rw [← hb]; exact corner_mem_localizedSubalgebra hQ b
  have hprop : P * causalPropagator Φ c m z * Q = 0 :=
    proj_mul_causalPropagator_eq_zero_of_mutually_uncoupled Φ hP hQ hc_flip hPQ hQP z
  refine ⟨fieldStrength_eq_zero_of_orthogonal_proj hP hQ horth ha_loc hb_loc,
    ymCurrent_eq_zero_of_orthogonal_proj hP hQ horth ha_loc hb_loc,
    ymAction_eq_zero_of_orthogonal_proj ω hP hQ horth ha_loc hb_loc, ?_⟩
  calc
    a * causalPropagator Φ c m z * b
      = (P * a * P) * causalPropagator Φ c m z * (Q * b * Q) := by rw [ha, hb]
    _ = P * a * (P * causalPropagator Φ c m z * Q) * b * Q := by simp only [mul_assoc]
    _ = 0 := by rw [hprop, mul_zero, zero_mul, zero_mul]

/-- Multi-direction Yang–Mills action `∑_{i < n} ∑_{j < n} ymAction ω (X i) (X j)`. -/
noncomputable def multiYmAction (ω : A →ₚ[ℂ] ℂ) (n : ℕ) (X : ℕ → A) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ymAction ω (X i) (X j)

theorem multiYmAction_nonneg (ω : A →ₚ[ℂ] ℂ) (n : ℕ) (X : ℕ → A) :
    0 ≤ multiYmAction ω n X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ymAction_nonneg ω _ _

theorem multiYmAction_unitary_conj {ω : A →ₚ[ℂ] ℂ} {U : A} (hU_cent : U ∈ stateCentralizer ω)
    (hU : star U * U = 1) (n : ℕ) (X : ℕ → A) :
    multiYmAction ω n (fun i ↦ U * X i * star U) = multiYmAction ω n X := by
  unfold multiYmAction
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact ymAction_unitary_conj hU_cent hU (X i) (X j)

omit [StarOrderedRing A] in
/-- Exact quartic scaling `ymAction ω (λ • X) (λ • Y) = λ ^ 4 * ymAction ω X Y`. -/
theorem ymAction_smul (ω : A →ₚ[ℂ] ℂ) (lam : ℝ) (X Y : A) :
    ymAction ω ((lam : ℂ) • X) ((lam : ℂ) • Y) = lam ^ 4 * ymAction ω X Y := by
  have hF : fieldStrength ((lam : ℂ) • X) ((lam : ℂ) • Y) =
      ((lam ^ 2 : ℝ) : ℂ) • fieldStrength X Y := by
    simp only [fieldStrength, adOp_apply, smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub]
    congr 1
    push_cast
    ring
  have hpur : purity ω (((lam ^ 2 : ℝ) : ℂ) • fieldStrength X Y) =
      lam ^ 4 * purity ω (fieldStrength X Y) := by
    change (ω (star (((lam ^ 2 : ℝ) : ℂ) • fieldStrength X Y) *
      (((lam ^ 2 : ℝ) : ℂ) • fieldStrength X Y))).re = _
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, map_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (lam ^ 2 * lam ^ 2) * purity ω (fieldStrength X Y) = _
    ring
  rw [ymAction, ymAction, hF, hpur]
  ring

omit [StarOrderedRing A] in
/-- Exact quartic scaling of `multiYmAction ω n`. -/
theorem multiYmAction_smul (ω : A →ₚ[ℂ] ℂ) (n : ℕ) (lam : ℝ) (X : ℕ → A) :
    multiYmAction ω n (fun i ↦ (lam : ℂ) • X i) = lam ^ 4 * multiYmAction ω n X := by
  unfold multiYmAction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ ymAction_smul ω lam (X i) (X j)

private theorem eq_of_pow_eq_of_pos_ne_one {lam : ℝ} (hpos : 0 < lam) (hne : lam ≠ 1)
    {a b : ℕ} (heq : lam ^ a = lam ^ b) : a = b := by
  have hpow_ne_one : ∀ k : ℕ, lam ^ (k + 1) ≠ 1 := by
    intro k
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : lam ^ (k + 1) < 1 := by
        induction k with
        | zero => simpa using hlt
        | succ k ih =>
          rw [pow_succ]
          nlinarith [pow_pos hpos (k + 1)]
      exact h1.ne
    · have h1 : 1 < lam ^ (k + 1) := by
        induction k with
        | zero => simpa using hgt
        | succ k ih =>
          rw [pow_succ]
          nlinarith
      exact h1.ne'
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hmul : lam ^ a * 1 = lam ^ a * lam ^ (k + 1) := by
      rw [mul_one, ← pow_add]
      simpa [add_assoc] using heq
    have h1 : lam ^ (k + 1) = 1 := (mul_left_cancel₀ (pow_ne_zero a hpos.ne') hmul).symm
    exact absurd h1 (hpow_ne_one k)
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hmul : lam ^ b * lam ^ (k + 1) = lam ^ b * 1 := by
      rw [mul_one, ← pow_add]
      simpa [add_assoc] using heq
    have h1 : lam ^ (k + 1) = 1 := mul_left_cancel₀ (pow_ne_zero b hpos.ne') hmul
    exact absurd h1 (hpow_ne_one k)

omit [StarOrderedRing A] in
/-- Volume-weighted multi-direction Yang–Mills action `(lam ^ D)⁻¹ * multiYmAction ω n (lam • X)`
is scale-invariant (`lam > 0`, `lam ≠ 1`) on any nonzero curvature configuration if and only if
the spacetime dimension is `D = 4`. -/
theorem scaled_multiYmAction_eq_iff_dim_four (ω : A →ₚ[ℂ] ℂ) (n : ℕ) (X : ℕ → A)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1) (D : ℕ)
    (hpos : 0 < multiYmAction ω n X) :
    (lam ^ D)⁻¹ * multiYmAction ω n (fun i ↦ (lam : ℂ) • X i) = multiYmAction ω n X ↔ D = 4 := by
  rw [multiYmAction_smul]
  constructor
  · intro hinv
    have hcoeff : (lam ^ D)⁻¹ * lam ^ 4 = 1 := by
      have hmul : ((lam ^ D)⁻¹ * lam ^ 4) * multiYmAction ω n X = 1 * multiYmAction ω n X := by
        rw [one_mul, mul_assoc]
        exact hinv
      exact mul_right_cancel₀ hpos.ne' hmul
    have hpow : lam ^ 4 = lam ^ D := by
      have h := congrArg (lam ^ D * ·) hcoeff
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero D hlam_pos.ne'), one_mul, mul_one] at h
    exact eq_of_pow_eq_of_pos_ne_one hlam_pos hlam_ne hpow.symm
  · rintro rfl
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hlam_pos.ne'), one_mul]

/-- Every centralizer gauge generator `H` sourced by a Yang–Mills current
(`ymCurrent X Y + g • H = 0`, `g ≠ 0`) induces zero linear phase drift
`(d/dt)|_{t=0} ω (unitaryEvol H t) = 0`. -/
theorem hasDerivAt_posMap_unitaryEvol_zero_of_sourced_ym {ω : A →ₚ[ℂ] ℂ} {g : ℝ} (hg : g ≠ 0)
    {H X Y : A} (hX_cent : X ∈ stateCentralizer ω)
    (hsol : ymCurrent X Y + (g : ℂ) • H = 0) :
    HasDerivAt (fun t : ℝ ↦ ω (unitaryEvol H t)) 0 0 := by
  have hωH : ω H = 0 := gauss_law_closed_universe hg hX_cent hsol
  let Lc : A →L[ℝ] ℂ := (posMapCLM ω).restrictScalars ℝ
  have hd : HasDerivAt (fun t : ℝ ↦ ω (unitaryEvol H t))
      (ω ((Complex.I • H) * unitaryEvol H 0)) 0 :=
    Lc.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_unitaryEvol_left H 0)
  have hval : ω ((Complex.I • H) * unitaryEvol H 0) = 0 := by
    have h0 : unitaryEvol H 0 = 1 := by
      unfold unitaryEvol
      simp
    rw [h0, mul_one, map_smul, smul_eq_mul, hωH, mul_zero]
  rwa [hval] at hd

end StateCovariantUnifiedFieldTheory

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a normalized state `ω` and a nonzero self-adjoint centralizer
fluctuation `J` obeying closed-universe Gauss neutrality `ω J = 0`. -/
theorem exists_neutral_centralizer_fluctuation :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (J : B.Alg),
      ω 1 = 1 ∧ IsSelfAdjoint J ∧ J ≠ 0 ∧ J ∈ stateCentralizer ω ∧ ω J = 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, _, _, Z, hω1, _, _, _, _, hZ_cent, _, _, hZ_sa, _, _, hZsq, _, _, _, _, _, _, _, _,
      _, _, _, _, hωZ⟩
  have hZne : Z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hZsq
    exact zero_ne_one hZsq
  exact ⟨ω, Z, hω1, hZ_sa, hZne, hZ_cent, hωZ⟩

/-- Every `BoundedSystem` simultaneously realizes all four physical pillars across every normalized
state `ω : B.Alg →ₚ[ℂ] ℂ`, without selecting a preferred splitting or state. -/
theorem exists_unified_nontriviality :
    (∃ x y : B.Alg, ¬ Commute x y) ∧
    (∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 → ¬ ∀ x y : B.Alg, ω (x * y) = ω (y * x)) ∧
    ∃ X Y P₁ P₂ : B.Alg,
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsProjection P₁ ∧ IsProjection P₂ ∧ P₁ + P₂ = 1 ∧
      ymCurrent X Y = (4 : ℂ) • Y ∧
      ∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 →
        ymAction ω X Y = 2 ∧
        (1 : ENNReal) ≤ spectralDist ω X ((2 : ℂ) • P₁) ((2 : ℂ) • P₂) ∧
        spectralAction ω (-2) 1 X = -1 := by
  rcases B.exists_pauli_triple with
    ⟨_, _, _, X, Y, Z, _, _, _, _, _, _, hX, hY, hZ, hXsq, hYsq, hZsq, hXY, hZX, hXYanti, _⟩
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
  have hXsq' : X ^ 2 = ((1 ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
    rw [sq, hXsq]
    simp
  have hJ : ymCurrent X Y = (4 : ℂ) • Y := by
    simpa using higgs_broken_mode_ymCurrent 1 hXsq' hXYanti
  refine ⟨B.exists_not_commute,
    fun ω h1 htr ↦ B.not_exists_tracial_linearMap ⟨ω.toLinearMap, h1, htr⟩,
    X, Y, P₁, P₂, hX, hY, hP₁, hP₂, hadd, hJ, fun ω h1 ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ymAction_eq_two_of_fieldStrength_eq_two_smul h1 hZ hZsq (fieldStrength_pauli hX hY hZ hXY)
  · exact one_le_spectralDist_of_involution_diff h1 hZsq hdiff
      (lipNorm_pauli_eq_two hX hY hZ hYsq hZX)
  · have h := spectralAction_mexicanHat_eq_min_of_sq h1 1 1 hX hXsq'
    simpa using h

/-- Every `BoundedSystem` admits a normalized state `ω`, centralizer gauge fields `X, Y`, a neutral
self-adjoint source `J ≠ 0` solving `ymCurrent X Y + J = 0`, and a nontrivial density state `ρ`,
witnessing sourced Yang–Mills stationarity, closed-universe Gauss neutrality, the no-monopole
obstruction, the on-shell Ward identity, unitary and coupled Schrödinger–Heisenberg conservation of
`unifiedAction ω` and `spectralDist ω`, and a nonzero field-strength uncertainty lower bound. -/
theorem exists_coupled_matter_gauge_dynamics :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (X Y J ρ : B.Alg) (hX_sa : IsSelfAdjoint X)
      (hρ_cent : ρ ∈ stateCentralizer ω) (hρ_nn : 0 ≤ ρ),
      ω 1 = 1 ∧
      X ∈ stateCentralizer ω ∧ Y ∈ stateCentralizer ω ∧ IsSelfAdjoint Y ∧
      IsSelfAdjoint J ∧ J ≠ 0 ∧ ω J = 0 ∧
      ymCurrent X Y + (1 : ℂ) • J = 0 ∧
      expectation ω J (fieldStrength X Y) = 0 ∧
      (∀ δa : B.Alg, star δa = δa →
        HasDerivAt (fun t : ℝ ↦ unifiedAction ω 1 J X (Y + (t : ℂ) • δa)) 0 0) ∧
      IsDensityState ω ρ ∧ ρ ≠ 1 ∧
      (∀ Y' : B.Alg, ymCurrent X Y' + (1 : ℂ) • ρ ≠ 0) ∧
      ‖expectation ω ρ (fieldStrength X Y)‖ ^ 2 = 4 ∧
      4 ≤ 4 * stateVariance (densityPosMap ω ρ hρ_cent hρ_nn) X *
        stateVariance (densityPosMap ω ρ hρ_cent hρ_nn) Y ∧
      innerDeriv X ρ ≠ 0 ∧
      ∀ t : ℝ,
        unifiedAction ω 1 (schrodingerEvol X (-t) ρ)
          (heisenbergEvol X hX_sa t X) (heisenbergEvol X hX_sa t Y) =
          unifiedAction ω 1 ρ X Y ∧
        HasDerivAt
          (fun s : ℝ ↦ unifiedAction ω 1 (schrodingerEvol X (-s) ρ)
            (heisenbergEvol X hX_sa s X) (heisenbergEvol X hX_sa s Y)) 0 t ∧
        spectralDist ω (heisenbergEvol X hX_sa t X)
          (schrodingerEvol X (-t) ρ) (schrodingerEvol X (-t) 1) =
          spectralDist ω X ρ 1 := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, hX_cent, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, hXYanti, _, _, _, _, _, _, _, hωX, hωY, hωZ⟩
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2s : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
  let P : B.Alg := ((2 : ℂ)⁻¹) • (1 + Z)
  let ρ : B.Alg := (2 : ℂ) • P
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
  have hρ_eq : ρ = 1 + Z := by
    simp only [ρ, P, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hρ_ds : IsDensityState ω ρ := isDensityState_scaled_proj hP hP_cent (by norm_num) hωP
  have hρ_ne1 : ρ ≠ 1 := by
    intro h1
    rw [hρ_eq] at h1
    have hZ0 : Z = 0 := add_eq_left.mp h1
    have h0 : Z * Z = 0 := by rw [hZ0, zero_mul]
    rw [hZsq] at h0
    exact one_ne_zero h0
  have hXsq' : X ^ 2 = ((1 ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
    rw [sq, hXsq]
    simp
  have hJ_cur : ymCurrent X Y = (4 : ℂ) • Y := by
    simpa using higgs_broken_mode_ymCurrent 1 hXsq' hXYanti
  let J : B.Alg := (-4 : ℂ) • Y
  have hJ_sa : IsSelfAdjoint J := by
    change star ((-4 : ℂ) • Y) = (-4 : ℂ) • Y
    rw [star_smul, hY_sa.star_eq, star_neg]
    have h4 : star (4 : ℂ) = (4 : ℂ) := by
      rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
    rw [h4]
  have hY_ne : Y ≠ 0 := by
    intro h0
    have h1 : Y * Y = 0 := by rw [h0, zero_mul]
    rw [hYsq] at h1
    exact one_ne_zero h1
  have hJ_ne : J ≠ 0 := by
    intro h0
    exact hY_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hsol : ymCurrent X Y + ((1 : ℝ) : ℂ) • J = 0 := by
    rw [hJ_cur, Complex.ofReal_one, one_smul]
    dsimp only [J]
    rw [← add_smul]
    norm_num
  have hωJ : ω J = 0 := gauss_law_closed_universe (by norm_num : (1 : ℝ) ≠ 0) hX_cent hsol
  have hward : expectation ω J (fieldStrength X Y) = 0 :=
    expectation_fieldStrength_eq_zero_of_sourced_ym (by norm_num : (1 : ℝ) ≠ 0) hX_cent hY_cent hsol
  have hstat : ∀ δa : B.Alg, star δa = δa →
      HasDerivAt (fun t : ℝ ↦ unifiedAction ω 1 J X (Y + (t : ℂ) • δa)) 0 0 := by
    have hpur0 : purity ω (ymCurrent X Y + ((1 : ℝ) : ℂ) • J) = 0 := by
      rw [hsol]
      simp [purity]
    exact (purity_sourced_ym_eq_zero_iff_stationary 1 hX_cent hJ_sa hX_sa hY_sa).mp hpur0
  have hnomon : ∀ Y' : B.Alg, ymCurrent X Y' + (1 : ℂ) • ρ ≠ 0 := fun Y' ↦ by
    simpa using no_monopole_density_source (by norm_num : (1 : ℝ) ≠ 0) hX_cent hρ_ds Y'
  have hF : fieldStrength X Y = (2 : ℂ) • Z := fieldStrength_pauli hX_sa hY_sa hZ_sa hXY
  have hexpF : expectation ω ρ (fieldStrength X Y) = 2 := by
    change ω (ρ * fieldStrength X Y) = 2
    rw [hρ_eq, hF, mul_smul_comm, add_mul, one_mul, hZsq, map_smul, map_add, hωZ, hω1, zero_add,
      smul_eq_mul, mul_one]
  have hnormF : ‖expectation ω ρ (fieldStrength X Y)‖ ^ 2 = 4 := by
    rw [hexpF, Complex.norm_ofNat]
    norm_num
  have hunc : 4 ≤ 4 * stateVariance (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1) X *
      stateVariance (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1) Y := by
    have h := uncertainty_lower_bound_by_fieldStrength hρ_ds.1 hρ_ds.2.1 hX_sa hY_sa
    rwa [hnormF] at h
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hcomm_XZ : X * Z - Z * X = ((2 : ℂ) * Complex.I) • Y := by
    rw [hXZ, hZX, neg_smul, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  have hd_ρ : innerDeriv X ρ ≠ 0 := by
    have heq : innerDeriv X ρ = innerDeriv X Z := by
      rw [hρ_eq, map_add, innerDeriv_one, zero_add]
    rw [heq]
    intro h0
    rw [innerDeriv_apply, hcomm_XZ, smul_smul] at h0
    have hc : Complex.I * ((2 : ℂ) * Complex.I) = -2 := by
      calc
        Complex.I * ((2 : ℂ) * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc] at h0
    exact hY_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  refine ⟨ω, X, Y, J, ρ, hX_sa, hρ_ds.1, hρ_ds.2.1, hω1, hX_cent, hY_cent, hY_sa, hJ_sa, hJ_ne,
    hωJ, ?_, hward, hstat, hρ_ds, hρ_ne1, hnomon, hnormF, hunc, hd_ρ, fun t ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa using hsol
  · exact unifiedAction_heisenberg_schrodinger hX_cent hX_sa t 1 ρ X Y
  · exact hasDerivAt_unifiedAction_coupledEvol hX_cent hX_sa 1 ρ X Y t
  · exact spectralDist_coupledEvol hX_cent hX_sa t X ρ 1

/-- For every `n ≥ 2`, `B` admits an orthogonal local net `P` of size `n` carrying non-abelian local
gauge fields `H i, X i ∈ localizedSubalgebra (P i)` inside every region `i < n` whose
`fieldStrength`, `ymCurrent`, and local `gaugeTransform` remain localized in `P i` while all
cross-region `fieldStrength`, `ymCurrent`, and `ymAction` vanish identically for `i ≠ j`. -/
theorem exists_spacelike_gauge_decoupling (n : ℕ) (hn : 2 ≤ n) :
    ∃ (P : ℕ → B.Alg) (hP : ∀ i < n, IsProjection (P i)) (H X : ℕ → B.Alg),
      (∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0) ∧
      ∑ i ∈ Finset.range n, P i = 1 ∧
      (∀ i (hi : i < n),
        H i ∈ localizedSubalgebra (P i) (hP i hi) ∧
        X i ∈ localizedSubalgebra (P i) (hP i hi) ∧
        fieldStrength (H i) (X i) ≠ 0 ∧
        fieldStrength (H i) (X i) ∈ localizedSubalgebra (P i) (hP i hi) ∧
        ymCurrent (H i) (X i) ∈ localizedSubalgebra (P i) (hP i hi) ∧
        ∀ t : ℝ, gaugeTransform (H i) (unitaryEvol (H i) t) (X i) ∈
          localizedSubalgebra (P i) (hP i hi)) ∧
      (∀ i < n, ∀ j < n, i ≠ j →
        fieldStrength (H i) (X j) = 0 ∧
        ymCurrent (H i) (X j) = 0 ∧
        ∀ ω : B.Alg →ₚ[ℂ] ℂ, ymAction ω (H i) (X j) = 0) := by
  rcases B.exists_local_net_dynamics n hn with
    ⟨P, hP, H, X, _, horth, hsum, hloc, hevol, _⟩
  refine ⟨P, hP, H, X, horth, hsum, fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · rcases hloc i hi with ⟨hHi, hXi, _, hnc⟩
    refine ⟨hHi, hXi, ?_,
      fieldStrength_mem_localizedSubalgebra (hP i hi) hHi hXi,
      ymCurrent_mem_localizedSubalgebra (hP i hi) hHi hXi,
      fun t ↦ gaugeTransform_mem_localizedSubalgebra (hP i hi) hHi (hevol i hi t).1 hXi⟩
    intro h0
    exact hnc ((fieldStrength_eq_zero_iff (H i) (X i)).mp h0).eq
  · exact ⟨fieldStrength_eq_zero_of_orthogonal_proj (hP i hi) (hP j hj) (horth i hi j hj hij)
        (hloc i hi).1 (hloc j hj).2.1,
      ymCurrent_eq_zero_of_orthogonal_proj (hP i hi) (hP j hj) (horth i hi j hj hij)
        (hloc i hi).1 (hloc j hj).2.1,
      fun ω ↦ ymAction_eq_zero_of_orthogonal_proj ω (hP i hi) (hP j hj) (horth i hi j hj hij)
        (hloc i hi).1 (hloc j hj).2.1⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, a `Ψ`-odd centralizer Higgs vacuum `D`
(`D ^ 2 = 1`) minimizing the Mexican-hat spectral action at `-1`, an anticommuting massless
Goldstone mode `δG` with purely quartic fluctuation `-1 + t ^ 4`, a commuting radial Higgs mode `δH`
with quadratic mass `4`, and a `Ψ`-odd zero-mean matter source `ρ_src` solving the coupled
spectral–matter equation with virial elimination `spectralMatterAction ω 1 1 1 ρ_src D = -4`. -/
theorem exists_spectral_action_higgs_and_goldstone_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (Ψ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (D δG δH ρ_src : B.Alg),
      ω 1 = 1 ∧
      (∀ x : B.Alg, ω (Ψ x) = ω x) ∧
      D ∈ stateCentralizer ω ∧ IsSelfAdjoint D ∧ Ψ D = -D ∧ D ^ 2 = (1 : B.Alg) ∧
      IsSelfAdjoint δG ∧ δG ≠ 0 ∧ D * δG + δG * D = 0 ∧
      IsSelfAdjoint δH ∧ δH ≠ 0 ∧ Commute D δH ∧
      spectralAction ω (-2) 1 D = -1 ∧
      (∀ t : ℝ, spectralAction ω (-2) 1 (D + (t : ℂ) • δG) = -1 + t ^ 4) ∧
      purity ω (D * δH + δH * D) = 4 ∧
      IsSelfAdjoint ρ_src ∧ ρ_src ≠ 0 ∧ Ψ ρ_src = -ρ_src ∧ ω ρ_src = 0 ∧
      (2 * 1 : ℂ) • D + (4 * 1 : ℂ) • D ^ 3 + (1 : ℂ) • ρ_src = 0 ∧
      2 * 1 * purity ω D + 4 * 1 * purity ω (D ^ 2) + 1 * (expectation ω ρ_src D).re = 0 ∧
      spectralMatterAction ω 1 1 1 ρ_src D = -4 ∧
      (∀ δD : B.Alg, star δD = δD →
        HasDerivAt (fun t : ℝ ↦ spectralMatterAction ω 1 1 1 ρ_src (D + (t : ℂ) • δD)) 0 0) := by
  rcases B.exists_pauli_triple with
    ⟨ω, flipAut, _, X, _, Z, hω1, hωflip, _, _, _, hZ_cent, hX_sa, _, hZ_sa,
      hXsq, _, hZsq, _, _, _, hZXanti, _, _, hflipZ, _, _, _, _, _, hωZ⟩
  have hZsq_pow : Z ^ 2 = (1 : B.Alg) := by rw [sq, hZsq]
  have hZvac : Z ^ 2 = ((1 ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by simp [hZsq_pow]
  have hX_ne : X ≠ 0 := by
    intro h0
    have h1 : X * X = 0 := by rw [h0, zero_mul]
    rw [hXsq] at h1
    exact one_ne_zero h1
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have h1 : Z * Z = 0 := by rw [h0, zero_mul]
    rw [hZsq] at h1
    exact one_ne_zero h1
  have hmin : spectralAction ω (-2) 1 Z = -1 := by
    simpa using spectralAction_mexicanHat_eq_min_of_sq hω1 1 1 hZ_sa hZvac
  have hpur_X2 : purity ω (X ^ 2) = 1 := by
    unfold purity
    rw [sq, hXsq, star_one, mul_one, hω1, Complex.one_re]
  have hpur_Z : purity ω Z = 1 := by
    unfold purity
    rw [hZ_sa.star_eq, hZsq, hω1, Complex.one_re]
  have hpur_Z2 : purity ω (Z ^ 2) = 1 := by
    unfold purity
    rw [hZsq_pow, star_one, mul_one, hω1, Complex.one_re]
  have hgold : ∀ t : ℝ, spectralAction ω (-2) 1 (Z + (t : ℂ) • X) = -1 + t ^ 4 := fun t ↦ by
    have h := goldstone_mode_quartic_only hω1 1 1 hZ_sa hX_sa hZvac hZXanti t
    rw [hpur_X2] at h
    simpa using h
  have hhiggs_mass : purity ω (Z * Z + Z * Z) = 4 := by
    have h := higgs_commuting_mode_mass ω 1 hZ_sa hZvac (Commute.refl Z)
    rw [hpur_Z] at h
    simpa using h
  let ρ_src : B.Alg := (-6 : ℂ) • Z
  have hρ_sa : IsSelfAdjoint ρ_src := by
    change star ((-6 : ℂ) • Z) = (-6 : ℂ) • Z
    rw [star_smul, hZ_sa.star_eq, star_neg]
    have h6 : star (6 : ℂ) = (6 : ℂ) := by
      rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
    rw [h6]
  have hρ_ne : ρ_src ≠ 0 := by
    intro h0
    exact hZ_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hZ3 : Z ^ 3 = Z := by
    rw [pow_succ, hZsq_pow, one_mul]
  have hsol : (2 * (1 : ℝ) : ℂ) • Z + (4 * (1 : ℝ) : ℂ) • Z ^ 3 + ((1 : ℝ) : ℂ) • ρ_src = 0 := by
    rw [hZ3]
    dsimp only [ρ_src]
    rw [smul_smul, ← add_smul, ← add_smul]
    have hc : (2 * (1 : ℝ) : ℂ) + (4 * (1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * (-6 : ℂ) = 0 := by norm_num
    rw [hc, zero_smul]
  have hpar := aut_odd_source_posMap_eq_zero_of_spectralMatter hωflip (by norm_num : (1 : ℝ) ≠ 0)
    hflipZ hsol
  have hvir := virial_spectralMatterAction ω 1 1 1 hZ_sa hsol
  have honshell : spectralMatterAction ω 1 1 1 ρ_src Z = -4 := by
    rw [onShell_spectralMatterAction_eq ω 1 1 1 hZ_sa hsol, hpur_Z, hpur_Z2]
    norm_num
  have hstat : ∀ δD : B.Alg, star δD = δD →
      HasDerivAt (fun t : ℝ ↦ spectralMatterAction ω 1 1 1 ρ_src (Z + (t : ℂ) • δD)) 0 0 := by
    have hpur0 : purity ω ((2 * (1 : ℝ) : ℂ) • Z + (4 * (1 : ℝ) : ℂ) • Z ^ 3 +
        ((1 : ℝ) : ℂ) • ρ_src) = 0 := by
      rw [hsol]
      simp [purity]
    exact (purity_spectralMatter_grad_eq_zero_iff_stationary 1 1 1 hZ_cent hρ_sa hZ_sa).mp hpur0
  refine ⟨ω, flipAut, Z, X, Z, ρ_src, hω1, hωflip, hZ_cent, hZ_sa, hflipZ, hZsq_pow,
    hX_sa, hX_ne, hZXanti, hZ_sa, hZ_ne, Commute.refl Z, hmin, hgold, hhiggs_mass,
    hρ_sa, hρ_ne, hpar.1, hpar.2, ?_, hvir, honshell, hstat⟩
  simpa using hsol

/-- Every `BoundedSystem` admits a normalized state `ω`, a centralizer Higgs vacuum `Φ`
(`Φ ^ 2 = 1`) with chiral projections `P₁ = higgsPosProj 1 Φ` and `P₂ = higgsNegProj 1 Φ`, and
non-commuting gauge fields `X, Y` witnessing unbroken/broken splitting via `binaryPinch`, Proca
mass generation `ymAction ω Φ (X + Φ) = 2`, a stationary BPS vacuum `(P₁, P₂, Φ)` achieving
`ymHiggsAction ω 1 1 P₁ P₂ Φ = -1`, and a strictly excited broken configuration with
`ymHiggsAction ω 1 1 X Y Φ = 5` invariant under centralizer unitary conjugation. -/
theorem exists_ym_higgs_bps_and_proca_mass_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (X Y Φ U : B.Alg),
      ω 1 = 1 ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Φ ∧ Φ ∈ stateCentralizer ω ∧
      Φ ^ 2 = (1 : B.Alg) ∧
      U ∈ stateCentralizer ω ∧ star U * U = 1 ∧ U ≠ 1 ∧
      IsProjection (higgsPosProj 1 Φ) ∧
      higgsPosProj 1 Φ + higgsNegProj 1 Φ = 1 ∧
      higgsPosProj 1 Φ * higgsNegProj 1 Φ = 0 ∧
      higgsEvenPart 1 Φ (X + Φ) = binaryPinch (higgsPosProj 1 Φ) (X + Φ) ∧
      higgsEvenPart 1 Φ (X + Φ) = Φ ∧
      higgsOddPart 1 Φ (X + Φ) = X ∧
      ymAction ω Φ (X + Φ) = 2 ∧
      ymHiggsAction ω 1 1 (higgsPosProj 1 Φ) (higgsNegProj 1 Φ) Φ = -1 ∧
      (∀ δa : B.Alg, star δa = δa →
        HasDerivAt (fun t : ℝ ↦
          ymHiggsAction ω 1 1 (higgsPosProj 1 Φ) (higgsNegProj 1 Φ + (t : ℂ) • δa) Φ) 0 0) ∧
      ymHiggsAction ω 1 1 X Y Φ = 5 ∧
      ymHiggsAction ω 1 1 (U * X * star U) (U * Y * star U) (U * Φ * star U) =
        ymHiggsAction ω 1 1 X Y Φ := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, _, hY_cent, hZ_cent, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, _, hZXanti, _, _, _, _, _, _, _, hωY, _⟩
  have hZsq_pow : Z ^ 2 = (1 : B.Alg) := by rw [sq, hZsq]
  have hZvac : Z ^ 2 = ((1 ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by simp [hZsq_pow]
  have hU1 : star Y * Y = 1 := by rw [hY_sa.star_eq, hYsq]
  have hU_ne : Y ≠ 1 := by
    intro h1
    have h := congrArg ω h1
    rw [hωY, hω1] at h
    exact zero_ne_one h
  have hP₁ : IsProjection (higgsPosProj 1 Z) :=
    isProjection_higgsPosProj (by norm_num) hZ_sa hZvac
  have hP₁_cent : higgsPosProj 1 Z ∈ stateCentralizer ω := by
    unfold higgsPosProj
    exact SMulMemClass.smul_mem _ (add_mem (one_mem _) (SMulMemClass.smul_mem _ hZ_cent))
  have hP₂_sa : IsSelfAdjoint (higgsNegProj 1 Z) := by
    change star ((2⁻¹ : ℂ) • (1 - (((1 : ℝ)⁻¹ : ℝ) : ℂ) • Z)) =
      (2⁻¹ : ℂ) • (1 - (((1 : ℝ)⁻¹ : ℝ) : ℂ) • Z)
    have h2s : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
      rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
    rw [star_smul, h2s, star_sub, star_one, star_smul, hZ_sa.star_eq, Complex.star_def,
      Complex.conj_ofReal]
  have hP₁_P₂ : higgsPosProj 1 Z * higgsNegProj 1 Z = 0 :=
    higgsPosProj_mul_negProj (by norm_num) hZvac
  have hP₂_P₁ : higgsNegProj 1 Z * higgsPosProj 1 Z = 0 := by
    have h := congrArg star hP₁_P₂
    simpa [star_mul, hP₁.2.star_eq, hP₂_sa.star_eq] using h
  have hcomm_P : Commute (higgsPosProj 1 Z) (higgsNegProj 1 Z) := by
    change higgsPosProj 1 Z * higgsNegProj 1 Z = higgsNegProj 1 Z * higgsPosProj 1 Z
    rw [hP₁_P₂, hP₂_P₁]
  have hcomm_ZP₁ : Commute Z (higgsPosProj 1 Z) := by
    change Z * ((2⁻¹ : ℂ) • (1 + (((1 : ℝ)⁻¹ : ℝ) : ℂ) • Z)) =
      ((2⁻¹ : ℂ) • (1 + (((1 : ℝ)⁻¹ : ℝ) : ℂ) • Z)) * Z
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
  have hcomm_ZP₂ : Commute Z (higgsNegProj 1 Z) := by
    change Z * ((2⁻¹ : ℂ) • (1 - (((1 : ℝ)⁻¹ : ℝ) : ℂ) • Z)) =
      ((2⁻¹ : ℂ) • (1 - (((1 : ℝ)⁻¹ : ℝ) : ℂ) • Z)) * Z
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul]
  have hZXZ : Z * X * Z = -X := by
    have hXZ : X * Z = -(Z * X) := by
      calc
        X * Z = (Z * X + X * Z) - Z * X := by abel
        _ = -(Z * X) := by rw [hZXanti, zero_sub]
    calc
      Z * X * Z = Z * (X * Z) := by rw [mul_assoc]
      _ = Z * (-(Z * X)) := by rw [hXZ]
      _ = -((Z * Z) * X) := by rw [mul_neg, mul_assoc]
      _ = -X := by rw [hZsq, one_mul]
  have hZZZ : Z * Z * Z = Z := by rw [hZsq, one_mul]
  have heven : higgsEvenPart 1 Z (X + Z) = Z := by
    simp only [higgsEvenPart, one_pow, inv_one, Complex.ofReal_one, one_smul, mul_add, add_mul,
      hZXZ, hZZZ]
    have hsum : X + Z + (-X + Z) = (2 : ℂ) • Z := by rw [two_smul]; abel
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hodd : higgsOddPart 1 Z (X + Z) = X := by
    simp only [higgsOddPart, one_pow, inv_one, Complex.ofReal_one, one_smul, mul_add, add_mul,
      hZXZ, hZZZ]
    have hsub : X + Z - (-X + Z) = (2 : ℂ) • X := by rw [two_smul]; abel
    rw [hsub, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hpur_X : purity ω X = 1 := by
    unfold purity
    rw [hX_sa.star_eq, hXsq, hω1, Complex.one_re]
  have hproca : ymAction ω Z (X + Z) = 2 := by
    rw [ymAction_eq_broken_mass ω (by norm_num : (1 : ℝ) ≠ 0) hZ_sa hZvac (X + Z), hodd, hpur_X]
    norm_num
  have hbps : ymHiggsAction ω 1 1 (higgsPosProj 1 Z) (higgsNegProj 1 Z) Z = -1 := by
    simpa using ymHiggsAction_eq_min_of_flat_unbroken hω1 1 1 hZ_sa hcomm_P hcomm_ZP₁ hcomm_ZP₂
      hZvac
  have hbps_stat : ∀ δa : B.Alg, star δa = δa →
      HasDerivAt (fun t : ℝ ↦
        ymHiggsAction ω 1 1 (higgsPosProj 1 Z) (higgsNegProj 1 Z + (t : ℂ) • δa) Z) 0 0 := by
    have hJ1 : ymCurrent (higgsPosProj 1 Z) (higgsNegProj 1 Z) = 0 := by
      simp [ymCurrent, (fieldStrength_eq_zero_iff _ _).mpr hcomm_P]
    have hJ2 : ymCurrent Z (higgsNegProj 1 Z) = 0 := by
      simp [ymCurrent, (fieldStrength_eq_zero_iff _ _).mpr hcomm_ZP₂]
    have hpur0 : purity ω (ymCurrent (higgsPosProj 1 Z) (higgsNegProj 1 Z) +
        ymCurrent Z (higgsNegProj 1 Z)) = 0 := by
      rw [hJ1, hJ2, add_zero]
      simp [purity]
    exact (purity_ymHiggs_grad_eq_zero_iff_stationary 1 1 hP₁_cent hZ_cent hP₁.2 hP₂_sa hZ_sa).mp
      hpur0
  have hact_XY : ymAction ω X Y = 2 :=
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hZ_sa hZsq
      (fieldStrength_pauli hX_sa hY_sa hZ_sa hXY)
  have hact_ZX : ymAction ω Z X = 2 :=
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hY_sa hYsq
      (fieldStrength_pauli hZ_sa hX_sa hY_sa hZX)
  have hZY : Z * Y = Complex.I • X := by
    calc
      Z * Y = (Complex.I • (X * Y)) * Y := by
        rw [hXY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      _ = Complex.I • (X * (Y * Y)) := by rw [smul_mul_assoc, mul_assoc]
      _ = Complex.I • X := by rw [hYsq, mul_one]
  have hYZ : Y * Z = (-Complex.I) • X := by
    have h := congrArg star hZY
    rw [star_mul, hY_sa.star_eq, hZ_sa.star_eq, star_smul, hX_sa.star_eq, Complex.star_def,
      Complex.conj_I] at h
    exact h
  have hact_ZY : ymAction ω Z Y = 2 := by
    rw [ymAction_symm]
    exact ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hX_sa hXsq
      (fieldStrength_pauli hY_sa hZ_sa hX_sa hYZ)
  have hspec_Z : spectralAction ω (-2) 1 Z = -1 := by
    simpa using spectralAction_mexicanHat_eq_min_of_sq hω1 1 1 hZ_sa hZvac
  have hexc : ymHiggsAction ω 1 1 X Y Z = 5 := by
    rw [ymHiggsAction, hact_XY, hact_ZX, hact_ZY]
    have hsp : spectralAction ω (-2 * 1 * 1 ^ 2) 1 Z = -1 := by simpa using hspec_Z
    rw [hsp]
    norm_num
  exact ⟨ω, X, Y, Z, Y, hω1, hX_sa, hY_sa, hZ_sa, hZ_cent, hZsq_pow, hY_cent, hU1, hU_ne,
    hP₁, higgsPosProj_add_negProj 1 Z, hP₁_P₂,
    higgsEvenPart_eq_binaryPinch 1 Z (X + Z), heven, hodd, hproca, hbps, hbps_stat, hexc,
    ymHiggsAction_unitary_conj hY_cent hU1 1 1 X Y Z⟩

/-- Every `BoundedSystem` admits a normalized state `ω`, commuting Klein-4 automorphisms
`(flipAut, signAut)` preserving `ω`, a `flipAut`-odd centralizer Higgs vacuum `D`, and gauge fields
`X, Y` whose `fieldStrength` and `ymCurrent` reverse sign under `flipAut` and are fixed by
`signAut`, while `ymAction ω`, `unifiedAction ω`, `spectralAction ω`, `spectralMatterAction ω`, and
`ymHiggsAction ω` are all invariant under both symmetries. -/
theorem exists_klein4_cpt_unified_symmetry :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X Y D : B.Alg),
      ω 1 = 1 ∧
      (∀ x : B.Alg, ω (flipAut x) = ω x) ∧
      (∀ x : B.Alg, ω (signAut x) = ω x) ∧
      X ∈ stateCentralizer ω ∧ Y ∈ stateCentralizer ω ∧ D ∈ stateCentralizer ω ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint D ∧
      D ^ 2 = (1 : B.Alg) ∧
      flipAut X = X ∧ flipAut Y = -Y ∧ flipAut D = -D ∧
      signAut X = X ∧ signAut Y = Y ∧ signAut D = D ∧
      flipAut (fieldStrength X Y) = -fieldStrength X Y ∧
      flipAut (ymCurrent X Y) = -ymCurrent X Y ∧
      signAut (fieldStrength X Y) = fieldStrength X Y ∧
      signAut (ymCurrent X Y) = ymCurrent X Y ∧
      ymAction ω (flipAut X) (flipAut Y) = ymAction ω X Y ∧
      unifiedAction ω 1 (flipAut D) (flipAut X) (flipAut Y) = unifiedAction ω 1 D X Y ∧
      spectralAction ω (-2) 1 (flipAut D) = spectralAction ω (-2) 1 D ∧
      spectralMatterAction ω 1 1 1 (flipAut D) (flipAut D) =
        spectralMatterAction ω 1 1 1 D D ∧
      ymHiggsAction ω 1 1 (flipAut X) (flipAut Y) (flipAut D) = ymHiggsAction ω 1 1 X Y D ∧
      ymAction ω (signAut X) (signAut Y) = ymAction ω X Y ∧
      unifiedAction ω 1 (signAut D) (signAut X) (signAut Y) = unifiedAction ω 1 D X Y ∧
      spectralAction ω (-2) 1 (signAut D) = spectralAction ω (-2) 1 D := by
  rcases B.exists_pauli_triple with
    ⟨ω, flipAut, signAut, X, Y, Z, hω1, hωflip, hωsign, hX_cent, hY_cent, hZ_cent,
      hX_sa, hY_sa, hZ_sa, _, _, hZsq, hXY, _, _, _, hflipX, hflipY, hflipZ,
      hsignX, hsignY, hsignZ, _⟩
  have hZsq_pow : Z ^ 2 = (1 : B.Alg) := by rw [sq, hZsq]
  have hF : fieldStrength X Y = (2 : ℂ) • Z := fieldStrength_pauli hX_sa hY_sa hZ_sa hXY
  have hflipF : flipAut (fieldStrength X Y) = -fieldStrength X Y := by
    rw [hF, map_smul, hflipZ, smul_neg]
  have hflipJ : flipAut (ymCurrent X Y) = -ymCurrent X Y := by
    rw [aut_ymCurrent, hflipX, hflipY]
    have hFneg : fieldStrength X (-Y) = -fieldStrength X Y := by
      simp only [fieldStrength, adOp_apply, ← smul_neg]
      congr 1
      noncomm_ring
    change (-Complex.I) • adOp X (fieldStrength X (-Y)) =
      -((-Complex.I) • adOp X (fieldStrength X Y))
    rw [hFneg, map_neg, smul_neg]
  have hsignF : signAut (fieldStrength X Y) = fieldStrength X Y := by
    rw [aut_fieldStrength, hsignX, hsignY]
  have hsignJ : signAut (ymCurrent X Y) = ymCurrent X Y := by
    rw [aut_ymCurrent, hsignX, hsignY]
  exact ⟨ω, flipAut, signAut, X, Y, Z, hω1, hωflip, hωsign, hX_cent, hY_cent, hZ_cent,
    hX_sa, hY_sa, hZ_sa, hZsq_pow, hflipX, hflipY, hflipZ, hsignX, hsignY, hsignZ,
    hflipF, hflipJ, hsignF, hsignJ,
    ymAction_aut_of_invariant hωflip X Y,
    unifiedAction_aut_of_invariant hωflip 1 Z X Y,
    spectralAction_aut_of_invariant hωflip (-2) 1 Z,
    spectralMatterAction_aut_of_invariant hωflip 1 1 1 Z Z,
    ymHiggsAction_aut_of_invariant hωflip 1 1 X Y Z,
    ymAction_aut_of_invariant hωsign X Y,
    unifiedAction_aut_of_invariant hωsign 1 Z X Y,
    spectralAction_aut_of_invariant hωsign (-2) 1 Z⟩

/-- For every branching factor `k ≥ 2`, `B` admits a normalized state `ω`, an orthogonal multi-scale
hierarchy of centralizer projections `P m i` (`i < k ^ m`) with equal holographic weight
`(ω (P m i)).re = ((k ^ m : ℕ) : ℝ)⁻¹` and uniform horizon states `ρ_unif m i` saturating the
holographic capacity bound `(ω (P m i)).re * purity ω (ρ_unif m i) = 1` at every depth `m`, and
local non-abelian gauge fields `H m i, X m i ∈ localizedSubalgebra (P m i)` with nonzero localized
curvature that decouple across distinct cells `i ≠ j`. -/
theorem exists_multiscale_holographic_gauge_net (k : ℕ) (hk : 2 ≤ k) :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P : ℕ → ℕ → B.Alg) (hP : ∀ m, ∀ i < k ^ m, IsProjection (P m i))
      (ρ_unif H X : ℕ → ℕ → B.Alg),
      ω 1 = 1 ∧
      (∀ m, ∀ i < k ^ m, P m i ∈ stateCentralizer ω) ∧
      (∀ m, ∀ i < k ^ m, ∀ j < k ^ m, i ≠ j → P m i * P m j = 0) ∧
      (∀ m, ∑ i ∈ Finset.range (k ^ m), P m i = 1) ∧
      (∀ m, ∀ i < k ^ m,
        (ω (P m i)).re = ((k ^ m : ℕ) : ℝ)⁻¹ ∧
        IsDensityState ω (ρ_unif m i) ∧
        P m i * ρ_unif m i = ρ_unif m i ∧
        (ω (P m i)).re * purity ω (ρ_unif m i) = 1 ∧
        hsDistSq ω (ρ_unif m i) ((((ω (P m i)).re⁻¹ : ℝ) : ℂ) • P m i) = 0) ∧
      (∀ m, ∀ i (hi : i < k ^ m),
        H m i ∈ localizedSubalgebra (P m i) (hP m i hi) ∧
        X m i ∈ localizedSubalgebra (P m i) (hP m i hi) ∧
        fieldStrength (H m i) (X m i) ≠ 0 ∧
        fieldStrength (H m i) (X m i) ∈ localizedSubalgebra (P m i) (hP m i hi) ∧
        ymCurrent (H m i) (X m i) ∈ localizedSubalgebra (P m i) (hP m i hi)) ∧
      (∀ m, ∀ i < k ^ m, ∀ j < k ^ m, i ≠ j →
        fieldStrength (H m i) (X m j) = 0 ∧
        ymCurrent (H m i) (X m j) = 0 ∧
        ymAction ω (H m i) (X m j) = 0) := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨_, s₁, s₂, _, _, _, _, _, _, _, _, _, _, _, _, hs1, hs2, hs12, hs21, _, _⟩
  rcases B.exists_k_fold_hierarchy k (by omega) with ⟨ω, V, hω1, hV1, hV2, hVsum, hunit, _, _⟩
  let P : ℕ → ℕ → B.Alg := fun m i ↦ V m i * star (V m i)
  have hP : ∀ m, ∀ i < k ^ m, IsProjection (P m i) := fun m i hi ↦
    ⟨by
      change (V m i * star (V m i)) * (V m i * star (V m i)) = V m i * star (V m i)
      calc
        (V m i * star (V m i)) * (V m i * star (V m i))
          = V m i * (star (V m i) * V m i) * star (V m i) := by simp only [mul_assoc]
        _ = V m i * star (V m i) := by rw [hV1 m i hi, mul_one],
     by change star (V m i * star (V m i)) = V m i * star (V m i); rw [star_mul, star_star]⟩
  have hP_cent : ∀ m, ∀ i < k ^ m, P m i ∈ stateCentralizer ω := fun m i hi ↦
    (hunit m i hi i hi).1
  have hP_orth : ∀ m, ∀ i < k ^ m, ∀ j < k ^ m, i ≠ j → P m i * P m j = 0 :=
    fun m i hi j hj hne ↦ by
      change (V m i * star (V m i)) * (V m j * star (V m j)) = 0
      calc
        (V m i * star (V m i)) * (V m j * star (V m j))
          = V m i * (star (V m i) * V m j) * star (V m j) := by simp only [mul_assoc]
        _ = 0 := by rw [hV2 m i hi j hj hne, mul_zero, zero_mul]
  have hωP : ∀ m, ∀ i < k ^ m, ω (P m i) = ((k ^ m : ℕ) : ℂ)⁻¹ := fun m i hi ↦ by
    have hu := (hunit m i hi i hi).2
    rw [ite_eq_left rfl] at hu
    simpa [P] using hu
  have hωP_re : ∀ m, ∀ i < k ^ m, (ω (P m i)).re = ((k ^ m : ℕ) : ℝ)⁻¹ := fun m i hi ↦ by
    rw [hωP m i hi, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  let ρ_unif : ℕ → ℕ → B.Alg := fun m i ↦ ((k ^ m : ℕ) : ℂ) • P m i
  have hkm_pos : ∀ m : ℕ, (0 : ℝ) < ((k ^ m : ℕ) : ℝ) := fun m ↦ by
    have h : 0 < k ^ m := pow_pos (by omega) m
    exact_mod_cast h
  have hholo : ∀ m, ∀ i < k ^ m,
      (ω (P m i)).re = ((k ^ m : ℕ) : ℝ)⁻¹ ∧
      IsDensityState ω (ρ_unif m i) ∧
      P m i * ρ_unif m i = ρ_unif m i ∧
      (ω (P m i)).re * purity ω (ρ_unif m i) = 1 ∧
      hsDistSq ω (ρ_unif m i) ((((ω (P m i)).re⁻¹ : ℝ) : ℂ) • P m i) = 0 := by
    intro m i hi
    have hds : IsDensityState ω (ρ_unif m i) := by
      have h := isDensityState_scaled_proj (hP m i hi) (hP_cent m i hi) (hkm_pos m)
        (by simpa using hωP m i hi)
      simpa [ρ_unif] using h
    have hsupp : P m i * ρ_unif m i = ρ_unif m i := by
      simp only [ρ_unif, mul_smul_comm, (hP m i hi).1]
    have hreq : ((((ω (P m i)).re⁻¹ : ℝ) : ℂ) • P m i) = ρ_unif m i := by
      simp only [hωP_re m i hi, inv_inv, Complex.ofReal_natCast, ρ_unif]
    have hhs : hsDistSq ω (ρ_unif m i) ((((ω (P m i)).re⁻¹ : ℝ) : ℂ) • P m i) = 0 := by
      rw [hreq]
      simp [hsDistSq]
    have hpos : 0 < (ω (P m i)).re := by
      rw [hωP_re m i hi]
      exact inv_pos.mpr (hkm_pos m)
    have hsat : (ω (P m i)).re * purity ω (ρ_unif m i) = 1 :=
      (posMap_mul_purity_eq_one_iff_hsDistSq_zero (hP m i hi) hpos hds.isSelfAdjoint
        hds.2.2 hsupp).mpr hhs
    exact ⟨hωP_re m i hi, hds, hsupp, hsat, hhs⟩
  let w₁ : ℕ → ℕ → B.Alg := fun m i ↦ V m i * s₁
  let w₂ : ℕ → ℕ → B.Alg := fun m i ↦ V m i * s₂
  let e : ℕ → ℕ → B.Alg := fun m i ↦ w₁ m i * star (w₂ m i)
  let H : ℕ → ℕ → B.Alg := fun m i ↦ symGenOf (e m i)
  let X : ℕ → ℕ → B.Alg := fun m i ↦ fluxGenOf (e m i)
  have hw1 : ∀ m, ∀ i < k ^ m, star (w₁ m i) * w₁ m i = 1 := fun m i hi ↦ by
    calc
      star (V m i * s₁) * (V m i * s₁) = star s₁ * (star (V m i) * V m i) * s₁ := by
        simp only [star_mul, mul_assoc]
      _ = 1 := by rw [hV1 m i hi, mul_one, hs1]
  have hw2 : ∀ m, ∀ i < k ^ m, star (w₂ m i) * w₂ m i = 1 := fun m i hi ↦ by
    calc
      star (V m i * s₂) * (V m i * s₂) = star s₂ * (star (V m i) * V m i) * s₂ := by
        simp only [star_mul, mul_assoc]
      _ = 1 := by rw [hV1 m i hi, mul_one, hs2]
  have hw12 : ∀ m, ∀ i < k ^ m, star (w₁ m i) * w₂ m i = 0 := fun m i hi ↦ by
    calc
      star (V m i * s₁) * (V m i * s₂) = star s₁ * (star (V m i) * V m i) * s₂ := by
        simp only [star_mul, mul_assoc]
      _ = 0 := by rw [hV1 m i hi, mul_one, hs12]
  have hw21 : ∀ m, ∀ i < k ^ m, star (w₂ m i) * w₁ m i = 0 := fun m i hi ↦ by
    calc
      star (V m i * s₂) * (V m i * s₁) = star s₂ * (star (V m i) * V m i) * s₁ := by
        simp only [star_mul, mul_assoc]
      _ = 0 := by rw [hV1 m i hi, mul_one, hs21]
  have hP_e : ∀ m, ∀ i < k ^ m, P m i * e m i * P m i = e m i := fun m i hi ↦ by
    have hL : P m i * w₁ m i = w₁ m i := by
      calc
        (V m i * star (V m i)) * (V m i * s₁) = V m i * (star (V m i) * V m i) * s₁ := by
          simp only [mul_assoc]
        _ = V m i * s₁ := by rw [hV1 m i hi, mul_one]
    have hR : star (w₂ m i) * P m i = star (w₂ m i) := by
      calc
        star (V m i * s₂) * (V m i * star (V m i)) =
            star s₂ * (star (V m i) * V m i) * star (V m i) := by
          simp only [star_mul, mul_assoc]
        _ = star s₂ * star (V m i) := by rw [hV1 m i hi, mul_one]
        _ = star (V m i * s₂) := by rw [star_mul]
    calc
      P m i * e m i * P m i = (P m i * w₁ m i) * (star (w₂ m i) * P m i) := by
        simp only [e, mul_assoc]
      _ = e m i := by rw [hL, hR]
  have hH_loc : ∀ m, ∀ i (hi : i < k ^ m), H m i ∈ localizedSubalgebra (P m i) (hP m i hi) := by
    intro m i hi
    have h := corner_mem_localizedSubalgebra (hP m i hi) (H m i)
    have hPe : P m i * H m i * P m i = H m i := by
      change P m i * (e m i + star (e m i)) * P m i = e m i + star (e m i)
      have hst : P m i * star (e m i) * P m i = star (e m i) := by
        have hs := congrArg star (hP_e m i hi)
        simpa [star_mul, (hP m i hi).2.star_eq, mul_assoc] using hs
      rw [mul_add, add_mul, hP_e m i hi, hst]
    rwa [hPe] at h
  have hX_loc : ∀ m, ∀ i (hi : i < k ^ m), X m i ∈ localizedSubalgebra (P m i) (hP m i hi) := by
    intro m i hi
    have h := corner_mem_localizedSubalgebra (hP m i hi) (X m i)
    have hPe : P m i * X m i * P m i = X m i := by
      change P m i * (Complex.I • (e m i - star (e m i))) * P m i =
        Complex.I • (e m i - star (e m i))
      have hst : P m i * star (e m i) * P m i = star (e m i) := by
        have hs := congrArg star (hP_e m i hi)
        simpa [star_mul, (hP m i hi).2.star_eq, mul_assoc] using hs
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hP_e m i hi, hst]
    rwa [hPe] at h
  have hF_ne : ∀ m, ∀ i < k ^ m, fieldStrength (H m i) (X m i) ≠ 0 := fun m i hi h0 ↦ by
    have hcomm : H m i * X m i = X m i * H m i :=
      ((fieldStrength_eq_zero_iff (H m i) (X m i)).mp h0).eq
    have he1 : e m i * star (e m i) = w₁ m i * star (w₁ m i) := by
      calc
        e m i * star (e m i) = w₁ m i * (star (w₂ m i) * w₂ m i) * star (w₁ m i) := by
          simp only [e, star_mul, star_star, mul_assoc]
        _ = w₁ m i * star (w₁ m i) := by rw [hw2 m i hi, mul_one]
    have he2 : star (e m i) * e m i = w₂ m i * star (w₂ m i) := by
      calc
        star (e m i) * e m i = w₂ m i * (star (w₁ m i) * w₁ m i) * star (w₂ m i) := by
          simp only [e, star_mul, star_star, mul_assoc]
        _ = w₂ m i * star (w₂ m i) := by rw [hw1 m i hi, mul_one]
    have he_sq : e m i * e m i = 0 := by
      calc
        e m i * e m i = w₁ m i * (star (w₂ m i) * w₁ m i) * star (w₂ m i) := by
          simp only [e, mul_assoc]
        _ = 0 := by rw [hw21 m i hi, mul_zero, zero_mul]
    have hes_sq : star (e m i) * star (e m i) = 0 := by
      have hs := congrArg star he_sq
      simpa [star_mul] using hs
    have h1 : (e m i + star (e m i)) * (e m i - star (e m i)) =
        -(e m i * star (e m i)) + star (e m i) * e m i := by
      simp only [add_mul, mul_sub, he_sq, hes_sq]
      abel
    have h2 : (e m i - star (e m i)) * (e m i + star (e m i)) =
        e m i * star (e m i) - star (e m i) * e m i := by
      simp only [sub_mul, mul_add, he_sq, hes_sq]
      abel
    have hsub : H m i * X m i - X m i * H m i =
        ((-2 : ℂ) * Complex.I) • (e m i * star (e m i) - star (e m i) * e m i) := by
      change (e m i + star (e m i)) * (Complex.I • (e m i - star (e m i))) -
        (Complex.I • (e m i - star (e m i))) * (e m i + star (e m i)) = _
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h1, h2]
      have halg : -(e m i * star (e m i)) + star (e m i) * e m i -
          (e m i * star (e m i) - star (e m i) * e m i) =
          (-2 : ℂ) • (e m i * star (e m i) - star (e m i) * e m i) := by
        rw [neg_smul, two_smul]
        abel
      rw [halg, smul_smul, mul_comm Complex.I (-2 : ℂ)]
    rw [hcomm, sub_self] at hsub
    have hzero : e m i * star (e m i) - star (e m i) * e m i = 0 :=
      ((smul_eq_zero.mp hsub.symm).resolve_left
        (mul_ne_zero (by norm_num) Complex.I_ne_zero))
    have hmul := congrArg (fun u : B.Alg ↦ star (w₁ m i) * u * w₁ m i) hzero
    rw [he1, he2, mul_sub, sub_mul, mul_zero, zero_mul] at hmul
    have ha : star (w₁ m i) * (w₁ m i * star (w₁ m i)) * w₁ m i = 1 := by
      calc
        star (w₁ m i) * (w₁ m i * star (w₁ m i)) * w₁ m i
          = (star (w₁ m i) * w₁ m i) * (star (w₁ m i) * w₁ m i) := by simp only [mul_assoc]
        _ = 1 := by rw [hw1 m i hi, mul_one]
    have hb : star (w₁ m i) * (w₂ m i * star (w₂ m i)) * w₁ m i = 0 := by
      calc
        star (w₁ m i) * (w₂ m i * star (w₂ m i)) * w₁ m i
          = (star (w₁ m i) * w₂ m i) * (star (w₂ m i) * w₁ m i) := by simp only [mul_assoc]
        _ = 0 := by rw [hw12 m i hi, zero_mul]
    rw [ha, hb, sub_zero] at hmul
    exact one_ne_zero hmul
  refine ⟨ω, P, hP, ρ_unif, H, X, hω1, hP_cent, hP_orth, hVsum, hholo,
    fun m i hi ↦ ⟨hH_loc m i hi, hX_loc m i hi, hF_ne m i hi,
      fieldStrength_mem_localizedSubalgebra (hP m i hi) (hH_loc m i hi) (hX_loc m i hi),
      ymCurrent_mem_localizedSubalgebra (hP m i hi) (hH_loc m i hi) (hX_loc m i hi)⟩,
    fun m i hi j hj hij ↦
      ⟨fieldStrength_eq_zero_of_orthogonal_proj (hP m i hi) (hP m j hj) (hP_orth m i hi j hj hij)
          (hH_loc m i hi) (hX_loc m j hj),
        ymCurrent_eq_zero_of_orthogonal_proj (hP m i hi) (hP m j hj) (hP_orth m i hi j hj hij)
          (hH_loc m i hi) (hX_loc m j hj),
        ymAction_eq_zero_of_orthogonal_proj ω (hP m i hi) (hP m j hj) (hP_orth m i hi j hj hij)
          (hH_loc m i hi) (hX_loc m j hj)⟩⟩

/-- Every `BoundedSystem` admits a normalized state, and for every normalized state `ω`, its tracial
gauge centralizer `stateCentralizer ω` is a strictly proper closed `*-subalgebra` of `B.Alg`. -/
theorem exists_state_and_forall_stateCentralizer_lt_top :
    (∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1) ∧
    ∀ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 → stateCentralizer ω < ⊤ := by
  refine ⟨?_, fun ω hω1 ↦ lt_top_iff_ne_top.mpr fun htop ↦ B.not_exists_tracial_linearMap ?_⟩
  · rcases B.exists_state with ⟨ω, hω1, _⟩
    exact ⟨ω, hω1⟩
  · refine ⟨ω.toLinearMap, hω1, fun x y ↦ ?_⟩
    have hx : x ∈ stateCentralizer ω := by
      rw [htop]
      trivial
    exact hx y

/-- Every `BoundedSystem` admits a Cuntz pair `(s₁, s₂)` with `s₁ * star s₂ ∈ B.Dir` for which every
Bogoliubov `*-automorphism` preserving the causal upper-triangular block is forced into the diagonal
`U(1) × U(1)` torus, and every Bogoliubov `*-automorphism` reversing it is forced into the
anti-diagonal `U(1) × U(1)` swap sector. -/
theorem exists_bogoliubov_dir_rigidity :
    ∃ s₁ s₂ : B.Alg,
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      s₁ * star s₂ ∈ B.Dir ∧
      (∀ Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg, ∀ u₁₁ u₁₂ u₂₁ u₂₂ : ℂ,
        Φ s₁ = u₁₁ • s₁ + u₂₁ • s₂ →
        Φ s₂ = u₁₂ • s₁ + u₂₂ • s₂ →
        star s₂ * Φ (s₁ * star s₂) * s₁ = 0 →
        u₁₂ = 0 ∧ u₂₁ = 0 ∧ star u₁₁ * u₁₁ = 1 ∧ star u₂₂ * u₂₂ = 1) ∧
      (∀ Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg, ∀ u₁₁ u₁₂ u₂₁ u₂₂ : ℂ,
        Φ s₁ = u₁₁ • s₁ + u₂₁ • s₂ →
        Φ s₂ = u₁₂ • s₁ + u₂₂ • s₂ →
        star s₂ * star (Φ (s₁ * star s₂)) * s₁ = 0 →
        u₁₁ = 0 ∧ u₂₂ = 0 ∧ star u₁₂ * u₁₂ = 1 ∧ star u₂₁ * u₂₁ = 1) := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨_, s₁, s₂, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h12, h21, hsum, _, _, _, hdir, _⟩
  exact ⟨s₁, s₂, h1, h2, hsum, hdir,
    fun Φ u₁₁ u₁₂ u₂₁ u₂₂ hΦ1 hΦ2 hup ↦
      bogoliubov_dir_preserving_diagonal h1 h2 h12 h21 Φ hΦ1 hΦ2 hup,
    fun Φ u₁₁ u₁₂ u₂₁ u₂₂ hΦ1 hΦ2 hrev ↦
      bogoliubov_dir_reversing_antidiagonal h1 h2 h12 h21 Φ hΦ1 hΦ2 hrev⟩

/-- Every `BoundedSystem` admits a state `ω`, a centralizer Clifford triple `E 0, E 1, E 2`
generating the `spin(3) ≅ su(2)` bivector algebra and chiral grading `chiralGrading (E 0) (E 1)`, a
nonzero multi-direction Yang–Mills action `multiYmAction ω 3 E = 12` whose volume-weighted scaling
invariance selects `D = 4` uniquely, and a sourced unimodular gauge generator `J` with `ω J = 0` and
zero linear phase drift `(d/dt)|_{t=0} ω (unitaryEvol J t) = 0`. -/
theorem exists_spin3_and_dim4_ym_scaling_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (E : ℕ → B.Alg) (J : B.Alg),
      ω 1 = 1 ∧
      IsSelfAdjoint (spinBivector (E 0) (E 1)) ∧
      spinBivector (E 0) (E 1) * spinBivector (E 0) (E 1) = ((4 : ℂ)⁻¹) • (1 : B.Alg) ∧
      adOp (spinBivector (E 0) (E 1)) (spinBivector (E 1) (E 2)) =
        Complex.I • spinBivector (E 0) (E 2) ∧
      IsSelfAdjoint (chiralGrading (E 0) (E 1)) ∧
      chiralGrading (E 0) (E 1) * chiralGrading (E 0) (E 1) = 1 ∧
      chiralGrading (E 0) (E 1) * E 0 + E 0 * chiralGrading (E 0) (E 1) = 0 ∧
      chiralGrading (E 0) (E 1) * E 1 + E 1 * chiralGrading (E 0) (E 1) = 0 ∧
      Commute (chiralGrading (E 0) (E 1)) (spinBivector (E 0) (E 1)) ∧
      multiYmAction ω 3 E = 12 ∧
      (∀ lam : ℝ, 0 < lam → lam ≠ 1 → ∀ D : ℕ,
        (lam ^ D)⁻¹ * multiYmAction ω 3 (fun i ↦ (lam : ℂ) • E i) = multiYmAction ω 3 E ↔
          D = 4) ∧
      ymCurrent (E 0) (E 1) + (1 : ℂ) • J = 0 ∧
      ω J = 0 ∧
      HasDerivAt (fun t : ℝ ↦ ω (unitaryEvol J t)) 0 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, hX_cent, _, _, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, hZX, hXYanti, hZXanti, _⟩
  have hZY : Z * Y = Complex.I • X := by
    calc
      Z * Y = (Complex.I • (X * Y)) * Y := by
        rw [hXY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      _ = Complex.I • (X * (Y * Y)) := by rw [smul_mul_assoc, mul_assoc]
      _ = Complex.I • X := by rw [hYsq, mul_one]
  have hYZ : Y * Z = (-Complex.I) • X := by
    have h := congrArg star hZY
    rw [star_mul, hY_sa.star_eq, hZ_sa.star_eq, star_smul, hX_sa.star_eq, Complex.star_def,
      Complex.conj_I] at h
    exact h
  have hYZanti : Y * Z + Z * Y = 0 := by
    rw [hYZ, hZY, neg_smul, neg_add_cancel]
  have hXZanti : X * Z + Z * X = 0 := by
    rw [add_comm]
    exact hZXanti
  let E : ℕ → B.Alg := fun i ↦ if i = 0 then X else if i = 1 then Y else Z
  have hE0 : E 0 = X := rfl
  have hE1 : E 1 = Y := rfl
  have hE2 : E 2 = Z := rfl
  have hact_XY : ymAction ω X Y = 2 :=
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hZ_sa hZsq
      (fieldStrength_pauli hX_sa hY_sa hZ_sa hXY)
  have hact_ZX : ymAction ω Z X = 2 :=
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hY_sa hYsq
      (fieldStrength_pauli hZ_sa hX_sa hY_sa hZX)
  have hact_YZ : ymAction ω Y Z = 2 :=
    ymAction_eq_two_of_fieldStrength_eq_two_smul hω1 hX_sa hXsq
      (fieldStrength_pauli hY_sa hZ_sa hX_sa hYZ)
  have hmulti : multiYmAction ω 3 E = 12 := by
    unfold multiYmAction
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hE0, hE1, hE2,
      ymAction_eq_zero_of_commute ω (Commute.refl X),
      ymAction_eq_zero_of_commute ω (Commute.refl Y),
      ymAction_eq_zero_of_commute ω (Commute.refl Z),
      hact_XY, hact_ZX, hact_YZ]
    rw [ymAction_symm ω X Y, ymAction_symm ω Z X, ymAction_symm ω Y Z, hact_XY, hact_ZX, hact_YZ]
    norm_num
  have hmulti_pos : 0 < multiYmAction ω 3 E := by rw [hmulti]; norm_num
  have hXsq' : X ^ 2 = ((1 ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by rw [sq, hXsq]; simp
  have hJ_cur : ymCurrent X Y = (4 : ℂ) • Y := by
    simpa using higgs_broken_mode_ymCurrent 1 hXsq' hXYanti
  let J : B.Alg := (-4 : ℂ) • Y
  have hsol : ymCurrent X Y + ((1 : ℝ) : ℂ) • J = 0 := by
    rw [hJ_cur, Complex.ofReal_one, one_smul]
    dsimp only [J]
    rw [← add_smul]
    norm_num
  have hωJ : ω J = 0 := gauss_law_closed_universe (by norm_num : (1 : ℝ) ≠ 0) hX_cent hsol
  have hdrift : HasDerivAt (fun t : ℝ ↦ ω (unitaryEvol J t)) 0 0 :=
    hasDerivAt_posMap_unitaryEvol_zero_of_sourced_ym (by norm_num : (1 : ℝ) ≠ 0) hX_cent hsol
  refine ⟨ω, E, J, hω1,
    isSelfAdjoint_spinBivector hX_sa hY_sa hXYanti,
    spinBivector_sq hXsq hYsq hXYanti,
    spinBivector_comm_shared hYsq hXYanti hYZanti hXZanti,
    isSelfAdjoint_chiralGrading hX_sa hY_sa hXYanti,
    chiralGrading_sq hXsq hYsq hXYanti,
    chiralGrading_anticommute_left hXYanti,
    chiralGrading_anticommute_right hXYanti,
    commute_chiralGrading_spinBivector X Y,
    hmulti,
    fun lam hpos hne D ↦ scaled_multiYmAction_eq_iff_dim_four ω 3 E hpos hne D hmulti_pos,
    ?_, hωJ, hdrift⟩
  simpa [hE0, hE1] using hsol

end BoundedSystem
