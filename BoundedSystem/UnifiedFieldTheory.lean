module

public import BoundedSystem.YangMills

/-!
This module combines `QuantumMechanics`, `QuantumFieldTheory`, `GeneralRelativity`, and `YangMills`
into coupled cross-domain equations and global consistency constraints:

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
- Spacelike decoupling of local gauge fields on `kAryNet ht m` and holographic horizon capacity
  bounds on `k`-ary regions.
- Cross-domain bounds linking non-abelian field strength to Robertson–Heisenberg uncertainty and
  Connes spectral distance.
- Covariant Ward identities (`posMap_adOp_skew`, `posMap_fieldStrength_mul_ymCurrent`,
  `expectation_fieldStrength_eq_zero_of_sourced_ym`), Chamseddine–Connes spectral action
  `spectralAction ω c₂ c₄ D`, coupled spectral–matter backreaction
  `spectralMatterAction ω c₂ c₄ g ρ D`, Mexican-hat Higgs vacua, Goldstone vs Higgs mass splitting,
  automorphism source selection rules, on-shell virial elimination, Proca mass generation for broken
  gauge modes, identification of the unbroken sector with `binaryPinch (higgsPosProj v Φ)`, and the
  coupled `ymHiggsAction ω` BPS bound and field equation.
- `exists_unified_nontriviality` showing all four pillars hold simultaneously across normalized
  states on `BoundedSystem`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralUnifiedAlgebra

variable {A : Type*} [CStarAlgebra A]

/-- Local gauge transformations preserve membership in every `k`-ary local algebra
`(kAryNet ht m).region I`. -/
theorem gaugeTransform_mem_kAryNet {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ)
    {I : Finset ℕ} {D U a : A} (hD : D ∈ (kAryNet ht m).region I)
    (hU : U ∈ (kAryNet ht m).region I) (ha : a ∈ (kAryNet ht m).region I) :
    gaugeTransform D U a ∈ (kAryNet ht m).region I := by
  unfold gaugeTransform
  exact sub_mem (mul_mem (mul_mem hU (add_mem hD ha)) (star_mem hU)) hD

/-- Local field strength `fieldStrength X Y` remains inside `(kAryNet ht m).region I`. -/
theorem fieldStrength_mem_kAryNet {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ)
    {I : Finset ℕ} {X Y : A} (hX : X ∈ (kAryNet ht m).region I)
    (hY : Y ∈ (kAryNet ht m).region I) :
    fieldStrength X Y ∈ (kAryNet ht m).region I := by
  unfold fieldStrength
  rw [adOp_apply]
  exact SMulMemClass.smul_mem Complex.I (sub_mem (mul_mem hX hY) (mul_mem hY hX))

/-- Local Yang–Mills current `ymCurrent X Y` remains inside `(kAryNet ht m).region I`. -/
theorem ymCurrent_mem_kAryNet {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ)
    {I : Finset ℕ} {X Y : A} (hX : X ∈ (kAryNet ht m).region I)
    (hY : Y ∈ (kAryNet ht m).region I) :
    ymCurrent X Y ∈ (kAryNet ht m).region I := by
  unfold ymCurrent
  have hF := fieldStrength_mem_kAryNet ht m hX hY
  rw [adOp_apply]
  exact SMulMemClass.smul_mem (-Complex.I) (sub_mem (mul_mem hX hF) (mul_mem hF hX))

/-- Spacelike-separated local gauge fields on `kAryNet ht m` have zero mutual field strength. -/
theorem fieldStrength_eq_zero_of_disjoint_kAryNet {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J) {X Y : A}
    (hX : X ∈ (kAryNet ht m).region I) (hY : Y ∈ (kAryNet ht m).region J) :
    fieldStrength X Y = 0 := by
  rw [fieldStrength_eq_zero_iff]
  exact (kAryNet_isEinsteinLocal ht m hdisj hX Y hY).symm

/-- Spacelike-separated local gauge fields on `kAryNet ht m` exert zero Yang–Mills current on one
another. -/
theorem ymCurrent_eq_zero_of_disjoint_kAryNet {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J) {X Y : A}
    (hX : X ∈ (kAryNet ht m).region I) (hY : Y ∈ (kAryNet ht m).region J) :
    ymCurrent X Y = 0 := by
  rw [ymCurrent, fieldStrength_eq_zero_of_disjoint_kAryNet ht m hdisj hX hY, map_zero, smul_zero]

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
/-- Spacelike-separated local gauge fields on `kAryNet ht m` have zero mutual Yang–Mills action. -/
theorem ymAction_eq_zero_of_disjoint_kAryNet (ω : A →ₚ[ℂ] ℂ) {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (m : ℕ) {I J : Finset ℕ} (hdisj : Disjoint I J) {X Y : A}
    (hX : X ∈ (kAryNet ht m).region I) (hY : Y ∈ (kAryNet ht m).region J) :
    ymAction ω X Y = 0 :=
  ymAction_eq_zero_of_commute ω (kAryNet_isEinsteinLocal ht m hdisj hX Y hY).symm

/-- In a normalized `k`-fold invariant state `ω`, any normalized self-adjoint state `ρ` supported on
a nonempty level-`m` region `I` satisfies `1 ≤ (ω (kAryRegionProj k t m I)).re * purity ω ρ`. -/
theorem holographic_bound_kAryRegion {ω : A →ₚ[ℂ] ℂ} {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x) (m : ℕ) {I : Finset ℕ}
    (hne : (I ∩ Finset.range (k ^ m)).Nonempty) {ρ : A} (hρ_sa : IsSelfAdjoint ρ) (hρ_ω : ω ρ = 1)
    (hsupp : kAryRegionProj k t m I * ρ = ρ) :
    1 ≤ (ω (kAryRegionProj k t m I)).re * purity ω ρ :=
  one_le_posMap_mul_purity_of_supported (isProjection_kAryRegionProj ht m I)
    (kFold_kAryRegionProj_re_pos ht h1 hω m hne) hρ_sa hρ_ω hsupp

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

/-- For `D ∈ stateCentralizer ω`, `D` is stationary for `spectralMatterAction ω c₂ c₄ g ρ` under
all self-adjoint variations `δD` if and only if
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

end StateCovariantUnifiedFieldTheory

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- The splitting density fluctuation `2 • (s₁ * s₁*) - 1 = B.pauliZ s₁ s₂` is self-adjoint, lies
in `stateCentralizer (splittingVacuum hs)`, and satisfies closed-universe Gauss neutrality. -/
theorem splitSlice_sub_one_neutral {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) :
    IsSelfAdjoint ((2 : ℂ) • (s₁ * star s₁) - 1) ∧
    (2 : ℂ) • (s₁ * star s₁) - 1 ∈ stateCentralizer (splittingVacuum hs) ∧
    splittingVacuum hs ((2 : ℂ) • (s₁ * star s₁) - 1) = 0 := by
  have heq : (2 : ℂ) • (s₁ * star s₁) - 1 = B.pauliZ s₁ s₂ := by
    rw [pauliZ, two_smul, ← hs.range_add]
    abel
  rw [heq]
  exact ⟨isSelfAdjoint_pauliZ s₁ s₂,
    kAryCore_le_stateCentralizer hs.isCuntzTuple (splittingVacuum_coarseMap hs)
      (pauliZ_mem_kAryCore s₁ s₂),
    splittingVacuum_pauliZ hs⟩

/-- `B.pauliX s₁ s₂` attains the global minimum `-c₄` of the Mexican-hat spectral action at `v = 1`
in `splittingVacuum hs`. -/
theorem pauliX_is_higgs_vacuum {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) (c₄ : ℝ) :
    spectralAction (splittingVacuum hs) (-2 * c₄) c₄ (B.pauliX s₁ s₂) = -c₄ := by
  have h := spectralAction_mexicanHat_eq_min_of_sq (splittingVacuum_one hs) c₄ 1
    (isSelfAdjoint_pauliX s₁ s₂) (by rw [pauliX_sq hs]; simp)
  simpa using h

/-- `B.pauliY s₁ s₂` attains the global minimum `-c₄` of the Mexican-hat spectral action at `v = 1`
in `splittingVacuum hs`. -/
theorem pauliY_is_higgs_vacuum {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) (c₄ : ℝ) :
    spectralAction (splittingVacuum hs) (-2 * c₄) c₄ (B.pauliY s₁ s₂) = -c₄ := by
  have h := spectralAction_mexicanHat_eq_min_of_sq (splittingVacuum_one hs) c₄ 1
    (isSelfAdjoint_pauliY s₁ s₂) (by rw [pauliY_sq hs]; simp)
  simpa using h

/-- `B.pauliZ s₁ s₂` attains the global minimum `-c₄` of the Mexican-hat spectral action at `v = 1`
in `splittingVacuum hs`. -/
theorem pauliZ_is_higgs_vacuum {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) (c₄ : ℝ) :
    spectralAction (splittingVacuum hs) (-2 * c₄) c₄ (B.pauliZ s₁ s₂) = -c₄ := by
  have h := spectralAction_mexicanHat_eq_min_of_sq (splittingVacuum_one hs) c₄ 1
    (isSelfAdjoint_pauliZ s₁ s₂) (by rw [pauliZ_sq hs]; simp)
  simpa using h

/-- Proca mass current `ymCurrent (B.pauliX s₁ s₂) (B.pauliY s₁ s₂) = (4 : ℂ) • B.pauliY s₁ s₂`
for every recursive splitting. -/
theorem ymCurrent_pauliX_pauliY {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) :
    ymCurrent (B.pauliX s₁ s₂) (B.pauliY s₁ s₂) = (4 : ℂ) • B.pauliY s₁ s₂ := by
  have h := higgs_broken_mode_ymCurrent 1 (by rw [pauliX_sq hs]; simp)
    (pauliX_anticommute_pauliY hs)
  simpa using h

/-- For every recursive splitting, `splittingVacuum hs` simultaneously realizes non-commutativity,
non-traciality, positive Yang–Mills curvature and Proca mass, positive Connes spectral distance,
and a global Mexican-hat Higgs vacuum. -/
theorem unified_nontriviality {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) :
    (∃ x y : B.Alg, ¬ Commute x y) ∧
    (¬ ∀ x y : B.Alg, splittingVacuum hs (x * y) = splittingVacuum hs (y * x)) ∧
    ymAction (splittingVacuum hs) (B.pauliX s₁ s₂) (B.pauliY s₁ s₂) = 2 ∧
    ymCurrent (B.pauliX s₁ s₂) (B.pauliY s₁ s₂) = (4 : ℂ) • B.pauliY s₁ s₂ ∧
    (1 : ENNReal) ≤
      spectralDist (splittingVacuum hs) (B.pauliX s₁ s₂)
        ((2 : ℂ) • (s₁ * star s₁)) ((2 : ℂ) • (s₂ * star s₂)) ∧
    spectralAction (splittingVacuum hs) (-2) 1 (B.pauliX s₁ s₂) = -1 := by
  refine ⟨B.exists_not_commute,
    fun htr ↦ B.not_exists_tracial_linearMap
      ⟨(splittingVacuum hs).toLinearMap, splittingVacuum_one hs, htr⟩,
    B.ymAction_pauliX_pauliY hs, B.ymCurrent_pauliX_pauliY hs,
    B.one_le_spectralDist_pauliX_splitSlices hs, ?_⟩
  simpa using B.pauliX_is_higgs_vacuum hs 1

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
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  refine ⟨B.exists_not_commute,
    fun ω h1 htr ↦ B.not_exists_tracial_linearMap ⟨ω.toLinearMap, h1, htr⟩,
    B.pauliX s₁ s₂, B.pauliY s₁ s₂, s₁ * star s₁, s₂ * star s₂,
    isSelfAdjoint_pauliX s₁ s₂, isSelfAdjoint_pauliY s₁ s₂,
    hs.isProjection_left, hs.isProjection_right, hs.range_add,
    B.ymCurrent_pauliX_pauliY hs, fun ω h1 ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ymAction_eq_two_of_fieldStrength_eq_two_smul h1 (isSelfAdjoint_pauliZ s₁ s₂)
      (pauliZ_mul_self hs) (B.fieldStrength_pauliX_pauliY hs)
  · exact one_le_spectralDist_of_involution_diff h1 (pauliZ_mul_self hs)
      (by rw [← smul_sub, pauliZ]) (B.lipNorm_pauliX_pauliZ hs)
  · have h := spectralAction_mexicanHat_eq_min_of_sq h1 1 1 (isSelfAdjoint_pauliX s₁ s₂)
      (by rw [pauliX_sq hs]; simp)
    simpa using h

end BoundedSystem
