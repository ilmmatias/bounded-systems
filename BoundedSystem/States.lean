module

public import BoundedSystem.GNS

/-!
This module constructs propagator-dressed states from a faithful tracial state on a
`BoundedSystem` `B`:

- `B.FaithfulTracialState`: a normalized, faithful, tracial, `flipAut`-invariant positive linear
  functional `τ : B.Alg →ₚ[ℂ] ℂ`.
- Propagator Gram element `B.propagatorGram = K * Kᴴ` and its inverse
  `B.propagatorGramInv = (1 - B.fwd)ᴴ * (1 - B.fwd)`.
- Normalized, faithful propagator-dressed state `B.propagatorState τ` and its `flipAut`-invariant
  symmetrization `B.symPropagatorState τ`.
- `B.propagatorState τ` is tracial if and only if `B.fwd = 0`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

/-- For any `ℂ`-linear functional `f` on a `StarOrderedRing` `A`, nonnegativity on elements of the
form `star s * s` suffices for monotonicity. -/
theorem monotone_of_nonneg_star_mul_self {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [StarOrderedRing A] [Module ℂ A] (f : A →ₗ[ℂ] ℂ)
    (hpos : ∀ s : A, (0 : ℂ) ≤ f (star s * s)) : Monotone f := by
  intro x y hxy
  rw [StarOrderedRing.le_iff] at hxy
  rcases hxy with ⟨p, hp, rfl⟩
  rw [map_add]
  refine le_add_of_nonneg_right ?_
  induction hp using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    exact hpos s
  | zero =>
    rw [map_zero]
  | add u v _ _ ihu ihv =>
    rw [map_add]
    exact add_nonneg ihu ihv

private theorem inv_pos_complex_mul_nonneg {c z : ℂ} (hc : (0 : ℂ) ≤ c) (hz : (0 : ℂ) ≤ z) :
    (0 : ℂ) ≤ c⁻¹ * z := by
  rw [Complex.le_def] at hc hz ⊢
  rcases hc with ⟨hcre, hcim⟩
  rcases hz with ⟨hzre, hzim⟩
  have hcim0 : c.im = 0 := by simpa using hcim.symm
  have hzim0 : z.im = 0 := by simpa using hzim.symm
  have hceq : c = (c.re : ℂ) := Complex.ext rfl hcim0
  have hzeq : z = (z.re : ℂ) := Complex.ext rfl hzim0
  rw [hceq, hzeq, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact ⟨by simpa using mul_nonneg (inv_nonneg.mpr hcre) hzre, by simp⟩

namespace BoundedSystem

/-- A normalized, faithful, tracial, `flipAut`-invariant state on a bounded system `B`. -/
structure FaithfulTracialState (B : BoundedSystem.{u}) where
  /-- Underlying positive linear functional. -/
  toPosMap : B.Alg →ₚ[ℂ] ℂ
  /-- Normalization `τ 1 = 1`. -/
  map_one : toPosMap 1 = 1
  /-- Traciality `τ (x * y) = τ (y * x)`. -/
  tracial : ∀ x y : B.Alg, toPosMap (x * y) = toPosMap (y * x)
  /-- Faithfulness `τ (star x * x) = 0 → x = 0`. -/
  faithful : IsFaithful toPosMap
  /-- Strict `T`-invariance `τ (B.flipAut x) = τ x`. -/
  flipAut_inv : ∀ x : B.Alg, toPosMap (B.flipAut x) = toPosMap x
  /-- Strict `C`-invariance `τ (B.signAut x) = τ x`. -/
  signAut_inv : ∀ x : B.Alg, toPosMap (B.signAut x) = toPosMap x

variable (B : BoundedSystem.{u})

theorem FaithfulTracialState.eq_zero_of_mul_eq_zero (τ : B.FaithfulTracialState) {a : B.Alg}
    (h : ∀ x : B.Alg, τ.toPosMap (a * x) = 0) : a = 0 := by
  apply τ.faithful a
  rw [τ.tracial]
  exact h (star a)

/-- Propagator Gram element `K * Kᴴ`, where `K = B.fwdPropagator 1`. -/
noncomputable def propagatorGram : B.Alg :=
  B.fwdPropagator 1 * star (B.fwdPropagator 1)

/-- Exact two-sided inverse `(1 - B.fwd)ᴴ * (1 - B.fwd)` of `B.propagatorGram`. -/
noncomputable def propagatorGramInv : B.Alg :=
  star (1 - B.fwd) * (1 - B.fwd)

theorem isSelfAdjoint_propagatorGram : IsSelfAdjoint B.propagatorGram := by
  change star (B.fwdPropagator 1 * star (B.fwdPropagator 1)) =
    B.fwdPropagator 1 * star (B.fwdPropagator 1)
  rw [star_mul, star_star]

theorem propagatorGram_mul_inv : B.propagatorGram * B.propagatorGramInv = 1 := by
  have h1 : B.fwdPropagator 1 * (1 - B.fwd) = 1 := by
    simpa using B.fwdPropagator_mul_one_sub 1
  have h2 : star (B.fwdPropagator 1) * star (1 - B.fwd) = 1 := by
    rw [← star_mul]
    have h3 : (1 - B.fwd) * B.fwdPropagator 1 = 1 := by
      simpa using B.one_sub_mul_fwdPropagator 1
    rw [h3, star_one]
  calc
    B.propagatorGram * B.propagatorGramInv
      = B.fwdPropagator 1 * (star (B.fwdPropagator 1) * star (1 - B.fwd)) * (1 - B.fwd) := by
        simp only [propagatorGram, propagatorGramInv, mul_assoc]
    _ = B.fwdPropagator 1 * (1 - B.fwd) := by rw [h2, mul_one]
    _ = 1 := h1

theorem propagatorGramInv_mul : B.propagatorGramInv * B.propagatorGram = 1 := by
  have h1 : (1 - B.fwd) * B.fwdPropagator 1 = 1 := by
    simpa using B.one_sub_mul_fwdPropagator 1
  have h2 : star (1 - B.fwd) * star (B.fwdPropagator 1) = 1 := by
    rw [← star_mul]
    have h3 : B.fwdPropagator 1 * (1 - B.fwd) = 1 := by
      simpa using B.fwdPropagator_mul_one_sub 1
    rw [h3, star_one]
  calc
    B.propagatorGramInv * B.propagatorGram
      = star (1 - B.fwd) * ((1 - B.fwd) * B.fwdPropagator 1) * star (B.fwdPropagator 1) := by
        simp only [propagatorGram, propagatorGramInv, mul_assoc]
    _ = star (1 - B.fwd) * star (B.fwdPropagator 1) := by rw [h1, mul_one]
    _ = 1 := h2

theorem tracial_propagatorGram_ne_zero (τ : B.FaithfulTracialState) :
    τ.toPosMap B.propagatorGram ≠ 0 := by
  intro h0
  have hK : star (B.fwdPropagator 1) = 0 := by
    apply τ.faithful
    rw [star_star]
    exact h0
  have h1 : (1 : B.Alg) = 0 := by
    have hm := B.propagatorGram_mul_inv
    rw [propagatorGram, hK, mul_zero, zero_mul] at hm
    exact hm.symm
  exact one_ne_zero h1

theorem tracial_propagatorGram_nonneg (τ : B.FaithfulTracialState) :
    (0 : ℂ) ≤ τ.toPosMap B.propagatorGram := by
  rw [propagatorGram, τ.tracial]
  have h := τ.toPosMap.monotone' (star_mul_self_nonneg (B.fwdPropagator 1))
  simpa using h

/-- Normalized propagator density `ρ_K = (τ (K * Kᴴ))⁻¹ • (K * Kᴴ)`. -/
noncomputable def propagatorDensity (τ : B.FaithfulTracialState) : B.Alg :=
  (τ.toPosMap B.propagatorGram)⁻¹ • B.propagatorGram

/-- Exact two-sided inverse `ρ_K⁻¹` of `B.propagatorDensity τ`. -/
noncomputable def propagatorDensityInv (τ : B.FaithfulTracialState) : B.Alg :=
  (τ.toPosMap B.propagatorGram) • B.propagatorGramInv

theorem propagatorDensity_mul_inv (τ : B.FaithfulTracialState) :
    B.propagatorDensity τ * B.propagatorDensityInv τ = 1 := by
  rw [propagatorDensity, propagatorDensityInv, smul_mul_smul_comm,
    inv_mul_cancel₀ (B.tracial_propagatorGram_ne_zero τ), one_smul, B.propagatorGram_mul_inv]

theorem propagatorDensityInv_mul (τ : B.FaithfulTracialState) :
    B.propagatorDensityInv τ * B.propagatorDensity τ = 1 := by
  rw [propagatorDensity, propagatorDensityInv, smul_mul_smul_comm,
    mul_inv_cancel₀ (B.tracial_propagatorGram_ne_zero τ), one_smul, B.propagatorGramInv_mul]

/-- Canonical propagator-dressed state `ω_K(x) = τ (ρ_K * x)` on `B.Alg`. -/
noncomputable def propagatorState (τ : B.FaithfulTracialState) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun x ↦ τ.toPosMap (B.propagatorDensity τ * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add]
      map_smul' := fun r x ↦ by rw [mul_smul_comm, map_smul]; rfl }
  monotone' := monotone_of_nonneg_star_mul_self
    { toFun := fun x ↦ τ.toPosMap (B.propagatorDensity τ * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add]
      map_smul' := fun r x ↦ by rw [mul_smul_comm, map_smul]; rfl }
    fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [propagatorDensity, smul_mul_assoc, map_smul, smul_eq_mul]
      refine inv_pos_complex_mul_nonneg (B.tracial_propagatorGram_nonneg τ) ?_
      have hcy : τ.toPosMap (B.propagatorGram * (star x * x)) =
          τ.toPosMap (star (x * B.fwdPropagator 1) * (x * B.fwdPropagator 1)) := by
        rw [propagatorGram, star_mul, mul_assoc (B.fwdPropagator 1),
          τ.tracial (B.fwdPropagator 1)]
        simp only [mul_assoc]
      rw [hcy]
      have hpos := τ.toPosMap.monotone' (star_mul_self_nonneg (x * B.fwdPropagator 1))
      simpa using hpos

@[simp]
theorem propagatorState_apply (τ : B.FaithfulTracialState) (x : B.Alg) :
    B.propagatorState τ x = τ.toPosMap (B.propagatorDensity τ * x) :=
  rfl

@[simp]
theorem propagatorState_one (τ : B.FaithfulTracialState) : B.propagatorState τ 1 = 1 := by
  rw [propagatorState_apply, mul_one, propagatorDensity, map_smul, smul_eq_mul,
    inv_mul_cancel₀ (B.tracial_propagatorGram_ne_zero τ)]

theorem isFaithful_propagatorState (τ : B.FaithfulTracialState) :
    IsFaithful (B.propagatorState τ) := by
  intro x hx
  rw [propagatorState_apply, propagatorDensity, smul_mul_assoc, map_smul, smul_eq_mul] at hx
  have hne : (τ.toPosMap B.propagatorGram)⁻¹ ≠ 0 :=
    inv_ne_zero (B.tracial_propagatorGram_ne_zero τ)
  have htr0 : τ.toPosMap (B.propagatorGram * (star x * x)) = 0 :=
    (mul_eq_zero.mp hx).resolve_left hne
  have hcy : τ.toPosMap (star (x * B.fwdPropagator 1) * (x * B.fwdPropagator 1)) = 0 := by
    rw [← htr0, propagatorGram, star_mul, mul_assoc (B.fwdPropagator 1),
      τ.tracial (B.fwdPropagator 1)]
    simp only [mul_assoc]
  have hxK : x * B.fwdPropagator 1 = 0 := τ.faithful (x * B.fwdPropagator 1) hcy
  have h1 : B.fwdPropagator 1 * (1 - B.fwd) = 1 := by
    simpa using B.fwdPropagator_mul_one_sub 1
  calc
    x = x * (B.fwdPropagator 1 * (1 - B.fwd)) := by rw [h1, mul_one]
    _ = (x * B.fwdPropagator 1) * (1 - B.fwd) := by rw [mul_assoc]
    _ = 0 := by rw [hxK, zero_mul]

/-- Exact non-traciality obstruction: for any bounded system with nilpotent communication,
`B.propagatorState τ` is tracial on `B.Alg` if and only if `B.fwd = 0`. -/
theorem propagatorState_tracial_iff_fwd_eq_zero (τ : B.FaithfulTracialState) :
    (∀ x y : B.Alg, B.propagatorState τ (x * y) = B.propagatorState τ (y * x)) ↔ B.fwd = 0 := by
  constructor
  · intro htr
    have hcomm_rho : ∀ x : B.Alg, Commute (B.propagatorDensity τ) x := by
      intro x
      change B.propagatorDensity τ * x = x * B.propagatorDensity τ
      rw [← sub_eq_zero]
      apply τ.eq_zero_of_mul_eq_zero
      intro y
      rw [sub_mul, map_sub, sub_eq_zero]
      have hxy := htr x y
      rw [propagatorState_apply, propagatorState_apply, ← mul_assoc] at hxy
      rw [hxy, τ.tracial (B.propagatorDensity τ) (y * x), mul_assoc,
        τ.tracial y (x * B.propagatorDensity τ)]
    have hcomm_inv : Commute (B.propagatorDensityInv τ) (1 - B.fwd) := by
      have h := hcomm_rho (1 - B.fwd)
      calc
        B.propagatorDensityInv τ * (1 - B.fwd)
          = B.propagatorDensityInv τ * (1 - B.fwd) *
              (B.propagatorDensity τ * B.propagatorDensityInv τ) := by
            rw [B.propagatorDensity_mul_inv τ, mul_one]
        _ = B.propagatorDensityInv τ * ((1 - B.fwd) * B.propagatorDensity τ) *
              B.propagatorDensityInv τ := by
            simp only [mul_assoc]
        _ = B.propagatorDensityInv τ * (B.propagatorDensity τ * (1 - B.fwd)) *
              B.propagatorDensityInv τ := by
            rw [h.symm.eq]
        _ = (B.propagatorDensityInv τ * B.propagatorDensity τ) * (1 - B.fwd) *
              B.propagatorDensityInv τ := by
            simp only [mul_assoc]
        _ = (1 - B.fwd) * B.propagatorDensityInv τ := by
            rw [B.propagatorDensityInv_mul τ, one_mul]
    have hcomm_ginv : Commute B.propagatorGramInv (1 - B.fwd) := by
      have h := hcomm_inv.eq
      rw [propagatorDensityInv, smul_mul_assoc, mul_smul_comm] at h
      have hsmul := congrArg ((τ.toPosMap B.propagatorGram)⁻¹ • ·) h
      simp only [smul_smul, inv_mul_cancel₀ (B.tracial_propagatorGram_ne_zero τ),
        one_smul] at hsmul
      exact hsmul
    have hnormal : star (1 - B.fwd) * (1 - B.fwd) = (1 - B.fwd) * star (1 - B.fwd) := by
      have h := congrArg (· * B.fwdPropagator 1) hcomm_ginv.eq
      have hK : (1 - B.fwd) * B.fwdPropagator 1 = 1 := by
        simpa using B.one_sub_mul_fwdPropagator 1
      simp only [propagatorGramInv, mul_assoc, hK, mul_one] at h
      exact h
    have hbf : Commute B.bwd B.fwd := by
      rw [bwd]
      change star B.fwd * B.fwd = B.fwd * star B.fwd
      rw [star_sub, star_one] at hnormal
      have hexp1 : (1 - star B.fwd) * (1 - B.fwd) =
          1 - B.fwd - star B.fwd + star B.fwd * B.fwd := by noncomm_ring
      have hexp2 : (1 - B.fwd) * (1 - star B.fwd) =
          1 - B.fwd - star B.fwd + B.fwd * star B.fwd := by noncomm_ring
      rw [hexp1, hexp2] at hnormal
      exact add_left_cancel hnormal
    exact B.commute_bwd_fwd_iff_fwd_eq_zero.mp hbf
  · intro hf x y
    rcases B.exists_smul_one_of_fwd_eq_zero hf x with ⟨cx, rfl⟩
    rcases B.exists_smul_one_of_fwd_eq_zero hf y with ⟨cy, rfl⟩
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm cx cy]

/-- Symmetrized `ℤ₂`-invariant propagator state `ω_sym = (1/2)(ω_K + ω_K ∘ flipAut)`. -/
noncomputable def symPropagatorState (τ : B.FaithfulTracialState) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    ((2 : ℂ)⁻¹) • ((B.propagatorState τ).toLinearMap +
      (pullbackPosMap B.flipAut.toStarAlgHom (B.propagatorState τ)).toLinearMap)
  monotone' := monotone_of_nonneg_star_mul_self _ fun x ↦ by
    dsimp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    refine inv_pos_complex_mul_nonneg (by norm_num : (0 : ℂ) ≤ 2) (add_nonneg ?_ ?_)
    · have h := (B.propagatorState τ).monotone' (star_mul_self_nonneg x)
      simpa using h
    · have h := (pullbackPosMap B.flipAut.toStarAlgHom
        (B.propagatorState τ)).monotone' (star_mul_self_nonneg x)
      simpa using h

@[simp]
theorem symPropagatorState_apply (τ : B.FaithfulTracialState) (x : B.Alg) :
    B.symPropagatorState τ x =
      ((2 : ℂ)⁻¹) * (B.propagatorState τ x + B.propagatorState τ (B.flipAut x)) :=
  rfl

@[simp]
theorem symPropagatorState_one (τ : B.FaithfulTracialState) : B.symPropagatorState τ 1 = 1 := by
  rw [symPropagatorState_apply, map_one B.flipAut, B.propagatorState_one τ]
  norm_num

@[simp]
theorem symPropagatorState_flipAut (τ : B.FaithfulTracialState) (x : B.Alg) :
    B.symPropagatorState τ (B.flipAut x) = B.symPropagatorState τ x := by
  rw [symPropagatorState_apply, symPropagatorState_apply, B.flipAut_flipAut, add_comm]

theorem isFaithful_symPropagatorState (τ : B.FaithfulTracialState) :
    IsFaithful (B.symPropagatorState τ) := by
  intro x hx
  rw [symPropagatorState_apply] at hx
  have hsum : B.propagatorState τ (star x * x) +
      B.propagatorState τ (B.flipAut (star x * x)) = 0 :=
    (mul_eq_zero.mp hx).resolve_left (by norm_num)
  have h1 : (0 : ℂ) ≤ B.propagatorState τ (star x * x) := by
    have h := (B.propagatorState τ).monotone' (star_mul_self_nonneg x)
    simpa using h
  have h2 : (0 : ℂ) ≤ B.propagatorState τ (B.flipAut (star x * x)) := by
    rw [map_mul, map_star]
    have h := (B.propagatorState τ).monotone' (star_mul_self_nonneg (B.flipAut x))
    simpa using h
  have h1re : 0 ≤ (B.propagatorState τ (star x * x)).re := by
    simpa using (Complex.le_def.mp h1).1
  have h2re : 0 ≤ (B.propagatorState τ (B.flipAut (star x * x))).re := by
    simpa using (Complex.le_def.mp h2).1
  have hre : (B.propagatorState τ (star x * x)).re = 0 := by
    have h := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.zero_re] at h
    linarith
  have him : (B.propagatorState τ (star x * x)).im = 0 :=
    (Complex.le_def.mp h1).2.symm
  exact B.isFaithful_propagatorState τ x (Complex.ext hre him)

/-- Canonical faithful tracial state on `BoundedSystem.trivial` (`Alg = ℂ`). -/
noncomputable def trivialTracialState : BoundedSystem.trivial.FaithfulTracialState where
  toPosMap :=
    { toLinearMap := LinearMap.id
      monotone' := fun _ _ h ↦ h }
  map_one := rfl
  tracial := fun (x y : ℂ) ↦ mul_comm x y
  faithful := fun (x : ℂ) hx ↦ by
    change star x * x = 0 at hx
    change x = (0 : ℂ)
    have hre := congrArg Complex.re hx
    simp only [Complex.zero_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, neg_mul, sub_neg_eq_add] at hre
    exact Complex.ext (by simp; nlinarith [sq_nonneg x.re, sq_nonneg x.im])
      (by simp; nlinarith [sq_nonneg x.re, sq_nonneg x.im])
  flipAut_inv _ := rfl
  signAut_inv _ := rfl


/-- Any `signAut`-invariant tracial state annihilates every odd power of `B.fwd`. -/
theorem FaithfulTracialState.odd_pow_fwd_eq_zero (τ : B.FaithfulTracialState) (k : ℕ) :
    τ.toPosMap (B.fwd ^ (2 * k + 1)) = 0 := by
  have h : τ.toPosMap (B.fwd ^ (2 * k + 1)) = -τ.toPosMap (B.fwd ^ (2 * k + 1)) := by
    calc
      τ.toPosMap (B.fwd ^ (2 * k + 1))
        = τ.toPosMap (B.signAut (B.fwd ^ (2 * k + 1))) := (τ.signAut_inv _).symm
      _ = τ.toPosMap ((-B.fwd) ^ (2 * k + 1)) := by rw [map_pow, B.signAut_fwd]
      _ = τ.toPosMap (-(B.fwd ^ (2 * k + 1))) := by rw [Odd.neg_pow ⟨k, rfl⟩]
      _ = -τ.toPosMap (B.fwd ^ (2 * k + 1)) := map_neg _ _
  have h2 : (2 : ℂ) * τ.toPosMap (B.fwd ^ (2 * k + 1)) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Any `signAut`-invariant tracial state annihilates every odd power of `B.symGen`. -/
theorem FaithfulTracialState.odd_pow_symGen_eq_zero (τ : B.FaithfulTracialState) (k : ℕ) :
    τ.toPosMap (B.symGen ^ (2 * k + 1)) = 0 := by
  have h : τ.toPosMap (B.symGen ^ (2 * k + 1)) = -τ.toPosMap (B.symGen ^ (2 * k + 1)) := by
    calc
      τ.toPosMap (B.symGen ^ (2 * k + 1))
        = τ.toPosMap (B.signAut (B.symGen ^ (2 * k + 1))) := (τ.signAut_inv _).symm
      _ = τ.toPosMap ((-B.symGen) ^ (2 * k + 1)) := by rw [map_pow, B.signAut_symGen]
      _ = τ.toPosMap (-(B.symGen ^ (2 * k + 1))) := by rw [Odd.neg_pow ⟨k, rfl⟩]
      _ = -τ.toPosMap (B.symGen ^ (2 * k + 1)) := map_neg _ _
  have h2 : (2 : ℂ) * τ.toPosMap (B.symGen ^ (2 * k + 1)) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Any `signAut`-invariant tracial state annihilates every odd power of `B.fluxGen`. -/
theorem FaithfulTracialState.odd_pow_fluxGen_eq_zero (τ : B.FaithfulTracialState) (k : ℕ) :
    τ.toPosMap (B.fluxGen ^ (2 * k + 1)) = 0 := by
  have h : τ.toPosMap (B.fluxGen ^ (2 * k + 1)) = -τ.toPosMap (B.fluxGen ^ (2 * k + 1)) := by
    calc
      τ.toPosMap (B.fluxGen ^ (2 * k + 1))
        = τ.toPosMap (B.signAut (B.fluxGen ^ (2 * k + 1))) := (τ.signAut_inv _).symm
      _ = τ.toPosMap ((-B.fluxGen) ^ (2 * k + 1)) := by rw [map_pow, B.signAut_fluxGen]
      _ = τ.toPosMap (-(B.fluxGen ^ (2 * k + 1))) := by rw [Odd.neg_pow ⟨k, rfl⟩]
      _ = -τ.toPosMap (B.fluxGen ^ (2 * k + 1)) := map_neg _ _
  have h2 : (2 : ℂ) * τ.toPosMap (B.fluxGen ^ (2 * k + 1)) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end BoundedSystem
