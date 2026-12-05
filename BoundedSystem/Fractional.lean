module

public import BoundedSystem.Dissipation

/-!
This module develops dyadic fractional powers via continuous functional calculus for any
`BoundedSystem`:

- Operator square root `opSqrt a = cfc Real.sqrt a` and modulus `opAbs x = opSqrt (star x * x)`.
- Degree-gauging identities `gnsNormSq ω (opSqrt a) = (ω a).re` and
  `gnsNormSq ω (opSqrt (opAbs x)) = gnsL1Norm ω x`, plus operator Hellinger distance
  `hellingerDistSq` and fidelity `opFidelity`.
- Covariance of `opSqrt`, `opAbs`, and `gnsL1Norm` under unital `*-endomorphisms`, including the
  binary scale shift `scaleShift s₁ s₂`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralFractional

variable {B : BoundedSystem.{u}}

/-- Positive operator square root `cfc Real.sqrt a` (`a^(1/2)`). -/
noncomputable def opSqrt (a : B.Alg) : B.Alg :=
  cfc Real.sqrt a

/-- Operator modulus `opSqrt (star x * x)` (`|x| = (x* x)^(1/2)`). -/
noncomputable def opAbs (x : B.Alg) : B.Alg :=
  opSqrt (star x * x)

/-- Linear `L¹` state functional `(ω (opAbs x)).re` gauged from `gnsNormSq` via `opSqrt`. -/
noncomputable def gnsL1Norm (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : ℝ :=
  (ω (opAbs x)).re

theorem isSelfAdjoint_opSqrt (a : B.Alg) : IsSelfAdjoint (opSqrt a) :=
  cfc_predicate Real.sqrt a

theorem opSqrt_nonneg (a : B.Alg) : (0 : B.Alg) ≤ opSqrt a :=
  cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x

theorem opSqrt_mul_self {a : B.Alg} (ha : (0 : B.Alg) ≤ a) : opSqrt a * opSqrt a = a := by
  have : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha
  unfold opSqrt
  rw [← cfc_mul Real.sqrt Real.sqrt a Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) a = cfc (id : ℝ → ℝ) a :=
    cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg ha hx)
  rw [hcongr, cfc_id ℝ a]

/-- Any nonnegative element `b` satisfying `b * b = c` equals `opSqrt c`. -/
theorem opSqrt_unique {b c : B.Alg} (hb : (0 : B.Alg) ≤ b) (hsq : b * b = c) :
    b = opSqrt c := by
  have : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb
  rw [← hsq]
  unfold opSqrt
  have hbb : b * b = cfc (fun x : ℝ ↦ x * x) b := by
    have hmul : cfc (fun x : ℝ ↦ x * x) b = cfc (id : ℝ → ℝ) b * cfc (id : ℝ → ℝ) b :=
      cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) b continuous_id.continuousOn
        continuous_id.continuousOn
    rw [cfc_id ℝ b] at hmul
    exact hmul.symm
  have hcomp : cfc (Real.sqrt ∘ fun x : ℝ ↦ x * x) b =
      cfc Real.sqrt (cfc (fun x : ℝ ↦ x * x) b) :=
    cfc_comp Real.sqrt (fun x : ℝ ↦ x * x) b
  rw [hbb, ← hcomp]
  have hcongr : cfc (Real.sqrt ∘ fun x : ℝ ↦ x * x) b = cfc (id : ℝ → ℝ) b :=
    cfc_congr fun x hx ↦ Real.sqrt_mul_self (spectrum_nonneg_of_nonneg hb hx)
  rw [hcongr, cfc_id ℝ b]

theorem opSqrt_mem_closed_starSubalgebra {S : StarSubalgebra ℂ B.Alg}
    (hS : IsClosed (S : Set B.Alg)) {a : B.Alg} (ha : a ∈ S) :
    opSqrt a ∈ S := by
  have : IsClosed (S : Set B.Alg) := hS
  exact cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) Real.sqrt ha

theorem opSqrt_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {a : B.Alg}
    (ha : a ∈ stateCentralizer ω) : opSqrt a ∈ stateCentralizer ω :=
  opSqrt_mem_closed_starSubalgebra (stateCentralizer_closed ω) ha

theorem isSelfAdjoint_opAbs (x : B.Alg) : IsSelfAdjoint (opAbs x) :=
  isSelfAdjoint_opSqrt (star x * x)

theorem opAbs_nonneg (x : B.Alg) : (0 : B.Alg) ≤ opAbs x :=
  opSqrt_nonneg (star x * x)

theorem opAbs_mul_self (x : B.Alg) : opAbs x * opAbs x = star x * x :=
  opSqrt_mul_self (star_mul_self_nonneg x)

theorem opAbs_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {x : B.Alg}
    (hx : x ∈ stateCentralizer ω) : opAbs x ∈ stateCentralizer ω :=
  opSqrt_mem_stateCentralizer (mul_mem (star_mem hx) hx)

theorem gnsNormSq_eq_posMap_opAbs_sq (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    gnsNormSq ω x = (ω (opAbs x * opAbs x)).re := by
  rw [opAbs_mul_self]; rfl

theorem gnsNormSq_opSqrt_eq_re (ω : B.Alg →ₚ[ℂ] ℂ) {a : B.Alg} (ha : (0 : B.Alg) ≤ a) :
    gnsNormSq ω (opSqrt a) = (ω a).re := by
  unfold gnsNormSq
  rw [(isSelfAdjoint_opSqrt a).star_eq, opSqrt_mul_self ha]

/-- Replacing `x` with `opSqrt (opAbs x)` gauges quadratic `gnsNormSq` into linear `gnsL1Norm`. -/
theorem gnsNormSq_opSqrt_opAbs_eq_gnsL1Norm (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    gnsNormSq ω (opSqrt (opAbs x)) = gnsL1Norm ω x :=
  gnsNormSq_opSqrt_eq_re ω (opAbs_nonneg x)

theorem gnsL1Norm_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : 0 ≤ gnsL1Norm ω x :=
  (Complex.nonneg_iff.mp (ω.map_nonneg (opAbs_nonneg x))).1

theorem opSqrt_zero : opSqrt (0 : B.Alg) = 0 :=
  (opSqrt_unique le_rfl (mul_zero 0)).symm

theorem opAbs_zero : opAbs (0 : B.Alg) = 0 := by
  rw [opAbs, star_zero, zero_mul, opSqrt_zero]

theorem gnsL1Norm_zero (ω : B.Alg →ₚ[ℂ] ℂ) : gnsL1Norm ω 0 = 0 := by
  simp [gnsL1Norm, opAbs_zero]

theorem opSqrt_one : opSqrt (1 : B.Alg) = 1 := by
  have h01 : (0 : B.Alg) ≤ 1 := by simp
  exact (opSqrt_unique h01 (mul_one 1)).symm

theorem opAbs_eq_one_of_isometry {s : B.Alg} (hs : star s * s = 1) : opAbs s = 1 := by
  rw [opAbs, hs, opSqrt_one]

theorem opSqrt_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) {a : B.Alg} (ha : (0 : B.Alg) ≤ a) :
    Φ (opSqrt a) = opSqrt (Φ a) := by
  have hnn : (0 : B.Alg) ≤ Φ (opSqrt a) := by
    have hsq : star (opSqrt (opSqrt a)) * opSqrt (opSqrt a) = opSqrt a := by
      rw [(isSelfAdjoint_opSqrt (opSqrt a)).star_eq, opSqrt_mul_self (opSqrt_nonneg a)]
    rw [← hsq, map_mul, map_star]
    exact star_mul_self_nonneg (Φ (opSqrt (opSqrt a)))
  exact opSqrt_unique hnn (by rw [← map_mul, opSqrt_mul_self ha])

theorem opAbs_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    Φ (opAbs x) = opAbs (Φ x) := by
  unfold opAbs
  rw [opSqrt_starAlgHom Φ (star_mul_self_nonneg x), map_mul, map_star]

theorem gnsL1Norm_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (x : B.Alg) :
    gnsL1Norm ω (Φ x) = gnsL1Norm ω x := by
  unfold gnsL1Norm
  rw [← opAbs_starAlgHom, hinv]

theorem opSqrt_scaleShift {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) {a : B.Alg} (ha : (0 : B.Alg) ≤ a) :
    scaleShift s₁ s₂ (opSqrt a) = opSqrt (scaleShift s₁ s₂ a) := by
  let α : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := scaleShift s₁ s₂
      map_one' := scaleShift_one hsum
      map_mul' := scaleShift_mul h1 h2 hsum
      map_zero' := scaleShift_zero s₁ s₂
      map_add' := scaleShift_add s₁ s₂
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, scaleShift, mul_smul_comm, smul_mul_assoc,
          mul_one, ← smul_add, hsum]
      map_star' := scaleShift_star s₁ s₂ }
  exact opSqrt_starAlgHom α ha

theorem opAbs_scaleShift {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (x : B.Alg) :
    scaleShift s₁ s₂ (opAbs x) = opAbs (scaleShift s₁ s₂ x) := by
  unfold opAbs
  rw [opSqrt_scaleShift h1 h2 hsum (star_mul_self_nonneg x), scaleShift_mul h1 h2 hsum,
    scaleShift_star]

theorem gnsL1Norm_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (x : B.Alg) :
    gnsL1Norm ω (heisenbergEvol H hH x) = gnsL1Norm ω x :=
  gnsL1Norm_starAlgHom_of_invariant (Φ := (heisenbergEvol H hH).toStarAlgHom)
    (posMap_heisenbergEvol hH_cent hH) x

/-- The binary scale shift does not fix the branch projection `s₁ * star s₁`, separating algebraic
scale covariance from state invariance `ω ∘ scaleShift s₁ s₂ = ω`. -/
theorem scaleShift_proj_ne {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    scaleShift s₁ s₂ (s₁ * star s₁) ≠ s₁ * star s₁ := by
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun a : B.Alg ↦ star s₁ * a * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h
    exact add_eq_left.mp h
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12
    simpa [star_mul] using h
  intro heq
  have hconj := congrArg (fun a : B.Alg ↦ star s₂ * a * s₂) heq
  have hl : star s₂ * scaleShift s₁ s₂ (s₁ * star s₁) * s₂ = s₁ * star s₁ := by
    unfold scaleShift
    rw [mul_add, add_mul]
    have ht1 : star s₂ * (s₁ * (s₁ * star s₁) * star s₁) * s₂ = 0 := by
      calc star s₂ * (s₁ * (s₁ * star s₁) * star s₁) * s₂
          = (star s₂ * s₁) * (s₁ * star s₁) * star s₁ * s₂ := by simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul, zero_mul, zero_mul]
    have ht2 : star s₂ * (s₂ * (s₁ * star s₁) * star s₂) * s₂ = s₁ * star s₁ := by
      calc star s₂ * (s₂ * (s₁ * star s₁) * star s₂) * s₂
          = (star s₂ * s₂) * (s₁ * star s₁) * (star s₂ * s₂) := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h2, one_mul, mul_one]
    rw [ht1, ht2, zero_add]
  have hr : star s₂ * (s₁ * star s₁) * s₂ = 0 := by
    calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by simp only [mul_assoc]
      _ = 0 := by rw [h21, zero_mul]
  rw [hl, hr] at hconj
  have h10 := congrArg (fun a : B.Alg ↦ star s₁ * a * s₁) hconj
  rw [mul_zero, zero_mul] at h10
  have h11 : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
    calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one]
  rw [h11] at h10
  exact one_ne_zero h10

/-- Operator modulus scales positively under `((‖s‖ : ℝ) : ℂ) • ·`. -/
theorem opAbs_rescale (s x : B.Alg) :
    opAbs (((‖s‖ : ℝ) : ℂ) • x) = ((‖s‖ : ℝ) : ℂ) • opAbs x := by
  have hnn : (0 : B.Alg) ≤ ((‖s‖ : ℝ) : ℂ) • opAbs x := by
    have hr : (0 : ℝ) ≤ ‖s‖ := norm_nonneg s
    have hsq : star (((Real.sqrt ‖s‖ : ℝ) : ℂ) • opSqrt (opAbs x)) *
        (((Real.sqrt ‖s‖ : ℝ) : ℂ) • opSqrt (opAbs x)) = ((‖s‖ : ℝ) : ℂ) • opAbs x := by
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hr,
        (isSelfAdjoint_opSqrt (opAbs x)).star_eq, opSqrt_mul_self (opAbs_nonneg x)]
    rw [← hsq]
    exact star_mul_self_nonneg _
  have hsq : (((‖s‖ : ℝ) : ℂ) • opAbs x) * (((‖s‖ : ℝ) : ℂ) • opAbs x) =
      star (((‖s‖ : ℝ) : ℂ) • x) * (((‖s‖ : ℝ) : ℂ) • x) := by
    rw [smul_mul_smul_comm, opAbs_mul_self, star_smul, Complex.star_def, Complex.conj_ofReal,
      smul_mul_smul_comm]
  exact (opSqrt_unique hnn hsq).symm

/-- `gnsL1Norm ω` is positively homogeneous of degree 1 under `((‖s‖ : ℝ) : ℂ) • ·`. -/
theorem gnsL1Norm_rescale (ω : B.Alg →ₚ[ℂ] ℂ) (s x : B.Alg) :
    gnsL1Norm ω (((‖s‖ : ℝ) : ℂ) • x) = ‖s‖ * gnsL1Norm ω x := by
  unfold gnsL1Norm
  rw [opAbs_rescale, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- Operator Hellinger / Wigner–Yanase squared distance `hsDistSq ω (opSqrt ρ₁) (opSqrt ρ₂)`. -/
noncomputable def hellingerDistSq (ω : B.Alg →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : B.Alg) : ℝ :=
  hsDistSq ω (opSqrt ρ₁) (opSqrt ρ₂)

/-- Operator fidelity `(ω (opSqrt ρ₁ * opSqrt ρ₂)).re`. -/
noncomputable def opFidelity (ω : B.Alg →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : B.Alg) : ℝ :=
  (ω (opSqrt ρ₁ * opSqrt ρ₂)).re

theorem hellingerDistSq_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : B.Alg) :
    0 ≤ hellingerDistSq ω ρ₁ ρ₂ :=
  hsDistSq_nonneg ω _ _

theorem hellingerDistSq_self (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) :
    hellingerDistSq ω ρ ρ = 0 := by
  simp [hellingerDistSq, hsDistSq]

/-- Expansion of `hellingerDistSq ω ρ₁ ρ₂` in terms of `opSqrt ρ₁` and `opSqrt ρ₂` for nonnegative
elements `ρ₁, ρ₂`. -/
theorem hellingerDistSq_eq_sub_opSqrt_mul (ω : B.Alg →ₚ[ℂ] ℂ) {ρ₁ ρ₂ : B.Alg}
    (h1 : (0 : B.Alg) ≤ ρ₁) (h2 : (0 : B.Alg) ≤ ρ₂) :
    hellingerDistSq ω ρ₁ ρ₂ =
      (ω ρ₁).re + (ω ρ₂).re - (ω (opSqrt ρ₁ * opSqrt ρ₂)).re -
        (ω (opSqrt ρ₂ * opSqrt ρ₁)).re := by
  let a : B.Alg := opSqrt ρ₁
  let b : B.Alg := opSqrt ρ₂
  have ha : IsSelfAdjoint a := isSelfAdjoint_opSqrt ρ₁
  have hb : IsSelfAdjoint b := isSelfAdjoint_opSqrt ρ₂
  have hsq : star (a - b) * (a - b) = ρ₁ - a * b - b * a + ρ₂ := by
    rw [star_sub, ha.star_eq, hb.star_eq]
    simp only [sub_mul, mul_sub]
    rw [opSqrt_mul_self h1, opSqrt_mul_self h2]
    abel
  change (ω (star (a - b) * (a - b))).re = _
  rw [hsq, map_add, map_sub, map_sub, Complex.add_re, Complex.sub_re, Complex.sub_re]
  ring

/-- For normalized nonnegative densities (`ω ρ₁ = 1`, `ω ρ₂ = 1`), operator fidelity satisfies
`opFidelity ω ρ₁ ρ₂ ≤ 1`. -/
theorem opFidelity_le_one (ω : B.Alg →ₚ[ℂ] ℂ) {ρ₁ ρ₂ : B.Alg}
    (h1 : (0 : B.Alg) ≤ ρ₁) (h2 : (0 : B.Alg) ≤ ρ₂) (hω1 : ω ρ₁ = 1) (hω2 : ω ρ₂ = 1) :
    opFidelity ω ρ₁ ρ₂ ≤ 1 := by
  have hexp := hellingerDistSq_eq_sub_opSqrt_mul ω h1 h2
  have hnn := hellingerDistSq_nonneg ω ρ₁ ρ₂
  have hcross : (ω (opSqrt ρ₂ * opSqrt ρ₁)).re = (ω (opSqrt ρ₁ * opSqrt ρ₂)).re := by
    have hst : star (opSqrt ρ₁ * opSqrt ρ₂) = opSqrt ρ₂ * opSqrt ρ₁ := by
      rw [star_mul, (isSelfAdjoint_opSqrt ρ₁).star_eq, (isSelfAdjoint_opSqrt ρ₂).star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  rw [hω1, hω2, Complex.one_re, hcross] at hexp
  change (ω (opSqrt ρ₁ * opSqrt ρ₂)).re ≤ 1
  linarith

theorem hellingerDistSq_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) {ρ₁ ρ₂ : B.Alg}
    (h1 : (0 : B.Alg) ≤ ρ₁) (h2 : (0 : B.Alg) ≤ ρ₂) :
    hellingerDistSq ω (Φ ρ₁) (Φ ρ₂) = hellingerDistSq ω ρ₁ ρ₂ := by
  unfold hellingerDistSq
  rw [← opSqrt_starAlgHom Φ h1, ← opSqrt_starAlgHom Φ h2, hsDistSq_starAlgHom_of_invariant hinv]

theorem opFidelity_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) {ρ₁ ρ₂ : B.Alg}
    (h1 : (0 : B.Alg) ≤ ρ₁) (h2 : (0 : B.Alg) ≤ ρ₂) :
    opFidelity ω (Φ ρ₁) (Φ ρ₂) = opFidelity ω ρ₁ ρ₂ := by
  unfold opFidelity
  rw [← opSqrt_starAlgHom Φ h1, ← opSqrt_starAlgHom Φ h2, ← map_mul, hinv]

theorem hellingerDistSq_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H ρ₁ ρ₂ : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H)
    (h1 : (0 : B.Alg) ≤ ρ₁) (h2 : (0 : B.Alg) ≤ ρ₂) :
    hellingerDistSq ω (heisenbergEvol H hH ρ₁) (heisenbergEvol H hH ρ₂) =
      hellingerDistSq ω ρ₁ ρ₂ :=
  hellingerDistSq_starAlgHom_of_invariant (Φ := (heisenbergEvol H hH).toStarAlgHom)
    (posMap_heisenbergEvol hH_cent hH) h1 h2

theorem opFidelity_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H ρ₁ ρ₂ : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H)
    (h1 : (0 : B.Alg) ≤ ρ₁) (h2 : (0 : B.Alg) ≤ ρ₂) :
    opFidelity ω (heisenbergEvol H hH ρ₁) (heisenbergEvol H hH ρ₂) =
      opFidelity ω ρ₁ ρ₂ :=
  opFidelity_starAlgHom_of_invariant (Φ := (heisenbergEvol H hH).toStarAlgHom)
    (posMap_heisenbergEvol hH_cent hH) h1 h2

end GeneralFractional
