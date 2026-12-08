module

public import BoundedSystem.Dissipation

/-!
This module defines the functional-calculus operators `opSqrt a`, `opAbs x`, and the GNS L1 norm
`gnsL1Norm ω x = (ω (opAbs x)).re` on a `BoundedSystem`:

- Self-adjointness, positivity, square laws (`opSqrt_mul_self`, `opAbs_mul_self`), and closed
  `*-subalgebra` / `stateCentralizer` closure.
- Covariance under `*-endomorphisms` (`opSqrt_starAlgHom`, `opAbs_starAlgHom`,
  `gnsL1Norm_starAlgHom_of_invariant`).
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

theorem opSqrt_mul_self {a : B.Alg} (ha : (0 : B.Alg) ≤ a) : star (opSqrt a) * opSqrt a = a := by
  rw [(isSelfAdjoint_opSqrt a).star_eq]
  have : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha
  unfold opSqrt
  rw [← cfc_mul Real.sqrt Real.sqrt a Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) a = cfc (id : ℝ → ℝ) a :=
    cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg ha hx)
  rw [hcongr, cfc_id ℝ a]

/-- For any nonnegative element `b`, `opSqrt (star b * b) = b`. -/
theorem opSqrt_star_mul_self {b : B.Alg} (hb : (0 : B.Alg) ≤ b) :
    b = opSqrt (star b * b) := by
  have hb_sa : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb
  rw [hb_sa.star_eq]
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

theorem opAbs_mul_self (x : B.Alg) : star (opAbs x) * opAbs x = star x * x :=
  opSqrt_mul_self (star_mul_self_nonneg x)

theorem opAbs_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {x : B.Alg}
    (hx : x ∈ stateCentralizer ω) : opAbs x ∈ stateCentralizer ω :=
  opSqrt_mem_stateCentralizer (mul_mem (star_mem hx) hx)

theorem gnsNormSq_eq_posMap_opAbs_sq (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    gnsNormSq ω x = (ω (star (opAbs x) * opAbs x)).re := by
  rw [opAbs_mul_self]; rfl

theorem gnsNormSq_opSqrt_eq_re (ω : B.Alg →ₚ[ℂ] ℂ) {a : B.Alg} (ha : (0 : B.Alg) ≤ a) :
    gnsNormSq ω (opSqrt a) = (ω a).re := by
  unfold gnsNormSq
  rw [opSqrt_mul_self ha]

/-- Replacing `x` with `opSqrt (opAbs x)` gauges quadratic `gnsNormSq` into linear `gnsL1Norm`. -/
theorem gnsNormSq_opSqrt_opAbs_eq_gnsL1Norm (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    gnsNormSq ω (opSqrt (opAbs x)) = gnsL1Norm ω x :=
  gnsNormSq_opSqrt_eq_re ω (opAbs_nonneg x)

theorem gnsL1Norm_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : 0 ≤ gnsL1Norm ω x :=
  (Complex.nonneg_iff.mp (ω.map_nonneg (opAbs_nonneg x))).1

theorem opSqrt_zero : opSqrt (0 : B.Alg) = 0 := by
  simpa using (opSqrt_star_mul_self (B := B) (b := 0) le_rfl).symm

theorem opAbs_zero : opAbs (0 : B.Alg) = 0 := by
  rw [opAbs, star_zero, zero_mul, opSqrt_zero]

theorem gnsL1Norm_zero (ω : B.Alg →ₚ[ℂ] ℂ) : gnsL1Norm ω 0 = 0 := by
  simp [gnsL1Norm, opAbs_zero]

theorem opSqrt_one : opSqrt (1 : B.Alg) = 1 := by
  have h01 : (0 : B.Alg) ≤ 1 := by simp
  simpa using (opSqrt_star_mul_self (B := B) (b := 1) h01).symm

theorem opAbs_eq_one_of_isometry {s : B.Alg} (hs : star s * s = 1) : opAbs s = 1 := by
  rw [opAbs, hs, opSqrt_one]

theorem opSqrt_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) {a : B.Alg} (ha : (0 : B.Alg) ≤ a) :
    Φ (opSqrt a) = opSqrt (Φ a) := by
  have hnn : (0 : B.Alg) ≤ Φ (opSqrt a) := by
    have hsq : star (opSqrt (opSqrt a)) * opSqrt (opSqrt a) = opSqrt a :=
      opSqrt_mul_self (opSqrt_nonneg a)
    rw [← hsq, map_mul, map_star]
    exact star_mul_self_nonneg (Φ (opSqrt (opSqrt a)))
  have h1 := opSqrt_star_mul_self hnn
  rwa [← map_star, ← map_mul, opSqrt_mul_self ha] at h1

theorem opAbs_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    Φ (opAbs x) = opAbs (Φ x) := by
  unfold opAbs
  rw [opSqrt_starAlgHom Φ (star_mul_self_nonneg x), map_mul, map_star]

theorem gnsL1Norm_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : pullbackPosMap Φ ω = ω) (x : B.Alg) :
    gnsL1Norm ω (Φ x) = gnsL1Norm ω x := by
  have h : ω (Φ (opAbs x)) = ω (opAbs x) :=
    congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ (opAbs x)) hinv
  unfold gnsL1Norm
  rw [← opAbs_starAlgHom, h]

end GeneralFractional
