module

public import BoundedSystem.QuantumUncertainty

/-!
This module develops C⋆-algebraic quantum mechanics for any `BoundedSystem`:

- Positive-cone kinematics (`isSelfAdjoint_of_nonneg`, `star_mul_nonneg_of_nonneg`,
  `proj_mul_nonneg_of_nonneg`) and GNS orbit map `gnsOrbitMap ω` with dense range.
- Density states `IsDensityState ω ρ` (`ρ ∈ stateCentralizer ω ∧ 0 ≤ ρ ∧ ω ρ = 1`), normalized
  positive expectation functionals `densityPosMap ω`, the Born rule
  `bornProb ω ρ P = (ω (ρ * P)).re ∈ [0, 1]` with additivity and complementation, centralizer
  Lüders update `ludersUpdate ω P ρ`, projective pinching `projPinch`, and Robertson–Heisenberg
  uncertainty in density states (`density_robertson_heisenberg_uncertainty`).
- General non-centralizer C⋆-algebraic Lüders state
  `ludersState ω P hP hpos : B.Alg →ₚ[ℂ] ℂ` (`a ↦ (ω P)⁻¹ * ω (P * a * P)`) for any projection
  `P` with `0 < (ω P).re`, with normalization (`ludersState_one`), repeatability and idempotence
  (`ludersState_self`, `ludersState_complement`, `ludersState_idem`), Bayes sequential composition
  on commuting projections (`posMap_mul_eq_mul_ludersState_of_commute`,
  `ludersState_comp_of_commute`), non-disturbance on the commutant of `P`
  (`ludersState_nondisturb_of_commute`), `*-automorphism` covariance (`ludersState_aut`),
  agreement with `densityPosMap ω (ludersUpdate ω P 1)` on `stateCentralizer ω`
  (`ludersState_eq_densityPosMap_ludersUpdate`), and parameter-free ergodic post-measurement
  relaxation (`ludersState_ergodic_relaxation`).
- Asymmetric Powers `III_λ` non-centralizer quantum mechanics witness
  (`exists_asymmetric_powers_quantum_mechanics_witness`) exhibiting a faithful non-tracial RG-fixed
  state `ω` with KMS skew-commutation, a projection `P ∉ stateCentralizer ω`, non-centralizer
  Lüders collapse, measurement disturbance, Bayes sequential composition on a commuting projection,
  unitary flip dynamics, Robertson–Heisenberg uncertainty saturation in the post-measurement state,
  departure from the RG fixed point, and ergodic relaxation back to `ω` under
  `weightedCoarseMap s₁ s₂ ω`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open NormedSpace

universe u

section GeneralQuantumMechanics

variable {B : BoundedSystem.{u}}

/-- Every positive element `0 ≤ x` in `A` is self-adjoint. -/
theorem isSelfAdjoint_of_nonneg {x : B.Alg} (hx : 0 ≤ x) : IsSelfAdjoint x := by
  rw [StarOrderedRing.nonneg_iff] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    change star (star s * s) = star s * s
    rw [star_mul, star_star]
  | zero => exact IsSelfAdjoint.zero B.Alg
  | add u v _ _ ihu ihv => exact ihu.add ihv

/-- Congruence invariance of the positive cone (`0 ≤ ρ → 0 ≤ star a * ρ * a`). -/
theorem star_mul_nonneg_of_nonneg (a : B.Alg) {ρ : B.Alg} (hρ : 0 ≤ ρ) :
    0 ≤ star a * ρ * a := by
  rw [StarOrderedRing.nonneg_iff] at hρ ⊢
  induction hρ using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    have heq : star a * (star s * s) * a = star (s * a) * (s * a) := by
      rw [star_mul]
      simp only [mul_assoc]
    rw [heq]
    exact AddSubmonoid.subset_closure ⟨s * a, rfl⟩
  | zero =>
    rw [mul_zero, zero_mul]
    exact AddSubmonoid.zero_mem _
  | add u v _ _ ihu ihv =>
    have hdistrib : star a * (u + v) * a = star a * u * a + star a * v * a := by
      rw [mul_add, add_mul]
    rw [hdistrib]
    exact AddSubmonoid.add_mem _ ihu ihv

/-- Compression of any positive element `0 ≤ ρ` by an orthogonal projection `P` is positive. -/
theorem proj_mul_nonneg_of_nonneg {P ρ : B.Alg} (hP : IsProjection P) (hρ : 0 ≤ ρ) :
    0 ≤ P * ρ * P := by
  simpa [hP.2.star_eq] using star_mul_nonneg_of_nonneg P hρ

/-- Linear orbit map `a ↦ π_ω(a) Ω_ω` into the GNS Hilbert space `ω.GNS`. -/
noncomputable def gnsOrbitMap (ω : B.Alg →ₚ[ℂ] ℂ) : B.Alg →ₗ[ℂ] ω.GNS where
  toFun a := ω.gnsStarAlgHom a (gnsCyclicVector ω)
  map_add' a b := by rw [map_add, add_apply]
  map_smul' c a := by rw [map_smul, smul_apply, RingHom.id_apply]

@[simp]
theorem gnsOrbitMap_apply (ω : B.Alg →ₚ[ℂ] ℂ) (a : B.Alg) :
    gnsOrbitMap ω a = ω.gnsStarAlgHom a (gnsCyclicVector ω) :=
  rfl

theorem gnsOrbitMap_denseRange (ω : B.Alg →ₚ[ℂ] ℂ) : DenseRange (gnsOrbitMap ω) :=
  gns_cyclicVector_denseRange ω

/-- A quantum density state relative to `ω : A →ₚ[ℂ] ℂ` is a positive element
`ρ ∈ stateCentralizer ω` normalized by `ω ρ = 1`. -/
def IsDensityState (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) : Prop :=
  ρ ∈ stateCentralizer ω ∧ 0 ≤ ρ ∧ ω ρ = 1

theorem IsDensityState.mem_centralizer {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    ρ ∈ stateCentralizer ω :=
  hρ.1

theorem IsDensityState.nonneg {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) : 0 ≤ ρ :=
  hρ.2.1

theorem IsDensityState.posMap_eq_one {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    ω ρ = 1 :=
  hρ.2.2

theorem IsDensityState.isSelfAdjoint {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    IsSelfAdjoint ρ :=
  isSelfAdjoint_of_nonneg hρ.2.1

theorem IsDensityState.ne_zero {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    ρ ≠ 0 := by
  intro h0
  have h1 := hρ.2.2
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The reference density `1 : A` is a density state for every normalized state `ω`. -/
theorem isDensityState_one {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) : IsDensityState ω 1 :=
  ⟨one_mem (stateCentralizer ω), zero_le_one, h1⟩

/-- Quantum expectation value `⟨x⟩_ρ = ω (ρ * x)` relative to `ω`. -/
def expectation (ω : B.Alg →ₚ[ℂ] ℂ) (ρ x : B.Alg) : ℂ :=
  ω (ρ * x)

@[simp]
theorem expectation_one {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    expectation ω ρ 1 = 1 := by
  rw [expectation, mul_one, hρ.2.2]

/-- Bundled positive linear functional `x ↦ expectation ω ρ x` induced by any positive density
`ρ ∈ stateCentralizer ω`. -/
noncomputable def densityPosMap (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) (hρ_cent : ρ ∈ stateCentralizer ω)
    (hρ : 0 ≤ ρ) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := expectation ω ρ
      map_add' := fun x y ↦ by simp only [expectation, mul_add, map_add]
      map_smul' := fun c x ↦ by simp only [expectation, mul_smul_comm, map_smul, RingHom.id_apply] }
  monotone' := by
    intro x y hxy
    rw [StarOrderedRing.le_iff] at hxy
    rcases hxy with ⟨p, hp, rfl⟩
    change ω (ρ * x) ≤ ω (ρ * (x + p))
    rw [mul_add, map_add]
    have hfp : (0 : ℂ) ≤ ω (ρ * p) := by
      induction hp using AddSubmonoid.closure_induction with
      | mem _ hs =>
        rcases hs with ⟨s, rfl⟩
        exact posMap_nonneg_mul_star_mul_self_of_mem_stateCentralizer hρ_cent hρ s
      | zero => rw [mul_zero, map_zero]
      | add _ _ _ _ ha hb => rw [mul_add, map_add]; exact add_nonneg ha hb
    exact le_add_of_nonneg_right hfp

@[simp]
theorem densityPosMap_apply (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) (hρ_cent : ρ ∈ stateCentralizer ω)
    (hρ : 0 ≤ ρ) (x : B.Alg) :
    densityPosMap ω ρ hρ_cent hρ x = expectation ω ρ x :=
  rfl

/-- Expectations of self-adjoint elements in any positive centralizer density are real. -/
theorem expectation_im_eq_zero_of_isSelfAdjoint {ω : B.Alg →ₚ[ℂ] ℂ} {ρ x : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hx : IsSelfAdjoint x) :
    (expectation ω ρ x).im = 0 := by
  have hst := posMap_star (densityPosMap ω ρ hρ_cent hρ) x
  rw [densityPosMap_apply, hx.star_eq, densityPosMap_apply, Complex.star_def] at hst
  have him := congrArg Complex.im hst
  simp only [Complex.conj_im] at him
  linarith

/-- Born-rule probability `p_ρ(P) = Re (ω (ρ * P))` of outcome `P` in state `ρ`. -/
noncomputable def bornProb (ω : B.Alg →ₚ[ℂ] ℂ) (ρ P : B.Alg) : ℝ :=
  (ω (ρ * P)).re

theorem posMap_mul_proj_eq_compressed {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg}
    (hP_cent : P ∈ stateCentralizer ω) (hP : IsProjection P) (ρ : B.Alg) :
    ω (ρ * P) = ω (P * ρ * P) := by
  calc
    ω (ρ * P) = ω (ρ * (P * P)) := by rw [hP.1]
    _ = ω ((ρ * P) * P) := by rw [mul_assoc]
    _ = ω (P * ρ * P) := by rw [← hP_cent (ρ * P), mul_assoc]

theorem posMap_mul_proj_nonneg {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    (0 : ℂ) ≤ ω (ρ * P) := by
  have hmul : P = star P * P := by rw [hP.2.star_eq, hP.1]
  rw [hmul]
  exact posMap_nonneg_mul_star_mul_self_of_mem_stateCentralizer hρ_cent hρ P

theorem posMap_mul_proj_eq_bornProb {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    ω (ρ * P) = (bornProb ω ρ P : ℂ) := by
  have hnn := posMap_mul_proj_nonneg hρ_cent hρ hP
  have him : (ω (ρ * P)).im = 0 := (Complex.le_def.mp hnn).2.symm
  exact Complex.ext rfl him

@[simp]
theorem bornProb_zero (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) : bornProb ω ρ 0 = 0 := by
  simp [bornProb]

@[simp]
theorem bornProb_one {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    bornProb ω ρ 1 = 1 := by
  simp [bornProb, hρ.2.2]

theorem bornProb_nonneg {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    0 ≤ bornProb ω ρ P :=
  (Complex.le_def.mp (posMap_mul_proj_nonneg hρ_cent hρ hP)).1

theorem bornProb_complement {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P : B.Alg} (hρ : IsDensityState ω ρ) :
    bornProb ω ρ (1 - P) = 1 - bornProb ω ρ P := by
  unfold bornProb
  rw [mul_sub, mul_one, map_sub, hρ.2.2, Complex.sub_re, Complex.one_re]

theorem bornProb_le_one {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P : B.Alg} (hρ : IsDensityState ω ρ) (hP :
    IsProjection P) :
    bornProb ω ρ P ≤ 1 := by
  have hc := bornProb_nonneg hρ.1 hρ.2.1 hP.complement
  rw [bornProb_complement hρ] at hc
  linarith

/-- Finite additivity of Born probabilities on projections. -/
theorem bornProb_add {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P Q : B.Alg} :
    bornProb ω ρ (P + Q) = bornProb ω ρ P + bornProb ω ρ Q := by
  unfold bornProb
  rw [mul_add, map_add, Complex.add_re]

/-- Normalized Lüders post-measurement state `(bornProb ω ρ P)⁻¹ • (P * ρ * P)`. -/
noncomputable def ludersUpdate (ω : B.Alg →ₚ[ℂ] ℂ) (P ρ : B.Alg) : B.Alg :=
  (ω (ρ * P))⁻¹ • (P * ρ * P)

/-- Whenever `0 < bornProb ω ρ P` for `P, ρ ∈ stateCentralizer ω`, `ludersUpdate ω P ρ` is a valid
normalized density state. -/
theorem isDensityState_ludersUpdate {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ)
    (hP_cent : P ∈ stateCentralizer ω) (hP : IsProjection P) (hpos : 0 < bornProb ω ρ P) :
    IsDensityState ω (ludersUpdate ω P ρ) := by
  have hp_eq : ω (ρ * P) = (bornProb ω ρ P : ℂ) := posMap_mul_proj_eq_bornProb hρ_cent hρ hP
  have hp_ne : ω (ρ * P) ≠ 0 := by
    rw [hp_eq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold ludersUpdate
    exact SMulMemClass.smul_mem _ (mul_mem (mul_mem hP_cent hρ_cent) hP_cent)
  · unfold ludersUpdate
    let r : ℝ := √(bornProb ω ρ P)⁻¹
    have hr : r * r = (bornProb ω ρ P)⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hpos.le)
    rw [hp_eq, ← Complex.ofReal_inv, ← hr, Complex.ofReal_mul]
    have hsmul : ((r : ℂ) * (r : ℂ)) • (P * ρ * P) =
        star ((r : ℂ) • P) * ρ * ((r : ℂ) • P) := by
      rw [star_smul, hP.2.star_eq, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    rw [hsmul]
    exact star_mul_nonneg_of_nonneg ((r : ℂ) • P) hρ
  · unfold ludersUpdate
    rw [map_smul, ← posMap_mul_proj_eq_compressed hP_cent hP ρ, smul_eq_mul, inv_mul_cancel₀ hp_ne]

/-- Measuring `P` after obtaining `P` yields probability `1`. -/
theorem bornProb_ludersUpdate_self {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ)
    (hP_cent : P ∈ stateCentralizer ω) (hP : IsProjection P) (hpos : 0 < bornProb ω ρ P) :
    bornProb ω (ludersUpdate ω P ρ) P = 1 := by
  have hp_ne : ω (ρ * P) ≠ 0 := by
    rw [posMap_mul_proj_eq_bornProb hρ_cent hρ hP]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  unfold bornProb ludersUpdate
  rw [smul_mul_assoc, mul_assoc, hP.1, map_smul, ← posMap_mul_proj_eq_compressed hP_cent hP ρ,
    smul_eq_mul, inv_mul_cancel₀ hp_ne, Complex.one_re]

/-- Measuring the orthogonal complement `1 - P` after obtaining `P` yields `0`. -/
theorem bornProb_ludersUpdate_complement {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P : B.Alg} (hP : IsProjection P) :
    bornProb ω (ludersUpdate ω P ρ) (1 - P) = 0 := by
  unfold bornProb ludersUpdate
  rw [smul_mul_assoc, mul_assoc, hP.mul_complement, mul_zero, smul_zero, map_zero, Complex.zero_re]

/-- Idempotence of selective Lüders state collapse. -/
theorem ludersUpdate_idem {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ)
    (hP_cent : P ∈ stateCentralizer ω) (hP : IsProjection P) (hpos : 0 < bornProb ω ρ P) :
    ludersUpdate ω P (ludersUpdate ω P ρ) = ludersUpdate ω P ρ := by
  have h1 : ω (ludersUpdate ω P ρ * P) = 1 := by
    have hd := isDensityState_ludersUpdate hρ_cent hρ hP_cent hP hpos
    rw [posMap_mul_proj_eq_bornProb hd.1 hd.2.1 hP,
      bornProb_ludersUpdate_self hρ_cent hρ hP_cent hP hpos, Complex.ofReal_one]
  conv_lhs => rw [ludersUpdate]
  rw [h1, inv_one, one_smul]
  unfold ludersUpdate
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  calc
    P * (P * ρ * P) * P = (P * P) * ρ * (P * P) := by simp only [mul_assoc]
    _ = P * ρ * P := by rw [hP.1]

/-- Sequential Born / Bayes rule for compatible (commuting) centralizer projections. -/
theorem bornProb_mul_of_commute {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P Q : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ)
    (hP_cent : P ∈ stateCentralizer ω) (hP : IsProjection P) (hQ : IsProjection Q)
    (hcomm : Commute P Q) (hpos : 0 < bornProb ω ρ P) :
    bornProb ω ρ (P * Q) = bornProb ω ρ P * bornProb ω (ludersUpdate ω P ρ) Q := by
  have hPQ : IsProjection (P * Q) := hP.mul_of_commute hQ hcomm
  have hp_eq := posMap_mul_proj_eq_bornProb hρ_cent hρ hP
  have hp_ne : ω (ρ * P) ≠ 0 := by
    rw [hp_eq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have htr_prod : ω (ρ * (P * Q)) = ω (P * ρ * P * Q) := by
    calc
      ω (ρ * (P * Q)) = ω (ρ * ((P * P) * Q)) := by rw [hP.1]
      _ = ω (ρ * (P * (Q * P))) := by rw [mul_assoc P P Q, hcomm.eq]
      _ = ω ((ρ * P * Q) * P) := by simp only [mul_assoc]
      _ = ω (P * ρ * P * Q) := by
          rw [← hP_cent (ρ * P * Q)]
          simp only [mul_assoc]
  have hC : (bornProb ω ρ (P * Q) : ℂ) =
      (bornProb ω ρ P : ℂ) * (bornProb ω (ludersUpdate ω P ρ) Q : ℂ) := by
    have hd := isDensityState_ludersUpdate hρ_cent hρ hP_cent hP hpos
    rw [← posMap_mul_proj_eq_bornProb hρ_cent hρ hPQ, ← hp_eq,
      ← posMap_mul_proj_eq_bornProb hd.1 hd.2.1 hQ, ludersUpdate, smul_mul_assoc, map_smul,
      smul_eq_mul, mul_inv_cancel_left₀ hp_ne, htr_prod]
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hC)

/-- Weighted Lüders identity `(bornProb ω ρ P : ℂ) • ludersUpdate ω P ρ = P * ρ * P` whenever
`0 < bornProb ω ρ P`. -/
theorem bornProb_smul_ludersUpdate {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ)
    (hP : IsProjection P) (hpos : 0 < bornProb ω ρ P) :
    (bornProb ω ρ P : ℂ) • ludersUpdate ω P ρ = P * ρ * P := by
  have hp_eq := posMap_mul_proj_eq_bornProb hρ_cent hρ hP
  have hp_ne : ω (ρ * P) ≠ 0 := by
    rw [hp_eq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  unfold ludersUpdate
  rw [← hp_eq, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]

/-- Equivalence between the Born-weighted complementary Lüders ensemble and `projPinch P Q ρ`. -/
theorem sum_ludersUpdate_eq_projPinch {ω : B.Alg →ₚ[ℂ] ℂ} {ρ P Q : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ)
    (hP : IsProjection P) (hQ : IsProjection Q)
    (hpos : 0 < bornProb ω ρ P) (hposc : 0 < bornProb ω ρ Q) :
    (bornProb ω ρ P : ℂ) • ludersUpdate ω P ρ +
      (bornProb ω ρ Q : ℂ) • ludersUpdate ω Q ρ =
    projPinch P Q ρ := by
  rw [bornProb_smul_ludersUpdate hρ_cent hρ hP hpos,
    bornProb_smul_ludersUpdate hρ_cent hρ hQ hposc]
  rfl

/-- Projective pinching preserves density states whenever `P ∈ stateCentralizer ω`. -/
theorem isDensityState_projPinch {ω : B.Alg →ₚ[ℂ] ℂ} {P Q ρ : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (hsum : P + Q = 1)
    (hP_cent : P ∈ stateCentralizer ω) (hρ : IsDensityState ω ρ) :
    IsDensityState ω (projPinch P Q ρ) := by
  have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
  have hQ_cent : Q ∈ stateCentralizer ω := by rw [hQeq]; exact sub_mem (one_mem _) hP_cent
  refine ⟨?_, ?_, ?_⟩
  · unfold projPinch
    exact add_mem (mul_mem (mul_mem hP_cent hρ.1) hP_cent)
      (mul_mem (mul_mem hQ_cent hρ.1) hQ_cent)
  · have h0 : projPinchPosMap hP hQ 0 = 0 := projPinch_zero P Q
    rw [← projPinchPosMap_apply hP hQ, ← h0]
    exact (projPinchPosMap hP hQ).monotone hρ.2.1
  · rw [posMap_projPinch hP hQ hsum hP_cent, hρ.2.2]

theorem density_robertson_heisenberg_uncertainty {ω : B.Alg →ₚ[ℂ] ℂ} {ρ x y : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ)
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    let dx : B.Alg := x - expectation ω ρ x • (1 : B.Alg)
    let dy : B.Alg := y - expectation ω ρ y • (1 : B.Alg)
    expectation ω ρ (adOp x y) =
        expectation ω ρ (dx * dy) - star (expectation ω ρ (dx * dy)) ∧
    ‖expectation ω ρ (adOp x y)‖ ≤ ‖expectation ω ρ (dx * dy)‖ + ‖expectation ω ρ (dy * dx)‖ ∧
    ‖expectation ω ρ (dx * dy)‖ * ‖expectation ω ρ (dy * dx)‖ ≤
      stateVariance (densityPosMap ω ρ hρ_cent hρ) x *
        stateVariance (densityPosMap ω ρ hρ_cent hρ) y ∧
    (expectation ω ρ (dx * dy)).im * (expectation ω ρ (dx * dy)).im ≤
      stateVariance (densityPosMap ω ρ hρ_cent hρ) x *
        stateVariance (densityPosMap ω ρ hρ_cent hρ) y :=
  robertson_heisenberg_uncertainty (densityPosMap ω ρ hρ_cent hρ) hx hy

/-- Any `ω`-preserving unital `*-endomorphism` `Φ` preserves `bornProb ω` and `stateVariance ω`. -/
theorem bornProb_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (ρ P : B.Alg) :
    bornProb ω (Φ ρ) (Φ P) = bornProb ω ρ P := by
  unfold bornProb
  rw [← map_mul, hinv]

theorem stateVariance_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (x : B.Alg) :
    stateVariance ω (Φ x) = stateVariance ω x := by
  have h1 : Φ (x - ω x • (1 : B.Alg)) = Φ x - ω (Φ x) • (1 : B.Alg) := by
    rw [map_sub, map_smul, map_one, hinv]
  unfold stateVariance
  rw [← h1, ← map_star, ← map_mul, hinv]

/-- Any unital `*-endomorphism` maps orthogonal projections to orthogonal projections. -/
theorem IsProjection.map (φ : B.Alg →⋆ₐ[ℂ] B.Alg) {P : B.Alg} (hP : IsProjection P) :
    IsProjection (φ P) :=
  ⟨by rw [← map_mul, hP.1], by change star (φ P) = φ P; rw [← map_star, hP.2.star_eq]⟩

/-- General C⋆-algebraic Lüders post-measurement state `a ↦ (ω P)⁻¹ * ω (P * a * P)` induced by
any projection `P` with `0 < (ω P).re`, without requiring `P ∈ stateCentralizer ω`. -/
noncomputable def ludersState (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) (hP : IsProjection P)
    (hpos : 0 < (ω P).re) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun a ↦ (ω P)⁻¹ * ω (P * a * P)
      map_add' := fun a b ↦ by rw [mul_add, add_mul, map_add, mul_add]
      map_smul' := fun c a ↦ by
        simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  monotone' := fun x y hxy ↦ by
    have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
    have hcomp : (0 : B.Alg) ≤ P * (y - x) * P := proj_mul_nonneg_of_nonneg hP hsub
    have hω_sub : (0 : ℂ) ≤ ω (P * (y - x) * P) := posMap_nonneg ω hcomp
    have hP_nn : (0 : B.Alg) ≤ P := by
      have h : star P * P = P := by rw [hP.2.star_eq, hP.1]
      rw [← h]; exact star_mul_self_nonneg P
    have hωP_nn : (0 : ℂ) ≤ ω P := posMap_nonneg ω hP_nn
    have hωP_eq : ω P = ((ω P).re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp hωP_nn).2.symm])
    have hinv_nn : (0 : ℂ) ≤ (ω P)⁻¹ := by
      rw [hωP_eq, ← Complex.ofReal_inv, Complex.le_def]
      exact ⟨inv_nonneg.mpr hpos.le, rfl⟩
    have hmul_nn : (0 : ℂ) ≤ (ω P)⁻¹ * ω (P * (y - x) * P) := mul_nonneg hinv_nn hω_sub
    have heq : (ω P)⁻¹ * ω (P * y * P) - (ω P)⁻¹ * ω (P * x * P) =
        (ω P)⁻¹ * ω (P * (y - x) * P) := by
      rw [mul_sub, sub_mul, map_sub, mul_sub]
    change (ω P)⁻¹ * ω (P * x * P) ≤ (ω P)⁻¹ * ω (P * y * P)
    exact sub_nonneg.mp (by rw [heq]; exact hmul_nn)

@[simp]
theorem ludersState_apply (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) (hP : IsProjection P)
    (hpos : 0 < (ω P).re) (a : B.Alg) :
    ludersState ω P hP hpos a = (ω P)⁻¹ * ω (P * a * P) :=
  rfl

/-- Normalization of `ludersState ω P hP hpos` for any projection `P` with `0 < (ω P).re`. -/
@[simp]
theorem ludersState_one {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg} (hP : IsProjection P)
    (hpos : 0 < (ω P).re) :
    ludersState ω P hP hpos 1 = 1 := by
  have hne : ω P ≠ 0 := fun h0 ↦ hpos.ne' (by rw [h0, Complex.zero_re])
  rw [ludersState_apply, mul_one, hP.1, inv_mul_cancel₀ hne]

/-- Repeatability of non-centralizer Lüders measurement (`ludersState ω P hP hpos P = 1`). -/
@[simp]
theorem ludersState_self {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg} (hP : IsProjection P)
    (hpos : 0 < (ω P).re) :
    ludersState ω P hP hpos P = 1 := by
  have hne : ω P ≠ 0 := fun h0 ↦ hpos.ne' (by rw [h0, Complex.zero_re])
  rw [ludersState_apply, hP.1, hP.1, inv_mul_cancel₀ hne]

/-- Measuring the orthogonal complement `1 - P` after obtaining `P` yields `0`. -/
@[simp]
theorem ludersState_complement {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg} (hP : IsProjection P)
    (hpos : 0 < (ω P).re) :
    ludersState ω P hP hpos (1 - P) = 0 := by
  rw [ludersState_apply, hP.mul_complement, zero_mul, map_zero, mul_zero]

/-- Idempotence of non-centralizer Lüders state collapse. -/
theorem ludersState_idem {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg} (hP : IsProjection P)
    (hpos : 0 < (ω P).re) (hpos' : 0 < (ludersState ω P hP hpos P).re) :
    ludersState (ludersState ω P hP hpos) P hP hpos' = ludersState ω P hP hpos := by
  ext a
  rw [ludersState_apply, ludersState_self, inv_one, one_mul, ludersState_apply, ludersState_apply]
  congr 2
  calc P * (P * a * P) * P = (P * P) * a * (P * P) := by simp only [mul_assoc]
    _ = P * a * P := by rw [hP.1]

/-- Multiplicative Bayes identity `ω (P * a) = ω P * ludersState ω P hP hpos a` for every element
`a` commuting with `P`, without assuming `P ∈ stateCentralizer ω`. -/
theorem posMap_mul_eq_mul_ludersState_of_commute {ω : B.Alg →ₚ[ℂ] ℂ} {P a : B.Alg}
    (hP : IsProjection P) (hpos : 0 < (ω P).re) (hcomm : Commute P a) :
    ω (P * a) = ω P * ludersState ω P hP hpos a := by
  have hne : ω P ≠ 0 := fun h0 ↦ hpos.ne' (by rw [h0, Complex.zero_re])
  have hPaP : P * a * P = P * a := by
    calc P * a * P = P * (a * P) := by rw [mul_assoc]
      _ = P * (P * a) := by rw [hcomm.eq]
      _ = (P * P) * a := by rw [← mul_assoc]
      _ = P * a := by rw [hP.1]
  rw [ludersState_apply, hPaP, mul_inv_cancel_left₀ hne]

/-- Real-part Bayes product rule `(ω (P * Q)).re = (ω P).re * (ludersState ω P hP hpos Q).re` on
any pair of commuting projections `P, Q`. -/
theorem re_posMap_mul_proj_eq_mul_ludersState_of_commute {ω : B.Alg →ₚ[ℂ] ℂ} {P Q : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (hcomm : Commute P Q) (hpos : 0 < (ω P).re) :
    (ω (P * Q)).re = (ω P).re * (ludersState ω P hP hpos Q).re := by
  have hP_nn : (0 : B.Alg) ≤ P := by
    have h : star P * P = P := by rw [hP.2.star_eq, hP.1]
    rw [← h]; exact star_mul_self_nonneg P
  have hQ_nn : (0 : B.Alg) ≤ Q := by
    have h : star Q * Q = Q := by rw [hQ.2.star_eq, hQ.1]
    rw [← h]; exact star_mul_self_nonneg Q
  have hωP_im : (ω P).im = 0 := (Complex.le_def.mp (posMap_nonneg ω hP_nn)).2.symm
  have hψQ_im : (ludersState ω P hP hpos Q).im = 0 :=
    (Complex.le_def.mp (posMap_nonneg (ludersState ω P hP hpos) hQ_nn)).2.symm
  rw [posMap_mul_eq_mul_ludersState_of_commute hP hpos hcomm, Complex.mul_re, hωP_im, hψQ_im,
    mul_zero, sub_zero]

/-- Sequential Bayes composition of non-centralizer Lüders states on commuting projections
`P, Q`. -/
theorem ludersState_comp_of_commute {ω : B.Alg →ₚ[ℂ] ℂ} {P Q : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (hcomm : Commute P Q)
    (hposP : 0 < (ω P).re) (hposQ : 0 < (ludersState ω P hP hposP Q).re)
    (hposPQ : 0 < (ω (P * Q)).re) :
    ludersState (ludersState ω P hP hposP) Q hQ hposQ =
      ludersState ω (P * Q) (hP.mul_of_commute hQ hcomm) hposPQ := by
  have hωP_ne : ω P ≠ 0 := fun h0 ↦ hposP.ne' (by rw [h0, Complex.zero_re])
  have hPQP : P * Q * P = P * Q := by
    calc P * Q * P = P * (Q * P) := by rw [mul_assoc]
      _ = P * (P * Q) := by rw [hcomm.eq]
      _ = (P * P) * Q := by rw [← mul_assoc]
      _ = P * Q := by rw [hP.1]
  ext a
  rw [ludersState_apply, ludersState_apply, ludersState_apply, ludersState_apply, hPQP]
  have hQaQ : P * (Q * a * Q) * P = (P * Q) * a * (P * Q) := by
    calc P * (Q * a * Q) * P = (P * Q) * a * (Q * P) := by simp only [mul_assoc]
      _ = (P * Q) * a * (P * Q) := by rw [hcomm.eq]
  rw [hQaQ, mul_inv, inv_inv, mul_comm (ω P) (ω (P * Q))⁻¹, mul_assoc (ω (P * Q))⁻¹,
    ← mul_assoc (ω P) (ω P)⁻¹, mul_inv_cancel₀ hωP_ne, one_mul]

/-- Non-disturbance on the commutant of `P` for the non-selective Lüders ensemble
`ω P * ludersState ω P hP hposP a + ω Q * ludersState ω Q hQ hposQ a = ω a`. -/
theorem ludersState_nondisturb_of_commute {ω : B.Alg →ₚ[ℂ] ℂ} {P Q a : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (hsum : P + Q = 1)
    (hposP : 0 < (ω P).re) (hposQ : 0 < (ω Q).re) (hcomm : Commute P a) :
    ω P * ludersState ω P hP hposP a + ω Q * ludersState ω Q hQ hposQ a = ω a := by
  have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
  have hcommQ : Commute Q a := by rw [hQeq]; exact (Commute.one_left a).sub_left hcomm
  rw [← posMap_mul_eq_mul_ludersState_of_commute hP hposP hcomm,
    ← posMap_mul_eq_mul_ludersState_of_commute hQ hposQ hcommQ,
    ← map_add, ← add_mul, hsum, one_mul]

/-- `ludersState` is covariant under every `*-algebra` automorphism `Φ`. -/
theorem ludersState_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) {P : B.Alg}
    (hP : IsProjection P) (hpos : 0 < (ω (Φ P)).re) :
    ludersState (pullbackPosMap Φ.toStarAlgHom ω) P hP hpos =
      pullbackPosMap Φ.toStarAlgHom (ludersState ω (Φ P) (hP.map Φ.toStarAlgHom) hpos) := by
  ext a
  change (ω (Φ P))⁻¹ * ω (Φ (P * a * P)) = (ω (Φ P))⁻¹ * ω (Φ P * Φ a * Φ P)
  rw [map_mul Φ, map_mul Φ]

/-- Whenever `P ∈ stateCentralizer ω` satisfies `0 < (ω P).re`, `ludersUpdate ω P 1` is a density
state. -/
theorem isDensityState_ludersUpdate_one {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg}
    (hP_cent : P ∈ stateCentralizer ω) (hP : IsProjection P) (hpos : 0 < (ω P).re) :
    IsDensityState ω (ludersUpdate ω P 1) :=
  isDensityState_ludersUpdate (one_mem (stateCentralizer ω)) zero_le_one
    hP_cent hP (by simpa only [bornProb, one_mul] using hpos)

/-- Whenever `P ∈ stateCentralizer ω`, `ludersState ω P hP hpos` agrees with the centralizer
density functional `densityPosMap ω (ludersUpdate ω P 1)`. -/
theorem ludersState_eq_densityPosMap_ludersUpdate {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg}
    (hP : IsProjection P) (hP_cent : P ∈ stateCentralizer ω) (hpos : 0 < (ω P).re) :
    ludersState ω P hP hpos =
      densityPosMap ω (ludersUpdate ω P 1)
        (isDensityState_ludersUpdate_one hP_cent hP hpos).1
        (isDensityState_ludersUpdate_one hP_cent hP hpos).2.1 := by
  ext a
  rw [ludersState_apply, densityPosMap_apply, expectation, ludersUpdate, one_mul, mul_one,
    smul_mul_assoc, map_smul, smul_eq_mul, hP.1]
  congr 1
  calc ω (P * a * P) = ω (P * (P * a)) := (hP_cent (P * a)).symm
    _ = ω (P * a) := by rw [← mul_assoc, hP.1]

end GeneralQuantumMechanics

namespace BoundedSystem

variable (B : BoundedSystem.{u})

private theorem isFaithful_of_weighted_rg_fixed {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hfix : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω) :
    IsFaithful ω := by
  have hkms := B.weighted_pair_kms h1 h2 hsum hfix
  have hc11 : ∀ y : B.Alg, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y := hkms.1
  have hc22 : ∀ y : B.Alg, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y := hkms.2.1
  have hP1_cent : s₁ * star s₁ ∈ stateCentralizer ω := fun y ↦ by
    calc ω (s₁ * star s₁ * y) = ω (s₁ * (star s₁ * y)) := by rw [mul_assoc]
      _ = ω (s₁ * star s₁) * ω (star s₁ * y * s₁) := hkms.2.2.2.2.1 (star s₁ * y)
      _ = ω (s₁ * star s₁) * ω (star s₁ * (y * s₁)) := by rw [mul_assoc]
      _ = ω ((y * s₁) * star s₁) := hkms.2.2.2.2.2.2.1 (y * s₁)
      _ = ω (y * (s₁ * star s₁)) := by rw [mul_assoc]
  have hP2_cent : s₂ * star s₂ ∈ stateCentralizer ω := fun y ↦ by
    calc ω (s₂ * star s₂ * y) = ω (s₂ * (star s₂ * y)) := by rw [mul_assoc]
      _ = ω (s₂ * star s₂) * ω (star s₂ * y * s₂) := hkms.2.2.2.2.2.1 (star s₂ * y)
      _ = ω (s₂ * star s₂) * ω (star s₂ * (y * s₂)) := by rw [mul_assoc]
      _ = ω ((y * s₂) * star s₂) := hkms.2.2.2.2.2.2.2 (y * s₂)
      _ = ω (y * (s₂ * star s₂)) := by rw [mul_assoc]
  let I : Set B.Alg := { a : B.Alg | ω (star a * a) = 0 }
  have hI_zero : (0 : B.Alg) ∈ I := by change ω (star 0 * 0) = 0; simp
  have hI_smul : ∀ (c : ℂ) (a : B.Alg), a ∈ I → c • a ∈ I := fun c a ha ↦ by
    change ω (star (c • a) * (c • a)) = 0
    rw [star_smul, smul_mul_smul_comm, map_smul, ha, smul_zero]
  have hI_add : ∀ a b : B.Alg, a ∈ I → b ∈ I → a + b ∈ I := fun a b ha hb ↦ by
    change ω (star (a + b) * (a + b)) = 0
    have hcs1 : ω (star a * b) = 0 := by
      have hle := PositiveLinearMap.cauchy_schwarz_star_mul ω a b
      rw [ha, norm_zero, Real.sqrt_zero, zero_mul] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hcs2 : ω (star b * a) = 0 := by
      have hle := PositiveLinearMap.cauchy_schwarz_star_mul ω b a
      rw [hb, norm_zero, Real.sqrt_zero, zero_mul] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, ha, hb, hcs1, hcs2,
      add_zero, add_zero]
  have hI_left : ∀ a b : B.Alg, a ∈ I → b * a ∈ I := fun a b ha ↦ by
    change ω (star (b * a) * (b * a)) = 0
    have heq : star (b * a) * (b * a) = star (star b * (b * a)) * a := by
      simp only [star_mul, star_star, mul_assoc]
    rw [heq]
    have hle := PositiveLinearMap.cauchy_schwarz_star_mul ω (star b * (b * a)) a
    rw [ha, norm_zero, Real.sqrt_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hI_right_iso : ∀ (s : B.Alg), star s * s = 1 → 0 < (ω (s * star s)).re →
      s * star s ∈ stateCentralizer ω →
      (∀ y : B.Alg, ω (s * y * star s) = ω (s * star s) * ω y) →
      ∀ a : B.Alg, a ∈ I → a * s ∈ I ∧ a * star s ∈ I := fun s hs hw_pos hP_cent hcc a ha ↦ by
    have hw_ne : ω (s * star s) ≠ 0 := fun h0 ↦ hw_pos.ne' (by rw [h0, Complex.zero_re])
    refine ⟨?_, ?_⟩
    · change ω (star (a * s) * (a * s)) = 0
      have hmul : ω (s * star s) * ω (star (a * s) * (a * s)) =
          ω (star (a * (s * star s)) * a) := by
        rw [← hcc]
        have heq1 : s * (star (a * s) * (a * s)) * star s =
            ((s * star s) * star a * a) * (s * star s) := by
          rw [star_mul]; simp only [mul_assoc]
        have hP_idem : (s * star s) * (s * star s) = s * star s := by
          calc s * star s * (s * star s) = s * (star s * s) * star s := by simp only [mul_assoc]
            _ = s * star s := by rw [hs, mul_one]
        rw [heq1, ← hP_cent]
        congr 1
        calc (s * star s) * ((s * star s) * star a * a)
            = ((s * star s) * (s * star s)) * star a * a := by simp only [mul_assoc]
          _ = (s * star s) * star a * a := by rw [hP_idem]
          _ = star (a * (s * star s)) * a := by rw [star_mul, star_mul, star_star]
      have hcs : ω (star (a * (s * star s)) * a) = 0 := by
        have hle := PositiveLinearMap.cauchy_schwarz_star_mul ω (a * (s * star s)) a
        rw [ha, norm_zero, Real.sqrt_zero, mul_zero] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      rw [hcs] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hw_ne
    · change ω (star (a * star s) * (a * star s)) = 0
      have heq : star (a * star s) * (a * star s) = s * (star a * a) * star s := by
        rw [star_mul, star_star]; simp only [mul_assoc]
      rw [heq, hcc, ha, mul_zero]
  have hcont : Continuous ω := posMap_continuous ω
  let S : StarSubalgebra ℂ B.Alg :=
    { carrier := { b : B.Alg | ∀ a : B.Alg, a ∈ I → a * b ∈ I ∧ a * star b ∈ I }
      mul_mem' := fun {b₁ b₂} hb₁ hb₂ a ha ↦ by
        refine ⟨?_, ?_⟩
        · rw [← mul_assoc]; exact (hb₂ (a * b₁) (hb₁ a ha).1).1
        · rw [star_mul, ← mul_assoc]; exact (hb₁ (a * star b₂) (hb₂ a ha).2).2
      one_mem' := fun a ha ↦ ⟨by simpa using ha, by simpa using ha⟩
      add_mem' := fun {b₁ b₂} hb₁ hb₂ a ha ↦ by
        refine ⟨?_, ?_⟩
        · rw [mul_add]; exact hI_add _ _ (hb₁ a ha).1 (hb₂ a ha).1
        · rw [star_add, mul_add]; exact hI_add _ _ (hb₁ a ha).2 (hb₂ a ha).2
      zero_mem' := fun a _ ↦ by simp [hI_zero]
      algebraMap_mem' := fun c a ha ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, star_smul, star_one]
        exact ⟨hI_smul c a ha, hI_smul (star c) a ha⟩
      star_mem' := fun {b} hb a ha ↦ by
        simpa [star_star] using ⟨(hb a ha).2, (hb a ha).1⟩ }
  have hS_closed : IsClosed (S : Set B.Alg) := by
    have hI_closed : IsClosed I :=
      isClosed_eq (hcont.comp (continuous_star.mul continuous_id)) continuous_const
    have heq : (S : Set B.Alg) =
        ⋂ a : B.Alg, ⋂ (_ : a ∈ I),
          ((fun b : B.Alg ↦ a * b) ⁻¹' I) ∩ ((fun b : B.Alg ↦ a * star b) ⁻¹' I) := by
      ext b; simp [S]
    rw [heq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ IsClosed.inter ?_ ?_
    · exact hI_closed.preimage (continuous_const.mul continuous_id)
    · exact hI_closed.preimage (continuous_const.mul continuous_star)
  have hs₁_S : s₁ ∈ S := hI_right_iso s₁ h1 hw1_pos hP1_cent hc11
  have hs₂_S : s₂ ∈ S := hI_right_iso s₂ h2 hw2_pos hP2_cent hc22
  have hgen' : ∀ T : StarSubalgebra ℂ B.Alg,
      IsClosed (T : Set B.Alg) → s₁ ∈ T → s₂ ∈ T → ∀ x : B.Alg, x ∈ T := fun T hT h1T h2T x ↦ by
    have hsub : (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) : Set B.Alg) ⊆ (T : Set B.Alg) :=
      StarAlgebra.adjoin_le (Set.pair_subset h1T h2T)
    have hcl := closure_minimal hsub hT
    have hx : x ∈ closure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) : Set B.Alg) := by
      change x ∈ StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg))
      rw [hgen]; trivial
    exact hcl hx
  have hI_right : ∀ a b : B.Alg, a ∈ I → a * b ∈ I := fun a b ha ↦
    (hgen' S hS_closed hs₁_S hs₂_S b a ha).1
  have hsimple := cuntz_simple h1 h2 hsum hgen' I
    (fun a b ha ↦ ⟨hI_right a b ha, hI_left a b ha⟩)
  have h1not : (1 : B.Alg) ∉ I := by change ω (star 1 * 1) ≠ 0; simp [hω1]
  exact hsimple.resolve_right fun hall ↦ h1not (hall 1)

/-- Parameter-free ergodic post-measurement relaxation of any Lüders state `ludersState ω P hP hpos`
back to an RG-fixed state `ω` under `weightedCoarseMap s₁ s₂ ω`, without requiring
`P ∈ stateCentralizer ω`. -/
theorem ludersState_ergodic_relaxation {s₁ s₂ P : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hfix : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω)
    (hP : IsProjection P) (hpos : 0 < (ω P).re) :
    let Φ := B.weightedCoarseMap s₁ s₂ ω
    let ψ := ludersState ω P hP hpos
    (∀ x : B.Alg, ∀ S : Set B.Alg, IsClosed S →
      (∀ y : B.Alg, y ∈ B.rgOrbit Φ x → y ∈ S) → ω x • (1 : B.Alg) ∈ S) ∧
    (∀ x : B.Alg, ∀ ε : B.Alg, ε ≠ 0 →
      ∃ y : B.Alg, y ∈ B.rgOrbit Φ x ∧
        ‖y - ω x • (1 : B.Alg)‖ < ‖ε‖ ∧ ‖ψ y - ω x‖ < ‖ε‖) := by
  intro Φ ψ
  have hcl : ∀ x : B.Alg, ∀ S : Set B.Alg, IsClosed S →
      (∀ y : B.Alg, y ∈ B.rgOrbit Φ x → y ∈ S) → ω x • (1 : B.Alg) ∈ S := fun x S hS hsub ↦
    B.weighted_rg_fixed_point_mem_closure_orbit h1 h2 hsum hgen hω1 hw1_pos hw2_pos hfix x S hS
      (fun y hy ↦ hsub y hy)
  refine ⟨hcl, fun x ε hε ↦ ?_⟩
  have hε_pos : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  have hex : ∃ y : B.Alg, y ∈ B.rgOrbit Φ x ∧ ‖y - ω x • (1 : B.Alg)‖ < ‖ε‖ := by
    by_contra hno
    push Not at hno
    let S : Set B.Alg := { y : B.Alg | ‖ε‖ ≤ ‖y - ω x • (1 : B.Alg)‖ }
    have hS_closed : IsClosed S :=
      isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    have hmem : ω x • (1 : B.Alg) ∈ S := hcl x S hS_closed hno
    change ‖ε‖ ≤ ‖ω x • (1 : B.Alg) - ω x • (1 : B.Alg)‖ at hmem
    rw [sub_self, norm_zero] at hmem
    linarith only [hε_pos, hmem]
  rcases hex with ⟨y, hy_mem, hy_lt⟩
  have hψ_le : ‖ψ y - ω x‖ ≤ ‖y - ω x • (1 : B.Alg)‖ := by
    have hsub : ψ (y - ω x • (1 : B.Alg)) = ψ y - ω x := by
      rw [map_sub, map_smul, ludersState_one hP hpos, smul_eq_mul, mul_one]
    rw [← hsub]
    exact norm_posMap_le_of_state (ludersState_one hP hpos) (y - ω x • (1 : B.Alg))
  exact ⟨y, hy_mem, hy_lt, lt_of_le_of_lt hψ_le hy_lt⟩

/-- Every `BoundedSystem` admits a faithful asymmetric Powers `III_λ` RG-fixed state `ω` on a
generating Cuntz pair `(s₁, s₂)` with non-traciality and KMS skew-commutation, together with a
non-centralizer projection `P ∉ stateCentralizer ω` and complement `Q = 1 - P`, a commuting
projection `R`, and self-adjoint elements `X, Y, Z` exhibiting non-centralizer Lüders collapse,
measurement disturbance, Bayes sequential composition and non-disturbance on `R`, unitary flip
dynamics via `Z ∈ stateCentralizer ω`, Robertson–Heisenberg uncertainty saturation in the
post-measurement state `ludersState ω P hP hposP`, departure from the RG fixed point, and
parameter-free ergodic post-measurement relaxation back to `ω` under `weightedCoarseMap s₁ s₂ ω`. -/
theorem exists_asymmetric_powers_quantum_mechanics_witness :
    ∃ (s₁ s₂ P Q R X Y Z : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
      (hP : IsProjection P) (hposP : 0 < (ω P).re)
      (hQ : IsProjection Q) (hposQ : 0 < (ω Q).re)
      (hR : IsProjection R) (hcommPR : Commute P R)
      (hposPP : 0 < (ludersState ω P hP hposP P).re)
      (hposR_after : 0 < (ludersState ω P hP hposP R).re)
      (hposPR : 0 < (ω (P * R)).re),
      let Φ := B.weightedCoarseMap s₁ s₂ ω
      let ψ_P := ludersState ω P hP hposP
      let ψ_Q := ludersState ω Q hQ hposQ
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤ ∧
      ω 1 = 1 ∧ IsFaithful ω ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      (ω (s₂ * star s₂)).re < 1 ∧
      B.rgPullback Φ ω = ω ∧
      P + Q = 1 ∧ P * Q = 0 ∧ (ω P).re < 1 ∧
      P ∉ stateCentralizer ω ∧
      s₁ * star s₂ ∉ stateCentralizer ω ∧
      ω (P * (s₂ * star s₁)) ≠ ω ((s₂ * star s₁) * P) ∧
      ω ((s₁ * star s₂) * (s₂ * star s₁)) ≠ ω ((s₂ * star s₁) * (s₁ * star s₂)) ∧
      (∀ y : B.Alg,
        ω (s₂ * star s₂) * ω ((s₁ * star s₂) * y) =
          ω (s₁ * star s₁) * ω (y * (s₁ * star s₂))) ∧
      ψ_P 1 = 1 ∧ ψ_P P = 1 ∧ ψ_P Q = 0 ∧
      ψ_Q 1 = 1 ∧ ψ_Q Q = 1 ∧ ψ_Q P = 0 ∧
      ludersState ψ_P P hP hposPP = ψ_P ∧
      ψ_P ≠ ω ∧
      ψ_P (s₁ * star s₁) ≠ ω (s₁ * star s₁) ∧
      (ω (s₁ * star s₁)).re < (ψ_P (s₁ * star s₁)).re ∧
      IsSelfAdjoint X ∧ ω X = 0 ∧ ψ_P X = 1 ∧ ψ_P X ≠ ω X ∧
      projPinch (s₁ * star s₁) (s₂ * star s₂) X = 0 ∧
      projPinch (s₁ * star s₁) (s₂ * star s₂) X ≠ X ∧
      hsDistSq ω X (projPinch (s₁ * star s₁) (s₂ * star s₂) X) = 1 ∧
      projPinch P Q (s₁ * star s₁) ≠ s₁ * star s₁ ∧
      0 < (ω R).re ∧ (ω R).re < 1 ∧
      ω (P * R) = ω P * ψ_P R ∧
      ψ_P R = ω R ∧
      ludersState ψ_P R hR hposR_after =
        ludersState ω (P * R) (hP.mul_of_commute hR hcommPR) hposPR ∧
      ω P * ψ_P R + ω Q * ψ_Q R = ω R ∧
      IsSelfAdjoint Z ∧ Z ∈ stateCentralizer ω ∧ star Z * Z = 1 ∧ Z * star Z = 1 ∧
      Z * P * star Z = Q ∧ ψ_P (Z * P * star Z) = 0 ∧ innerDeriv Z P ≠ 0 ∧
      IsSelfAdjoint Y ∧
      (ψ_P (Y * Z)).im * (ψ_P (Y * Z)).im = stateVariance ψ_P Y * stateVariance ψ_P Z ∧
      ψ_P (Y * Z - Z * Y) ≠ 0 ∧
      B.rgPullback Φ ψ_P ≠ ψ_P ∧
      B.rgPullback Φ ψ_P ≠ ω ∧
      (∀ x : B.Alg, ∀ S : Set B.Alg, IsClosed S →
        (∀ y : B.Alg, y ∈ B.rgOrbit Φ x → y ∈ S) → ω x • (1 : B.Alg) ∈ S) ∧
      (∀ x : B.Alg, ∀ ε : B.Alg, ε ≠ 0 →
        ∃ y : B.Alg, y ∈ B.rgOrbit Φ x ∧
          ‖y - ω x • (1 : B.Alg)‖ < ‖ε‖ ∧ ‖ψ_P y - ω x‖ < ‖ε‖) := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, _, ω, _, h1, h2, hsum, hgen, _, _, hω1, _, hw1_pos, hw1_lt_w2, hw2_lt1, hfix, _⟩
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  have hfaith : IsFaithful ω :=
    B.isFaithful_of_weighted_rg_fixed h1 h2 hsum hgen hω1 hw1_pos hw2_pos hfix
  have hkms := B.weighted_pair_kms h1 h2 hsum hfix
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  let e : B.Alg := s₁ * star s₂
  let X : B.Alg := e + star e
  let Y : B.Alg := Complex.I • (star e - e)
  let Z : B.Alg := P₁ - P₂
  let P : B.Alg := ((2 : ℂ)⁻¹) • (1 + X)
  let Q : B.Alg := 1 - P
  let R : B.Alg := scaleShift s₁ s₂ P₁
  let Φ := B.weightedCoarseMap s₁ s₂ ω
  have hP1_idem : P₁ * P₁ = P₁ := by
    calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  have hP2_idem : P₂ * P₂ = P₂ := by
    calc (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [h2, mul_one]
  have hP1_sa : IsSelfAdjoint P₁ := by
    change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]
  have hP2_sa : IsSelfAdjoint P₂ := by
    change star (s₂ * star s₂) = s₂ * star s₂; rw [star_mul, star_star]
  have hP1P2 : P₁ * P₂ = 0 := by
    have h : P₁ * (P₁ + P₂) = P₁ := by dsimp only [P₁, P₂]; rw [hsum, mul_one]
    rw [mul_add, hP1_idem] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hP2P1 : P₂ * P₁ = 0 := by
    have h := congrArg star hP1P2
    rwa [star_mul, hP1_sa.star_eq, hP2_sa.star_eq, star_zero] at h
  have h12 : star s₁ * s₂ = 0 := by
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * P₂) * s₂ := by dsimp only [P₁, P₂]; simp only [mul_assoc]
      _ = 0 := by rw [hP1P2, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  have he_star_eq : star e = s₂ * star s₁ := by dsimp only [e]; rw [star_mul, star_star]
  have hee : e * e = 0 := by
    calc (s₁ * star s₂) * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hss : star e * star e = 0 := by rw [← star_mul, hee, star_zero]
  have hes : e * star e = P₁ := by
    rw [he_star_eq]
    calc (s₁ * star s₂) * (s₂ * star s₁) = s₁ * (star s₂ * s₂) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h2, mul_one]
  have hse : star e * e = P₂ := by
    rw [he_star_eq]
    calc (s₂ * star s₁) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [h1, mul_one]
  have hP1e : P₁ * e = e := by
    calc (s₁ * star s₁) * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = s₁ * star s₂ := by rw [h1, mul_one]
  have heP2 : e * P₂ = e := by
    calc (s₁ * star s₂) * (s₂ * star s₂) = s₁ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = s₁ * star s₂ := by rw [h2, mul_one]
  have hP2e : P₂ * e = 0 := by
    calc (s₂ * star s₂) * (s₁ * star s₂) = s₂ * (star s₂ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have heP1 : e * P₁ = 0 := by
    calc (s₁ * star s₂) * (s₁ * star s₁) = s₁ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hP2se : P₂ * star e = star e := by
    have h := congrArg star heP2; rwa [star_mul, hP2_sa.star_eq] at h
  have hseP1 : star e * P₁ = star e := by
    have h := congrArg star hP1e; rwa [star_mul, hP1_sa.star_eq] at h
  have hP1se : P₁ * star e = 0 := by
    have h := congrArg star heP1; rwa [star_mul, hP1_sa.star_eq, star_zero] at h
  have hseP2 : star e * P₂ = 0 := by
    have h := congrArg star hP2e; rwa [star_mul, hP2_sa.star_eq, star_zero] at h
  have hX_sa : IsSelfAdjoint X := by
    change star (e + star e) = e + star e; rw [star_add, star_star, add_comm]
  have hX_sq : X * X = 1 := by
    dsimp only [X]
    rw [add_mul, mul_add, mul_add, hee, hss, hes, hse, zero_add, add_zero, hsum]
  have hY_sa : IsSelfAdjoint Y := by
    change star (Complex.I • (star e - e)) = Complex.I • (star e - e)
    rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      neg_sub]
  have hY_sq : Y * Y = 1 := by
    dsimp only [Y]
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub, hss, hse,
      hes, hee, zero_sub, sub_zero, neg_sub, sub_neg_eq_add]
    exact hsum
  have hZ_sa : IsSelfAdjoint Z := by
    change star (P₁ - P₂) = P₁ - P₂; rw [star_sub, hP1_sa.star_eq, hP2_sa.star_eq]
  have hZ_sq : Z * Z = 1 := by
    dsimp only [Z]
    rw [sub_mul, mul_sub, mul_sub, hP1_idem, hP1P2, hP2P1, hP2_idem, sub_zero, zero_sub,
      sub_neg_eq_add]
    exact hsum
  have hZ_u1 : star Z * Z = 1 := by rw [hZ_sa.star_eq, hZ_sq]
  have hZ_u2 : Z * star Z = 1 := by rw [hZ_sa.star_eq, hZ_sq]
  have hYZ : Y * Z = Complex.I • X := by
    dsimp only [Y, Z, X]
    rw [smul_mul_assoc, sub_mul, mul_sub, mul_sub, hseP1, hseP2, heP1, heP2, sub_zero, zero_sub,
      sub_neg_eq_add, add_comm]
  have hZY : Z * Y = -(Complex.I • X) := by
    dsimp only [Y, Z, X]
    rw [mul_smul_comm, sub_mul, mul_sub, mul_sub, hP1se, hP1e, hP2se, hP2e, zero_sub, sub_zero,
      ← smul_neg, neg_add_rev, sub_eq_add_neg, add_comm]
  have hYZ_anti : Y * Z + Z * Y = 0 := by rw [hYZ, hZY, add_neg_cancel]
  have hXY : X * Y = Complex.I • Z := by
    dsimp only [X, Y, Z]
    rw [mul_smul_comm, add_mul, mul_sub, mul_sub, hes, hee, hss, hse, sub_zero, zero_sub,
      ← sub_eq_add_neg]
  have hYX : Y * X = -(Complex.I • Z) := by
    dsimp only [X, Y, Z]
    rw [smul_mul_assoc, sub_mul, mul_add, mul_add, hss, hse, hee, hes, zero_add, add_zero,
      ← smul_neg, neg_sub]
  have hXY_anti : X * Y + Y * X = 0 := by rw [hXY, hYX, add_neg_cancel]
  have hXZ : X * Z = star e - e := by
    dsimp only [X, Z]
    rw [add_mul, mul_sub, mul_sub, heP1, heP2, hseP1, hseP2, zero_sub, sub_zero, add_comm,
      sub_eq_add_neg]
  have hZX : Z * X = e - star e := by
    dsimp only [X, Z]
    rw [sub_mul, mul_add, mul_add, hP1e, hP1se, hP2e, hP2se, add_zero, zero_add]
  have hXZ_anti : X * Z + Z * X = 0 := by rw [hXZ, hZX]; abel
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2s : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.conj_ofReal]
  have hP : IsProjection P :=
    ⟨by
      dsimp only [P]
      rw [smul_mul_smul_comm]
      have h : ((1 : B.Alg) + X) * ((1 : B.Alg) + X) = (2 : ℂ) • ((1 : B.Alg) + X) := by
        simp only [add_mul, mul_add, mul_one, one_mul, hX_sq, two_smul]; abel
      rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ h2ne, mul_one],
     by
      change star (((2 : ℂ)⁻¹) • ((1 : B.Alg) + X)) = ((2 : ℂ)⁻¹) • ((1 : B.Alg) + X)
      rw [star_smul, h2s, star_add, star_one, hX_sa.star_eq]⟩
  have hQ : IsProjection Q := hP.complement
  have hPQ_sum : P + Q = 1 := add_sub_cancel _ _
  have hPQ_zero : P * Q = 0 := hP.mul_complement
  have hQ_eq : Q = ((2 : ℂ)⁻¹) • ((1 : B.Alg) - X) := by
    have hsum2 : P + ((2 : ℂ)⁻¹) • ((1 : B.Alg) - X) = 1 := by
      dsimp only [P]
      rw [← smul_add]
      have h11 : ((1 : B.Alg) + X) + ((1 : B.Alg) - X) = (2 : ℂ) • (1 : B.Alg) := by
        rw [two_smul]; abel
      rw [h11, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    exact (eq_sub_of_add_eq' hsum2).symm
  have hωe : ω e = 0 := by simpa only [e, mul_one] using hkms.2.2.1 1
  have hωse : ω (star e) = 0 := by rw [posMap_star, hωe, star_zero]
  have hωX : ω X = 0 := by dsimp only [X]; rw [map_add, hωe, hωse, add_zero]
  have hωP : ω P = (2 : ℂ)⁻¹ := by
    dsimp only [P]; rw [map_smul, map_add, hω1, hωX, add_zero, smul_eq_mul, mul_one]
  have hωQ : ω Q = (2 : ℂ)⁻¹ := by
    dsimp only [Q]; rw [map_sub, hω1, hωP]; norm_num
  have hωP_re : (ω P).re = 2⁻¹ := by rw [hωP]; norm_num
  have hposP : 0 < (ω P).re := by rw [hωP_re]; norm_num
  have hωP_lt1 : (ω P).re < 1 := by rw [hωP_re]; norm_num
  have hposQ : 0 < (ω Q).re := by rw [hωQ]; norm_num
  have hω_P_se : ω (P * (s₂ * star s₁)) = (2 : ℂ)⁻¹ * ω P₁ := by
    rw [← he_star_eq]
    have hmul : P * star e = ((2 : ℂ)⁻¹) • (star e + P₁) := by
      dsimp only [P, X]
      rw [smul_mul_assoc, add_mul, one_mul, add_mul, hes, hss, add_zero]
    rw [hmul, map_smul, map_add, hωse, zero_add, smul_eq_mul]
  have hω_se_P : ω ((s₂ * star s₁) * P) = (2 : ℂ)⁻¹ * ω P₂ := by
    rw [← he_star_eq]
    have hmul : star e * P = ((2 : ℂ)⁻¹) • (star e + P₂) := by
      dsimp only [P, X]
      rw [mul_smul_comm, mul_add, mul_one, mul_add, hse, hss, add_zero]
    rw [hmul, map_smul, map_add, hωse, zero_add, smul_eq_mul]
  have hnt_P : ω (P * (s₂ * star s₁)) ≠ ω ((s₂ * star s₁) * P) := by
    intro heq
    rw [hω_P_se, hω_se_P] at heq
    have h12_eq : ω P₁ = ω P₂ := mul_left_cancel₀ (inv_ne_zero h2ne) heq
    have hre := congrArg Complex.re h12_eq
    exact hw1_lt_w2.ne hre
  have hP_not_cent : P ∉ stateCentralizer ω := fun hc ↦ hnt_P (hc (s₂ * star s₁))
  have hnt_e : ω ((s₁ * star s₂) * (s₂ * star s₁)) ≠ ω ((s₂ * star s₁) * (s₁ * star s₂)) := by
    intro heq
    have h1' : (s₁ * star s₂) * (s₂ * star s₁) = P₁ := by rw [← he_star_eq]; exact hes
    have h2' : (s₂ * star s₁) * (s₁ * star s₂) = P₂ := by rw [← he_star_eq]; exact hse
    rw [h1', h2'] at heq
    exact hw1_lt_w2.ne (congrArg Complex.re heq)
  have he_not_cent : s₁ * star s₂ ∉ stateCentralizer ω := fun hc ↦ hnt_e (hc (s₂ * star s₁))
  have hkms_skew : ∀ y : B.Alg,
      ω (s₂ * star s₂) * ω ((s₁ * star s₂) * y) = ω (s₁ * star s₁) * ω (y * (s₁ * star s₂)) :=
    B.weighted_kms_offdiag_skew h1 h2 hsum hfix
  let ψ_P := ludersState ω P hP hposP
  let ψ_Q := ludersState ω Q hQ hposQ
  have hψP_1 : ψ_P 1 = 1 := ludersState_one hP hposP
  have hψP_P : ψ_P P = 1 := ludersState_self hP hposP
  have hψP_Q : ψ_P Q = 0 := ludersState_complement hP hposP
  have hψQ_1 : ψ_Q 1 = 1 := ludersState_one hQ hposQ
  have hψQ_Q : ψ_Q Q = 1 := ludersState_self hQ hposQ
  have hψQ_P : ψ_Q P = 0 := by
    have h := ludersState_complement hQ hposQ
    simpa only [Q, sub_sub_cancel] using h
  have hposPP : 0 < (ψ_P P).re := by rw [hψP_P, Complex.one_re]; exact zero_lt_one
  have hidem : ludersState ψ_P P hP hposPP = ψ_P := ludersState_idem hP hposP hposPP
  have hPXP : P * X * P = P := by
    have hPX : P * X = P := by
      dsimp only [P]
      rw [smul_mul_assoc, add_mul, one_mul, hX_sq, add_comm]
    rw [hPX, hP.1]
  have hψP_X : ψ_P X = 1 := by
    change (ω P)⁻¹ * ω (P * X * P) = 1
    rw [hPXP, hωP, inv_mul_cancel₀ (inv_ne_zero h2ne)]
  have hψP_X_ne : ψ_P X ≠ ω X := by rw [hψP_X, hωX]; exact one_ne_zero
  have hψP_ne_ω : ψ_P ≠ ω := fun h ↦ hψP_X_ne (congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ X) h)
  have h1pX_1mX : ((1 : B.Alg) + X) * ((1 : B.Alg) - X) = 0 := by
    calc ((1 : B.Alg) + X) * ((1 : B.Alg) - X)
        = (1 : B.Alg) * ((1 : B.Alg) - X) + X * ((1 : B.Alg) - X) := add_mul 1 X _
      _ = ((1 : B.Alg) - X) + (X - X * X) := by rw [one_mul, mul_sub X 1 X, mul_one]
      _ = 0 := by rw [hX_sq]; abel
  have hPZP : P * Z * P = 0 := by
    dsimp only [P]
    rw [smul_mul_assoc, smul_mul_smul_comm]
    have h0 : ((1 : B.Alg) + X) * Z * ((1 : B.Alg) + X) = 0 := by
      have h1' : Z * ((1 : B.Alg) + X) = ((1 : B.Alg) - X) * Z := by
        calc Z * ((1 : B.Alg) + X) = Z + Z * X := by rw [mul_add Z 1 X, mul_one]
          _ = Z - X * Z := by rw [eq_neg_of_add_eq_zero_right hXZ_anti, ← sub_eq_add_neg]
          _ = ((1 : B.Alg) - X) * Z := by rw [sub_mul 1 X Z, one_mul]
      rw [mul_assoc, h1', ← mul_assoc, h1pX_1mX, zero_mul]
    rw [h0, smul_zero]
  have hψP_Z : ψ_P Z = 0 := by change (ω P)⁻¹ * ω (P * Z * P) = 0; rw [hPZP, map_zero, mul_zero]
  have hPYP : P * Y * P = 0 := by
    dsimp only [P]
    rw [smul_mul_assoc, smul_mul_smul_comm]
    have h0 : ((1 : B.Alg) + X) * Y * ((1 : B.Alg) + X) = 0 := by
      have h1' : Y * ((1 : B.Alg) + X) = ((1 : B.Alg) - X) * Y := by
        calc Y * ((1 : B.Alg) + X) = Y + Y * X := by rw [mul_add Y 1 X, mul_one]
          _ = Y - X * Y := by rw [eq_neg_of_add_eq_zero_right hXY_anti, ← sub_eq_add_neg]
          _ = ((1 : B.Alg) - X) * Y := by rw [sub_mul 1 X Y, one_mul]
      rw [mul_assoc, h1', ← mul_assoc, h1pX_1mX, zero_mul]
    rw [h0, smul_zero]
  have hψP_Y : ψ_P Y = 0 := by change (ω P)⁻¹ * ω (P * Y * P) = 0; rw [hPYP, map_zero, mul_zero]
  have hP1_eq : P₁ = ((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z) := by
    have h : (1 : B.Alg) + Z = (2 : ℂ) • P₁ := by
      dsimp only [Z]
      rw [← hsum, two_smul]; abel
    rw [h, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hPP1P : P * P₁ * P = ((2 : ℂ)⁻¹) • P := by
    calc P * P₁ * P = P * (((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z)) * P := by rw [hP1_eq]
      _ = ((2 : ℂ)⁻¹) • (P * ((1 : B.Alg) + Z) * P) := by
        rw [mul_smul_comm (2 : ℂ)⁻¹ P ((1 : B.Alg) + Z), smul_mul_assoc]
      _ = ((2 : ℂ)⁻¹) • (P * P + P * Z * P) := by rw [mul_add, mul_one, add_mul]
      _ = ((2 : ℂ)⁻¹) • P := by rw [hP.1, hPZP, add_zero]
  have hψP_P1 : ψ_P P₁ = (2 : ℂ)⁻¹ := by
    change (ω P)⁻¹ * ω (P * P₁ * P) = (2 : ℂ)⁻¹
    rw [hPP1P, hωP, map_smul, hωP, smul_eq_mul, inv_mul_cancel_left₀ (inv_ne_zero h2ne)]
  have hw1_lt_half : (ω P₁).re < (2 : ℝ)⁻¹ := by
    have hs : (ω P₁).re + (ω P₂).re = 1 := by
      have h := congrArg Complex.re (by rw [← map_add, hsum, hω1] : ω P₁ + ω P₂ = 1)
      simpa only [Complex.add_re, Complex.one_re] using h
    linarith only [hs, hw1_lt_w2]
  have hψP_P1_gt : (ω P₁).re < (ψ_P P₁).re := by
    rw [hψP_P1]; simpa only [Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat] using
      (by linarith only [hw1_lt_half] : (ω P₁).re < (2 : ℝ) / ((2 : ℝ) * (2 : ℝ)))
  have hψP_P1_ne : ψ_P P₁ ≠ ω P₁ := fun h ↦ hψP_P1_gt.ne (congrArg Complex.re h).symm
  have hpinch_P1P2_X : projPinch P₁ P₂ X = 0 := by
    unfold projPinch
    dsimp only [X]
    rw [mul_add, add_mul, mul_add, add_mul, hP1e, heP1, hP1se, zero_mul, hP2e, zero_mul, hP2se,
      hseP2, add_zero, add_zero]
  have hpinch_P1P2_ne : projPinch P₁ P₂ X ≠ X := by
    intro h
    rw [hpinch_P1P2_X] at h
    have h0 : X * X = 0 := by rw [← h, zero_mul]
    rw [hX_sq] at h0
    exact one_ne_zero h0
  have hpinch_hs : hsDistSq ω X (projPinch P₁ P₂ X) = 1 := by
    rw [hpinch_P1P2_X, hsDistSq, sub_zero, hX_sa.star_eq, hX_sq, hω1, Complex.one_re]
  have hQZQ : Q * Z * Q = 0 := by
    rw [hQ_eq, smul_mul_assoc, smul_mul_smul_comm]
    have h0 : ((1 : B.Alg) - X) * Z * ((1 : B.Alg) - X) = 0 := by
      have h1' : Z * ((1 : B.Alg) - X) = ((1 : B.Alg) + X) * Z := by
        calc Z * ((1 : B.Alg) - X) = Z - Z * X := by rw [mul_sub Z 1 X, mul_one]
          _ = Z + X * Z := by rw [eq_neg_of_add_eq_zero_right hXZ_anti, sub_neg_eq_add]
          _ = ((1 : B.Alg) + X) * Z := by rw [add_mul 1 X Z, one_mul]
      have h2' : ((1 : B.Alg) - X) * ((1 : B.Alg) + X) = 0 := by
        calc ((1 : B.Alg) - X) * ((1 : B.Alg) + X)
            = (1 : B.Alg) * ((1 : B.Alg) + X) - X * ((1 : B.Alg) + X) := sub_mul 1 X _
          _ = ((1 : B.Alg) + X) - (X + X * X) := by rw [one_mul, mul_add X 1 X, mul_one]
          _ = 0 := by rw [hX_sq]; abel
      rw [mul_assoc, h1', ← mul_assoc, h2', zero_mul]
    rw [h0, smul_zero]
  have hQP1Q : Q * P₁ * Q = ((2 : ℂ)⁻¹) • Q := by
    calc Q * P₁ * Q = Q * (((2 : ℂ)⁻¹) • ((1 : B.Alg) + Z)) * Q := by rw [hP1_eq]
      _ = ((2 : ℂ)⁻¹) • (Q * ((1 : B.Alg) + Z) * Q) := by
        rw [mul_smul_comm (2 : ℂ)⁻¹ Q ((1 : B.Alg) + Z), smul_mul_assoc]
      _ = ((2 : ℂ)⁻¹) • (Q * Q + Q * Z * Q) := by rw [mul_add, mul_one, add_mul]
      _ = ((2 : ℂ)⁻¹) • Q := by rw [hQ.1, hQZQ, add_zero]
  have hpinch_PQ_P1 : projPinch P Q P₁ ≠ P₁ := by
    intro heq
    have hval : projPinch P Q P₁ = ((2 : ℂ)⁻¹) • (1 : B.Alg) := by
      unfold projPinch
      rw [hPP1P, hQP1Q, ← smul_add, hPQ_sum]
    rw [hval] at heq
    have hωeq := congrArg (fun u : B.Alg ↦ (ω u).re) heq
    rw [map_smul, hω1, smul_eq_mul, mul_one] at hωeq
    have hhalf : ((2 : ℂ)⁻¹).re = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf] at hωeq
    linarith only [hw1_lt_half, hωeq]
  have hR : IsProjection R :=
    ⟨by dsimp only [R]; rw [← scaleShift_mul h1 h2 hsum, hP1_idem],
     by
      change star (scaleShift s₁ s₂ P₁) = scaleShift s₁ s₂ P₁
      rw [← scaleShift_star, hP1_sa.star_eq]⟩
  have hcomm_mu := scaleShift_commute_matrixUnits h1 h2 hsum P₁
  have hcommPR : Commute P R := by
    have hcommX : Commute X R :=
      hcomm_mu.2.1.add_left (by rw [he_star_eq]; exact hcomm_mu.2.2.1)
    dsimp only [P]
    exact ((Commute.one_left R).add_left hcommX).smul_left (2 : ℂ)⁻¹
  have hωR : ω R = ω P₁ :=
    congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ P₁)
      (B.scaleShiftPullback_fixed_of_rgFixed h1 h2 hsum hω1 hfix)
  have hωR_pos : 0 < (ω R).re := by rw [hωR]; exact hw1_pos
  have hωR_lt1 : (ω R).re < 1 := by rw [hωR]; exact lt_trans hw1_lt_w2 hw2_lt1
  have hωPR : ω (P * R) = ω P * ω R := by
    have heR : e * R = s₁ * P₁ * star s₂ := by
      dsimp only [e, R, scaleShift]
      rw [mul_add]
      have ha : s₁ * star s₂ * (s₁ * P₁ * star s₁) = 0 := by
        calc s₁ * star s₂ * (s₁ * P₁ * star s₁)
            = s₁ * (star s₂ * s₁) * P₁ * star s₁ := by simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
      have hb : s₁ * star s₂ * (s₂ * P₁ * star s₂) = s₁ * P₁ * star s₂ := by
        calc s₁ * star s₂ * (s₂ * P₁ * star s₂)
            = s₁ * (star s₂ * s₂) * P₁ * star s₂ := by simp only [mul_assoc]
          _ = s₁ * P₁ * star s₂ := by rw [h2, mul_one]
      rw [ha, hb, zero_add]
    have hseR : star e * R = s₂ * P₁ * star s₁ := by
      rw [he_star_eq]
      dsimp only [R, scaleShift]
      rw [mul_add]
      have ha : s₂ * star s₁ * (s₁ * P₁ * star s₁) = s₂ * P₁ * star s₁ := by
        calc s₂ * star s₁ * (s₁ * P₁ * star s₁)
            = s₂ * (star s₁ * s₁) * P₁ * star s₁ := by simp only [mul_assoc]
          _ = s₂ * P₁ * star s₁ := by rw [h1, mul_one]
      have hb : s₂ * star s₁ * (s₂ * P₁ * star s₂) = 0 := by
        calc s₂ * star s₁ * (s₂ * P₁ * star s₂)
            = s₂ * (star s₁ * s₂) * P₁ * star s₂ := by simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
      rw [ha, hb, add_zero]
    have hωXR : ω (X * R) = 0 := by
      dsimp only [X]
      rw [add_mul, map_add, heR, hseR, hkms.2.2.1 P₁, hkms.2.2.2.1 P₁, add_zero]
    dsimp only [P]
    rw [smul_mul_assoc, add_mul, one_mul, map_smul, map_add, hωXR, add_zero, smul_eq_mul, hωP]
  have hposPR : 0 < (ω (P * R)).re := by
    have hR_nn : (0 : B.Alg) ≤ R := by
      have h : star R * R = R := by rw [hR.2.star_eq, hR.1]
      rw [← h]; exact star_mul_self_nonneg R
    have hωR_im : (ω R).im = 0 := (Complex.le_def.mp (posMap_nonneg ω hR_nn)).2.symm
    rw [hωPR, hωP, Complex.mul_re, hωR_im, mul_zero, sub_zero]
    have hhalf : ((2 : ℂ)⁻¹).re = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf]; exact mul_pos (by norm_num) hωR_pos
  have hbayes_PR : ω (P * R) = ω P * ψ_P R :=
    posMap_mul_eq_mul_ludersState_of_commute hP hposP hcommPR
  have hψP_R : ψ_P R = ω R :=
    mul_left_cancel₀ (by rw [hωP]; exact inv_ne_zero h2ne) (hbayes_PR.symm.trans hωPR)
  have hposR_after : 0 < (ψ_P R).re := by rw [hψP_R]; exact hωR_pos
  have hcomp_PR :
      ludersState ψ_P R hR hposR_after =
        ludersState ω (P * R) (hP.mul_of_commute hR hcommPR) hposPR :=
    ludersState_comp_of_commute hP hR hcommPR hposP hposR_after hposPR
  have hnondist_R : ω P * ψ_P R + ω Q * ψ_Q R = ω R :=
    ludersState_nondisturb_of_commute hP hQ hPQ_sum hposP hposQ hcommPR
  have hP1_cent : P₁ ∈ stateCentralizer ω := fun y ↦ by
    calc ω (s₁ * star s₁ * y) = ω (s₁ * (star s₁ * y)) := by rw [mul_assoc]
      _ = ω (s₁ * star s₁) * ω (star s₁ * y * s₁) := hkms.2.2.2.2.1 (star s₁ * y)
      _ = ω (s₁ * star s₁) * ω (star s₁ * (y * s₁)) := by rw [mul_assoc]
      _ = ω ((y * s₁) * star s₁) := hkms.2.2.2.2.2.2.1 (y * s₁)
      _ = ω (y * (s₁ * star s₁)) := by rw [mul_assoc]
  have hP2_cent : P₂ ∈ stateCentralizer ω := fun y ↦ by
    calc ω (s₂ * star s₂ * y) = ω (s₂ * (star s₂ * y)) := by rw [mul_assoc]
      _ = ω (s₂ * star s₂) * ω (star s₂ * y * s₂) := hkms.2.2.2.2.2.1 (star s₂ * y)
      _ = ω (s₂ * star s₂) * ω (star s₂ * (y * s₂)) := by rw [mul_assoc]
      _ = ω ((y * s₂) * star s₂) := hkms.2.2.2.2.2.2.2 (y * s₂)
      _ = ω (y * (s₂ * star s₂)) := by rw [mul_assoc]
  have hZ_cent : Z ∈ stateCentralizer ω := sub_mem hP1_cent hP2_cent
  have hZPZ : Z * P * star Z = Q := by
    have hZXZ : Z * X * Z = -X := by
      have hzx : Z * X = -(X * Z) := eq_neg_of_add_eq_zero_right hXZ_anti
      rw [hzx, neg_mul, mul_assoc, hZ_sq, mul_one]
    rw [hZ_sa.star_eq, hQ_eq]
    dsimp only [P]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, mul_one, add_mul, hZ_sq, hZXZ, sub_eq_add_neg]
  have hψP_ZPZ : ψ_P (Z * P * star Z) = 0 := by rw [hZPZ, hψP_Q]
  have hderiv_ZP : innerDeriv Z P ≠ 0 := by
    intro h0
    have hcomm : Z * P = P * Z := (innerDeriv_eq_zero_iff_commute Z P).mp h0
    have hQP : Q = P := by
      calc Q = Z * P * star Z := hZPZ.symm
        _ = P * (Z * star Z) := by rw [hcomm, mul_assoc]
        _ = P := by rw [hZ_u2, mul_one]
    have h10 : ψ_P Q = ψ_P P := congrArg ψ_P hQP
    rw [hψP_Q, hψP_P] at h10
    exact zero_ne_one h10
  have hψP_YZ : ψ_P (Y * Z) = Complex.I := by
    rw [hYZ, map_smul, hψP_X, smul_eq_mul, mul_one]
  have hsat_YZ : (ψ_P (Y * Z)).im * (ψ_P (Y * Z)).im = stateVariance ψ_P Y * stateVariance ψ_P Z :=
    robertson_heisenberg_uncertainty_eq_of_anticommute ψ_P hψP_1 hY_sa hZ_sa hψP_Y hψP_Z
      hY_sq hZ_sq hYZ_anti (by rw [hψP_YZ, Complex.norm_I])
  have hcomm_YZ_ne : ψ_P (Y * Z - Z * Y) ≠ 0 := by
    rw [map_sub, hYZ, hZY, map_neg, sub_neg_eq_add, map_smul, hψP_X, smul_eq_mul, mul_one,
      ← two_mul]
    exact mul_ne_zero h2ne Complex.I_ne_zero
  have hΦ_P1 : Φ P₁ = ω P₁ • (1 : B.Alg) := by
    dsimp only [Φ, P₁]
    rw [weightedCoarseMap_apply]
    have ht1 : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    have ht2 : star s₂ * (s₁ * star s₁) * s₂ = 0 := by
      calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [ht1, ht2, smul_zero, add_zero]
  have hpb_ne_ψP : B.rgPullback Φ ψ_P ≠ ψ_P := fun h ↦ by
    have hv := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ P₁) h
    rw [rgPullback_apply, hΦ_P1, map_smul, hψP_1, smul_eq_mul, mul_one] at hv
    exact hψP_P1_ne hv.symm
  have hpb_ne_ω : B.rgPullback Φ ψ_P ≠ ω := fun h ↦ by
    let P₁₁ : B.Alg := s₁ * P₁ * star s₁
    have hΦ_P11 : Φ P₁₁ = ω P₁ • P₁ := by
      dsimp only [Φ, P₁₁]
      rw [weightedCoarseMap_apply]
      have ht1 : star s₁ * (s₁ * P₁ * star s₁) * s₁ = P₁ := by
        calc star s₁ * (s₁ * P₁ * star s₁) * s₁ = (star s₁ * s₁) * P₁ * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = P₁ := by rw [h1, one_mul, mul_one]
      have ht2 : star s₂ * (s₁ * P₁ * star s₁) * s₂ = 0 := by
        calc star s₂ * (s₁ * P₁ * star s₁) * s₂ = (star s₂ * s₁) * P₁ * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      rw [ht1, ht2, smul_zero, add_zero]
    have hv := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ P₁₁) h
    rw [rgPullback_apply, hΦ_P11, map_smul, smul_eq_mul, hkms.1 P₁] at hv
    have hωP1_ne : ω P₁ ≠ 0 := fun h0 ↦ hw1_pos.ne' (by rw [h0, Complex.zero_re])
    exact hψP_P1_ne (mul_left_cancel₀ hωP1_ne hv)
  rcases B.ludersState_ergodic_relaxation h1 h2 hsum hgen hω1 hw1_pos hw2_pos hfix hP hposP with
    ⟨hcl, herg⟩
  exact ⟨s₁, s₂, P, Q, R, X, Y, Z, ω, hP, hposP, hQ, hposQ, hR, hcommPR, hposPP, hposR_after,
    hposPR, h1, h2, hsum, hgen, hω1, hfaith, hw1_pos, hw1_lt_w2, hw2_lt1, hfix,
    hPQ_sum, hPQ_zero, hωP_lt1, hP_not_cent, he_not_cent, hnt_P, hnt_e, hkms_skew,
    hψP_1, hψP_P, hψP_Q, hψQ_1, hψQ_Q, hψQ_P, hidem, hψP_ne_ω, hψP_P1_ne, hψP_P1_gt,
    hX_sa, hωX, hψP_X, hψP_X_ne, hpinch_P1P2_X, hpinch_P1P2_ne, hpinch_hs, hpinch_PQ_P1,
    hωR_pos, hωR_lt1, hbayes_PR, hψP_R, hcomp_PR, hnondist_R,
    hZ_sa, hZ_cent, hZ_u1, hZ_u2, hZPZ, hψP_ZPZ, hderiv_ZP,
    hY_sa, hsat_YZ, hcomm_YZ_ne, hpb_ne_ψP, hpb_ne_ω, hcl, herg⟩

end BoundedSystem
