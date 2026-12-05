module

public import BoundedSystem.QuantumUncertainty

/-!
This module develops C⋆-algebraic quantum mechanics for any `BoundedSystem`:

- Positive-cone kinematics (`isSelfAdjoint_of_nonneg`, `star_mul_nonneg_of_nonneg`,
  `proj_mul_nonneg_of_nonneg`) and GNS orbit map `gnsOrbitMap ω` with dense range.
- Density states `IsDensityState ω ρ` (`ρ ∈ stateCentralizer ω ∧ 0 ≤ ρ ∧ ω ρ = 1`), normalized
  positive expectation functionals `densityPosMap ω`, and the Born rule
  `bornProb ω ρ P = (ω (ρ * P)).re ∈ [0, 1]` with additivity and complementation.
- Selective Lüders update `ludersUpdate ω P ρ`, repeatability, Bayes sequential composition on
  commuting centralizer projectors, projective pinching `projPinch`, Robertson–Heisenberg
  uncertainty in density states, unitary conjugation dynamics
  (`exists_nontrivial_quantum_dynamics`), orthogonal density decomposition, and measurement
  disturbance.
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

/-- Any `ω`-preserving unital `*-endomorphism` `Φ` preserves `bornProb ω` and
`stateVariance ω`. -/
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

end GeneralQuantumMechanics

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a normalized state `ω` and complementary orthogonal centralizer projections `P` and
`1 - P` generating orthogonal density states `ρ₁ = ludersUpdate ω P 1` and
`ρ₂ = ludersUpdate ω (1 - P) 1` with disjoint Born probabilities. -/
theorem exists_orthogonal_density_decomposition :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P ρ₁ ρ₂ : B.Alg),
      ω 1 = 1 ∧ IsProjection P ∧ P ∈ stateCentralizer ω ∧
      IsDensityState ω ρ₁ ∧ IsDensityState ω ρ₂ ∧
      bornProb ω ρ₁ P = 1 ∧ bornProb ω ρ₁ (1 - P) = 0 ∧
      bornProb ω ρ₂ (1 - P) = 1 ∧ bornProb ω ρ₂ P = 0 := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, _, P, _, _, _, hω1, _, _, _, _, _, hP, _, _, _, _, _, _,
      hP_cent, _, _, _, hωP_pos, hωP_lt1, _⟩
  have h1ds : IsDensityState ω 1 := isDensityState_one hω1
  have hbpP : 0 < bornProb ω 1 P := by unfold bornProb; rw [one_mul]; exact hωP_pos
  have hbpQ : 0 < bornProb ω 1 (1 - P) := by
    rw [bornProb_complement h1ds]; unfold bornProb; rw [one_mul]; linarith
  have hQ_cent : 1 - P ∈ stateCentralizer ω := sub_mem (one_mem _) hP_cent
  have hρ₁ : IsDensityState ω (ludersUpdate ω P 1) :=
    isDensityState_ludersUpdate h1ds.1 h1ds.2.1 hP_cent hP hbpP
  have hρ₂ : IsDensityState ω (ludersUpdate ω (1 - P) 1) :=
    isDensityState_ludersUpdate h1ds.1 h1ds.2.1 hQ_cent hP.complement hbpQ
  refine ⟨ω, P, ludersUpdate ω P 1, ludersUpdate ω (1 - P) 1, hω1, hP, hP_cent, hρ₁, hρ₂,
    bornProb_ludersUpdate_self h1ds.1 h1ds.2.1 hP_cent hP hbpP,
    bornProb_ludersUpdate_complement hP,
    bornProb_ludersUpdate_self h1ds.1 h1ds.2.1 hQ_cent hP.complement hbpQ, ?_⟩
  have h := bornProb_ludersUpdate_complement (ω := ω) (ρ := 1) hP.complement
  simpa [sub_sub_cancel] using h

/-- Every `BoundedSystem` exhibits projective measurement disturbance (`projPinch P Q X = 0`,
`projPinch P Q X ≠ X`, and unit Hilbert–Schmidt disturbance) on a self-adjoint involution `X`. -/
theorem exists_measurement_disturbance :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P Q X : B.Alg),
      ω 1 = 1 ∧ IsProjection P ∧ IsProjection Q ∧ P + Q = 1 ∧ P * Q = 0 ∧ IsSelfAdjoint X ∧
      projPinch P Q X = 0 ∧ projPinch P Q X ≠ X ∧
      hsDistSq ω X (projPinch P Q X) = 1 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, _, _, hω1, _, _, _, _, _, _, _, _, _, h1, h2, h12, h21, hsum, _⟩
  let P : B.Alg := s₁ * star s₁
  let e : B.Alg := s₁ * star s₂
  let X : B.Alg := symGenOf e
  have hP : IsProjection P :=
    ⟨by
      change (s₁ * star s₁) * (s₁ * star s₁) = s₁ * star s₁
      calc
        (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hX_sa : IsSelfAdjoint X := isSelfAdjoint_symGenOf e
  have hX_sq : X * X = 1 := by
    have he2 : e * e = 0 := by
      calc
        e * e = s₁ * (star s₂ * s₁) * star s₂ := by simp only [e, mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    have hes2 : star e * star e = 0 := by
      have h := congrArg star he2
      simpa [star_mul] using h
    have hes : e * star e = s₁ * star s₁ := by
      calc
        e * star e = s₁ * (star s₂ * s₂) * star s₁ := by
          simp only [e, star_mul, star_star, mul_assoc]
        _ = s₁ * star s₁ := by rw [h2, mul_one]
    have hse : star e * e = s₂ * star s₂ := by
      calc
        star e * e = s₂ * (star s₁ * s₁) * star s₂ := by
          simp only [e, star_mul, star_star, mul_assoc]
        _ = s₂ * star s₂ := by rw [h1, mul_one]
    change (e + star e) * (e + star e) = 1
    rw [add_mul, mul_add, mul_add, he2, hes2, hes, hse, zero_add, add_zero, hsum]
  have hcompl : (1 : B.Alg) - P = s₂ * star s₂ := sub_eq_of_eq_add' hsum.symm
  have hP1e : P * e * P = 0 := by
    calc
      P * e * P = P * s₁ * (star s₂ * s₁) * star s₁ := by simp only [P, e, mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hP1es : P * star e * P = 0 := by
    calc
      P * star e * P = s₁ * (star s₁ * s₂) * star s₁ * P := by
        simp only [P, e, star_mul, star_star, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
  have hP2e : (s₂ * star s₂) * e * (s₂ * star s₂) = 0 := by
    calc
      (s₂ * star s₂) * e * (s₂ * star s₂)
        = s₂ * (star s₂ * s₁) * star s₂ * (s₂ * star s₂) := by simp only [e, mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
  have hP2es : (s₂ * star s₂) * star e * (s₂ * star s₂) = 0 := by
    calc
      (s₂ * star s₂) * star e * (s₂ * star s₂)
        = (s₂ * star s₂) * s₂ * (star s₁ * s₂) * star s₂ := by
            simp only [e, star_mul, star_star, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  let Q : B.Alg := s₂ * star s₂
  have hQ : IsProjection Q := by dsimp only [Q]; rw [← hcompl]; exact hP.complement
  have hPQ : P * Q = 0 := by dsimp only [Q]; rw [← hcompl]; exact hP.mul_complement
  have hpinch : projPinch P Q X = 0 := by
    unfold projPinch
    change P * (e + star e) * P + (s₂ * star s₂) * (e + star e) * (s₂ * star s₂) = 0
    rw [mul_add, add_mul, mul_add, add_mul, hP1e, hP1es, hP2e, hP2es, add_zero, add_zero]
  refine ⟨ω, P, Q, X, hω1, hP, hQ, hsum, hPQ, hX_sa, hpinch, ?_, ?_⟩
  · intro heq
    rw [hpinch] at heq
    have h0 : X * X = 0 := by rw [← heq, zero_mul]
    rw [hX_sq] at h0
    exact one_ne_zero h0
  · rw [hpinch, hsDistSq, sub_zero, hX_sa.star_eq, hX_sq, hω1, Complex.one_re]

/-- `B` admits a faithful normalized state `ω`, a pure-sector density state `ρ`, a centralizer
self-adjoint unitary involution `U`, and a projection `P` such that algebraic unitary conjugation
`star U * ρ * U` preserves density states and `gnsNormSq`, agrees with Heisenberg conjugation
`U * Z * star U`, has nonzero inner derivation `innerDeriv U ρ ≠ 0`, and flips the Born probability
from `1` to `0`. -/
theorem exists_nontrivial_quantum_dynamics :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (ρ U P Z : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ IsDensityState ω ρ ∧
      U ∈ stateCentralizer ω ∧ IsSelfAdjoint U ∧ star U * U = 1 ∧ U * star U = 1 ∧
      IsProjection P ∧ P ∈ stateCentralizer ω ∧
      IsDensityState ω (star U * ρ * U) ∧
      gnsNormSq ω (star U * ρ * U) = gnsNormSq ω ρ ∧
      expectation ω (star U * ρ * U) Z = expectation ω ρ (U * Z * star U) ∧
      bornProb ω (star U * ρ * U) P = bornProb ω ρ (U * P * star U) ∧
      bornProb ω ρ P = 1 ∧
      bornProb ω (star U * ρ * U) P = 0 ∧
      innerDeriv U ρ ≠ 0 := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, _, P, Q, e, _, hω1, hfaith, _, _, _, _, hP, hQ, hPQ, hsum, he_star, hstar_e, he_sq,
      hP_cent, _, he_cent, _, hωP_pos, _⟩
  let X : B.Alg := e + star e
  let Z : B.Alg := P - Q
  have hX_cent : X ∈ stateCentralizer ω := add_mem he_cent (star_mem he_cent)
  have hX_sa : IsSelfAdjoint X := by
    change star (e + star e) = e + star e; rw [star_add, star_star, add_comm]
  have hss : star e * star e = 0 := by
    have h := congrArg star he_sq; simpa [star_mul] using h
  have hXsq : X * X = 1 := by
    dsimp only [X]
    rw [add_mul, mul_add, mul_add, he_sq, he_star, hstar_e, hss, zero_add, add_zero, hsum]
  have hU1 : star X * X = 1 := by rw [hX_sa.star_eq, hXsq]
  have hU2 : X * star X = 1 := by rw [hX_sa.star_eq, hXsq]
  have h1ds : IsDensityState ω 1 := isDensityState_one hω1
  have hbpP : 0 < bornProb ω 1 P := by unfold bornProb; rw [one_mul]; exact hωP_pos
  let ρ : B.Alg := ludersUpdate ω P 1
  have hρ_ds : IsDensityState ω ρ := isDensityState_ludersUpdate h1ds.1 h1ds.2.1 hP_cent hP hbpP
  have hPe : P * e = e := by
    have hQe : Q * e = 0 := by rw [← hstar_e, mul_assoc, he_sq, mul_zero]
    calc P * e = (P + Q) * e := by rw [add_mul, hQe, add_zero]
      _ = e := by rw [hsum, one_mul]
  have hPse : P * star e = 0 := by
    have heP : e * P = 0 := by rw [← he_star, ← mul_assoc, he_sq, zero_mul]
    have h := congrArg star heP; simpa [star_mul, hP.2.star_eq] using h
  have hXPX : X * P * X = Q := by
    have hPX : P * X = e := by dsimp only [X]; rw [mul_add, hPe, hPse, add_zero]
    have hXP : X * P = star e := by
      have h := congrArg star hPX; simpa [star_mul, hP.2.star_eq, hX_sa.star_eq] using h
    rw [hXP]; dsimp only [X]; rw [mul_add, hstar_e, hss, add_zero]
  have hρU_ds : IsDensityState ω (star X * ρ * X) := by
    refine ⟨mul_mem (mul_mem (star_mem hX_cent) hρ_ds.1) hX_cent, ?_, ?_⟩
    · rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ_ds.2.1 with ⟨a, ha⟩
      have heq : star X * (star a * a) * X = star (a * X) * (a * X) := by
        simp only [star_mul, mul_assoc]
      rw [ha, heq]; exact star_mul_self_nonneg _
    · rw [← hX_cent (star X * ρ), ← mul_assoc, hU2, one_mul, hρ_ds.2.2]
  have hpur_eq : gnsNormSq ω (star X * ρ * X) = gnsNormSq ω ρ := by
    unfold gnsNormSq
    have hmul : star (star X * ρ * X) * (star X * ρ * X) = star X * (star ρ * ρ) * X := by
      rw [star_mul, star_mul, star_star]
      calc star X * (star ρ * X) * (star X * ρ * X)
          = star X * star ρ * (X * star X) * ρ * X := by simp only [mul_assoc]
        _ = star X * (star ρ * ρ) * X := by rw [hU2, mul_one]; simp only [mul_assoc]
    rw [hmul, ← hX_cent (star X * (star ρ * ρ)), ← mul_assoc, hU2, one_mul]
  have hexp_eq : expectation ω (star X * ρ * X) Z = expectation ω ρ (X * Z * star X) := by
    change ω ((star X * ρ * X) * Z) = ω (ρ * (X * Z * star X))
    rw [mul_assoc, mul_assoc, (star_mem hX_cent) (ρ * (X * Z))]; simp only [mul_assoc]
  have hborn_eq : bornProb ω (star X * ρ * X) P = bornProb ω ρ (X * P * star X) := by
    unfold bornProb
    have h : ω ((star X * ρ * X) * P) = ω (ρ * (X * P * star X)) := by
      rw [mul_assoc, mul_assoc, (star_mem hX_cent) (ρ * (X * P))]; simp only [mul_assoc]
    rw [h]
  have hborn1 : bornProb ω ρ P = 1 :=
    bornProb_ludersUpdate_self h1ds.1 h1ds.2.1 hP_cent hP hbpP
  have hborn0 : bornProb ω (star X * ρ * X) P = 0 := by
    rw [hborn_eq, hX_sa.star_eq, hXPX]
    have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
    rw [hQeq]; exact bornProb_ludersUpdate_complement hP
  have hderiv_ne : innerDeriv X ρ ≠ 0 := by
    intro h0
    have hcomm : X * ρ = ρ * X := (innerDeriv_eq_zero_iff_commute X ρ).mp h0
    have h1eq : bornProb ω (star X * ρ * X) P = bornProb ω ρ P := by
      rw [hX_sa.star_eq, hcomm, mul_assoc, hXsq, mul_one]
    rw [hborn0, hborn1] at h1eq; norm_num at h1eq
  exact ⟨ω, ρ, X, P, Z, hω1, hfaith, hρ_ds, hX_cent, hX_sa, hU1, hU2, hP, hP_cent,
    hρU_ds, hpur_eq, hexp_eq, hborn_eq, hborn1, hborn0, hderiv_ne⟩

theorem exists_luders_collapse_and_bayes_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P Q R X : B.Alg),
      ω 1 = 1 ∧ IsProjection P ∧ IsProjection Q ∧ P + Q = 1 ∧ P * Q = 0 ∧
      IsProjection R ∧ Commute P R ∧
      P ∈ stateCentralizer ω ∧ R ∈ stateCentralizer ω ∧
      IsSelfAdjoint X ∧
      0 < bornProb ω 1 P ∧ bornProb ω 1 P < 1 ∧
      0 < bornProb ω 1 R ∧ bornProb ω 1 R < 1 ∧
      0 < bornProb ω 1 (P * R) ∧
      IsDensityState ω (ludersUpdate ω P 1) ∧
      bornProb ω (ludersUpdate ω P 1) P = 1 ∧
      bornProb ω (ludersUpdate ω P 1) Q = 0 ∧
      ludersUpdate ω P (ludersUpdate ω P 1) = ludersUpdate ω P 1 ∧
      bornProb ω (ludersUpdate ω P 1) R = bornProb ω 1 R ∧
      bornProb ω 1 (P * R) = bornProb ω 1 P * bornProb ω (ludersUpdate ω P 1) R ∧
      (bornProb ω 1 P : ℂ) • ludersUpdate ω P 1 +
        (bornProb ω 1 Q : ℂ) • ludersUpdate ω Q 1 = P * 1 * P + Q * 1 * Q ∧
      P * P * P + Q * P * Q = P ∧
      P * X * P + Q * X * Q ≠ X := by
  rcases B.exists_faithful_independent_proj_pair with
    ⟨ω, P, R, X, hω1, _, hP, hR, hcommPR, hP_cent, hR_cent, hX_sa, hnc,
      hωP_pos, hωP_lt1, hωR_pos, hωR_lt1, hωPR⟩
  let Q : B.Alg := 1 - P
  have hQ : IsProjection Q := hP.complement
  have hPQ_sum : P + Q = 1 := add_sub_cancel _ _
  have hPQ_zero : P * Q = 0 := hP.mul_complement
  have h1ds : IsDensityState ω 1 := isDensityState_one hω1
  have hbpP : bornProb ω 1 P = (ω P).re := by unfold bornProb; rw [one_mul]
  have hbpR : bornProb ω 1 R = (ω R).re := by unfold bornProb; rw [one_mul]
  have hP_pos : 0 < bornProb ω 1 P := by rw [hbpP]; exact hωP_pos
  have hP_lt1 : bornProb ω 1 P < 1 := by rw [hbpP]; exact hωP_lt1
  have hR_pos : 0 < bornProb ω 1 R := by rw [hbpR]; exact hωR_pos
  have hR_lt1 : bornProb ω 1 R < 1 := by rw [hbpR]; exact hωR_lt1
  have hQ_pos : 0 < bornProb ω 1 Q := by
    have hQbp : bornProb ω 1 Q = 1 - bornProb ω 1 P := bornProb_complement h1ds (P := P)
    linarith
  have hbpPR : bornProb ω 1 (P * R) = bornProb ω 1 P * bornProb ω 1 R := by
    have hP_real : ω P = (bornProb ω 1 P : ℂ) := by
      simpa only [one_mul] using posMap_mul_proj_eq_bornProb h1ds.1 h1ds.2.1 hP
    have hR_real : ω R = (bornProb ω 1 R : ℂ) := by
      simpa only [one_mul] using posMap_mul_proj_eq_bornProb h1ds.1 h1ds.2.1 hR
    conv_lhs => unfold bornProb
    rw [one_mul, hωPR, hP_real, hR_real, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hPR_pos : 0 < bornProb ω 1 (P * R) := by rw [hbpPR]; exact mul_pos hP_pos hR_pos
  have hbayes : bornProb ω 1 (P * R) = bornProb ω 1 P * bornProb ω (ludersUpdate ω P 1) R :=
    bornProb_mul_of_commute h1ds.1 h1ds.2.1 hP_cent hP hR hcommPR hP_pos
  have hindep : bornProb ω (ludersUpdate ω P 1) R = bornProb ω 1 R :=
    mul_left_cancel₀ hP_pos.ne' (hbayes.symm.trans hbpPR)
  have hsum_lu : (bornProb ω 1 P : ℂ) • ludersUpdate ω P 1 +
      (bornProb ω 1 Q : ℂ) • ludersUpdate ω Q 1 = P * 1 * P + Q * 1 * Q :=
    sum_ludersUpdate_eq_projPinch h1ds.1 h1ds.2.1 hP hQ hP_pos hQ_pos
  have hX_disturb : P * X * P + Q * X * Q ≠ X := fun hfix ↦
    hnc ((projPinch_eq_self_iff_commute hP hQ hPQ_sum hPQ_zero X).mp hfix)
  exact ⟨ω, P, Q, R, X, hω1, hP, hQ, hPQ_sum, hPQ_zero, hR, hcommPR, hP_cent, hR_cent, hX_sa,
    hP_pos, hP_lt1, hR_pos, hR_lt1, hPR_pos,
    isDensityState_ludersUpdate h1ds.1 h1ds.2.1 hP_cent hP hP_pos,
    bornProb_ludersUpdate_self h1ds.1 h1ds.2.1 hP_cent hP hP_pos,
    bornProb_ludersUpdate_complement hP,
    ludersUpdate_idem h1ds.1 h1ds.2.1 hP_cent hP hP_pos,
    hindep, hbayes, hsum_lu,
    (projPinch_eq_self_iff_commute hP hQ hPQ_sum hPQ_zero _).mpr (Commute.refl P),
    hX_disturb⟩

/-- `B` admits a faithful normalized state `ω`, complementary projections `P, Q` with
`P ∈ stateCentralizer ω`, and a density state `ρ` whose pinching `projPinch P Q ρ = 1` is again a
density state with `gnsNormSq ω (projPinch P Q ρ) < gnsNormSq ω ρ`. -/
theorem exists_density_pinch_decoherence :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P Q ρ : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ IsProjection P ∧ IsProjection Q ∧ P + Q = 1 ∧ P * Q = 0 ∧
      P ∈ stateCentralizer ω ∧ IsDensityState ω ρ ∧ IsDensityState ω (projPinch P Q ρ) ∧
      projPinch P Q ρ = 1 ∧
      gnsNormSq ω (projPinch P Q ρ) < gnsNormSq ω ρ := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, _, _, hω1, hfaith, _, _, _, _, _, _, _, _, h1, h2, h12, h21, hsum, _, _, _, _,
      hP_cent, _, he_cent, _, _, hωe⟩
  let P : B.Alg := s₁ * star s₁
  let e : B.Alg := s₁ * star s₂
  let ρ : B.Alg := 1 + (e + star e)
  have hP : IsProjection P :=
    ⟨by calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hcompl : 1 - P = s₂ * star s₂ := by
    change 1 - s₁ * star s₁ = s₂ * star s₂; rw [← hsum]; abel
  have hX_sq : (e + star e) * (e + star e) = 1 := by
    have hee : e * e = 0 := by
      calc (s₁ * star s₂) * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    have hss : star e * star e = 0 := by rw [← star_mul, hee, star_zero]
    have hes : e * star e = s₁ * star s₁ := by
      dsimp only [e]; rw [star_mul, star_star]
      calc (s₁ * star s₂) * (s₂ * star s₁) = s₁ * (star s₂ * s₂) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h2, mul_one]
    have hse : star e * e = s₂ * star s₂ := by
      dsimp only [e]; rw [star_mul, star_star]
      calc (s₂ * star s₁) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by
            simp only [mul_assoc]
        _ = s₂ * star s₂ := by rw [h1, mul_one]
    rw [add_mul, mul_add, mul_add, hee, hss, hes, hse, zero_add, add_zero, hsum]
  have hρ_nonneg : (0 : B.Alg) ≤ ρ := by
    let Q : B.Alg := ((2 : ℂ)⁻¹) • ρ
    have hQ_sa : star Q = Q := by
      change star (((2 : ℂ)⁻¹) • (1 + (e + star e))) = ((2 : ℂ)⁻¹) • (1 + (e + star e))
      rw [star_smul, star_add, star_one, star_add, star_star, add_comm (star e) e]
      congr 1; norm_num
    have hρ_sq : ρ * ρ = (2 : ℂ) • ρ := by
      calc ρ * ρ = 1 + (2 : ℂ) • (e + star e) + (e + star e) * (e + star e) := by
            dsimp only [ρ]; rw [two_smul]; noncomm_ring
        _ = (2 : ℂ) • ρ := by
            rw [hX_sq]; dsimp only [ρ]; simp only [two_smul, smul_add]; abel
    have hρ_eq : ρ = star (((Real.sqrt 2 : ℝ) : ℂ) • Q) * (((Real.sqrt 2 : ℝ) : ℂ) • Q) := by
      rw [star_smul, hQ_sa, smul_mul_smul_comm]
      have hQ2 : Q * Q = Q := by
        change (((2 : ℂ)⁻¹) • ρ) * (((2 : ℂ)⁻¹) • ρ) = ((2 : ℂ)⁻¹) • ρ
        rw [smul_mul_smul_comm, hρ_sq, smul_smul, mul_assoc,
          inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), mul_one]
      rw [hQ2, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]
      change ρ = (2 : ℂ) • (((2 : ℂ)⁻¹) • ρ)
      rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    rw [hρ_eq]; exact star_mul_self_nonneg _
  have hωe_star : ω (star e) = 0 := by rw [posMap_star, hωe, star_zero]
  have hωe' : ω e = 0 := hωe
  have hρ_ds : IsDensityState ω ρ :=
    ⟨add_mem (one_mem _) (add_mem he_cent (star_mem he_cent)), hρ_nonneg,
      by simp only [ρ, map_add, hω1, hωe', hωe_star, add_zero]⟩
  have hPeP : P * e * P = 0 := by
    calc (s₁ * star s₁) * (s₁ * star s₂) * (s₁ * star s₁)
        = s₁ * (star s₁ * s₁) * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hQeQ : (1 - P) * e * (1 - P) = 0 := by
    rw [hcompl]
    calc (s₂ * star s₂) * (s₁ * star s₂) * (s₂ * star s₂)
        = s₂ * (star s₂ * s₁) * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
  let Q : B.Alg := s₂ * star s₂
  have hQ : IsProjection Q := by dsimp only [Q]; rw [← hcompl]; exact hP.complement
  have hPQ : P * Q = 0 := by dsimp only [Q]; rw [← hcompl]; exact hP.mul_complement
  have hpinch_e : projPinch P Q e = 0 := by
    unfold projPinch; dsimp only [Q]; rw [hPeP, ← hcompl, hQeQ, add_zero]
  have hpinch_es : projPinch P Q (star e) = 0 := by
    rw [← projPinch_star hP hQ, hpinch_e, star_zero]
  have hpinch_ρ : projPinch P Q ρ = 1 := by
    simp only [ρ, projPinch_add, projPinch_one hP hQ hsum, hpinch_e, hpinch_es, add_zero]
  have hne : e + star e ≠ 0 := by
    intro h0
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) h0
    simp only [e, star_mul, star_star, mul_add, add_mul, mul_zero, zero_mul] at h
    have ha : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    have hb : star s₁ * (s₂ * star s₁) * s₂ = 0 := by
      calc star s₁ * (s₂ * star s₁) * s₂ = (star s₁ * s₂) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul]
    rw [ha, hb, add_zero] at h; exact one_ne_zero h
  have hdist_pos : 0 < hsDistSq ω ρ (projPinch P Q ρ) := by
    rw [hpinch_ρ]
    have hsub : ρ - 1 = e + star e := by simp only [ρ]; abel
    refine lt_of_le_of_ne (hsDistSq_nonneg ω ρ 1) (Ne.symm ?_)
    intro h0; unfold hsDistSq at h0; rw [hsub] at h0
    have hnn := posMap_nonneg ω (star_mul_self_nonneg (e + star e))
    exact hne (hfaith _ (Complex.ext h0 (Complex.nonneg_iff.mp hnn).2.symm))
  have hpyth := gnsNormSq_projPinch_add_hsDistSq hP hQ hsum hPQ hP_cent ρ
  exact ⟨ω, P, Q, ρ, hω1, hfaith, hP, hQ, hsum, hPQ, hP_cent, hρ_ds,
    isDensityState_projPinch hP hQ hsum hP_cent hρ_ds, hpinch_ρ, by linarith⟩

theorem exists_density_uncertainty_saturation :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (ρ X Y : B.Alg)
      (hρ_cent : ρ ∈ stateCentralizer ω) (hρ_nn : 0 ≤ ρ),
      ω 1 = 1 ∧ IsDensityState ω ρ ∧ ρ ≠ 1 ∧ 1 < gnsNormSq ω ρ ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      (expectation ω ρ (X * Y)).im * (expectation ω ρ (X * Y)).im =
        stateVariance (densityPosMap ω ρ hρ_cent hρ_nn) X *
          stateVariance (densityPosMap ω ρ hρ_cent hρ_nn) Y ∧
      expectation ω ρ (X * Y - Y * X) ≠ 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, X, Y, Z, hω1, _, _, _, _, hZ_cent, hX_sa, hY_sa, hZ_sa, hXsq, hYsq, hZsq,
      hXY, hZX, _, _, _, _, _, _, _, _, hωX, hωY, hωZ⟩
  let P₁ : B.Alg := ((2 : ℂ)⁻¹) • (1 + Z)
  let ρ : B.Alg := (2 : ℂ) • P₁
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
      rw [star_smul, h2s, star_add, star_one, hZ_sa.star_eq]⟩
  have hP₁_cent : P₁ ∈ stateCentralizer ω :=
    SMulMemClass.smul_mem _ (add_mem (one_mem _) hZ_cent)
  have hωP₁ : ω P₁ = (2 : ℂ)⁻¹ := by
    simp only [P₁, map_smul, map_add, hω1, hωZ, add_zero, smul_eq_mul, mul_one]
  have hωP₁' : ω P₁ = (2 : ℂ)⁻¹ := hωP₁
  have hbpP₁ : bornProb ω 1 P₁ = 2⁻¹ := by
    unfold bornProb; rw [one_mul, hωP₁']; norm_num
  have hρ_ds : IsDensityState ω ρ := by
    have hlu := isDensityState_ludersUpdate (isDensityState_one hω1).1
                                            (isDensityState_one hω1).2.1 hP₁_cent hP₁ (by linarith)
    have heq : ludersUpdate ω P₁ 1 = ρ := by
      unfold ludersUpdate; rw [one_mul, hωP₁', mul_one, hP₁.1]; norm_num; rfl
    rwa [heq] at hlu
  have hρ_eq : ρ = 1 + Z := by
    simp only [ρ, P₁, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hρ_ne1 : ρ ≠ 1 := by
    intro h1
    have hZ0 : Z = 0 := by rw [hρ_eq] at h1; exact add_eq_left.mp h1
    have h0 : Z * Z = 0 := by rw [hZ0, zero_mul]
    rw [hZsq] at h0
    exact one_ne_zero h0
  have hρ_pur : gnsNormSq ω ρ = 2 := by
    unfold gnsNormSq
    rw [hρ_ds.isSelfAdjoint.star_eq, hρ_eq]
    have hsq : (1 + Z) * (1 + Z) = (2 : ℂ) • (1 + Z) := by
      simp only [add_mul, mul_add, mul_one, one_mul, hZsq, two_smul]; abel
    rw [hsq, map_smul, map_add, hω1, hωZ, add_zero, smul_eq_mul, mul_one]
    norm_num
  have hZY : Z * Y = Complex.I • X := by
    calc
      Z * Y = (Complex.I • (X * Y)) * Y := by
        rw [hXY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      _ = Complex.I • (X * (Y * Y)) := by rw [smul_mul_assoc, mul_assoc]
      _ = Complex.I • X := by rw [hYsq, mul_one]
  have hexpX : densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1 X = 0 := by
    change ω (ρ * X) = 0
    rw [hρ_eq, add_mul, one_mul, map_add, hωX, hZX, map_smul, hωY, smul_zero, add_zero]
  have hexpY : densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1 Y = 0 := by
    change ω (ρ * Y) = 0
    rw [hρ_eq, add_mul, one_mul, map_add, hωY, hZY, map_smul, hωX, smul_zero, add_zero]
  have hcomm_XY : X * Y - Y * X = ((-2 : ℂ) * Complex.I) • Z := by
    rw [hXY, pauli_mul_rev hX_sa hY_sa hZ_sa hXY, ← sub_smul]; congr 1; ring
  have hexp_comm : expectation ω ρ (X * Y - Y * X) = (-2 : ℂ) * Complex.I := by
    unfold expectation
    rw [hcomm_XY, mul_smul_comm, map_smul, hρ_eq, add_mul, one_mul, hZsq, map_add, hωZ, hω1,
      zero_add, smul_eq_mul, mul_one]
  have hsat : (expectation ω ρ (X * Y)).im * (expectation ω ρ (X * Y)).im =
      stateVariance (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1) X *
        stateVariance (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1) Y := by
    change (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1 (X * Y)).im *
      (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1 (X * Y)).im = _
    refine robertson_heisenberg_uncertainty_eq_of_anticommute
      (densityPosMap ω ρ hρ_ds.1 hρ_ds.2.1) (expectation_one hρ_ds) hX_sa hY_sa hexpX hexpY
      hXsq hYsq (pauli_anticommute_of_mul hX_sa hY_sa hZ_sa hXY) ?_
    change ‖ω (ρ * (X * Y))‖ = 1
    rw [hXY, mul_smul_comm, map_smul, hρ_eq, add_mul, one_mul, hZsq, map_add, hωZ, hω1, zero_add,
      smul_eq_mul, mul_one, norm_neg, Complex.norm_I]
  have hρ_gt1 : 1 < gnsNormSq ω ρ := by linarith
  refine ⟨ω, ρ, X, Y, hρ_ds.1, hρ_ds.2.1, hω1, hρ_ds, hρ_ne1, hρ_gt1, hX_sa, hY_sa, hsat, ?_⟩
  rw [hexp_comm]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

end BoundedSystem
