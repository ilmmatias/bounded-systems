module

public import BoundedSystem.QuantumUncertainty
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
This module derives C⋆-algebraic quantum mechanics relative to a normalized state `ω : A →ₚ[ℂ] ℂ`
and proves density decompositions and measurement disturbance on `BoundedSystem`:

- Positive-cone kinematics (`isSelfAdjoint_of_nonneg`, `star_mul_nonneg_of_nonneg`,
  `proj_mul_nonneg_of_nonneg`) and GNS orbit map `gnsOrbitMap ω` with dense range.
- Density states `IsDensityState ω ρ` (`ρ ∈ stateCentralizer ω ∧ 0 ≤ ρ ∧ ω ρ = 1`), scaled
  projection densities, normalized positive expectation functionals `densityPosMap ω`, and the Born
  rule `bornProb ω ρ P = (ω (ρ * P)).re ∈ [0, 1]` with additivity and partition completeness.
- Schrödinger evolution `schrodingerEvol H t ρ = U_H(-t) * ρ * U_H(t)` preserving `IsDensityState ω`
  and `purity ω` for `H ∈ stateCentralizer ω`, Schrödinger–Heisenberg duality, and differential
  Schrödinger, Liouville–von Neumann, Heisenberg, and Ehrenfest equations.
- Selective Lüders update `ludersUpdate ω P ρ`, repeatability, Bayes sequential composition on
  commuting centralizer projectors, binary and partition pinching channels, Robertson–Heisenberg
  uncertainty in density states, and orthogonal density decomposition plus measurement disturbance
  on every `BoundedSystem`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open NormedSpace

universe u

section GeneralQuantumMechanics

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every positive element `0 ≤ x` in `A` is self-adjoint. -/
theorem isSelfAdjoint_of_nonneg {x : A} (hx : 0 ≤ x) : IsSelfAdjoint x := by
  rw [StarOrderedRing.nonneg_iff] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    change star (star s * s) = star s * s
    rw [star_mul, star_star]
  | zero => exact IsSelfAdjoint.zero A
  | add u v _ _ ihu ihv => exact ihu.add ihv

/-- Congruence invariance of the positive cone (`0 ≤ ρ → 0 ≤ star a * ρ * a`). -/
theorem star_mul_nonneg_of_nonneg (a : A) {ρ : A} (hρ : 0 ≤ ρ) :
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
theorem proj_mul_nonneg_of_nonneg {P ρ : A} (hP : IsProjection P) (hρ : 0 ≤ ρ) :
    0 ≤ P * ρ * P := by
  simpa [hP.2.star_eq] using star_mul_nonneg_of_nonneg P hρ

/-- Linear orbit map `a ↦ π_ω(a) Ω_ω` into the GNS Hilbert space `ω.GNS`. -/
noncomputable def gnsOrbitMap (ω : A →ₚ[ℂ] ℂ) : A →ₗ[ℂ] ω.GNS where
  toFun a := ω.gnsStarAlgHom a (gnsCyclicVector ω)
  map_add' a b := by rw [map_add, add_apply]
  map_smul' c a := by rw [map_smul, smul_apply, RingHom.id_apply]

@[simp]
theorem gnsOrbitMap_apply (ω : A →ₚ[ℂ] ℂ) (a : A) :
    gnsOrbitMap ω a = ω.gnsStarAlgHom a (gnsCyclicVector ω) :=
  rfl

theorem gnsOrbitMap_denseRange (ω : A →ₚ[ℂ] ℂ) : DenseRange (gnsOrbitMap ω) :=
  gns_cyclicVector_denseRange ω

/-- A quantum density state relative to `ω : A →ₚ[ℂ] ℂ` is a positive element
`ρ ∈ stateCentralizer ω` normalized by `ω ρ = 1`. -/
def IsDensityState (ω : A →ₚ[ℂ] ℂ) (ρ : A) : Prop :=
  ρ ∈ stateCentralizer ω ∧ 0 ≤ ρ ∧ ω ρ = 1

theorem IsDensityState.mem_centralizer {ω : A →ₚ[ℂ] ℂ} {ρ : A} (hρ : IsDensityState ω ρ) :
    ρ ∈ stateCentralizer ω :=
  hρ.1

theorem IsDensityState.nonneg {ω : A →ₚ[ℂ] ℂ} {ρ : A} (hρ : IsDensityState ω ρ) : 0 ≤ ρ :=
  hρ.2.1

theorem IsDensityState.posMap_eq_one {ω : A →ₚ[ℂ] ℂ} {ρ : A} (hρ : IsDensityState ω ρ) :
    ω ρ = 1 :=
  hρ.2.2

theorem IsDensityState.isSelfAdjoint {ω : A →ₚ[ℂ] ℂ} {ρ : A} (hρ : IsDensityState ω ρ) :
    IsSelfAdjoint ρ :=
  isSelfAdjoint_of_nonneg hρ.2.1

theorem IsDensityState.ne_zero {ω : A →ₚ[ℂ] ℂ} {ρ : A} (hρ : IsDensityState ω ρ) : ρ ≠ 0 := by
  intro h0
  have h1 := hρ.2.2
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The reference density `1 : A` is a density state for every normalized state `ω`. -/
theorem isDensityState_one {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) : IsDensityState ω 1 :=
  ⟨one_mem (stateCentralizer ω), zero_le_one, h1⟩

/-- Any centralizer projection `P` with positive real weight `ω P = (c : ℂ)⁻¹` (`0 < c`) yields a
normalized density state `(c : ℂ) • P`. -/
theorem isDensityState_scaled_proj {ω : A →ₚ[ℂ] ℂ} {P : A} {c : ℝ}
    (hP : IsProjection P) (hP_cent : P ∈ stateCentralizer ω) (hc : 0 < c)
    (hwt : ω P = (c : ℂ)⁻¹) :
    IsDensityState ω ((c : ℂ) • P) := by
  refine ⟨SMulMemClass.smul_mem _ hP_cent, ?_, ?_⟩
  · let r : ℝ := √c
    have hr : ((r * r : ℝ) : ℂ) = (c : ℂ) := by
      rw [Real.mul_self_sqrt hc.le]
    have heq : (c : ℂ) • P = star ((r : ℂ) • P) * ((r : ℂ) • P) := by
      rw [star_smul, hP.2.star_eq, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
        hP.1, ← Complex.ofReal_mul, hr]
    rw [heq]
    exact star_mul_self_nonneg _
  · rw [map_smul, hwt, smul_eq_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne')]

/-- Quantum expectation value `⟨x⟩_ρ = ω (ρ * x)` relative to `ω`. -/
def expectation (ω : A →ₚ[ℂ] ℂ) (ρ x : A) : ℂ :=
  ω (ρ * x)

@[simp]
theorem expectation_one {ω : A →ₚ[ℂ] ℂ} {ρ : A} (hρ : IsDensityState ω ρ) :
    expectation ω ρ 1 = 1 := by
  rw [expectation, mul_one, hρ.2.2]

/-- Bundled positive linear functional `x ↦ expectation ω ρ x` induced by any positive density
`ρ ∈ stateCentralizer ω`. -/
noncomputable def densityPosMap (ω : A →ₚ[ℂ] ℂ) (ρ : A) (hρ_cent : ρ ∈ stateCentralizer ω)
    (hρ : 0 ≤ ρ) : A →ₚ[ℂ] ℂ where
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
      have hmem : ∀ z ∈ AddSubmonoid.closure (Set.range fun s : A ↦ star s * s),
          (0 : ℂ) ≤ ω (ρ * z) := by
        intro z hz
        induction hz using AddSubmonoid.closure_induction with
        | mem _ hs =>
          rcases hs with ⟨s, rfl⟩
          exact posMap_nonneg_mul_star_mul_self_of_mem_stateCentralizer hρ_cent hρ s
        | zero =>
          rw [mul_zero, map_zero]
        | add _ _ _ _ ha hb =>
          rw [mul_add, map_add]
          exact add_nonneg ha hb
      exact hmem p hp
    exact le_add_of_nonneg_right hfp

@[simp]
theorem densityPosMap_apply (ω : A →ₚ[ℂ] ℂ) (ρ : A) (hρ_cent : ρ ∈ stateCentralizer ω)
    (hρ : 0 ≤ ρ) (x : A) :
    densityPosMap ω ρ hρ_cent hρ x = expectation ω ρ x :=
  rfl

/-- Expectations of self-adjoint observables in any positive centralizer density are real. -/
theorem expectation_im_eq_zero_of_isSelfAdjoint {ω : A →ₚ[ℂ] ℂ} {ρ x : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hx : IsSelfAdjoint x) :
    (expectation ω ρ x).im = 0 := by
  have hst := posMap_star (densityPosMap ω ρ hρ_cent hρ) x
  rw [densityPosMap_apply, hx.star_eq, densityPosMap_apply, Complex.star_def] at hst
  have him := congrArg Complex.im hst
  simp only [Complex.conj_im] at him
  linarith

/-- Born-rule probability `p_ρ(P) = Re (ω (ρ * P))` of outcome `P` in state `ρ`. -/
noncomputable def bornProb (ω : A →ₚ[ℂ] ℂ) (ρ P : A) : ℝ :=
  (ω (ρ * P)).re

theorem posMap_mul_proj_eq_compressed {ω : A →ₚ[ℂ] ℂ} {P : A}
    (hP_cent : P ∈ stateCentralizer ω) (hP : IsProjection P) (ρ : A) :
    ω (ρ * P) = ω (P * ρ * P) := by
  calc
    ω (ρ * P) = ω (ρ * (P * P)) := by rw [hP.1]
    _ = ω ((ρ * P) * P) := by rw [mul_assoc]
    _ = ω (P * ρ * P) := by rw [← hP_cent (ρ * P), mul_assoc]

theorem posMap_mul_proj_nonneg {ω : A →ₚ[ℂ] ℂ} {ρ P : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    (0 : ℂ) ≤ ω (ρ * P) := by
  have hmul : P = star P * P := by rw [hP.2.star_eq, hP.1]
  rw [hmul]
  exact posMap_nonneg_mul_star_mul_self_of_mem_stateCentralizer hρ_cent hρ P

theorem posMap_mul_proj_eq_bornProb {ω : A →ₚ[ℂ] ℂ} {ρ P : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    ω (ρ * P) = (bornProb ω ρ P : ℂ) := by
  have hnn := posMap_mul_proj_nonneg hρ_cent hρ hP
  have him : (ω (ρ * P)).im = 0 := (Complex.le_def.mp hnn).2.symm
  exact Complex.ext rfl him

omit [StarOrderedRing A] in
@[simp]
theorem bornProb_zero (ω : A →ₚ[ℂ] ℂ) (ρ : A) : bornProb ω ρ 0 = 0 := by
  simp [bornProb]

@[simp]
theorem bornProb_one {ω : A →ₚ[ℂ] ℂ} {ρ : A} (hρ : IsDensityState ω ρ) : bornProb ω ρ 1 = 1 := by
  simp [bornProb, hρ.2.2]

theorem bornProb_nonneg {ω : A →ₚ[ℂ] ℂ} {ρ P : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    0 ≤ bornProb ω ρ P :=
  (Complex.le_def.mp (posMap_mul_proj_nonneg hρ_cent hρ hP)).1

theorem bornProb_complement {ω : A →ₚ[ℂ] ℂ} {ρ P : A} (hρ : IsDensityState ω ρ) :
    bornProb ω ρ (1 - P) = 1 - bornProb ω ρ P := by
  unfold bornProb
  rw [mul_sub, mul_one, map_sub, hρ.2.2, Complex.sub_re, Complex.one_re]

theorem bornProb_le_one {ω : A →ₚ[ℂ] ℂ} {ρ P : A} (hρ : IsDensityState ω ρ) (hP : IsProjection P) :
    bornProb ω ρ P ≤ 1 := by
  have hc := bornProb_nonneg hρ.1 hρ.2.1 hP.complement
  rw [bornProb_complement hρ] at hc
  linarith

omit [StarOrderedRing A] in
/-- Finite additivity of Born probabilities on projections. -/
theorem bornProb_add {ω : A →ₚ[ℂ] ℂ} {ρ P Q : A} :
    bornProb ω ρ (P + Q) = bornProb ω ρ P + bornProb ω ρ Q := by
  unfold bornProb
  rw [mul_add, map_add, Complex.add_re]

/-- Born-probability normalization across any partition of `1`. -/
theorem sum_bornProb_proj_partition {ω : A →ₚ[ℂ] ℂ} {P : ℕ → A} {n : ℕ}
    (hsum : ∑ i ∈ Finset.range n, P i = 1) {ρ : A} (hρ : IsDensityState ω ρ) :
    ∑ i ∈ Finset.range n, bornProb ω ρ (P i) = 1 := by
  unfold bornProb
  have htot : ∑ i ∈ Finset.range n, (ω (ρ * P i)).re =
      (ω (ρ * ∑ i ∈ Finset.range n, P i)).re := by
    rw [Finset.mul_sum, map_sum, Complex.re_sum]
  rw [htot, hsum, mul_one, hρ.2.2, Complex.one_re]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Schrödinger-picture evolution `ρ(t) = U_H(-t) * ρ * U_H(t)`, dual to `heisenbergEvol`. -/
noncomputable def schrodingerEvol (H : A) (t : ℝ) (ρ : A) : A :=
  unitaryEvol H (-t) * ρ * unitaryEvol H t

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem schrodingerEvol_zero (H ρ : A) : schrodingerEvol H 0 ρ = ρ := by
  simp [schrodingerEvol]

omit [PartialOrder A] [StarOrderedRing A] in
theorem schrodingerEvol_add (H : A) (s t : ℝ) (ρ : A) :
    schrodingerEvol H (s + t) ρ = schrodingerEvol H s (schrodingerEvol H t ρ) := by
  unfold schrodingerEvol
  have hneg : -(s + t) = -s + -t := by ring
  rw [hneg, unitaryEvol_add, add_comm s t, unitaryEvol_add]
  simp only [mul_assoc]

/-- `schrodingerEvol` preserves density states for any self-adjoint `H ∈ stateCentralizer ω`. -/
theorem isDensityState_schrodingerEvol {ω : A →ₚ[ℂ] ℂ} {H ρ : A}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (hρ : IsDensityState ω ρ) (t : ℝ) :
    IsDensityState ω (schrodingerEvol H t ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold schrodingerEvol
    exact mul_mem (mul_mem (unitaryEvol_mem_stateCentralizer hH_cent (-t)) hρ.1)
      (unitaryEvol_mem_stateCentralizer hH_cent t)
  · unfold schrodingerEvol
    have hU : unitaryEvol H (-t) = star (unitaryEvol H t) := (star_unitaryEvol hH t).symm
    rw [hU]
    exact star_mul_nonneg_of_nonneg (unitaryEvol H t) hρ.2.1
  · unfold schrodingerEvol
    rw [← (unitaryEvol_mem_stateCentralizer hH_cent t) _,
      ← mul_assoc, unitaryEvol_mul_neg, one_mul, hρ.2.2]

/-- Schrödinger–Heisenberg expectation duality for any self-adjoint `H ∈ stateCentralizer ω`. -/
theorem expectation_schrodingerEvol_eq_heisenbergEvol {ω : A →ₚ[ℂ] ℂ} {H : A}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (t : ℝ) (ρ X : A) :
    expectation ω (schrodingerEvol H t ρ) X = expectation ω ρ (heisenbergEvol H hH t X) := by
  unfold expectation schrodingerEvol
  rw [heisenbergEvol_apply]
  calc
    ω (unitaryEvol H (-t) * ρ * unitaryEvol H t * X)
      = ω (unitaryEvol H (-t) * (ρ * (unitaryEvol H t * X))) := by simp only [mul_assoc]
    _ = ω ((ρ * (unitaryEvol H t * X)) * unitaryEvol H (-t)) :=
          (unitaryEvol_mem_stateCentralizer hH_cent (-t)) _
    _ = ω (ρ * (unitaryEvol H t * X * unitaryEvol H (-t))) := by simp only [mul_assoc]

/-- Schrödinger–Heisenberg Born-probability duality for any self-adjoint
`H ∈ stateCentralizer ω`. -/
theorem bornProb_schrodingerEvol_eq_heisenbergEvol {ω : A →ₚ[ℂ] ℂ} {H : A}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (t : ℝ) (ρ P : A) :
    bornProb ω (schrodingerEvol H t ρ) P = bornProb ω ρ (heisenbergEvol H hH t P) :=
  congrArg Complex.re (expectation_schrodingerEvol_eq_heisenbergEvol hH_cent hH t ρ P)

/-- Unitary Schrödinger evolution conserves Hilbert–Schmidt purity `purity ω`. -/
theorem purity_schrodingerEvol {ω : A →ₚ[ℂ] ℂ} {H : A} (hH_cent : H ∈ stateCentralizer ω)
    (hH : IsSelfAdjoint H) (t : ℝ) (ρ : A) :
    purity ω (schrodingerEvol H t ρ) = purity ω ρ := by
  have heq : schrodingerEvol H t ρ = heisenbergEvol H hH (-t) ρ := by
    rw [heisenbergEvol_apply, neg_neg]
    rfl
  rw [heq, purity_heisenbergEvol_of_mem_stateCentralizer hH_cent]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Left propagator derivative `(d/dt) U_H(t) = (i • H) * U_H(t)`. -/
theorem hasDerivAt_unitaryEvol_left (H : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ unitaryEvol H s) ((Complex.I • H) * unitaryEvol H t) t := by
  have hC : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • (Complex.I • H)))
      ((Complex.I • H) * NormedSpace.exp ((t : ℂ) • (Complex.I • H))) (t : ℂ) :=
    hasDerivAt_exp_smul_const' (Complex.I • H) (t : ℂ)
  have hcomp := (hC.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hfun : (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • (Complex.I • H))) =
      (fun s : ℝ ↦ unitaryEvol H s) := by
    funext s
    unfold unitaryEvol
    rw [smul_smul]
  have hval : ((ContinuousLinearMap.toSpanSingleton ℂ
      ((Complex.I • H) * NormedSpace.exp ((t : ℂ) • (Complex.I • H)))).restrictScalars ℝ)
        (Complex.ofRealCLM 1) =
      (Complex.I • H) * unitaryEvol H t := by
    change (Complex.ofRealCLM 1) • ((Complex.I • H) * NormedSpace.exp ((t : ℂ) • (Complex.I • H))) =
      (Complex.I • H) * unitaryEvol H t
    unfold unitaryEvol
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, smul_smul]
  simpa only [Function.comp_def, hfun, hval] using hcomp

omit [PartialOrder A] [StarOrderedRing A] in
/-- Right propagator derivative `(d/dt) U_H(t) = U_H(t) * (i • H)`. -/
theorem hasDerivAt_unitaryEvol_right (H : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ unitaryEvol H s) (unitaryEvol H t * (Complex.I • H)) t := by
  have hcomm : (Complex.I • H) * unitaryEvol H t = unitaryEvol H t * (Complex.I • H) := by
    unfold unitaryEvol
    exact ((Commute.refl H).smul_left Complex.I |>.smul_right ((t : ℂ) * Complex.I)).exp_right
  rw [← hcomm]
  exact hasDerivAt_unitaryEvol_left H t

omit [PartialOrder A] [StarOrderedRing A] in
private theorem hasDerivAt_unitaryEvol_neg_right (H : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ unitaryEvol H (-s)) (-(unitaryEvol H (-t) * (Complex.I • H))) t := by
  have h1 := HasDerivAt.scomp (𝕜 := ℝ) t (hasDerivAt_unitaryEvol_right H (-t)) (hasDerivAt_neg t)
  simpa [Function.comp_def] using h1

omit [PartialOrder A] [StarOrderedRing A] in
private theorem hasDerivAt_unitaryEvol_neg_left (H : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ unitaryEvol H (-s)) (-((Complex.I • H) * unitaryEvol H (-t))) t := by
  have h1 := HasDerivAt.scomp (𝕜 := ℝ) t (hasDerivAt_unitaryEvol_left H (-t)) (hasDerivAt_neg t)
  simpa [Function.comp_def] using h1

omit [PartialOrder A] [StarOrderedRing A] in
/-- Differential Liouville–von Neumann equation
`(d/dt) ρ(t) = -innerDeriv H (ρ(t)) = -i • (H * ρ(t) - ρ(t) * H)`. -/
theorem hasDerivAt_schrodingerEvol (H ρ : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerEvol H s ρ) (-innerDeriv H (schrodingerEvol H t ρ)) t := by
  have hL : HasDerivAt (fun s : ℝ ↦ unitaryEvol H (-s) * ρ)
      ((-((Complex.I • H) * unitaryEvol H (-t))) * ρ) t :=
    (hasDerivAt_unitaryEvol_neg_left H t).mul_const ρ
  have hprod : HasDerivAt (fun s : ℝ ↦ schrodingerEvol H s ρ)
      (((-((Complex.I • H) * unitaryEvol H (-t))) * ρ) * unitaryEvol H t +
        (unitaryEvol H (-t) * ρ) * (unitaryEvol H t * (Complex.I • H))) t :=
    hL.mul (hasDerivAt_unitaryEvol_right H t)
  have hval : ((-((Complex.I • H) * unitaryEvol H (-t))) * ρ) * unitaryEvol H t +
        (unitaryEvol H (-t) * ρ) * (unitaryEvol H t * (Complex.I • H)) =
      -innerDeriv H (schrodingerEvol H t ρ) := by
    rw [innerDeriv_apply]
    unfold schrodingerEvol
    simp only [neg_mul, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel
  rwa [hval] at hprod

omit [PartialOrder A] [StarOrderedRing A] in
/-- Differential Heisenberg equation of motion
`(d/dt) X(t) = innerDeriv H (X(t)) = i • (H * X(t) - X(t) * H)`. -/
theorem hasDerivAt_heisenbergEvol {H : A} (hH : IsSelfAdjoint H) (X : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ heisenbergEvol H hH s X)
      (innerDeriv H (heisenbergEvol H hH t X)) t := by
  have hL : HasDerivAt (fun s : ℝ ↦ unitaryEvol H s * X)
      (((Complex.I • H) * unitaryEvol H t) * X) t :=
    (hasDerivAt_unitaryEvol_left H t).mul_const X
  have hprod : HasDerivAt (fun s : ℝ ↦ heisenbergEvol H hH s X)
      ((((Complex.I • H) * unitaryEvol H t) * X) * unitaryEvol H (-t) +
        (unitaryEvol H t * X) * (-(unitaryEvol H (-t) * (Complex.I • H)))) t :=
    hL.mul (hasDerivAt_unitaryEvol_neg_right H t)
  have hval : (((Complex.I • H) * unitaryEvol H t) * X) * unitaryEvol H (-t) +
        (unitaryEvol H t * X) * (-(unitaryEvol H (-t) * (Complex.I • H))) =
      innerDeriv H (heisenbergEvol H hH t X) := by
    rw [innerDeriv_apply, heisenbergEvol_apply]
    simp only [mul_neg, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel
  rwa [hval] at hprod

/-- Ehrenfest expectation theorem `(d/dt) ⟨X(t)⟩_ρ = ⟨innerDeriv H (X(t))⟩_ρ` for every positive
linear functional `ω : A →ₚ[ℂ] ℂ`. -/
theorem hasDerivAt_expectation_heisenbergEvol (ω : A →ₚ[ℂ] ℂ) {H : A} (hH : IsSelfAdjoint H)
    (ρ X : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expectation ω ρ (heisenbergEvol H hH s X))
      (expectation ω ρ (innerDeriv H (heisenbergEvol H hH t X))) t := by
  let Lc : A →L[ℝ] ℂ :=
    ((posMapCLM ω).comp (ContinuousLinearMap.mul ℂ A ρ)).restrictScalars ℝ
  exact Lc.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_heisenbergEvol hH X t)

/-- Selective Lüders post-measurement state `(ω (ρ * P))⁻¹ • (P * ρ * P)`. -/
noncomputable def ludersUpdate (ω : A →ₚ[ℂ] ℂ) (P ρ : A) : A :=
  (ω (ρ * P))⁻¹ • (P * ρ * P)

/-- Whenever `0 < bornProb ω ρ P` for `P, ρ ∈ stateCentralizer ω`, `ludersUpdate ω P ρ` is a valid
normalized density state. -/
theorem isDensityState_ludersUpdate {ω : A →ₚ[ℂ] ℂ} {ρ P : A}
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

/-- Measuring `P` immediately after obtaining `P` yields probability `1`. -/
theorem bornProb_ludersUpdate_self {ω : A →ₚ[ℂ] ℂ} {ρ P : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ)
    (hP_cent : P ∈ stateCentralizer ω) (hP : IsProjection P) (hpos : 0 < bornProb ω ρ P) :
    bornProb ω (ludersUpdate ω P ρ) P = 1 := by
  have hp_ne : ω (ρ * P) ≠ 0 := by
    rw [posMap_mul_proj_eq_bornProb hρ_cent hρ hP]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  unfold bornProb ludersUpdate
  rw [smul_mul_assoc, mul_assoc, hP.1, map_smul, ← posMap_mul_proj_eq_compressed hP_cent hP ρ,
    smul_eq_mul, inv_mul_cancel₀ hp_ne, Complex.one_re]

omit [StarOrderedRing A] in
/-- Measuring the orthogonal complement `1 - P` immediately after obtaining `P` yields `0`. -/
theorem bornProb_ludersUpdate_complement {ω : A →ₚ[ℂ] ℂ} {ρ P : A} (hP : IsProjection P) :
    bornProb ω (ludersUpdate ω P ρ) (1 - P) = 0 := by
  unfold bornProb ludersUpdate
  rw [smul_mul_assoc, mul_assoc, hP.mul_complement, mul_zero, smul_zero, map_zero, Complex.zero_re]

/-- Idempotence of selective Lüders state collapse. -/
theorem ludersUpdate_idem {ω : A →ₚ[ℂ] ℂ} {ρ P : A}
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
theorem bornProb_mul_of_commute {ω : A →ₚ[ℂ] ℂ} {ρ P Q : A}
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
theorem bornProb_smul_ludersUpdate {ω : A →ₚ[ℂ] ℂ} {ρ P : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ)
    (hP : IsProjection P) (hpos : 0 < bornProb ω ρ P) :
    (bornProb ω ρ P : ℂ) • ludersUpdate ω P ρ = P * ρ * P := by
  have hp_eq := posMap_mul_proj_eq_bornProb hρ_cent hρ hP
  have hp_ne : ω (ρ * P) ≠ 0 := by
    rw [hp_eq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  unfold ludersUpdate
  rw [← hp_eq, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Binary non-selective measurement channel `P * x * P + (1 - P) * x * (1 - P)`. -/
def binaryPinch (P x : A) : A :=
  P * x * P + (1 - P) * x * (1 - P)

/-- Equivalence between the Born-weighted two-outcome Lüders ensemble and `binaryPinch P ρ`. -/
theorem sum_ludersUpdate_eq_binaryPinch {ω : A →ₚ[ℂ] ℂ} {ρ P : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ)
    (hP : IsProjection P) (hpos : 0 < bornProb ω ρ P) (hposc : 0 < bornProb ω ρ (1 - P)) :
    (bornProb ω ρ P : ℂ) • ludersUpdate ω P ρ +
      (bornProb ω ρ (1 - P) : ℂ) • ludersUpdate ω (1 - P) ρ =
    binaryPinch P ρ := by
  rw [bornProb_smul_ludersUpdate hρ_cent hρ hP hpos,
    bornProb_smul_ludersUpdate hρ_cent hρ hP.complement hposc]
  rfl

/-- Non-selective pinching `projPinch P n` preserves `IsDensityState ω` whenever the partition
lies in `stateCentralizer ω`. -/
theorem isDensityState_projPinch {ω : A →ₚ[ℂ] ℂ} {P : ℕ → A} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (hsum : ∑ i ∈ Finset.range n, P i = 1)
    (hcent : ∀ i < n, P i ∈ stateCentralizer ω)
    {ρ : A} (hρ : IsDensityState ω ρ) :
    IsDensityState ω (projPinch P n ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold projPinch
    exact sum_mem fun i hi ↦
      mul_mem (mul_mem (hcent i (Finset.mem_range.mp hi)) hρ.1) (hcent i (Finset.mem_range.mp hi))
  · have h := (projPinchPosMap hP).monotone' hρ.2.1
    simpa [projPinchPosMap_apply] using h
  · rw [posMap_projPinch hP hsum hcent, hρ.2.2]

/-- Robertson–Heisenberg uncertainty relation in any positive centralizer density state `ρ` for
arbitrary self-adjoint observables `x, y : A`. -/
theorem density_robertson_heisenberg_uncertainty {ω : A →ₚ[ℂ] ℂ} {ρ x y : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : 0 ≤ ρ) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    ‖expectation ω ρ (x * y - y * x)‖ ^ 2 ≤
      4 * stateVariance (densityPosMap ω ρ hρ_cent hρ) x *
        stateVariance (densityPosMap ω ρ hρ_cent hρ) y :=
  robertson_heisenberg_uncertainty (densityPosMap ω ρ hρ_cent hρ) hx hy

omit [PartialOrder A] [StarOrderedRing A] in
/-- A binary projective measurement `binaryPinch P` leaves `x` undisturbed if and only if `P` and
`x` commute. -/
theorem binaryPinch_eq_self_iff_commute {P x : A} (hP : IsProjection P) :
    binaryPinch P x = x ↔ Commute P x := by
  constructor
  · intro heq
    have hL : P * binaryPinch P x = P * x * P := by
      unfold binaryPinch
      have h1 : P * (P * x * P) = P * x * P := by
        calc
          P * (P * x * P) = (P * P) * x * P := by simp only [mul_assoc]
          _ = P * x * P := by rw [hP.1]
      have h2 : P * ((1 - P) * x * (1 - P)) = 0 := by
        calc
          P * ((1 - P) * x * (1 - P)) = (P * (1 - P)) * x * (1 - P) := by simp only [mul_assoc]
          _ = 0 := by rw [hP.mul_complement, zero_mul, zero_mul]
      rw [mul_add, h1, h2, add_zero]
    have hR : binaryPinch P x * P = P * x * P := by
      unfold binaryPinch
      rw [add_mul, mul_assoc (P * x) P P, hP.1, mul_assoc ((1 - P) * x) (1 - P) P,
        hP.complement_mul, mul_zero, add_zero]
    rw [heq] at hL hR
    exact hL.trans hR.symm
  · intro hcomm
    unfold binaryPinch
    have h1 : P * x * P = P * x := by rw [mul_assoc, ← hcomm.eq, ← mul_assoc, hP.1]
    have h2 : (1 - P) * x * (1 - P) = (1 - P) * x := by
      have hc : Commute (1 - P) x := (Commute.one_left x).sub_left hcomm
      rw [mul_assoc, ← hc.eq, ← mul_assoc, hP.complement.1]
    rw [h1, h2, ← add_mul, add_sub_cancel, one_mul]

end GeneralQuantumMechanics

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- For every `n ≥ 1`, `B` admits a normalized state `ω` in which `1` resolves into `n` pairwise
orthogonal density states of purity `n`. -/
theorem exists_orthogonal_density_decomposition (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : ℕ → B.Alg),
      ω 1 = 1 ∧
      (∀ i < n, IsDensityState ω (ρ i)) ∧
      (∀ i < n, ∀ j < n, i ≠ j → ρ i * ρ j = 0) ∧
      (∀ i < n, purity ω (ρ i) = (n : ℝ)) ∧
      ((n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, ρ i) = 1 := by
  rcases B.exists_k_fold_hierarchy n hn with ⟨ω, V, hω1, hV1, hV2, hVsum, hunit, _, _⟩
  let P : ℕ → B.Alg := fun i ↦ V 1 i * star (V 1 i)
  let ρ : ℕ → B.Alg := fun i ↦ (n : ℂ) • P i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP : ∀ i < n, IsProjection (P i) := fun i hi ↦
    ⟨by
      change (V 1 i * star (V 1 i)) * (V 1 i * star (V 1 i)) = V 1 i * star (V 1 i)
      calc
        (V 1 i * star (V 1 i)) * (V 1 i * star (V 1 i))
          = V 1 i * (star (V 1 i) * V 1 i) * star (V 1 i) := by simp only [mul_assoc]
        _ = V 1 i * star (V 1 i) := by rw [hV1 1 i (by simpa using hi), mul_one],
     by change star (V 1 i * star (V 1 i)) = V 1 i * star (V 1 i); rw [star_mul, star_star]⟩
  have hP_orth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0 := fun i hi j hj hne ↦ by
    change (V 1 i * star (V 1 i)) * (V 1 j * star (V 1 j)) = 0
    calc
      (V 1 i * star (V 1 i)) * (V 1 j * star (V 1 j))
        = V 1 i * (star (V 1 i) * V 1 j) * star (V 1 j) := by simp only [mul_assoc]
      _ = 0 := by rw [hV2 1 i (by simpa using hi) j (by simpa using hj) hne, mul_zero, zero_mul]
  have hP_wt : ∀ i < n, P i ∈ stateCentralizer ω ∧ ω (P i) = (n : ℂ)⁻¹ := fun i hi ↦ by
    have hu := hunit 1 i (by simpa using hi) i (by simpa using hi)
    simpa [P] using hu
  refine ⟨ω, ρ, hω1,
    fun i hi ↦ by
      have hds := isDensityState_scaled_proj (hP i hi) (hP_wt i hi).1 hn_pos
        (by simpa using (hP_wt i hi).2)
      simpa [ρ] using hds,
    fun i hi j hj hij ↦ by
      dsimp only [ρ]
      rw [smul_mul_smul_comm, hP_orth i hi j hj hij, smul_zero],
    fun i hi ↦ by
      unfold purity
      dsimp only [ρ]
      rw [star_smul, (hP i hi).2.star_eq, smul_mul_smul_comm, (hP i hi).1, map_smul,
        (hP_wt i hi).2, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hn_ne, mul_one]
      have hconj : star (n : ℂ) = ((n : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_natCast, Complex.ofReal_natCast]
      rw [hconj, Complex.ofReal_re],
    by
      dsimp only [ρ]
      have hsum : ∑ i ∈ Finset.range n, P i = 1 := by
        have h := hVsum 1
        simpa [P] using h
      rw [← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hn_ne, one_smul, hsum]⟩

/-- Every `BoundedSystem` exhibits strict projective measurement disturbance (`binaryPinch P X = 0`,
`binaryPinch P X ≠ X`, and unit Hilbert–Schmidt disturbance) on a self-adjoint involution `X`. -/
theorem exists_measurement_disturbance :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P X : B.Alg),
      ω 1 = 1 ∧ IsProjection P ∧ IsSelfAdjoint X ∧
      binaryPinch P X = 0 ∧ binaryPinch P X ≠ X ∧
      hsDistSq ω X (binaryPinch P X) = 1 := by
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
  have hpinch : binaryPinch P X = 0 := by
    rw [binaryPinch, hcompl]
    change P * (e + star e) * P + (s₂ * star s₂) * (e + star e) * (s₂ * star s₂) = 0
    rw [mul_add, add_mul, mul_add, add_mul, hP1e, hP1es, hP2e, hP2es, add_zero, add_zero]
  refine ⟨ω, P, X, hω1, hP, hX_sa, hpinch, ?_, ?_⟩
  · intro heq
    rw [hpinch] at heq
    have h0 : X * X = 0 := by rw [← heq, zero_mul]
    rw [hX_sq] at h0
    exact one_ne_zero h0
  · rw [hpinch, hsDistSq, sub_zero, hX_sa.star_eq, hX_sq, hω1, Complex.one_re]

end BoundedSystem
