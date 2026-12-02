module

public import BoundedSystem.QuantumUncertainty
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
This module derives quantum mechanics inside any `BoundedSystem` `B`:

- Positive-cone kinematics (`isSelfAdjoint_of_nonneg`, `star_mul_nonneg_of_nonneg`,
  `proj_mul_nonneg_of_nonneg`), vacuum GNS orbit map `B.gnsOrbitMap` with dense range and unbounded
  rank, and absence of classical characters (`B.isEmpty_starAlgHom_complex`).
- Internal core density states `B.IsDensityState ρ` (`ρ ∈ B.dyadicCore ∧ 0 ≤ ρ ∧ B.vacuum ρ = 1`),
  orthogonal dyadic decompositions of `1` at every scale `k`, normalized positive
  expectation functionals `B.densityPosMap`, and the Born rule
  `B.bornProb ρ P = (B.vacuum (ρ * P)).re ∈ [0, 1]` with additivity and dyadic completeness.
- Reversible Schrödinger state evolution `B.schrodingerEvol H t ρ = U_H(-t) * ρ * U_H(t)` preserving
  `B.IsDensityState` and `B.purity` for `H ∈ B.dyadicCore`, Schrödinger–Heisenberg duality, and
  differential Schrödinger, Liouville–von Neumann, Heisenberg, and Ehrenfest equations (`HasDerivAt`
  via `innerDeriv H`).
- Selective Lüders projection update `B.ludersUpdate P ρ`, repeatability, Bayes sequential
  composition on commuting core projectors, binary and dyadic Kraus pinching channels,
  Robertson–Heisenberg uncertainty in every core density state, and measurement disturbance between
  `B.splitLeft * star B.splitLeft` and `B.pauliX`.
-/

@[expose] public section

open scoped InnerProductSpace
open NormedSpace

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

section PositivityAndKinematics

open scoped ComplexOrder

/-- Every positive element `0 ≤ x` in `B.Alg` is self-adjoint. -/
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
  simpa [hP.2.star_eq] using B.star_mul_nonneg_of_nonneg P hρ

/-- Linear orbit map `a ↦ π_ω(a) Ω_ω` into the vacuum GNS Hilbert space `B.vacuum.GNS`. -/
noncomputable def gnsOrbitMap : B.Alg →ₗ[ℂ] B.vacuum.GNS where
  toFun a := B.vacuum.gnsStarAlgHom a (gnsCyclicVector B.vacuum)
  map_add' a b := by rw [map_add, add_apply]
  map_smul' c a := by rw [map_smul, smul_apply, RingHom.id_apply]

@[simp]
theorem gnsOrbitMap_apply (a : B.Alg) :
    B.gnsOrbitMap a = B.vacuum.gnsStarAlgHom a (gnsCyclicVector B.vacuum) :=
  rfl

theorem gnsOrbitMap_denseRange : DenseRange B.gnsOrbitMap :=
  gns_cyclicVector_denseRange B.vacuum

/-- An internal core quantum state is a positive element `ρ ∈ B.dyadicCore` normalized in `B.vacuum`
(`ρ ∈ B.dyadicCore ∧ 0 ≤ ρ ∧ B.vacuum ρ = 1`). -/
def IsDensityState (ρ : B.Alg) : Prop :=
  ρ ∈ B.dyadicCore ∧ 0 ≤ ρ ∧ B.vacuum ρ = 1

theorem IsDensityState.mem_core {ρ : B.Alg} (hρ : B.IsDensityState ρ) : ρ ∈ B.dyadicCore :=
  hρ.1

theorem IsDensityState.nonneg {ρ : B.Alg} (hρ : B.IsDensityState ρ) : 0 ≤ ρ :=
  hρ.2.1

theorem IsDensityState.vacuum_eq_one {ρ : B.Alg} (hρ : B.IsDensityState ρ) : B.vacuum ρ = 1 :=
  hρ.2.2

theorem IsDensityState.isSelfAdjoint {ρ : B.Alg} (hρ : B.IsDensityState ρ) : IsSelfAdjoint ρ :=
  B.isSelfAdjoint_of_nonneg hρ.2.1

theorem IsDensityState.ne_zero {ρ : B.Alg} (hρ : B.IsDensityState ρ) : ρ ≠ 0 := by
  intro h0
  have h1 := hρ.2.2
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The vacuum reference density `1 : B.Alg` is an internal density state. -/
theorem isDensityState_one : B.IsDensityState 1 :=
  ⟨one_mem B.dyadicCore, zero_le_one, B.vacuum_one⟩

/-- At every dyadic scale `k`, each scaled slice `(2 ^ k) • B.dyadicProj k i` (`i < 2 ^ k`) is an
internal density state of purity `2 ^ k`. -/
theorem isDensityState_dyadicSlice {k i : ℕ} (hi : i < 2 ^ k) :
    B.IsDensityState (((2 : ℂ) ^ k) • B.dyadicProj k i) := by
  have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  refine ⟨SMulMemClass.smul_mem _ (B.dyadicProj_mem_dyadicCore k i hi), ?_, ?_⟩
  · let r : ℝ := √((2 : ℝ) ^ k)
    have hr : ((r * r : ℝ) : ℂ) = (2 : ℂ) ^ k := by
      rw [Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    have heq : ((2 : ℂ) ^ k) • B.dyadicProj k i =
        star ((r : ℂ) • B.dyadicProj k i) * ((r : ℂ) • B.dyadicProj k i) := by
      rw [star_smul, (B.isProjection_dyadicProj k i).2.star_eq, Complex.star_def,
        Complex.conj_ofReal, smul_mul_smul_comm, (B.isProjection_dyadicProj k i).1,
        ← Complex.ofReal_mul, hr]
    rw [heq]
    exact star_mul_self_nonneg _
  · rw [map_smul, B.vacuum_dyadicProj k i hi, smul_eq_mul, mul_inv_cancel₀ h2k]

/-- At every scale `k`, the vacuum density `1` resolves into `2 ^ k` pairwise orthogonal internal
density states of purity `2 ^ k`. -/
theorem exists_dyadic_density_decomposition (k : ℕ) :
    ∃ ρ : ℕ → B.Alg,
      (∀ i < 2 ^ k, B.IsDensityState (ρ i)) ∧
      (∀ i < 2 ^ k, ∀ j < 2 ^ k, i ≠ j → ρ i * ρ j = 0) ∧
      (∀ i < 2 ^ k, B.purity (ρ i) = (2 : ℝ) ^ k) ∧
      (((2 : ℂ) ^ k)⁻¹ • ∑ i ∈ Finset.range (2 ^ k), ρ i) = 1 := by
  let ρ : ℕ → B.Alg := fun i ↦ ((2 : ℂ) ^ k) • B.dyadicProj k i
  have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  refine ⟨ρ, fun i hi ↦ B.isDensityState_dyadicSlice hi, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    dsimp only [ρ]
    rw [smul_mul_smul_comm, B.dyadicProj_mul_of_ne hi hj hij, smul_zero]
  · intro i hi
    unfold purity
    dsimp only [ρ]
    rw [star_smul, (B.isProjection_dyadicProj k i).2.star_eq, smul_mul_smul_comm,
      (B.isProjection_dyadicProj k i).1, map_smul, B.vacuum_dyadicProj k i hi, smul_eq_mul,
      mul_assoc, mul_inv_cancel₀ h2k, mul_one]
    have hconj : star ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by
      rw [star_pow]
      have h2 : star (2 : ℂ) = 2 := by norm_num
      rw [h2]
      push_cast
      rfl
    rw [hconj, Complex.ofReal_re]
  · dsimp only [ρ]
    rw [← Finset.smul_sum, smul_smul, inv_mul_cancel₀ h2k, one_smul, B.dyadicProj_sum]

/-- Quantum expectation value `⟨x⟩_ρ = B.vacuum (ρ * x)` of an observable `x` in `ρ`. -/
noncomputable def expectation (ρ x : B.Alg) : ℂ :=
  B.vacuum (ρ * x)

@[simp]
theorem expectation_one {ρ : B.Alg} (hρ : B.IsDensityState ρ) : B.expectation ρ 1 = 1 := by
  rw [expectation, mul_one, hρ.2.2]

/-- Bundled positive linear functional `x ↦ B.expectation ρ x` induced by any positive core density
`ρ ∈ B.dyadicCore`. -/
noncomputable def densityPosMap (ρ : B.Alg) (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ) :
    B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := B.expectation ρ
      map_add' := fun x y ↦ by simp only [expectation, mul_add, map_add]
      map_smul' := fun c x ↦ by simp only [expectation, mul_smul_comm, map_smul, RingHom.id_apply] }
  monotone' := monotone_of_nonneg_star_mul_self
    { toFun := B.expectation ρ
      map_add' := fun x y ↦ by simp only [expectation, mul_add, map_add]
      map_smul' := fun c x ↦ by simp only [expectation, mul_smul_comm, map_smul, RingHom.id_apply] }
    (B.vacuum_nonneg_mul_star_mul_self_of_mem_dyadicCore hρ_core hρ)

@[simp]
theorem densityPosMap_apply (ρ : B.Alg) (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ) (x : B.Alg) :
    B.densityPosMap ρ hρ_core hρ x = B.expectation ρ x :=
  rfl

/-- Expectations of self-adjoint observables in any positive core density are real (`im = 0`). -/
theorem expectation_im_eq_zero_of_isSelfAdjoint {ρ x : B.Alg} (hρ_core : ρ ∈ B.dyadicCore)
    (hρ : 0 ≤ ρ) (hx : IsSelfAdjoint x) :
    (B.expectation ρ x).im = 0 := by
  have hst := posMap_star (B.densityPosMap ρ hρ_core hρ) x
  rw [densityPosMap_apply, hx.star_eq, densityPosMap_apply, Complex.star_def] at hst
  have him := congrArg Complex.im hst
  simp only [Complex.conj_im] at him
  linarith

/-- Born-rule probability `p_ρ(P) = Re(B.vacuum (ρ * P))` of outcome `P` in state `ρ`. -/
noncomputable def bornProb (ρ P : B.Alg) : ℝ :=
  (B.vacuum (ρ * P)).re

theorem vacuum_mul_proj_eq_compressed {P : B.Alg} (hP_core : P ∈ B.dyadicCore) (hP : IsProjection P)
    (ρ : B.Alg) :
    B.vacuum (ρ * P) = B.vacuum (P * ρ * P) := by
  calc
    B.vacuum (ρ * P) = B.vacuum (ρ * (P * P)) := by rw [hP.1]
    _ = B.vacuum ((ρ * P) * P) := by rw [mul_assoc]
    _ = B.vacuum (P * ρ * P) := by
        rw [← B.vacuum_mul_comm_of_mem_dyadicCore hP_core (ρ * P), mul_assoc]

theorem vacuum_mul_proj_nonneg {ρ P : B.Alg} (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ)
    (hP : IsProjection P) :
    (0 : ℂ) ≤ B.vacuum (ρ * P) := by
  have hmul : P = star P * P := by rw [hP.2.star_eq, hP.1]
  rw [hmul]
  exact B.vacuum_nonneg_mul_star_mul_self_of_mem_dyadicCore hρ_core hρ P

theorem vacuum_mul_proj_eq_bornProb {ρ P : B.Alg} (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ)
    (hP : IsProjection P) :
    B.vacuum (ρ * P) = (B.bornProb ρ P : ℂ) := by
  have hnn := B.vacuum_mul_proj_nonneg hρ_core hρ hP
  have him : (B.vacuum (ρ * P)).im = 0 := (Complex.le_def.mp hnn).2.symm
  exact Complex.ext rfl him

@[simp]
theorem bornProb_zero (ρ : B.Alg) : B.bornProb ρ 0 = 0 := by
  simp [bornProb]

@[simp]
theorem bornProb_one {ρ : B.Alg} (hρ : B.IsDensityState ρ) : B.bornProb ρ 1 = 1 := by
  simp [bornProb, hρ.2.2]

theorem bornProb_nonneg {ρ P : B.Alg} (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ)
    (hP : IsProjection P) :
    0 ≤ B.bornProb ρ P :=
  (Complex.le_def.mp (B.vacuum_mul_proj_nonneg hρ_core hρ hP)).1

theorem bornProb_complement {ρ P : B.Alg} (hρ : B.IsDensityState ρ) :
    B.bornProb ρ (1 - P) = 1 - B.bornProb ρ P := by
  unfold bornProb
  rw [mul_sub, mul_one, map_sub, hρ.2.2, Complex.sub_re, Complex.one_re]

theorem bornProb_le_one {ρ P : B.Alg} (hρ : B.IsDensityState ρ) (hP : IsProjection P) :
    B.bornProb ρ P ≤ 1 := by
  have hc := B.bornProb_nonneg hρ.1 hρ.2.1 hP.complement
  rw [B.bornProb_complement hρ] at hc
  linarith

/-- Finite additivity of Born probabilities on projections. -/
theorem bornProb_add {ρ P Q : B.Alg} :
    B.bornProb ρ (P + Q) = B.bornProb ρ P + B.bornProb ρ Q := by
  unfold bornProb
  rw [mul_add, map_add, Complex.add_re]

/-- Complete Born-probability normalization across the scale-`k` dyadic resolution of `1`. -/
theorem sum_bornProb_dyadicProj {ρ : B.Alg} (hρ : B.IsDensityState ρ) (k : ℕ) :
    ∑ i ∈ Finset.range (2 ^ k), B.bornProb ρ (B.dyadicProj k i) = 1 := by
  unfold bornProb
  have hsum : ∑ i ∈ Finset.range (2 ^ k), (B.vacuum (ρ * B.dyadicProj k i)).re =
      (B.vacuum (ρ * ∑ i ∈ Finset.range (2 ^ k), B.dyadicProj k i)).re := by
    rw [Finset.mul_sum, map_sum, Complex.re_sum]
  rw [hsum, B.dyadicProj_sum, mul_one, hρ.2.2, Complex.one_re]

end PositivityAndKinematics

section QuantumDynamics

/-- Schrödinger-picture evolution `ρ(t) = U_H(-t) * ρ * U_H(t)`, dual to `B.heisenbergEvol`. -/
noncomputable def schrodingerEvol (H : B.Alg) (t : ℝ) (ρ : B.Alg) : B.Alg :=
  B.unitaryEvol H (-t) * ρ * B.unitaryEvol H t

@[simp]
theorem schrodingerEvol_zero (H ρ : B.Alg) : B.schrodingerEvol H 0 ρ = ρ := by
  simp [schrodingerEvol]

theorem schrodingerEvol_add (H : B.Alg) (s t : ℝ) (ρ : B.Alg) :
    B.schrodingerEvol H (s + t) ρ = B.schrodingerEvol H s (B.schrodingerEvol H t ρ) := by
  unfold schrodingerEvol
  have hneg : -(s + t) = -s + -t := by ring
  rw [hneg, B.unitaryEvol_add, add_comm s t, B.unitaryEvol_add]
  simp only [mul_assoc]

/-- `schrodingerEvol` preserves internal core density states for any self-adjoint
`H ∈ B.dyadicCore`. -/
theorem isDensityState_schrodingerEvol {H ρ : B.Alg} (hH_core : H ∈ B.dyadicCore)
    (hH : IsSelfAdjoint H) (hρ : B.IsDensityState ρ) (t : ℝ) :
    B.IsDensityState (B.schrodingerEvol H t ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold schrodingerEvol
    exact mul_mem (mul_mem (B.unitaryEvol_mem_dyadicCore hH_core (-t)) hρ.1)
      (B.unitaryEvol_mem_dyadicCore hH_core t)
  · unfold schrodingerEvol
    have hU : B.unitaryEvol H (-t) = star (B.unitaryEvol H t) :=
      (B.star_unitaryEvol hH t).symm
    rw [hU]
    exact B.star_mul_nonneg_of_nonneg (B.unitaryEvol H t) hρ.2.1
  · unfold schrodingerEvol
    rw [← B.vacuum_mul_comm_of_mem_dyadicCore (B.unitaryEvol_mem_dyadicCore hH_core t),
      ← mul_assoc, B.unitaryEvol_mul_neg, one_mul, hρ.2.2]

/-- Schrödinger–Heisenberg expectation duality for any self-adjoint `H ∈ B.dyadicCore`. -/
theorem expectation_schrodingerEvol_eq_heisenbergEvol {H : B.Alg} (hH_core : H ∈ B.dyadicCore)
    (hH : IsSelfAdjoint H) (t : ℝ) (ρ X : B.Alg) :
    B.expectation (B.schrodingerEvol H t ρ) X =
      B.expectation ρ (B.heisenbergEvol H hH t X) := by
  unfold expectation schrodingerEvol
  rw [B.heisenbergEvol_apply]
  calc
    B.vacuum (B.unitaryEvol H (-t) * ρ * B.unitaryEvol H t * X)
      = B.vacuum (B.unitaryEvol H (-t) * (ρ * (B.unitaryEvol H t * X))) := by
          simp only [mul_assoc]
    _ = B.vacuum ((ρ * (B.unitaryEvol H t * X)) * B.unitaryEvol H (-t)) :=
          B.vacuum_mul_comm_of_mem_dyadicCore (B.unitaryEvol_mem_dyadicCore hH_core (-t)) _
    _ = B.vacuum (ρ * (B.unitaryEvol H t * X * B.unitaryEvol H (-t))) := by
          simp only [mul_assoc]

/-- Schrödinger–Heisenberg Born-probability duality for any self-adjoint `H ∈ B.dyadicCore`. -/
theorem bornProb_schrodingerEvol_eq_heisenbergEvol {H : B.Alg} (hH_core : H ∈ B.dyadicCore)
    (hH : IsSelfAdjoint H) (t : ℝ) (ρ P : B.Alg) :
    B.bornProb (B.schrodingerEvol H t ρ) P =
      B.bornProb ρ (B.heisenbergEvol H hH t P) :=
  congrArg Complex.re (B.expectation_schrodingerEvol_eq_heisenbergEvol hH_core hH t ρ P)

/-- Unitary core Schrödinger evolution conserves Hilbert–Schmidt purity `B.purity`. -/
theorem purity_schrodingerEvol {H : B.Alg} (hH_core : H ∈ B.dyadicCore) (hH : IsSelfAdjoint H)
    (t : ℝ) (ρ : B.Alg) :
    B.purity (B.schrodingerEvol H t ρ) = B.purity ρ := by
  have heq : B.schrodingerEvol H t ρ = B.heisenbergEvol H hH (-t) ρ := by
    rw [B.heisenbergEvol_apply, neg_neg]
    rfl
  rw [heq, B.purity_heisenbergEvol_of_mem_dyadicCore hH_core]

/-- Left propagator derivative `(d/dt) U_H(t) = (i • H) * U_H(t)`. -/
theorem hasDerivAt_unitaryEvol_left (H : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B.unitaryEvol H s)
      ((Complex.I • H) * B.unitaryEvol H t) t := by
  have hC : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • (Complex.I • H)))
      ((Complex.I • H) * NormedSpace.exp ((t : ℂ) • (Complex.I • H))) (t : ℂ) :=
    hasDerivAt_exp_smul_const' (Complex.I • H) (t : ℂ)
  have hcomp := (hC.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hfun : (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • (Complex.I • H))) =
      (fun s : ℝ ↦ B.unitaryEvol H s) := by
    funext s
    unfold unitaryEvol
    rw [smul_smul]
  have hval : ((ContinuousLinearMap.toSpanSingleton ℂ
      ((Complex.I • H) * NormedSpace.exp ((t : ℂ) • (Complex.I • H)))).restrictScalars ℝ)
        (Complex.ofRealCLM 1) =
      (Complex.I • H) * B.unitaryEvol H t := by
    change (Complex.ofRealCLM 1) • ((Complex.I • H) * NormedSpace.exp ((t : ℂ) • (Complex.I • H))) =
      (Complex.I • H) * B.unitaryEvol H t
    unfold unitaryEvol
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, smul_smul]
  simpa only [Function.comp_def, hfun, hval] using hcomp

/-- Right propagator derivative `(d/dt) U_H(t) = U_H(t) * (i • H)`. -/
theorem hasDerivAt_unitaryEvol_right (H : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B.unitaryEvol H s)
      (B.unitaryEvol H t * (Complex.I • H)) t := by
  have hcomm : (Complex.I • H) * B.unitaryEvol H t = B.unitaryEvol H t * (Complex.I • H) := by
    unfold unitaryEvol
    exact ((Commute.refl H).smul_left Complex.I |>.smul_right ((t : ℂ) * Complex.I)).exp_right
  rw [← hcomm]
  exact B.hasDerivAt_unitaryEvol_left H t

private theorem hasDerivAt_unitaryEvol_neg_right (H : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B.unitaryEvol H (-s))
      (-(B.unitaryEvol H (-t) * (Complex.I • H))) t := by
  have h1 := HasDerivAt.scomp (𝕜 := ℝ) t (B.hasDerivAt_unitaryEvol_right H (-t)) (hasDerivAt_neg t)
  simpa [Function.comp_def] using h1

private theorem hasDerivAt_unitaryEvol_neg_left (H : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B.unitaryEvol H (-s))
      (-((Complex.I • H) * B.unitaryEvol H (-t))) t := by
  have h1 := HasDerivAt.scomp (𝕜 := ℝ) t (B.hasDerivAt_unitaryEvol_left H (-t)) (hasDerivAt_neg t)
  simpa [Function.comp_def] using h1

/-- Differential Liouville–von Neumann equation
`(d/dt) ρ(t) = -innerDeriv H (ρ(t)) = -i • (H * ρ(t) - ρ(t) * H)`. -/
theorem hasDerivAt_schrodingerEvol (H ρ : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B.schrodingerEvol H s ρ)
      (-innerDeriv H (B.schrodingerEvol H t ρ)) t := by
  have hL : HasDerivAt (fun s : ℝ ↦ B.unitaryEvol H (-s) * ρ)
      ((-((Complex.I • H) * B.unitaryEvol H (-t))) * ρ) t :=
    (B.hasDerivAt_unitaryEvol_neg_left H t).mul_const ρ
  have hprod : HasDerivAt (fun s : ℝ ↦ B.schrodingerEvol H s ρ)
      (((-((Complex.I • H) * B.unitaryEvol H (-t))) * ρ) * B.unitaryEvol H t +
        (B.unitaryEvol H (-t) * ρ) * (B.unitaryEvol H t * (Complex.I • H))) t :=
    hL.mul (B.hasDerivAt_unitaryEvol_right H t)
  have hval : ((-((Complex.I • H) * B.unitaryEvol H (-t))) * ρ) * B.unitaryEvol H t +
        (B.unitaryEvol H (-t) * ρ) * (B.unitaryEvol H t * (Complex.I • H)) =
      -innerDeriv H (B.schrodingerEvol H t ρ) := by
    rw [innerDeriv_apply]
    unfold schrodingerEvol
    simp only [neg_mul, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel
  rwa [hval] at hprod

/-- Differential Heisenberg equation of motion
`(d/dt) X(t) = innerDeriv H (X(t)) = i • (H * X(t) - X(t) * H)`. -/
theorem hasDerivAt_heisenbergEvol {H : B.Alg} (hH : IsSelfAdjoint H) (X : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B.heisenbergEvol H hH s X)
      (innerDeriv H (B.heisenbergEvol H hH t X)) t := by
  have hL : HasDerivAt (fun s : ℝ ↦ B.unitaryEvol H s * X)
      (((Complex.I • H) * B.unitaryEvol H t) * X) t :=
    (B.hasDerivAt_unitaryEvol_left H t).mul_const X
  have hprod : HasDerivAt (fun s : ℝ ↦ B.heisenbergEvol H hH s X)
      ((((Complex.I • H) * B.unitaryEvol H t) * X) * B.unitaryEvol H (-t) +
        (B.unitaryEvol H t * X) * (-(B.unitaryEvol H (-t) * (Complex.I • H)))) t :=
    hL.mul (B.hasDerivAt_unitaryEvol_neg_right H t)
  have hval : (((Complex.I • H) * B.unitaryEvol H t) * X) * B.unitaryEvol H (-t) +
        (B.unitaryEvol H t * X) * (-(B.unitaryEvol H (-t) * (Complex.I • H))) =
      innerDeriv H (B.heisenbergEvol H hH t X) := by
    rw [innerDeriv_apply, B.heisenbergEvol_apply]
    simp only [mul_neg, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel
  rwa [hval] at hprod

/-- Ehrenfest expectation theorem `(d/dt) ⟨X(t)⟩_ρ = ⟨innerDeriv H (X(t))⟩_ρ`. -/
theorem hasDerivAt_expectation_heisenbergEvol {H : B.Alg} (hH : IsSelfAdjoint H)
    (ρ X : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B.expectation ρ (B.heisenbergEvol H hH s X))
      (B.expectation ρ (innerDeriv H (B.heisenbergEvol H hH t X))) t := by
  let Lc : B.Alg →L[ℝ] ℂ :=
    (B.vacuumCLM.comp (ContinuousLinearMap.mul ℂ B.Alg ρ)).restrictScalars ℝ
  have hd := Lc.hasFDerivAt.comp_hasDerivAt t (B.hasDerivAt_heisenbergEvol hH X t)
  exact hd

end QuantumDynamics

section CollapseUncertaintyAndDisturbance

open scoped ComplexOrder

/-- Selective Lüders post-measurement state `(B.vacuum (ρ * P))⁻¹ • (P * ρ * P)`. -/
noncomputable def ludersUpdate (P ρ : B.Alg) : B.Alg :=
  (B.vacuum (ρ * P))⁻¹ • (P * ρ * P)

/-- Whenever `0 < B.bornProb ρ P` for `P, ρ ∈ B.dyadicCore`, `B.ludersUpdate P ρ` is a valid
normalized `IsDensityState`. -/
theorem isDensityState_ludersUpdate {ρ P : B.Alg} (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ)
    (hP_core : P ∈ B.dyadicCore) (hP : IsProjection P) (hpos : 0 < B.bornProb ρ P) :
    B.IsDensityState (B.ludersUpdate P ρ) := by
  have hp_eq : B.vacuum (ρ * P) = (B.bornProb ρ P : ℂ) :=
    B.vacuum_mul_proj_eq_bornProb hρ_core hρ hP
  have hp_ne : B.vacuum (ρ * P) ≠ 0 := by
    rw [hp_eq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold ludersUpdate
    exact SMulMemClass.smul_mem _ (mul_mem (mul_mem hP_core hρ_core) hP_core)
  · unfold ludersUpdate
    let r : ℝ := √(B.bornProb ρ P)⁻¹
    have hr : r * r = (B.bornProb ρ P)⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hpos.le)
    rw [hp_eq, ← Complex.ofReal_inv, ← hr, Complex.ofReal_mul]
    have hsmul : ((r : ℂ) * (r : ℂ)) • (P * ρ * P) =
        star ((r : ℂ) • P) * ρ * ((r : ℂ) • P) := by
      rw [star_smul, hP.2.star_eq, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    rw [hsmul]
    exact B.star_mul_nonneg_of_nonneg ((r : ℂ) • P) hρ
  · unfold ludersUpdate
    rw [map_smul, ← B.vacuum_mul_proj_eq_compressed hP_core hP ρ, smul_eq_mul,
      inv_mul_cancel₀ hp_ne]

/-- Measuring `P` immediately after obtaining `P` yields probability `1`. -/
theorem bornProb_ludersUpdate_self {ρ P : B.Alg} (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ)
    (hP_core : P ∈ B.dyadicCore) (hP : IsProjection P) (hpos : 0 < B.bornProb ρ P) :
    B.bornProb (B.ludersUpdate P ρ) P = 1 := by
  have hp_ne : B.vacuum (ρ * P) ≠ 0 := by
    rw [B.vacuum_mul_proj_eq_bornProb hρ_core hρ hP]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  unfold bornProb ludersUpdate
  rw [smul_mul_assoc, mul_assoc, hP.1, map_smul, ← B.vacuum_mul_proj_eq_compressed hP_core hP ρ,
    smul_eq_mul, inv_mul_cancel₀ hp_ne, Complex.one_re]

/-- Measuring the orthogonal complement `1 - P` immediately after obtaining `P` yields `0`. -/
theorem bornProb_ludersUpdate_complement {ρ P : B.Alg} (hP : IsProjection P) :
    B.bornProb (B.ludersUpdate P ρ) (1 - P) = 0 := by
  unfold bornProb ludersUpdate
  rw [smul_mul_assoc, mul_assoc, hP.mul_complement, mul_zero, smul_zero, map_zero, Complex.zero_re]

/-- Idempotence of selective Lüders state collapse. -/
theorem ludersUpdate_idem {ρ P : B.Alg} (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ)
    (hP_core : P ∈ B.dyadicCore) (hP : IsProjection P) (hpos : 0 < B.bornProb ρ P) :
    B.ludersUpdate P (B.ludersUpdate P ρ) = B.ludersUpdate P ρ := by
  have h1 : B.vacuum (B.ludersUpdate P ρ * P) = 1 := by
    have hd := B.isDensityState_ludersUpdate hρ_core hρ hP_core hP hpos
    rw [B.vacuum_mul_proj_eq_bornProb hd.1 hd.2.1 hP,
      B.bornProb_ludersUpdate_self hρ_core hρ hP_core hP hpos, Complex.ofReal_one]
  conv_lhs => rw [ludersUpdate]
  rw [h1, inv_one, one_smul]
  unfold ludersUpdate
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  calc
    P * (P * ρ * P) * P = (P * P) * ρ * (P * P) := by simp only [mul_assoc]
    _ = P * ρ * P := by rw [hP.1]

/-- Sequential Born / Bayes rule for compatible (commuting) core projections. -/
theorem bornProb_mul_of_commute {ρ P Q : B.Alg} (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ)
    (hP_core : P ∈ B.dyadicCore) (hP : IsProjection P) (hQ : IsProjection Q) (hcomm : Commute P Q)
    (hpos : 0 < B.bornProb ρ P) :
    B.bornProb ρ (P * Q) = B.bornProb ρ P * B.bornProb (B.ludersUpdate P ρ) Q := by
  have hPQ : IsProjection (P * Q) := hP.mul_of_commute hQ hcomm
  have hp_eq := B.vacuum_mul_proj_eq_bornProb hρ_core hρ hP
  have hp_ne : B.vacuum (ρ * P) ≠ 0 := by
    rw [hp_eq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have htr_prod : B.vacuum (ρ * (P * Q)) = B.vacuum (P * ρ * P * Q) := by
    calc
      B.vacuum (ρ * (P * Q)) = B.vacuum (ρ * ((P * P) * Q)) := by rw [hP.1]
      _ = B.vacuum (ρ * (P * (Q * P))) := by rw [mul_assoc P P Q, hcomm.eq]
      _ = B.vacuum ((ρ * P * Q) * P) := by simp only [mul_assoc]
      _ = B.vacuum (P * ρ * P * Q) := by
          rw [← B.vacuum_mul_comm_of_mem_dyadicCore hP_core (ρ * P * Q)]
          simp only [mul_assoc]
  have hC : (B.bornProb ρ (P * Q) : ℂ) =
      (B.bornProb ρ P : ℂ) * (B.bornProb (B.ludersUpdate P ρ) Q : ℂ) := by
    have hd := B.isDensityState_ludersUpdate hρ_core hρ hP_core hP hpos
    rw [← B.vacuum_mul_proj_eq_bornProb hρ_core hρ hPQ, ← hp_eq,
      ← B.vacuum_mul_proj_eq_bornProb hd.1 hd.2.1 hQ, ludersUpdate, smul_mul_assoc, map_smul,
      smul_eq_mul, mul_inv_cancel_left₀ hp_ne, htr_prod]
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hC)

/-- Weighted Lüders identity `(bornProb ρ P : ℂ) • ludersUpdate P ρ = P * ρ * P` whenever
`0 < B.bornProb ρ P`. -/
theorem bornProb_smul_ludersUpdate {ρ P : B.Alg} (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ)
    (hP : IsProjection P) (hpos : 0 < B.bornProb ρ P) :
    (B.bornProb ρ P : ℂ) • B.ludersUpdate P ρ = P * ρ * P := by
  have hp_eq := B.vacuum_mul_proj_eq_bornProb hρ_core hρ hP
  have hp_ne : B.vacuum (ρ * P) ≠ 0 := by
    rw [hp_eq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  unfold ludersUpdate
  rw [← hp_eq, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]

/-- Binary non-selective measurement channel `P * x * P + (1 - P) * x * (1 - P)`. -/
def binaryPinch (P x : B.Alg) : B.Alg :=
  P * x * P + (1 - P) * x * (1 - P)

/-- Equivalence between the Born-weighted two-outcome Lüders ensemble and `B.binaryPinch P ρ`. -/
theorem sum_ludersUpdate_eq_binaryPinch {ρ P : B.Alg} (hρ_core : ρ ∈ B.dyadicCore) (hρ : 0 ≤ ρ)
    (hP : IsProjection P) (hpos : 0 < B.bornProb ρ P) (hposc : 0 < B.bornProb ρ (1 - P)) :
    (B.bornProb ρ P : ℂ) • B.ludersUpdate P ρ +
      (B.bornProb ρ (1 - P) : ℂ) • B.ludersUpdate (1 - P) ρ =
    B.binaryPinch P ρ := by
  rw [B.bornProb_smul_ludersUpdate hρ_core hρ hP hpos,
    B.bornProb_smul_ludersUpdate hρ_core hρ hP.complement hposc]
  rfl

/-- Non-selective dyadic pinching `B.dyadicPinch k` preserves `B.IsDensityState`. -/
theorem isDensityState_dyadicPinch {ρ : B.Alg} (hρ : B.IsDensityState ρ) (k : ℕ) :
    B.IsDensityState (B.dyadicPinch k ρ) := by
  refine ⟨B.dyadicPinch_mem_dyadicCore hρ.1, ?_, ?_⟩
  · have h := (B.dyadicPinchPosMap k).monotone' hρ.2.1
    simpa [dyadicPinchPosMap_apply] using h
  · rw [B.vacuum_dyadicPinch, hρ.2.2]

/-- Robertson–Heisenberg uncertainty relation in any positive core density state `ρ` for arbitrary
self-adjoint observables `x, y : B.Alg`. -/
theorem density_robertson_heisenberg_uncertainty {ρ x y : B.Alg} (hρ_core : ρ ∈ B.dyadicCore)
    (hρ : 0 ≤ ρ) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    ‖B.expectation ρ (x * y - y * x)‖ ^ 2 ≤
      4 * stateVariance (B.densityPosMap ρ hρ_core hρ) x *
        stateVariance (B.densityPosMap ρ hρ_core hρ) y :=
  robertson_heisenberg_uncertainty (B.densityPosMap ρ hρ_core hρ) hx hy

/-- A binary projective measurement `B.binaryPinch P` leaves `x` undisturbed if and only if `P` and
`x` commute. -/
theorem binaryPinch_eq_self_iff_commute {P x : B.Alg} (hP : IsProjection P) :
    B.binaryPinch P x = x ↔ Commute P x := by
  constructor
  · intro heq
    have hL : P * B.binaryPinch P x = P * x * P := by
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
    have hR : B.binaryPinch P x * P = P * x * P := by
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

/-- Projective measurement of the left splitting sector strictly disturbs `B.pauliX` with unit
Hilbert–Schmidt disturbance on every `BoundedSystem`. -/
theorem measurement_disturbance_pauliX :
    B.binaryPinch (B.splitLeft * star B.splitLeft) B.pauliX = 0 ∧
    B.binaryPinch (B.splitLeft * star B.splitLeft) B.pauliX ≠ B.pauliX ∧
    B.hsDistSq B.pauliX (B.binaryPinch (B.splitLeft * star B.splitLeft) B.pauliX) = 1 := by
  have hs := B.isRecursiveSplitting_split
  have hcompl : (1 : B.Alg) - B.splitLeft * star B.splitLeft = B.splitRight * star B.splitRight :=
    sub_eq_of_eq_add' hs.range_add.symm
  have hpinch : B.binaryPinch (B.splitLeft * star B.splitLeft) B.pauliX = 0 := by
    rw [binaryPinch, hcompl]
    have heq : B.splitLeft * star B.splitLeft * B.pauliX * (B.splitLeft * star B.splitLeft) +
        B.splitRight * star B.splitRight * B.pauliX * (B.splitRight * star B.splitRight) =
        B.dyadicPinch 1 (B.symGenOf (B.dyadicChain 1)) := by
      rw [dyadicPinch, show 2 ^ 1 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_one]
      simp [dyadicProj, dyadicIsom, B.dyadicChain_one, pauliX]
    rw [heq, B.dyadicPinch_symGenOf_dyadicChain]
  have hdist : B.hsDistSq B.pauliX 0 = 1 := by
    rw [hsDistSq, sub_zero, B.isSelfAdjoint_pauliX.star_eq, B.pauliX_mul_self, B.vacuum_one,
      Complex.one_re]
  refine ⟨hpinch, ?_, ?_⟩
  · intro heq
    rw [hpinch] at heq
    have h1 : B.pauliX * B.pauliX = 0 := by rw [← heq, zero_mul]
    rw [B.pauliX_mul_self] at h1
    exact one_ne_zero h1
  · rw [hpinch, hdist]

end CollapseUncertaintyAndDisturbance

end BoundedSystem
