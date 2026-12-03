module

public import BoundedSystem.QuantumUncertainty
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
This module derives C⋆-algebraic quantum mechanics relative to a normalized state `ω : A →ₚ[ℂ] ℂ`
and proves measurement disturbance on `BoundedSystem`:

- Positive-cone kinematics (`isSelfAdjoint_of_nonneg`, `star_mul_nonneg_of_nonneg`,
  `proj_mul_nonneg_of_nonneg`) and GNS orbit map `gnsOrbitMap ω` with dense range.
- Density states `IsDensityState ω ρ` (`ρ ∈ stateCentralizer ω ∧ 0 ≤ ρ ∧ ω ρ = 1`), orthogonal
  `k`-ary decompositions of `1`, normalized positive expectation functionals `densityPosMap ω`,
  and the Born rule `bornProb ω ρ P = (ω (ρ * P)).re ∈ [0, 1]` with additivity and completeness.
- Schrödinger evolution `schrodingerEvol H t ρ = U_H(-t) * ρ * U_H(t)` preserving
  `IsDensityState ω` and `purity ω` for `H ∈ stateCentralizer ω`, Schrödinger–Heisenberg duality,
  and differential Schrödinger, Liouville–von Neumann, Heisenberg, and Ehrenfest equations
  (`HasDerivAt` via `innerDeriv H`).
- Selective Lüders update `ludersUpdate ω P ρ`, repeatability, Bayes sequential composition on
  commuting centralizer projectors, binary and `k`-ary pinching channels, Robertson–Heisenberg
  uncertainty in density states, and measurement disturbance on `(s₁ * star s₁, B.pauliX s₁ s₂)`.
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

/-- Each scaled `k`-ary slice `(k ^ m) • kAryProj k t m i` (`i < k ^ m`) is a density state of
purity `k ^ m` relative to a normalized `k`-fold invariant state `ω`. -/
theorem isDensityState_kArySlice {ω : A →ₚ[ℂ] ℂ} {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    {m i : ℕ} (hi : i < k ^ m) :
    IsDensityState ω (((k : ℂ) ^ m) • kAryProj k t m i) := by
  have hnt : Nontrivial A := ⟨⟨1, 0, fun h10 ↦ by
    have h0 : ω 1 = 0 := by rw [h10, map_zero]
    rw [h1] at h0
    exact one_ne_zero h0⟩⟩
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ht.one_le; omega)
  have hkm : (k : ℂ) ^ m ≠ 0 := pow_ne_zero m hk_ne
  refine ⟨SMulMemClass.smul_mem _
    (kAryCore_le_stateCentralizer ht hω (kAryProj_mem_kAryCore k t m i hi)), ?_, ?_⟩
  · let r : ℝ := √((k : ℝ) ^ m)
    have hr : ((r * r : ℝ) : ℂ) = (k : ℂ) ^ m := by
      rw [Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    have heq : ((k : ℂ) ^ m) • kAryProj k t m i =
        star ((r : ℂ) • kAryProj k t m i) * ((r : ℂ) • kAryProj k t m i) := by
      rw [star_smul, (isProjection_kAryProj ht m i hi).2.star_eq, Complex.star_def,
        Complex.conj_ofReal, smul_mul_smul_comm, (isProjection_kAryProj ht m i hi).1,
        ← Complex.ofReal_mul, hr]
    rw [heq]
    exact star_mul_self_nonneg _
  · rw [map_smul, kFold_kAryProj ht h1 hω m i hi, smul_eq_mul, mul_inv_cancel₀ hkm]

/-- The reference density `1` resolves into `k ^ m` pairwise orthogonal density states of purity
`k ^ m`. -/
theorem exists_kAry_density_decomposition {ω : A →ₚ[ℂ] ℂ} {k : ℕ} {t : ℕ → A}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x) (m : ℕ) :
    ∃ ρ : ℕ → A,
      (∀ i < k ^ m, IsDensityState ω (ρ i)) ∧
      (∀ i < k ^ m, ∀ j < k ^ m, i ≠ j → ρ i * ρ j = 0) ∧
      (∀ i < k ^ m, purity ω (ρ i) = (k : ℝ) ^ m) ∧
      (((k : ℂ) ^ m)⁻¹ • ∑ i ∈ Finset.range (k ^ m), ρ i) = 1 := by
  let ρ : ℕ → A := fun i ↦ ((k : ℂ) ^ m) • kAryProj k t m i
  have hnt : Nontrivial A := ⟨⟨1, 0, fun h10 ↦ by
    have h0 : ω 1 = 0 := by rw [h10, map_zero]
    rw [h1] at h0
    exact one_ne_zero h0⟩⟩
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ht.one_le; omega)
  have hkm : (k : ℂ) ^ m ≠ 0 := pow_ne_zero m hk_ne
  refine ⟨ρ, fun i hi ↦ isDensityState_kArySlice ht h1 hω hi, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    dsimp only [ρ]
    rw [smul_mul_smul_comm, kAryProj_mul_of_ne ht hi hj hij, smul_zero]
  · intro i hi
    unfold purity
    dsimp only [ρ]
    rw [star_smul, (isProjection_kAryProj ht m i hi).2.star_eq, smul_mul_smul_comm,
      (isProjection_kAryProj ht m i hi).1, map_smul, kFold_kAryProj ht h1 hω m i hi, smul_eq_mul,
      mul_assoc, mul_inv_cancel₀ hkm, mul_one]
    have hconj : star ((k : ℂ) ^ m) = (((k : ℝ) ^ m : ℝ) : ℂ) := by
      rw [star_pow, Complex.star_def, Complex.conj_natCast]
      push_cast
      rfl
    rw [hconj, Complex.ofReal_re]
  · dsimp only [ρ]
    rw [← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hkm, one_smul, kAryProj_sum ht]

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
  monotone' := monotone_of_nonneg_star_mul_self
    { toFun := expectation ω ρ
      map_add' := fun x y ↦ by simp only [expectation, mul_add, map_add]
      map_smul' := fun c x ↦ by simp only [expectation, mul_smul_comm, map_smul, RingHom.id_apply] }
    (posMap_nonneg_mul_star_mul_self_of_mem_stateCentralizer hρ_cent hρ)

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

/-- Born-probability normalization across a `k`-ary resolution of `1`. -/
theorem sum_bornProb_kAryProj {ω : A →ₚ[ℂ] ℂ} {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    {ρ : A} (hρ : IsDensityState ω ρ) (m : ℕ) :
    ∑ i ∈ Finset.range (k ^ m), bornProb ω ρ (kAryProj k t m i) = 1 := by
  unfold bornProb
  have hsum : ∑ i ∈ Finset.range (k ^ m), (ω (ρ * kAryProj k t m i)).re =
      (ω (ρ * ∑ i ∈ Finset.range (k ^ m), kAryProj k t m i)).re := by
    rw [Finset.mul_sum, map_sum, Complex.re_sum]
  rw [hsum, kAryProj_sum ht, mul_one, hρ.2.2, Complex.one_re]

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

/-- Non-selective `k`-ary pinching `kAryPinch k t m` preserves `IsDensityState ω` whenever every
level-`m` slice lies in `stateCentralizer ω`. -/
theorem isDensityState_kAryPinch {ω : A →ₚ[ℂ] ℂ} {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m : ℕ) (hcent : ∀ i < k ^ m, kAryProj k t m i ∈ stateCentralizer ω)
    {ρ : A} (hρ : IsDensityState ω ρ) :
    IsDensityState ω (kAryPinch k t m ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold kAryPinch
    exact sum_mem fun i hi ↦
      mul_mem (mul_mem (hcent i (Finset.mem_range.mp hi)) hρ.1) (hcent i (Finset.mem_range.mp hi))
  · have h := (kAryPinchPosMap ht m).monotone' hρ.2.1
    simpa [kAryPinchPosMap_apply] using h
  · rw [posMap_kAryPinch ht m hcent, hρ.2.2]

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

/-- Projective measurement of the left sector of any recursive splitting strictly disturbs
`B.pauliX s₁ s₂` with unit Hilbert–Schmidt disturbance in `splittingVacuum hs`. -/
theorem measurement_disturbance_pauliX {s₁ s₂ : B.Alg} (hs : B.IsRecursiveSplitting s₁ s₂) :
    binaryPinch (s₁ * star s₁) (B.pauliX s₁ s₂) = 0 ∧
    binaryPinch (s₁ * star s₁) (B.pauliX s₁ s₂) ≠ B.pauliX s₁ s₂ ∧
    hsDistSq (splittingVacuum hs) (B.pauliX s₁ s₂)
      (binaryPinch (s₁ * star s₁) (B.pauliX s₁ s₂)) = 1 := by
  have hcompl : (1 : B.Alg) - s₁ * star s₁ = s₂ * star s₂ :=
    sub_eq_of_eq_add' hs.range_add.symm
  have hpinch : binaryPinch (s₁ * star s₁) (B.pauliX s₁ s₂) = 0 := by
    rw [binaryPinch, hcompl]
    have heq : s₁ * star s₁ * B.pauliX s₁ s₂ * (s₁ * star s₁) +
        s₂ * star s₂ * B.pauliX s₁ s₂ * (s₂ * star s₂) =
        kAryPinch 2 (pairTuple s₁ s₂) 1 (kAryChain 2 (pairTuple s₁ s₂) 1 +
          star (kAryChain 2 (pairTuple s₁ s₂) 1)) := by
      rw [kAryPinch, show 2 ^ 1 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_one]
      simp [kAryProj, kAryIsom, pairTuple, kAryChain_pairTuple_one, pauliX, symGenOf]
    rw [heq, kAryPinch_add, kAryPinch_star hs.isCuntzTuple, kAryPinch_kAryChain hs.isCuntzTuple,
      star_zero, add_zero]
  have hdist : hsDistSq (splittingVacuum hs) (B.pauliX s₁ s₂) 0 = 1 := by
    rw [hsDistSq, sub_zero, (isSelfAdjoint_pauliX s₁ s₂).star_eq, pauliX_mul_self hs,
      splittingVacuum_one hs, Complex.one_re]
  refine ⟨hpinch, ?_, ?_⟩
  · intro heq
    rw [hpinch] at heq
    have h1 : B.pauliX s₁ s₂ * B.pauliX s₁ s₂ = 0 := by rw [← heq, zero_mul]
    rw [pauliX_mul_self hs] at h1
    exact one_ne_zero h1
  · rw [hpinch, hdist]

/-- Every `BoundedSystem` exhibits strict projective measurement disturbance (`binaryPinch P X = 0`
and `binaryPinch P X ≠ X`) on a self-adjoint involution `X`. -/
theorem exists_measurement_disturbance :
    ∃ P X : B.Alg, IsProjection P ∧ IsSelfAdjoint X ∧
      binaryPinch P X = 0 ∧ binaryPinch P X ≠ X := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  rcases B.measurement_disturbance_pauliX hs with ⟨h0, hne, _⟩
  exact ⟨s₁ * star s₁, B.pauliX s₁ s₂, hs.isProjection_left, isSelfAdjoint_pauliX s₁ s₂, h0, hne⟩

end BoundedSystem
