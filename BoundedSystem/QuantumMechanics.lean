module

public import BoundedSystem.TracialUniqueness
public import BoundedSystem.QuantumUncertainty
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
This module combines the previous theorems into a derivation of quantum mechanics inside any
`BoundedSystem` `B`:

- The canonical GNS orbit map `B.gnsOrbitMap : B.Alg →ₗ[ℂ] B.tracial.GNS` is a linear isomorphism
  (`B.gnsLinearEquiv`), so every GNS Hilbert-space vector arises from a unique internal amplitude
  `ψ : B.Alg`; `B.Alg ≃⋆ₐ[ℂ] FinOp n` with `n ≥ 2` and absence of dispersion-free multiplicative
  characters (`IsEmpty (B.Alg →⋆ₐ[ℂ] ℂ)`) are each equivalent to non-commutativity of `B.Alg`.
- Internal density states `B.IsDensityState ρ`
  (`0 ≤ ρ ∧ B.tracial ρ = 1`) induce normalized positive expectation functionals
  `B.densityPosMap ρ hρ : B.Alg →ₚ[ℂ] ℂ`, pure amplitude states `ψ * star ψ`, minimal-projection
  pure decompositions of `1`, and the Born rule `B.bornProb ρ P = (B.tracial (ρ * P)).re ∈ [0, 1]`
  with orthogonal additivity, layer completeness, and GNS norm-squared recovery.
- Reversible state evolution `B.schrodingerEvol H t ρ = U_H(-t) * ρ * U_H(t)` preserves
  `B.IsDensityState` and `B.purity`, satisfies duality with `B.heisenbergEvol`, and obeys the
  differential Schrödinger, Liouville–von Neumann, Heisenberg, and Ehrenfest equations (`HasDerivAt`
  via `innerDeriv H`).
- Selective Lüders projection update `B.ludersUpdate P ρ` preserves `B.IsDensityState`, satisfies
  repeatability (`bornProb = 1`) and Bayes sequential composition on commuting projectors, sums to
  binary and causal-layer Kraus pinching (`B.pastPinch`), obeys the Robertson–Heisenberg uncertainty
  relation in every internal density state, and exhibits strict measurement disturbance across
  causally branching projections (`CausalGrowth`).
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

/-- Faithfulness of `B.tracial` on the positive cone (`0 ≤ x` and `B.tracial x = 0` → `x = 0`). -/
theorem eq_zero_of_nonneg_of_tracial_eq_zero {x : B.Alg} (hx : 0 ≤ x)
    (htr : B.tracial x = 0) : x = 0 := by
  rw [StarOrderedRing.nonneg_iff] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    dsimp only at htr ⊢
    rw [B.tracial_faithful s htr, mul_zero]
  | zero => rfl
  | add u v hu hv ihu ihv =>
    have hu_nn : 0 ≤ u := StarOrderedRing.nonneg_iff.mpr hu
    have hv_nn : 0 ≤ v := StarOrderedRing.nonneg_iff.mpr hv
    have htu : (0 : ℂ) ≤ B.tracial u := by simpa using B.tracial.monotone' hu_nn
    have htv : (0 : ℂ) ≤ B.tracial v := by simpa using B.tracial.monotone' hv_nn
    rw [map_add] at htr
    have hre_u : 0 ≤ (B.tracial u).re := (Complex.le_def.mp htu).1
    have him_u : (B.tracial u).im = 0 := (Complex.le_def.mp htu).2.symm
    have hre_v : 0 ≤ (B.tracial v).re := (Complex.le_def.mp htv).1
    have him_v : (B.tracial v).im = 0 := (Complex.le_def.mp htv).2.symm
    have hre_sum : (B.tracial u).re + (B.tracial v).re = 0 := by
      have h := congrArg Complex.re htr
      simpa using h
    have hu_re0 : (B.tracial u).re = 0 := by linarith
    have hv_re0 : (B.tracial v).re = 0 := by linarith
    have hu0 : B.tracial u = 0 := Complex.ext hu_re0 him_u
    have hv0 : B.tracial v = 0 := Complex.ext hv_re0 him_v
    rw [ihu hu0, ihv hv0, add_zero]

/-- Canonical linear orbit map `a ↦ π_τ(a) Ω_τ` into the GNS Hilbert space `B.tracial.GNS`. -/
noncomputable def gnsOrbitMap : B.Alg →ₗ[ℂ] B.tracial.GNS where
  toFun a := B.tracial.gnsStarAlgHom a (gnsCyclicVector B.tracial)
  map_add' a b := by rw [map_add, add_apply]
  map_smul' c a := by rw [map_smul, smul_apply, RingHom.id_apply]

@[simp]
theorem gnsOrbitMap_apply (a : B.Alg) :
    B.gnsOrbitMap a = B.tracial.gnsStarAlgHom a (gnsCyclicVector B.tracial) :=
  rfl

/-- `B.gnsOrbitMap` is injective by faithfulness of `B.tracial`. -/
theorem gnsOrbitMap_injective : Function.Injective B.gnsOrbitMap := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hsq : ‖B.gnsOrbitMap a‖ ^ 2 = (B.tracial (star a * a)).re :=
    gns_norm_sq B.tracial a
  rw [ha, norm_zero, zero_pow (by norm_num)] at hsq
  have hpos : (0 : ℂ) ≤ B.tracial (star a * a) := by
    simpa using B.tracial.monotone' (star_mul_self_nonneg a)
  have him : (B.tracial (star a * a)).im = 0 := (Complex.le_def.mp hpos).2.symm
  exact B.tracial_faithful a (Complex.ext hsq.symm him)

/-- `B.gnsOrbitMap` is surjective because its range is both finite-dimensional (hence closed) and
dense in `B.tracial.GNS`. -/
theorem gnsOrbitMap_surjective : Function.Surjective B.gnsOrbitMap := by
  let R : Submodule ℂ B.tracial.GNS := LinearMap.range B.gnsOrbitMap
  have hfin : FiniteDimensional ℂ R := Module.Finite.range B.gnsOrbitMap
  have hclosed : IsClosed (R : Set B.tracial.GNS) := Submodule.isClosed_of_finiteDimensional R
  have hdense : Dense (R : Set B.tracial.GNS) := by
    change Dense (Set.range B.gnsOrbitMap)
    exact gns_cyclicVector_denseRange B.tracial
  intro ψ
  have hmem : ψ ∈ (R : Set B.tracial.GNS) := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
    trivial
  exact hmem

/-- Canonical linear isomorphism `B.Alg ≃ₗ[ℂ] B.tracial.GNS` identifying internal amplitudes with
state vectors in the GNS Hilbert space. -/
noncomputable def gnsLinearEquiv : B.Alg ≃ₗ[ℂ] B.tracial.GNS :=
  LinearEquiv.ofBijective B.gnsOrbitMap ⟨B.gnsOrbitMap_injective, B.gnsOrbitMap_surjective⟩

/-- `B.tracial.GNS` is finite-dimensional over `ℂ` with perfect-square Hilbert dimension `n ^ 2`. -/
theorem exists_finrank_gns_eq_sq :
    ∃ n : ℕ, 0 < n ∧ Module.finrank ℂ B.tracial.GNS = n ^ 2 := by
  rcases B.exists_finrank_eq_sq with ⟨n, hn, hdim⟩
  refine ⟨n, hn, ?_⟩
  rw [← B.gnsLinearEquiv.finrank_eq, hdim]

/-- The irreducible Hilbert-space dimension `n` in `B.Alg ≃⋆ₐ[ℂ] FinOp n` is at least `2` if and
only if `B.Alg` is non-commutative. -/
theorem exists_two_le_starAlgEquiv_finOp_iff :
    (∃ n : ℕ, 2 ≤ n ∧ Nonempty (B.Alg ≃⋆ₐ[ℂ] FinOp n)) ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · rintro ⟨n, hn2, ⟨e⟩⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [i0, i1] at hv
    refine ⟨e.symm (matUnit n i0 i1), e.symm (matUnit n i1 i0), fun hcomm ↦ ?_⟩
    have h := congrArg e hcomm.eq
    simp only [map_mul, e.apply_symm_apply, matUnit_mul, ↓reduceIte] at h
    have h0 := congrArg (fun f : FinOp n ↦ f (stdBasis n i0)) h
    simp only [matUnit_basis, ↓reduceIte, ite_eq_right h01.symm] at h0
    exact stdBasis_ne_zero n i0 h0
  · intro hnc
    rcases B.exists_starAlgEquiv_finOp with ⟨n, hn, ⟨e⟩⟩
    refine ⟨n, ?_, ⟨e⟩⟩
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hcomm_fin : ∀ S T : FinOp 1, S * T = T * S := by
      intro S T
      rw [finOp_eq_sum_matUnit S, finOp_eq_sum_matUnit T]
      simp only [Fin.sum_univ_one, smul_mul_smul_comm, mul_comm]
    rcases hnc with ⟨x, y, hxy⟩
    apply hxy
    apply e.injective
    change e (x * y) = e (y * x)
    rw [map_mul, map_mul]
    exact hcomm_fin (e x) (e y)

/-- `B.Alg` admits no multiplicative dispersion-free character `χ : B.Alg →⋆ₐ[ℂ] ℂ` if and only if
`B.Alg` is non-commutative. -/
theorem isEmpty_starAlgHom_complex_iff :
    IsEmpty (B.Alg →⋆ₐ[ℂ] ℂ) ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · intro hempty
    by_contra hall
    push Not at hall
    let χ : B.Alg →⋆ₐ[ℂ] ℂ :=
      { toFun := fun x ↦ B.tracial x
        map_one' := B.tracial_one
        map_mul' := fun x y ↦ by
          rcases B.exists_smul_one_iff_commute.mpr hall x with ⟨cx, rfl⟩
          rcases B.exists_smul_one_iff_commute.mpr hall y with ⟨cy, rfl⟩
          rw [smul_mul_smul_comm, mul_one, map_smul, map_smul, map_smul, B.tracial_one,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_one]
        map_zero' := map_zero B.tracial
        map_add' := fun x y ↦ map_add B.tracial x y
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, B.tracial_one, smul_eq_mul, mul_one]
          rfl
        map_star' := fun x ↦ posMap_star B.tracial x }
    exact hempty.false χ
  · intro hnc
    refine ⟨fun χ ↦ ?_⟩
    rcases B.exists_two_le_starAlgEquiv_finOp_iff.mpr hnc with ⟨n, hn2, ⟨e⟩⟩
    let ψ : FinOp n →⋆ₐ[ℂ] ℂ := χ.comp e.symm.toStarAlgHom
    have hoff : ∀ i j : Fin n, i ≠ j → ψ (matUnit n i j) = 0 := by
      intro i j hij
      have hsq : matUnit n i j * matUnit n i j = 0 := by
        rw [matUnit_mul, ite_eq_right hij.symm]
      have hmul : ψ (matUnit n i j) * ψ (matUnit n i j) = 0 := by
        rw [← map_mul, hsq, map_zero]
      exact mul_self_eq_zero.mp hmul
    have hdiag : ∀ i : Fin n, ψ (matUnit n i i) = 0 := by
      intro i
      let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hij : i ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only [j] at hv
        split_ifs at hv with h0 <;> simp only at hv <;> omega
      have hfac : matUnit n i i = matUnit n i j * matUnit n j i := by
        rw [matUnit_mul, ite_eq_left rfl]
      rw [hfac, map_mul, hoff i j hij, zero_mul]
    have hone : (1 : FinOp n) = ∑ i : Fin n, matUnit n i i := by
      apply finOp_ext_basis
      intro k
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · rw [matUnit_basis, ite_eq_left rfl]; rfl
      · intro i _ hik; rw [matUnit_basis, ite_eq_right hik]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    have h10 : (1 : ℂ) = 0 := by
      calc
        (1 : ℂ) = ψ 1 := (map_one ψ).symm
        _ = ψ (∑ i : Fin n, matUnit n i i) := by rw [← hone]
        _ = ∑ i : Fin n, ψ (matUnit n i i) := map_sum ψ _ _
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ hdiag i
    exact one_ne_zero h10

/-- An internal quantum state on `B` is a positive observable `ρ : B.Alg` normalized in the unique
canonical trace (`0 ≤ ρ ∧ B.tracial ρ = 1`). -/
def IsDensityState (ρ : B.Alg) : Prop :=
  0 ≤ ρ ∧ B.tracial ρ = 1

theorem IsDensityState.nonneg {ρ : B.Alg} (hρ : B.IsDensityState ρ) : 0 ≤ ρ :=
  hρ.1

theorem IsDensityState.tracial_eq_one {ρ : B.Alg} (hρ : B.IsDensityState ρ) : B.tracial ρ = 1 :=
  hρ.2

theorem IsDensityState.isSelfAdjoint {ρ : B.Alg} (hρ : B.IsDensityState ρ) : IsSelfAdjoint ρ :=
  B.isSelfAdjoint_of_nonneg hρ.1

theorem IsDensityState.ne_zero {ρ : B.Alg} (hρ : B.IsDensityState ρ) : ρ ≠ 0 := by
  intro h0
  have h1 := hρ.2
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The maximally mixed tracial state `1 : B.Alg` is an internal density state. -/
theorem isDensityState_one : B.IsDensityState 1 :=
  ⟨zero_le_one, B.tracial_one⟩

/-- The causal propagator density `B.propagatorDensity` is an internal density state. -/
theorem isDensityState_propagatorDensity : B.IsDensityState B.propagatorDensity := by
  refine ⟨?_, B.tracial_propagatorDensity⟩
  unfold propagatorDensity
  have hG : 0 ≤ B.propagatorGram := by
    unfold propagatorGram
    have hs := star_mul_self_nonneg (star (B.fwdPropagator 1))
    rwa [star_star] at hs
  have hc_pos := B.tracial_propagatorGram_nonneg
  have hc_im : (B.tracial B.propagatorGram).im = 0 := (Complex.le_def.mp hc_pos).2.symm
  have hc_re : 0 ≤ (B.tracial B.propagatorGram).re := (Complex.le_def.mp hc_pos).1
  have h1 : B.tracial B.propagatorGram = ((B.tracial B.propagatorGram).re : ℂ) :=
    Complex.ext rfl hc_im
  rw [h1, ← Complex.ofReal_inv]
  let r : ℝ := √(B.tracial B.propagatorGram).re⁻¹
  have hr_sq : r * r = (B.tracial B.propagatorGram).re⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr hc_re)
  rw [← hr_sq, Complex.ofReal_mul]
  have hsmul : ((r : ℂ) * (r : ℂ)) • B.propagatorGram =
      star ((r : ℂ) • (1 : B.Alg)) * B.propagatorGram * ((r : ℂ) • (1 : B.Alg)) := by
    rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, smul_smul]
  rw [hsmul]
  exact B.star_mul_nonneg_of_nonneg ((r : ℂ) • (1 : B.Alg)) hG

/-- Pure-state density `ψ * star ψ` associated with any unit GNS amplitude `ψ : B.Alg`. -/
def pureDensity (ψ : B.Alg) : B.Alg :=
  ψ * star ψ

theorem isDensityState_pureDensity {ψ : B.Alg} (hψ : B.tracial (star ψ * ψ) = 1) :
    B.IsDensityState (B.pureDensity ψ) := by
  refine ⟨?_, ?_⟩
  · unfold pureDensity
    have hs := star_mul_self_nonneg (star ψ)
    rwa [star_star] at hs
  · unfold pureDensity
    rw [B.tracial_mul_comm, hψ]

/-- Every `BoundedSystem` admits an orthogonal resolution of the maximally mixed state `1` into `n`
minimal-projection pure density states `ρ_i` (`i : Fin n`), each with `B.purity (ρ_i) = n`. -/
theorem exists_pure_density_decomposition :
    ∃ (n : ℕ) (_ : 0 < n) (ρ : Fin n → B.Alg),
      (∀ i, B.IsDensityState (ρ i)) ∧
      (∀ i j, i ≠ j → ρ i * ρ j = 0) ∧
      (∀ i, B.purity (ρ i) = (n : ℝ)) ∧
      ((n : ℂ)⁻¹ • ∑ i : Fin n, ρ i) = 1 := by
  rcases B.exists_matrixUnits with ⟨n, hn, E, hstar, hmul, hsum, _, _⟩
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have htrE : ∀ i : Fin n, B.tracial (E i i) = (n : ℂ)⁻¹ := by
    intro i
    have hdiag : ∀ k : Fin n, B.tracial (E k k) = B.tracial (E i i) := by
      intro k
      have h1 : E k i * E i k = E k k := by rw [hmul, ite_eq_left rfl]
      have h2 : E i k * E k i = E i i := by rw [hmul, ite_eq_left rfl]
      rw [← h1, B.tracial_mul_comm, h2]
    have htot : (n : ℂ) * B.tracial (E i i) = 1 := by
      have h := congrArg B.tracial hsum
      rw [B.tracial_one, map_sum, Finset.sum_congr rfl fun k _ ↦ hdiag k, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      exact h
    calc
      B.tracial (E i i) = (n : ℂ)⁻¹ * ((n : ℂ) * B.tracial (E i i)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hnC, one_mul]
      _ = (n : ℂ)⁻¹ := by rw [htot, mul_one]
  let ρ : Fin n → B.Alg := fun i ↦ (n : ℂ) • E i i
  refine ⟨n, hn, ρ, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · let r : ℝ := √(n : ℝ)
      have hr : ((r * r : ℝ) : ℂ) = (n : ℂ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
      have heq : ρ i = star ((r : ℂ) • E i i) * ((r : ℂ) • E i i) := by
        dsimp only [ρ]
        rw [star_smul, hstar, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
          hmul, ite_eq_left rfl, ← Complex.ofReal_mul, hr]
      rw [heq]
      exact star_mul_self_nonneg _
    · dsimp only [ρ]
      rw [map_smul, htrE i, smul_eq_mul, mul_inv_cancel₀ hnC]
  · intro i j hij
    dsimp only [ρ]
    rw [smul_mul_smul_comm, hmul, ite_eq_right hij, smul_zero]
  · intro i
    unfold purity
    dsimp only [ρ]
    rw [star_smul, hstar, smul_mul_smul_comm, hmul, ite_eq_left rfl, map_smul, htrE i,
      smul_eq_mul, mul_assoc, mul_inv_cancel₀ hnC, mul_one]
    have hconj : star (n : ℂ) = ((n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.star_def, Complex.conj_ofReal]
    rw [hconj, Complex.ofReal_re]
  · dsimp only [ρ]
    rw [← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hnC, one_smul, hsum]

/-- Quantum expectation value `⟨x⟩_ρ = B.tracial (ρ * x)` of an observable `x` in `ρ`. -/
noncomputable def expectation (ρ x : B.Alg) : ℂ :=
  B.tracial (ρ * x)

@[simp]
theorem expectation_one {ρ : B.Alg} (hρ : B.IsDensityState ρ) : B.expectation ρ 1 = 1 := by
  rw [expectation, mul_one, hρ.2]

theorem expectation_star_mul_self_nonneg {ρ : B.Alg} (hρ : 0 ≤ ρ) (s : B.Alg) :
    (0 : ℂ) ≤ B.expectation ρ (star s * s) := by
  unfold expectation
  have hcyc : B.tracial (ρ * (star s * s)) = B.tracial (star (star s) * ρ * star s) := by
    rw [star_star, ← mul_assoc ρ (star s) s, B.tracial_mul_comm (ρ * star s) s]
    simp only [mul_assoc]
  rw [hcyc]
  simpa using B.tracial.monotone' (B.star_mul_nonneg_of_nonneg (star s) hρ)

/-- Bundled positive linear functional `x ↦ B.expectation ρ x` induced by any `0 ≤ ρ`. -/
noncomputable def densityPosMap (ρ : B.Alg) (hρ : 0 ≤ ρ) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := B.expectation ρ
      map_add' := fun x y ↦ by simp only [expectation, mul_add, map_add]
      map_smul' := fun c x ↦ by simp only [expectation, mul_smul_comm, map_smul, RingHom.id_apply] }
  monotone' := monotone_of_nonneg_star_mul_self
    { toFun := B.expectation ρ
      map_add' := fun x y ↦ by simp only [expectation, mul_add, map_add]
      map_smul' := fun c x ↦ by simp only [expectation, mul_smul_comm, map_smul, RingHom.id_apply] }
    (B.expectation_star_mul_self_nonneg hρ)

@[simp]
theorem densityPosMap_apply (ρ : B.Alg) (hρ : 0 ≤ ρ) (x : B.Alg) :
    B.densityPosMap ρ hρ x = B.expectation ρ x :=
  rfl

/-- Expectations of self-adjoint observables in any positive density `0 ≤ ρ` are real (`im = 0`). -/
theorem expectation_im_eq_zero_of_isSelfAdjoint {ρ x : B.Alg} (hρ : 0 ≤ ρ) (hx : IsSelfAdjoint x) :
    (B.expectation ρ x).im = 0 := by
  have hst := posMap_star (B.densityPosMap ρ hρ) x
  rw [densityPosMap_apply, hx.star_eq, densityPosMap_apply, Complex.star_def] at hst
  have him := congrArg Complex.im hst
  simp only [Complex.conj_im] at him
  linarith

/-- Born-rule probability `p_ρ(P) = Re(B.tracial (ρ * P))` of outcome `P` in state `ρ`. -/
noncomputable def bornProb (ρ P : B.Alg) : ℝ :=
  (B.tracial (ρ * P)).re

theorem tracial_mul_proj_eq_compressed {P : B.Alg} (hP : IsProjection P) (ρ : B.Alg) :
    B.tracial (ρ * P) = B.tracial (P * ρ * P) := by
  calc
    B.tracial (ρ * P) = B.tracial (ρ * (P * P)) := by rw [hP.1]
    _ = B.tracial ((ρ * P) * P) := by rw [mul_assoc]
    _ = B.tracial (P * ρ * P) := by rw [B.tracial_mul_comm (ρ * P) P, mul_assoc]

theorem tracial_mul_proj_nonneg {ρ P : B.Alg} (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    (0 : ℂ) ≤ B.tracial (ρ * P) := by
  rw [B.tracial_mul_proj_eq_compressed hP ρ]
  simpa using B.tracial.monotone' (B.proj_mul_nonneg_of_nonneg hP hρ)

theorem tracial_mul_proj_eq_bornProb {ρ P : B.Alg} (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    B.tracial (ρ * P) = (B.bornProb ρ P : ℂ) := by
  have hnn := B.tracial_mul_proj_nonneg hρ hP
  have him : (B.tracial (ρ * P)).im = 0 := (Complex.le_def.mp hnn).2.symm
  exact Complex.ext rfl him

@[simp]
theorem bornProb_zero (ρ : B.Alg) : B.bornProb ρ 0 = 0 := by
  simp [bornProb]

@[simp]
theorem bornProb_one {ρ : B.Alg} (hρ : B.IsDensityState ρ) : B.bornProb ρ 1 = 1 := by
  simp [bornProb, hρ.2]

theorem bornProb_nonneg {ρ P : B.Alg} (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    0 ≤ B.bornProb ρ P :=
  (Complex.le_def.mp (B.tracial_mul_proj_nonneg hρ hP)).1

theorem bornProb_complement {ρ P : B.Alg} (hρ : B.IsDensityState ρ) :
    B.bornProb ρ (1 - P) = 1 - B.bornProb ρ P := by
  unfold bornProb
  rw [mul_sub, mul_one, map_sub, hρ.2, Complex.sub_re, Complex.one_re]

theorem bornProb_le_one {ρ P : B.Alg} (hρ : B.IsDensityState ρ) (hP : IsProjection P) :
    B.bornProb ρ P ≤ 1 := by
  have hc := B.bornProb_nonneg hρ.1 hP.complement
  rw [B.bornProb_complement hρ] at hc
  linarith

/-- Finite additivity of Born probabilities on projections. -/
theorem bornProb_add {ρ P Q : B.Alg} :
    B.bornProb ρ (P + Q) = B.bornProb ρ P + B.bornProb ρ Q := by
  unfold bornProb
  rw [mul_add, map_add, Complex.add_re]

/-- Complete Born-probability normalization across the past causal-layer resolution of `1`. -/
theorem sum_bornProb_pastLayerProj {ρ : B.Alg} (hρ : B.IsDensityState ρ) :
    ∑ k ∈ Finset.range B.causalDepth, B.bornProb ρ (B.pastLayerProj k) = 1 := by
  unfold bornProb
  have hsum : ∑ k ∈ Finset.range B.causalDepth, (B.tracial (ρ * B.pastLayerProj k)).re =
      (B.tracial (ρ * ∑ k ∈ Finset.range B.causalDepth, B.pastLayerProj k)).re := by
    rw [Finset.mul_sum, map_sum, Complex.re_sum]
  rw [hsum, B.sum_pastLayerProj, mul_one, hρ.2, Complex.one_re]

/-- Complete Born-probability normalization across the future causal-layer resolution of `1`. -/
theorem sum_bornProb_futureLayerProj {ρ : B.Alg} (hρ : B.IsDensityState ρ) :
    ∑ k ∈ Finset.range B.causalDepth, B.bornProb ρ (B.futureLayerProj k) = 1 := by
  unfold bornProb
  have hsum : ∑ k ∈ Finset.range B.causalDepth, (B.tracial (ρ * B.futureLayerProj k)).re =
      (B.tracial (ρ * ∑ k ∈ Finset.range B.causalDepth, B.futureLayerProj k)).re := by
    rw [Finset.mul_sum, map_sum, Complex.re_sum]
  rw [hsum, B.sum_futureLayerProj, mul_one, hρ.2, Complex.one_re]

/-- On any pure density `ψ * star ψ`, the Born probability of `P` equals the squared GNS Hilbert
norm `‖B.gnsOrbitMap (P * ψ)‖ ^ 2`. -/
theorem bornProb_pureDensity_eq_gns_norm_sq (ψ : B.Alg) {P : B.Alg} (hP : IsProjection P) :
    B.bornProb (B.pureDensity ψ) P = ‖B.gnsOrbitMap (P * ψ)‖ ^ 2 := by
  rw [gnsOrbitMap_apply, gns_norm_sq]
  unfold bornProb pureDensity
  congr 1
  calc
    B.tracial (ψ * star ψ * P) = B.tracial (star ψ * P * ψ) := by
      rw [mul_assoc ψ (star ψ) P, B.tracial_mul_comm ψ (star ψ * P), mul_assoc]
    _ = B.tracial (star ψ * (P * P) * ψ) := by rw [hP.1]
    _ = B.tracial (star (P * ψ) * (P * ψ)) := by
      rw [star_mul, hP.2.star_eq]
      simp only [mul_assoc]

/-- Born probability vanishes if and only if the projected density `P * ρ * P` vanishes. -/
theorem bornProb_eq_zero_iff {ρ P : B.Alg} (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    B.bornProb ρ P = 0 ↔ P * ρ * P = 0 := by
  constructor
  · intro h0
    have htr : B.tracial (P * ρ * P) = 0 := by
      rw [← B.tracial_mul_proj_eq_compressed hP ρ, B.tracial_mul_proj_eq_bornProb hρ hP, h0,
        Complex.ofReal_zero]
    exact B.eq_zero_of_nonneg_of_tracial_eq_zero (B.proj_mul_nonneg_of_nonneg hP hρ) htr
  · intro hzero
    unfold bornProb
    rw [B.tracial_mul_proj_eq_compressed hP ρ, hzero, map_zero, Complex.zero_re]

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

/-- `schrodingerEvol` preserves internal quantum density states for any self-adjoint `H`. -/
theorem isDensityState_schrodingerEvol {H ρ : B.Alg} (hH : IsSelfAdjoint H)
    (hρ : B.IsDensityState ρ) (t : ℝ) :
    B.IsDensityState (B.schrodingerEvol H t ρ) := by
  refine ⟨?_, ?_⟩
  · unfold schrodingerEvol
    have hU : B.unitaryEvol H (-t) = star (B.unitaryEvol H t) :=
      (B.star_unitaryEvol hH t).symm
    rw [hU]
    exact B.star_mul_nonneg_of_nonneg (B.unitaryEvol H t) hρ.1
  · unfold schrodingerEvol
    rw [B.tracial_mul_comm, ← mul_assoc, B.unitaryEvol_mul_neg, one_mul, hρ.2]

/-- Schrödinger–Heisenberg expectation duality at all times `t : ℝ`. -/
theorem expectation_schrodingerEvol_eq_heisenbergEvol {H : B.Alg} (hH : IsSelfAdjoint H)
    (t : ℝ) (ρ X : B.Alg) :
    B.expectation (B.schrodingerEvol H t ρ) X =
      B.expectation ρ (B.heisenbergEvol H hH t X) := by
  unfold expectation schrodingerEvol
  rw [B.heisenbergEvol_apply]
  calc
    B.tracial (B.unitaryEvol H (-t) * ρ * B.unitaryEvol H t * X)
      = B.tracial (B.unitaryEvol H (-t) * (ρ * (B.unitaryEvol H t * X))) := by
          simp only [mul_assoc]
    _ = B.tracial ((ρ * (B.unitaryEvol H t * X)) * B.unitaryEvol H (-t)) :=
          B.tracial_mul_comm _ _
    _ = B.tracial (ρ * (B.unitaryEvol H t * X * B.unitaryEvol H (-t))) := by
          simp only [mul_assoc]

/-- Schrödinger–Heisenberg Born-probability duality at all times `t : ℝ`. -/
theorem bornProb_schrodingerEvol_eq_heisenbergEvol {H : B.Alg} (hH : IsSelfAdjoint H)
    (t : ℝ) (ρ P : B.Alg) :
    B.bornProb (B.schrodingerEvol H t ρ) P =
      B.bornProb ρ (B.heisenbergEvol H hH t P) :=
  congrArg Complex.re (B.expectation_schrodingerEvol_eq_heisenbergEvol hH t ρ P)

/-- Unitary Schrödinger evolution conserves Hilbert–Schmidt purity `B.purity`. -/
theorem purity_schrodingerEvol {H : B.Alg} (hH : IsSelfAdjoint H) (t : ℝ) (ρ : B.Alg) :
    B.purity (B.schrodingerEvol H t ρ) = B.purity ρ := by
  have heq : B.schrodingerEvol H t ρ = B.heisenbergEvol H hH (-t) ρ := by
    rw [B.heisenbergEvol_apply, neg_neg]
    rfl
  rw [heq, B.purity_heisenbergEvol]

/-- Left propagator derivative `(d/dt) U_H(t) = (i • H) * U_H(t)`. -/
theorem hasDerivAt_unitaryEvol_left (H : B.Alg) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B.unitaryEvol H s)
      ((Complex.I • H) * B.unitaryEvol H t) t := by
  have hC : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • (Complex.I • H)))
      ((Complex.I • H) * NormedSpace.exp ((t : ℂ) • (Complex.I • H))) (t : ℂ) :=
    hasDerivAt_exp_smul_const' (Complex.I • H) (t : ℂ)
  have hcomp := (hC.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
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
  let L : B.Alg →ₗ[ℂ] ℂ :=
    { toFun := B.expectation ρ
      map_add' := fun x y ↦ by simp only [expectation, mul_add, map_add]
      map_smul' := fun c x ↦ by simp only [expectation, mul_smul_comm, map_smul, RingHom.id_apply] }
  let Lc : B.Alg →L[ℝ] ℂ :=
    (L.restrictScalars ℝ).toContinuousLinearMap
  have hd := Lc.hasFDerivAt.comp_hasDerivAt t (B.hasDerivAt_heisenbergEvol hH X t)
  simpa [Function.comp_def, Lc, L] using! hd

end QuantumDynamics

section CollapseUncertaintyAndDisturbance

open scoped ComplexOrder

/-- Selective Lüders post-measurement state `(B.tracial (ρ * P))⁻¹ • (P * ρ * P)`. -/
noncomputable def ludersUpdate (P ρ : B.Alg) : B.Alg :=
  (B.tracial (ρ * P))⁻¹ • (P * ρ * P)

/-- Whenever `0 < B.bornProb ρ P`, `B.ludersUpdate P ρ` is a valid normalized `IsDensityState`. -/
theorem isDensityState_ludersUpdate {ρ P : B.Alg} (hρ : 0 ≤ ρ) (hP : IsProjection P)
    (hpos : 0 < B.bornProb ρ P) :
    B.IsDensityState (B.ludersUpdate P ρ) := by
  have hp_eq : B.tracial (ρ * P) = (B.bornProb ρ P : ℂ) := B.tracial_mul_proj_eq_bornProb hρ hP
  have hp_ne : B.tracial (ρ * P) ≠ 0 := by
    rw [hp_eq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨?_, ?_⟩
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
    rw [map_smul, ← B.tracial_mul_proj_eq_compressed hP ρ, smul_eq_mul, inv_mul_cancel₀ hp_ne]

/-- Measuring `P` immediately after obtaining `P` yields probability `1`. -/
theorem bornProb_ludersUpdate_self {ρ P : B.Alg} (hρ : 0 ≤ ρ) (hP : IsProjection P)
    (hpos : 0 < B.bornProb ρ P) :
    B.bornProb (B.ludersUpdate P ρ) P = 1 := by
  have hp_ne : B.tracial (ρ * P) ≠ 0 := by
    rw [B.tracial_mul_proj_eq_bornProb hρ hP]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  unfold bornProb ludersUpdate
  rw [smul_mul_assoc, mul_assoc, hP.1, map_smul, ← B.tracial_mul_proj_eq_compressed hP ρ,
    smul_eq_mul, inv_mul_cancel₀ hp_ne, Complex.one_re]

/-- Measuring the orthogonal complement `1 - P` immediately after obtaining `P` yields `0`. -/
theorem bornProb_ludersUpdate_complement {ρ P : B.Alg} (hP : IsProjection P) :
    B.bornProb (B.ludersUpdate P ρ) (1 - P) = 0 := by
  unfold bornProb ludersUpdate
  rw [smul_mul_assoc, mul_assoc, hP.mul_complement, mul_zero, smul_zero, map_zero, Complex.zero_re]

/-- Idempotence of selective Lüders state collapse. -/
theorem ludersUpdate_idem {ρ P : B.Alg} (hρ : 0 ≤ ρ) (hP : IsProjection P)
    (hpos : 0 < B.bornProb ρ P) :
    B.ludersUpdate P (B.ludersUpdate P ρ) = B.ludersUpdate P ρ := by
  have h1 : B.tracial (B.ludersUpdate P ρ * P) = 1 := by
    have hd := B.isDensityState_ludersUpdate hρ hP hpos
    rw [B.tracial_mul_proj_eq_bornProb hd.1 hP, B.bornProb_ludersUpdate_self hρ hP hpos,
      Complex.ofReal_one]
  conv_lhs => rw [ludersUpdate]
  rw [h1, inv_one, one_smul]
  unfold ludersUpdate
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  calc
    P * (P * ρ * P) * P = (P * P) * ρ * (P * P) := by simp only [mul_assoc]
    _ = P * ρ * P := by rw [hP.1]

/-- Sequential Born / Bayes rule for compatible (commuting) projections `Commute P Q`. -/
theorem bornProb_mul_of_commute {ρ P Q : B.Alg} (hρ : 0 ≤ ρ) (hP : IsProjection P)
    (hQ : IsProjection Q) (hcomm : Commute P Q) (hpos : 0 < B.bornProb ρ P) :
    B.bornProb ρ (P * Q) = B.bornProb ρ P * B.bornProb (B.ludersUpdate P ρ) Q := by
  have hPQ : IsProjection (P * Q) := by
    refine ⟨?_, ?_⟩
    · calc
        (P * Q) * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
        _ = (P * P) * (Q * Q) := by rw [← hcomm.eq]; simp only [mul_assoc]
        _ = P * Q := by rw [hP.1, hQ.1]
    · change star (P * Q) = P * Q
      rw [star_mul, hQ.2.star_eq, hP.2.star_eq, hcomm.eq]
  have hp_eq := B.tracial_mul_proj_eq_bornProb hρ hP
  have hp_ne : B.tracial (ρ * P) ≠ 0 := by
    rw [hp_eq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have htr_prod : B.tracial (ρ * (P * Q)) = B.tracial (P * ρ * P * Q) := by
    calc
      B.tracial (ρ * (P * Q)) = B.tracial (ρ * ((P * P) * Q)) := by rw [hP.1]
      _ = B.tracial (ρ * (P * (Q * P))) := by rw [mul_assoc P P Q, hcomm.eq]
      _ = B.tracial ((ρ * P * Q) * P) := by simp only [mul_assoc]
      _ = B.tracial (P * ρ * P * Q) := by
        rw [B.tracial_mul_comm (ρ * P * Q) P]
        simp only [mul_assoc]
  have hC : (B.bornProb ρ (P * Q) : ℂ) =
      (B.bornProb ρ P : ℂ) * (B.bornProb (B.ludersUpdate P ρ) Q : ℂ) := by
    have hd := B.isDensityState_ludersUpdate hρ hP hpos
    rw [← B.tracial_mul_proj_eq_bornProb hρ hPQ, ← hp_eq,
      ← B.tracial_mul_proj_eq_bornProb hd.1 hQ, ludersUpdate, smul_mul_assoc, map_smul,
      smul_eq_mul, mul_inv_cancel_left₀ hp_ne, htr_prod]
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hC)

/-- Weighted Lüders identity `(bornProb ρ P : ℂ) • ludersUpdate P ρ = P * ρ * P` (valid even when
`bornProb ρ P = 0`). -/
theorem bornProb_smul_ludersUpdate {ρ P : B.Alg} (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    (B.bornProb ρ P : ℂ) • B.ludersUpdate P ρ = P * ρ * P := by
  by_cases h0 : B.bornProb ρ P = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, (B.bornProb_eq_zero_iff hρ hP).mp h0]
  · have hp_eq := B.tracial_mul_proj_eq_bornProb hρ hP
    have hp_ne : B.tracial (ρ * P) ≠ 0 := by
      rw [hp_eq]
      exact Complex.ofReal_ne_zero.mpr h0
    unfold ludersUpdate
    rw [← hp_eq, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]

/-- Binary non-selective measurement channel `P * x * P + (1 - P) * x * (1 - P)`. -/
def binaryPinch (P x : B.Alg) : B.Alg :=
  P * x * P + (1 - P) * x * (1 - P)

/-- Equivalence between the Born-weighted two-outcome Lüders ensemble and the binary non-selective
pinching channel `B.binaryPinch P ρ`. -/
theorem sum_ludersUpdate_eq_binaryPinch {ρ P : B.Alg} (hρ : 0 ≤ ρ) (hP : IsProjection P) :
    (B.bornProb ρ P : ℂ) • B.ludersUpdate P ρ +
      (B.bornProb ρ (1 - P) : ℂ) • B.ludersUpdate (1 - P) ρ =
    B.binaryPinch P ρ := by
  rw [B.bornProb_smul_ludersUpdate hρ hP, B.bornProb_smul_ludersUpdate hρ hP.complement]
  rfl

/-- Equivalence between the Born-weighted causal-layer Lüders ensemble and the canonical past-layer
pinching channel `B.pastPinch ρ`. -/
theorem sum_ludersUpdate_pastLayerProj_eq_pastPinch {ρ : B.Alg} (hρ : 0 ≤ ρ) :
    ∑ k ∈ Finset.range B.causalDepth,
      (B.bornProb ρ (B.pastLayerProj k) : ℂ) • B.ludersUpdate (B.pastLayerProj k) ρ =
    B.pastPinch ρ := by
  unfold pastPinch
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact B.bornProb_smul_ludersUpdate hρ (B.isProjection_pastLayerProj k)

/-- Non-selective causal-layer pinching `B.pastPinch` preserves `B.IsDensityState`. -/
theorem isDensityState_pastPinch {ρ : B.Alg} (hρ : B.IsDensityState ρ) :
    B.IsDensityState (B.pastPinch ρ) := by
  refine ⟨?_, ?_⟩
  · have h := B.pastPinchPosMap.monotone' hρ.1
    simpa [pastPinchPosMap_apply] using h
  · rw [B.tracial_pastPinch, hρ.2]

/-- Robertson–Heisenberg uncertainty relation in any internal density state `ρ` for arbitrary
self-adjoint observables `x, y : B.Alg`. -/
theorem density_robertson_heisenberg_uncertainty {ρ x y : B.Alg} (hρ : 0 ≤ ρ)
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    ‖B.expectation ρ (x * y - y * x)‖ ^ 2 ≤
      4 * stateVariance (B.densityPosMap ρ hρ) x *
        stateVariance (B.densityPosMap ρ hρ) y :=
  robertson_heisenberg_uncertainty (B.densityPosMap ρ hρ) hx hy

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

/-- Whenever `B.branchingRate` is strictly superadditive at `(j, k)` (`j + k < B.causalDepth`),
measuring the past support `B.sourceProj j` strictly disturbs the future support `B.targetProj k`
with strictly positive Hilbert–Schmidt disturbance. -/
theorem measurement_disturbance_of_branchingRate_lt {j k : ℕ} (hjk : j + k < B.causalDepth)
    (hlt : B.branchingRate j + B.branchingRate k < B.branchingRate (j + k)) :
    B.binaryPinch (B.sourceProj j) (B.targetProj k) ≠ B.targetProj k ∧
    0 < B.hsDistSq (B.targetProj k) (B.binaryPinch (B.sourceProj j) (B.targetProj k)) := by
  have hnc : ¬ Commute (B.sourceProj j) (B.targetProj k) :=
    B.not_commute_proj_of_branchingRate_lt hjk hlt
  have hP : IsProjection (B.sourceProj j) :=
    ⟨B.sourceProj_mul_self j, B.isSelfAdjoint_sourceProj j⟩
  have hne : B.binaryPinch (B.sourceProj j) (B.targetProj k) ≠ B.targetProj k :=
    fun heq ↦ hnc ((B.binaryPinch_eq_self_iff_commute hP).mp heq)
  refine ⟨hne, ?_⟩
  refine lt_of_le_of_ne (B.hsDistSq_nonneg _ _) fun h0 ↦ ?_
  exact hne ((B.hsDistSq_eq_zero_iff _ _).mp h0.symm).symm

/-- Even though step-1 support projections commute, measuring `sourceProj 1` strictly disturbs
`targetProj 2`. -/
theorem diamond6Model_measurement_disturbance (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (diamond6Model θ hθ).binaryPinch ((diamond6Model θ hθ).sourceProj 1)
      ((diamond6Model θ hθ).targetProj 2) ≠
    (diamond6Model θ hθ).targetProj 2 := by
  have hdepth : 1 + 2 < (diamond6Model θ hθ).causalDepth := by
    rw [diamond6Model_causalDepth θ hθ]; omega
  exact ((diamond6Model θ hθ).measurement_disturbance_of_branchingRate_lt hdepth
    (diamond6Model_branchingRate_strict_superadditive θ hθ)).1

end CollapseUncertaintyAndDisturbance

end BoundedSystem
