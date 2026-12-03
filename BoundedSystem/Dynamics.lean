module

public import BoundedSystem.States
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
This module develops inner `*-derivations`, unitary evolution, and Heisenberg dynamics:

- Inner `*-derivations` `innerDeriv H : x ↦ Complex.I • (H * x - x * H)`.
- One-parameter unitary evolution `unitaryEvol H t = exp ((t * Complex.I) • H)` and Heisenberg
  `*-automorphisms` `heisenbergEvol H hH t`.
- Preservation of closed `*-subalgebras` (in particular `stateCentralizer ω`) and of positive
  linear functionals `ω` under Hamiltonians `H ∈ stateCentralizer ω`.
- Automorphism covariance of `unitaryEvol` under any `Φ : A ≃⋆ₐ[ℂ] A`, including time reversal on
  `fluxGenOf f`, `hermitianCausalOp Φ f N z`, and `Φ`-odd `symGenOf f`.
- Existence of a nonzero self-adjoint inner derivation inside `stateCentralizer ω` on
  `BoundedSystem`.
-/

@[expose] public section

open scoped ComplexOrder
open NormedSpace

universe u

section InnerDerivations

variable {B : BoundedSystem.{u}}

/-- Inner `*-derivation` `x ↦ Complex.I • (H * x - x * H)`. -/
def innerDeriv (H : B.Alg) : B.Alg →ₗ[ℂ] B.Alg where
  toFun x := Complex.I • (H * x - x * H)
  map_add' x y := by
    rw [mul_add, add_mul]
    have h : H * x + H * y - (x * H + y * H) = (H * x - x * H) + (H * y - y * H) := by abel
    rw [h, smul_add]
  map_smul' r x := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm Complex.I r]

theorem innerDeriv_apply (H x : B.Alg) : innerDeriv H x = Complex.I • (H * x - x * H) :=
  rfl

theorem innerDeriv_mul (H x y : B.Alg) :
    innerDeriv H (x * y) = innerDeriv H x * y + x * innerDeriv H y := by
  simp only [innerDeriv_apply, smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  noncomm_ring

@[simp]
theorem innerDeriv_one (H : B.Alg) : innerDeriv H 1 = 0 := by
  simp [innerDeriv_apply]

@[simp]
theorem innerDeriv_self (H : B.Alg) : innerDeriv H H = 0 := by
  simp [innerDeriv_apply]

theorem innerDeriv_star {H : B.Alg} (hH : IsSelfAdjoint H) (x : B.Alg) :
    star (innerDeriv H x) = innerDeriv H (star x) := by
  rw [innerDeriv_apply, innerDeriv_apply, star_smul, star_sub, star_mul, star_mul, hH.star_eq,
    Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

theorem innerDeriv_eq_zero_iff_commute (H x : B.Alg) :
    innerDeriv H x = 0 ↔ Commute H x := by
  rw [innerDeriv_apply, smul_eq_zero, sub_eq_zero]
  simp [Commute, SemiconjBy]

end InnerDerivations

section GeneralDynamics

variable {B : BoundedSystem.{u}}

/-- One-parameter evolution operator `exp ((t * Complex.I) • H)` inside a unital C⋆-algebra `A`. -/
noncomputable def unitaryEvol (H : B.Alg) (t : ℝ) : B.Alg :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • H)

@[simp]
theorem unitaryEvol_zero (H : B.Alg) : unitaryEvol H 0 = 1 := by
  simp [unitaryEvol, NormedSpace.exp_zero]

theorem unitaryEvol_add (H : B.Alg) (s t : ℝ) :
    unitaryEvol H (s + t) = unitaryEvol H s * unitaryEvol H t := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  unfold unitaryEvol
  have hcomm : Commute (((s : ℂ) * Complex.I) • H) (((t : ℂ) * Complex.I) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  have hadd : (((s + t : ℝ) : ℂ) * Complex.I) • H =
      ((s : ℂ) * Complex.I) • H + ((t : ℂ) * Complex.I) • H := by
    rw [Complex.ofReal_add, add_mul, add_smul]
  rw [hadd, NormedSpace.exp_add_of_commute hcomm]

@[simp]
theorem unitaryEvol_mul_neg (H : B.Alg) (t : ℝ) :
    unitaryEvol H t * unitaryEvol H (-t) = 1 := by
  rw [← unitaryEvol_add H t (-t), add_neg_cancel, unitaryEvol_zero]

@[simp]
theorem unitaryEvol_neg_mul (H : B.Alg) (t : ℝ) :
    unitaryEvol H (-t) * unitaryEvol H t = 1 := by
  rw [← unitaryEvol_add H (-t) t, neg_add_cancel, unitaryEvol_zero]

@[simp]
theorem star_unitaryEvol {H : B.Alg} (hH : IsSelfAdjoint H) (t : ℝ) :
    star (unitaryEvol H t) = unitaryEvol H (-t) := by
  unfold unitaryEvol
  rw [star_exp, star_smul, hH.star_eq, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg]
  congr 2
  ring

theorem star_unitaryEvol_mul_self {H : B.Alg} (hH : IsSelfAdjoint H) (t : ℝ) :
    star (unitaryEvol H t) * unitaryEvol H t = 1 := by
  rw [star_unitaryEvol hH t, unitaryEvol_neg_mul]

theorem unitaryEvol_mul_star_self {H : B.Alg} (hH : IsSelfAdjoint H) (t : ℝ) :
    unitaryEvol H t * star (unitaryEvol H t) = 1 := by
  rw [star_unitaryEvol hH t, unitaryEvol_mul_neg]

theorem commute_unitaryEvol_of_commute {H x : B.Alg} (hcomm : Commute H x) (t : ℝ) :
    Commute (unitaryEvol H t) x := by
  unfold unitaryEvol
  exact (hcomm.smul_left ((t : ℂ) * Complex.I)).exp_left

/-- Exponential of any element of a closed unital `*-subalgebra` `S` stays inside `S`. -/
theorem unitaryEvol_mem_closed_starSubalgebra {S : StarSubalgebra ℂ B.Alg}
    (hS : IsClosed (S : Set B.Alg)) {H : B.Alg} (hH : H ∈ S) (t : ℝ) :
    unitaryEvol H t ∈ S := by
  let x : B.Alg := ((t : ℂ) * Complex.I) • H
  have hx : x ∈ S := SMulMemClass.smul_mem _ hH
  have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • x ^ n) (NormedSpace.exp x) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) x).hasSum
  have hpart : ∀ s : Finset ℕ, (∑ n ∈ s, (n.factorial : ℂ)⁻¹ • x ^ n) ∈ S := fun s ↦
    sum_mem fun n _ ↦ SMulMemClass.smul_mem _ (pow_mem hx n)
  exact hS.mem_of_tendsto hhas (Filter.Eventually.of_forall hpart)

/-- Heisenberg `*-automorphism` `x ↦ unitaryEvol H t * x * unitaryEvol H (-t)`. -/
noncomputable def heisenbergEvol (H : B.Alg) (hH : IsSelfAdjoint H) (t : ℝ) :
    B.Alg ≃⋆ₐ[ℂ] B.Alg where
  toFun x := unitaryEvol H t * x * unitaryEvol H (-t)
  invFun x := unitaryEvol H (-t) * x * unitaryEvol H t
  left_inv x := by
    calc
      unitaryEvol H (-t) * (unitaryEvol H t * x * unitaryEvol H (-t)) * unitaryEvol H t
        = (unitaryEvol H (-t) * unitaryEvol H t) * x *
            (unitaryEvol H (-t) * unitaryEvol H t) := by simp only [mul_assoc]
      _ = x := by rw [unitaryEvol_neg_mul, one_mul, mul_one]
  right_inv x := by
    calc
      unitaryEvol H t * (unitaryEvol H (-t) * x * unitaryEvol H t) * unitaryEvol H (-t)
        = (unitaryEvol H t * unitaryEvol H (-t)) * x *
            (unitaryEvol H t * unitaryEvol H (-t)) := by simp only [mul_assoc]
      _ = x := by rw [unitaryEvol_mul_neg, one_mul, mul_one]
  map_mul' x y := by
    calc
      unitaryEvol H t * (x * y) * unitaryEvol H (-t)
        = unitaryEvol H t * x * (unitaryEvol H (-t) * unitaryEvol H t) * y *
            unitaryEvol H (-t) := by
          rw [unitaryEvol_neg_mul, mul_one]; simp only [mul_assoc]
      _ = (unitaryEvol H t * x * unitaryEvol H (-t)) *
            (unitaryEvol H t * y * unitaryEvol H (-t)) := by simp only [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r x := by rw [mul_smul_comm, smul_mul_assoc]
  map_star' x := by simp only [star_mul, star_unitaryEvol hH, neg_neg, mul_assoc]

@[simp]
theorem heisenbergEvol_apply (H : B.Alg) (hH : IsSelfAdjoint H) (t : ℝ) (x : B.Alg) :
    heisenbergEvol H hH t x = unitaryEvol H t * x * unitaryEvol H (-t) :=
  rfl

theorem heisenbergEvol_eq_of_commute {H x : B.Alg} (hH : IsSelfAdjoint H) (hcomm : Commute H x)
    (t : ℝ) : heisenbergEvol H hH t x = x := by
  rw [heisenbergEvol_apply, (commute_unitaryEvol_of_commute hcomm t).eq, mul_assoc,
    unitaryEvol_mul_neg, mul_one]

theorem heisenbergEvol_mem_closed_starSubalgebra {S : StarSubalgebra ℂ B.Alg}
    (hS : IsClosed (S : Set B.Alg)) {H x : B.Alg} (hH_mem : H ∈ S) (hH : IsSelfAdjoint H) (hx :
      x ∈ S)
    (t : ℝ) : heisenbergEvol H hH t x ∈ S := by
  rw [heisenbergEvol_apply]
  exact mul_mem (mul_mem (unitaryEvol_mem_closed_starSubalgebra hS hH_mem t) hx)
    (unitaryEvol_mem_closed_starSubalgebra hS hH_mem (-t))

theorem norm_heisenbergEvol (H : B.Alg) (hH : IsSelfAdjoint H) (t : ℝ) (X : B.Alg) :
    ‖heisenbergEvol H hH t X‖ = ‖X‖ :=
  StarAlgEquiv.norm_map (heisenbergEvol H hH t) X

theorem norm_unitaryEvol (H : B.Alg) (hH : IsSelfAdjoint H) (t : ℝ) :
    ‖unitaryEvol H t‖ = 1 := by
  have hsq : ‖unitaryEvol H t‖ * ‖unitaryEvol H t‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, star_unitaryEvol_mul_self hH t, norm_one]
  nlinarith [norm_nonneg (unitaryEvol H t)]

theorem norm_heisenbergEvol_sub_eq_commutator (H : B.Alg) (hH : IsSelfAdjoint H)
    (t : ℝ) (X : B.Alg) :
    ‖heisenbergEvol H hH t X - X‖ = ‖unitaryEvol H t * X - X * unitaryEvol H t‖ := by
  set U := unitaryEvol H t
  have hU1 : U * star U = 1 := unitaryEvol_mul_star_self hH t
  have hU2 : star U * U = 1 := star_unitaryEvol_mul_self hH t
  have hnormU : ‖U‖ = 1 := norm_unitaryEvol H hH t
  have hnormUs : ‖star U‖ = 1 := by rw [norm_star, hnormU]
  have heq : heisenbergEvol H hH t X - X = (U * X - X * U) * star U := by
    rw [heisenbergEvol_apply, ← star_unitaryEvol hH t]
    change U * X * star U - X = (U * X - X * U) * star U
    rw [sub_mul, mul_assoc X U (star U), hU1, mul_one]
  apply le_antisymm
  · rw [heq]
    calc
      ‖(U * X - X * U) * star U‖ ≤ ‖U * X - X * U‖ * ‖star U‖ := norm_mul_le _ _
      _ = ‖U * X - X * U‖ := by rw [hnormUs, mul_one]
  · have hrev : U * X - X * U = (heisenbergEvol H hH t X - X) * U := by
      rw [heq, mul_assoc, hU2, mul_one]
    rw [hrev]
    calc
      ‖(heisenbergEvol H hH t X - X) * U‖ ≤ ‖heisenbergEvol H hH t X - X‖ * ‖U‖ :=
        norm_mul_le _ _
      _ = ‖heisenbergEvol H hH t X - X‖ := by rw [hnormU, mul_one]

theorem norm_heisenbergEvol_sub_le (H : B.Alg) (hH : IsSelfAdjoint H) (t : ℝ) (X : B.Alg) :
    ‖heisenbergEvol H hH t X - X‖ ≤ 2 * ‖X‖ := by
  calc
    ‖heisenbergEvol H hH t X - X‖ ≤ ‖heisenbergEvol H hH t X‖ + ‖X‖ := norm_sub_le _ _
    _ = ‖X‖ + ‖X‖ := by rw [norm_heisenbergEvol]
    _ = 2 * ‖X‖ := by ring

/-- Covariance of `unitaryEvol` under any `*-algebra` automorphism `Φ : A ≃⋆ₐ[ℂ] A`. -/
theorem starAlgEquiv_unitaryEvol (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (H : B.Alg) (t : ℝ) :
    Φ (unitaryEvol H t) = unitaryEvol (Φ H) t := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  unfold unitaryEvol
  calc
    Φ (NormedSpace.exp (((t : ℂ) * Complex.I) • H))
      = Φ.toRingHom (NormedSpace.exp (((t : ℂ) * Complex.I) • H)) := rfl
    _ = NormedSpace.exp (Φ.toRingHom (((t : ℂ) * Complex.I) • H)) :=
        map_exp _ (StarAlgEquiv.isometry Φ).continuous _
    _ = NormedSpace.exp (((t : ℂ) * Complex.I) • Φ H) := by
        change NormedSpace.exp (Φ (((t : ℂ) * Complex.I) • H)) = _
        rw [map_smul]

theorem aut_unitaryEvol_symGenOf {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = star f) (t : ℝ) :
    Φ (unitaryEvol (symGenOf f) t) = unitaryEvol (symGenOf f) t := by
  rw [starAlgEquiv_unitaryEvol, symGenOf, map_add, map_star, hf, star_star, add_comm]

theorem aut_unitaryEvol_fluxGenOf {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = star f) (t : ℝ) :
    Φ (unitaryEvol (fluxGenOf f) t) = unitaryEvol (fluxGenOf f) (-t) := by
  have hflux : Φ (fluxGenOf f) = -fluxGenOf f := by
    rw [fluxGenOf, map_smul, map_sub, map_star, hf, star_star, ← smul_neg, neg_sub]
  rw [starAlgEquiv_unitaryEvol, hflux]
  unfold unitaryEvol
  rw [smul_neg, ← neg_smul, Complex.ofReal_neg, neg_mul]

theorem aut_unitaryEvol_hermitianCausalOp {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : ∀ x, Φ (Φ x) = x)
    (f : B.Alg) (N : ℕ) (z : ℂ) (t : ℝ) :
    Φ (unitaryEvol (hermitianCausalOp Φ f N z) t) =
      unitaryEvol (hermitianCausalOp Φ f N z) (-t) := by
  rw [starAlgEquiv_unitaryEvol, aut_hermitianCausalOp hinv]
  unfold unitaryEvol
  rw [smul_neg, ← neg_smul, Complex.ofReal_neg, neg_mul]

theorem aut_unitaryEvol_symGenOf_of_odd {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = -f) (t :
    ℝ) :
    Φ (unitaryEvol (symGenOf f) t) = unitaryEvol (symGenOf f) (-t) := by
  have hsym : Φ (symGenOf f) = -symGenOf f := by
    rw [symGenOf, map_add, map_star, hf, star_neg, neg_add]
  rw [starAlgEquiv_unitaryEvol, hsym]
  unfold unitaryEvol
  rw [smul_neg, ← neg_smul, Complex.ofReal_neg, neg_mul]

end GeneralDynamics

section StateDynamics

variable {B : BoundedSystem.{u}}

/-- Exponential of any element in `stateCentralizer ω` remains in `stateCentralizer ω`. -/
theorem unitaryEvol_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH : H ∈ stateCentralizer ω) (t : ℝ) :
    unitaryEvol H t ∈ stateCentralizer ω :=
  unitaryEvol_mem_closed_starSubalgebra (stateCentralizer_closed ω) hH t

theorem heisenbergEvol_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {H x : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (hx : x ∈ stateCentralizer ω)
    (t : ℝ) : heisenbergEvol H hH t x ∈ stateCentralizer ω :=
  heisenbergEvol_mem_closed_starSubalgebra (stateCentralizer_closed ω) hH_cent hH hx t

/-- Any Hamiltonian in `stateCentralizer ω` generates Heisenberg dynamics preserving `ω`. -/
theorem posMap_heisenbergEvol_of_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (t : ℝ) (x : B.Alg) :
    ω (heisenbergEvol H hH t x) = ω x := by
  rw [heisenbergEvol_apply, ← (unitaryEvol_mem_stateCentralizer hH_cent (-t)) _,
    ← mul_assoc, unitaryEvol_neg_mul, one_mul]

end StateDynamics

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a normalized state `ω` and self-adjoint centralizer observables `H, X` with
`innerDeriv H X ≠ 0`. -/
theorem exists_nonzero_innerDeriv :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (H X : B.Alg),
      ω 1 = 1 ∧ H ∈ stateCentralizer ω ∧ X ∈ stateCentralizer ω ∧
      IsSelfAdjoint H ∧ innerDeriv H X ≠ 0 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, _, _, hω1, _, _, _, _, _, _, _, _, _, h1, h2, h12, h21, _, _, _, _, _, _, _,
      he_cent, _, _, _⟩
  let e : B.Alg := s₁ * star s₂
  refine ⟨ω, symGenOf e, fluxGenOf e, hω1,
    add_mem he_cent (star_mem he_cent),
    SMulMemClass.smul_mem _ (sub_mem he_cent (star_mem he_cent)),
    isSelfAdjoint_symGenOf e, ?_⟩
  intro h0
  have hcomm : Commute (symGenOf e) (fluxGenOf e) :=
    (innerDeriv_eq_zero_iff_commute _ _).mp h0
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
  have hprod : symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e =
      ((-2 : ℂ) * Complex.I) • (e * star e - star e * e) := by
    rw [symGenOf, fluxGenOf, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have h1' : (e + star e) * (e - star e) - (e - star e) * (e + star e) =
        (-2 : ℂ) • (e * star e - star e * e) := by
      rw [neg_smul, two_smul]
      noncomm_ring
    rw [h1', smul_smul, mul_comm Complex.I]
  rw [sub_eq_zero.mpr hcomm.eq] at hprod
  have hdiff : e * star e - star e * e = 0 := by
    have hne : ((-2 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hinv := congrArg (fun u : B.Alg ↦ ((-2 : ℂ) * Complex.I)⁻¹ • u) hprod.symm
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
    exact hinv
  have heq : s₁ * star s₁ = s₂ * star s₂ := by
    rw [← hes, ← hse]
    exact sub_eq_zero.mp hdiff
  have hleft := congrArg (fun u : B.Alg ↦ star s₁ * u * s₁) heq
  have hl : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
    calc
      star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one]
  have hr : star s₁ * (s₂ * star s₂) * s₁ = 0 := by
    calc
      star s₁ * (s₂ * star s₂) * s₁ = (star s₁ * s₂) * (star s₂ * s₁) := by simp only [mul_assoc]
      _ = 0 := by rw [h12, zero_mul]
  rw [hl, hr] at hleft
  exact one_ne_zero hleft

end BoundedSystem
