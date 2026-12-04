module

public import BoundedSystem.States
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
This module develops inner `*-derivations` for any `BoundedSystem`:

- Inner `*-derivations` `innerDeriv H : x ↦ Complex.I • (H * x - x * H)` satisfying the Leibniz
  rule, star-preservation for self-adjoint `H`, and kernel characterization by commutation.
- Existence of a nonzero self-adjoint inner derivation inside `stateCentralizer ω`
  (`exists_nonzero_innerDeriv`).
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

section UnitaryEvolution

variable {B : BoundedSystem.{u}}

/-- Unitary operator `exp (Complex.I • H)` for a bounded generator `H : B.Alg`. -/
noncomputable def unitaryEvol (H : B.Alg) : B.Alg :=
  NormedSpace.exp (Complex.I • H)

@[simp]
theorem unitaryEvol_zero : unitaryEvol (0 : B.Alg) = 1 := by
  simp [unitaryEvol, NormedSpace.exp_zero]

theorem unitaryEvol_add_of_commute {H₁ H₂ : B.Alg} (h : Commute H₁ H₂) :
    unitaryEvol (H₁ + H₂) = unitaryEvol H₁ * unitaryEvol H₂ := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  unfold unitaryEvol
  rw [smul_add, NormedSpace.exp_add_of_commute ((h.smul_left Complex.I).smul_right Complex.I)]

@[simp]
theorem unitaryEvol_mul_neg (H : B.Alg) : unitaryEvol H * unitaryEvol (-H) = 1 := by
  rw [← unitaryEvol_add_of_commute (Commute.neg_right (Commute.refl H)), add_neg_cancel,
    unitaryEvol_zero]

@[simp]
theorem unitaryEvol_neg_mul (H : B.Alg) : unitaryEvol (-H) * unitaryEvol H = 1 := by
  rw [← unitaryEvol_add_of_commute (Commute.neg_left (Commute.refl H)), neg_add_cancel,
    unitaryEvol_zero]

@[simp]
theorem star_unitaryEvol {H : B.Alg} (hH : IsSelfAdjoint H) :
    star (unitaryEvol H) = unitaryEvol (-H) := by
  unfold unitaryEvol
  rw [star_exp, star_smul, hH.star_eq, Complex.star_def, Complex.conj_I, neg_smul, smul_neg]

theorem star_unitaryEvol_mul_self {H : B.Alg} (hH : IsSelfAdjoint H) :
    star (unitaryEvol H) * unitaryEvol H = 1 := by
  rw [star_unitaryEvol hH, unitaryEvol_neg_mul]

theorem unitaryEvol_mul_star_self {H : B.Alg} (hH : IsSelfAdjoint H) :
    unitaryEvol H * star (unitaryEvol H) = 1 := by
  rw [star_unitaryEvol hH, unitaryEvol_mul_neg]

theorem norm_unitaryEvol {H : B.Alg} (hH : IsSelfAdjoint H) : ‖unitaryEvol H‖ = 1 := by
  have hsq : ‖unitaryEvol H‖ * ‖unitaryEvol H‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, star_unitaryEvol_mul_self hH, norm_one]
  nlinarith [norm_nonneg (unitaryEvol H)]

theorem commute_unitaryEvol_of_commute {H x : B.Alg} (hcomm : Commute H x) :
    Commute (unitaryEvol H) x :=
  (hcomm.smul_left Complex.I).exp_left

theorem unitaryEvol_mem_closed_starSubalgebra {S : StarSubalgebra ℂ B.Alg}
    (hS : IsClosed (S : Set B.Alg)) {H : B.Alg} (hH : H ∈ S) :
    unitaryEvol H ∈ S := by
  let x : B.Alg := Complex.I • H
  have hx : x ∈ S := SMulMemClass.smul_mem _ hH
  have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • x ^ n) (NormedSpace.exp x) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) x).hasSum
  have hpart : ∀ s : Finset ℕ, (∑ n ∈ s, (n.factorial : ℂ)⁻¹ • x ^ n) ∈ S := fun s ↦
    sum_mem fun n _ ↦ SMulMemClass.smul_mem _ (pow_mem hx n)
  exact hS.mem_of_tendsto hhas (Filter.Eventually.of_forall hpart)

theorem unitaryEvol_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH : H ∈ stateCentralizer ω) : unitaryEvol H ∈ stateCentralizer ω :=
  unitaryEvol_mem_closed_starSubalgebra (stateCentralizer_closed ω) hH

theorem unitaryEvol_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (H : B.Alg) :
    Φ (unitaryEvol H) = unitaryEvol (Φ H) := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  have hcont : Continuous Φ :=
    (Φ.toLinearMap.mkContinuous 1 fun x ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le Φ.toNonUnitalStarAlgHom x).continuous
  unfold unitaryEvol
  calc Φ (NormedSpace.exp (Complex.I • H))
      = Φ.toRingHom (NormedSpace.exp (Complex.I • H)) := rfl
    _ = NormedSpace.exp (Φ.toRingHom (Complex.I • H)) := map_exp _ hcont _
    _ = NormedSpace.exp (Complex.I • Φ H) := by
        change NormedSpace.exp (Φ (Complex.I • H)) = _
        rw [map_smul]

/-- Inner Heisenberg `*-automorphism` `x ↦ unitaryEvol H * x * unitaryEvol (-H)`. -/
noncomputable def heisenbergEvol (H : B.Alg) (hH : IsSelfAdjoint H) : B.Alg ≃⋆ₐ[ℂ] B.Alg where
  toFun x := unitaryEvol H * x * unitaryEvol (-H)
  invFun x := unitaryEvol (-H) * x * unitaryEvol H
  left_inv x := by
    calc unitaryEvol (-H) * (unitaryEvol H * x * unitaryEvol (-H)) * unitaryEvol H
        = (unitaryEvol (-H) * unitaryEvol H) * x * (unitaryEvol (-H) * unitaryEvol H) := by
          simp only [mul_assoc]
      _ = x := by rw [unitaryEvol_neg_mul, one_mul, mul_one]
  right_inv x := by
    calc unitaryEvol H * (unitaryEvol (-H) * x * unitaryEvol H) * unitaryEvol (-H)
        = (unitaryEvol H * unitaryEvol (-H)) * x * (unitaryEvol H * unitaryEvol (-H)) := by
          simp only [mul_assoc]
      _ = x := by rw [unitaryEvol_mul_neg, one_mul, mul_one]
  map_mul' x y := by
    calc unitaryEvol H * (x * y) * unitaryEvol (-H)
        = unitaryEvol H * x * (unitaryEvol (-H) * unitaryEvol H) * y * unitaryEvol (-H) := by
          rw [unitaryEvol_neg_mul, mul_one]; simp only [mul_assoc]
      _ = (unitaryEvol H * x * unitaryEvol (-H)) * (unitaryEvol H * y * unitaryEvol (-H)) := by
          simp only [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r x := by rw [mul_smul_comm, smul_mul_assoc]
  map_star' x := by
    simp only [star_mul, star_unitaryEvol hH, star_unitaryEvol hH.neg, neg_neg, mul_assoc]

@[simp]
theorem heisenbergEvol_apply (H : B.Alg) (hH : IsSelfAdjoint H) (x : B.Alg) :
    heisenbergEvol H hH x = unitaryEvol H * x * unitaryEvol (-H) :=
  rfl

/-- Continuous Heisenberg evolution generated by a centralizer self-adjoint element preserves
`ω`. -/
theorem posMap_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (x : B.Alg) :
    ω (heisenbergEvol H hH x) = ω x := by
  have hU_cent : unitaryEvol H ∈ stateCentralizer ω := unitaryEvol_mem_stateCentralizer hH_cent
  calc ω (heisenbergEvol H hH x)
      = ω (unitaryEvol H * (x * unitaryEvol (-H))) := by rw [heisenbergEvol_apply, mul_assoc]
    _ = ω ((x * unitaryEvol (-H)) * unitaryEvol H) := hU_cent (x * unitaryEvol (-H))
    _ = ω x := by rw [mul_assoc, unitaryEvol_neg_mul, mul_one]

/-- Any isometry `s` carrying KMS modular weight `(2 : ℂ)⁻¹` (`ω (s * y) = (2 : ℂ)⁻¹ * ω (y * s)`)
in a normalized state lies outside the equilibrium subalgebra `stateCentralizer ω`. -/
theorem not_mem_stateCentralizer_of_kms_shift {ω : B.Alg →ₚ[ℂ] ℂ} {s : B.Alg}
    (h1 : ω 1 = 1) (hs : star s * s = 1)
    (hkms : ∀ y : B.Alg, ω (s * y) = ((1 + 1 : ℂ)⁻¹) * ω (y * s)) :
    s ∉ stateCentralizer ω := by
  intro hcent
  have hA : ω (s * star s) = 1 := by rw [hcent (star s), hs, h1]
  have hB : ω (s * star s) = (1 + 1 : ℂ)⁻¹ := by
    rw [hkms (star s), hs, h1, mul_one]
  rw [hA] at hB
  norm_num at hB

end UnitaryEvolution

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a normalized state `ω` and self-adjoint centralizer elements `H, X` with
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

/-- Every normalized state `ω` on a `BoundedSystem` has a proper centralizer
(`∃ x : B.Alg, x ∉ stateCentralizer ω`), forcing nontrivial modular thermal time. -/
theorem exists_not_mem_stateCentralizer (ω : B.Alg →ₚ[ℂ] ℂ) (h1 : ω 1 = 1) :
    ∃ x : B.Alg, x ∉ stateCentralizer ω := by
  by_contra h
  push Not at h
  exact B.not_exists_tracial_linearMap ⟨posMapCLM ω, h1, fun x y ↦ h x y⟩

end BoundedSystem
