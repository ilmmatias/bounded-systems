module

public import BoundedSystem.System
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
This module develops inner `*-derivations` and unitary Heisenberg automorphisms for any
`BoundedSystem`:

- Inner `*-derivations` `innerDeriv H : x ↦ Complex.I • (H * x - x * H)`.
- Unitary exponential `unitaryEvol H = exp (Complex.I • H)` and inner Heisenberg `*-automorphism`
  `heisenbergEvol H hH : B.Alg ≃⋆ₐ[ℂ] B.Alg`.
- Nonzero inner derivation witness `exists_nonzero_innerDeriv` built from the Klein-4 nilpotent
  splitting.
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

theorem innerDeriv_one (H : B.Alg) : innerDeriv H 1 = 0 := by
  simp [innerDeriv]

@[simp]
theorem innerDeriv_self (H : B.Alg) : innerDeriv H H = 0 := by
  simp [innerDeriv]

theorem innerDeriv_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (H : B.Alg) :
    Φ.toLinearMap.comp (innerDeriv H) = (innerDeriv (Φ H)).comp Φ.toLinearMap := by
  ext x
  change Φ (Complex.I • (H * x - x * H)) = Complex.I • (Φ H * Φ x - Φ x * Φ H)
  rw [map_smul, map_sub, map_mul, map_mul]

end InnerDerivations

section UnitaryEvolution

variable {B : BoundedSystem.{u}}

/-- Unitary exponential `exp (Complex.I • H)` for `H : B.Alg`. -/
noncomputable def unitaryEvol (H : B.Alg) : B.Alg :=
  NormedSpace.exp (Complex.I • H)

@[simp]
theorem unitaryEvol_zero : unitaryEvol (0 : B.Alg) = 1 := by
  simp [unitaryEvol, NormedSpace.exp_zero]

theorem unitaryEvol_mul_neg (H : B.Alg) : unitaryEvol H * unitaryEvol (-H) = 1 := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  unfold unitaryEvol
  rw [← NormedSpace.exp_add_of_commute (by
    show Commute (Complex.I • H) (Complex.I • (-H))
    exact ((Commute.refl H).neg_right).smul_left _ |>.smul_right _),
    ← smul_add, add_neg_cancel, smul_zero, NormedSpace.exp_zero]

/-- `unitaryEvol (-H) * unitaryEvol H = 1`. -/
theorem unitaryEvol_neg_mul (H : B.Alg) : unitaryEvol (-H) * unitaryEvol H = 1 := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  unfold unitaryEvol
  rw [← NormedSpace.exp_add_of_commute (by
    show Commute (Complex.I • (-H)) (Complex.I • H)
    exact ((Commute.refl H).neg_left).smul_left _ |>.smul_right _),
    ← smul_add, neg_add_cancel, smul_zero, NormedSpace.exp_zero]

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

theorem unitaryEvol_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (H : B.Alg) :
    Φ (unitaryEvol H) = unitaryEvol (Φ H) := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  have hcont : Continuous Φ := (starAlgHomCLM Φ).continuous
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

end UnitaryEvolution

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a nilpotent element `e` whose self-adjoint elements `symGenOf e` and `fluxGenOf e`
satisfy `innerDeriv (symGenOf e) (fluxGenOf e) ≠ 0`. -/
theorem exists_nonzero_innerDeriv :
    ∃ e : B.Alg,
      IsSelfAdjoint (symGenOf e) ∧ IsSelfAdjoint (fluxGenOf e) ∧
      innerDeriv (symGenOf e) (fluxGenOf e) ≠ 0 := by
  rcases B.exists_klein4_nilpotent_splitting with
    ⟨e, _, _, _, hinv, hmul, hsum, hP0, _, _, _, _, _, _, _, _, _⟩
  have hee : e * e = 0 := by
    have h1 : (1 : B.Alg) - e * e = 1 := by
      calc (1 : B.Alg) - e * e = (1 - e) * (1 + e) := by noncomm_ring
        _ = (1 - e) * Ring.inverse (1 - e) := by rw [hinv]
        _ = 1 := hmul
    exact sub_eq_self.mp h1
  refine ⟨e, isSelfAdjoint_symGenOf e, isSelfAdjoint_fluxGenOf e, ?_⟩
  intro h0
  have hcomm : Commute (symGenOf e) (fluxGenOf e) := by
    change Complex.I • (symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e) = 0 at h0
    have hsub : symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e = 0 :=
      (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    exact sub_eq_zero.mp hsub
  have hprod : symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e =
      ((-2 : ℂ) * Complex.I) • (e * star e - star e * e) := by
    rw [symGenOf, fluxGenOf, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have h1' : (e + star e) * (e - star e) - (e - star e) * (e + star e) =
        (-2 : ℂ) • (e * star e - star e * e) := by
      rw [neg_smul, two_smul]; noncomm_ring
    rw [h1', smul_smul, mul_comm Complex.I]
  rw [sub_eq_zero.mpr hcomm.eq] at hprod
  have hdiff : e * star e - star e * e = 0 := by
    have hne : ((-2 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hinv := congrArg (fun u : B.Alg ↦ ((-2 : ℂ) * Complex.I)⁻¹ • u) hprod.symm
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
    exact hinv
  have heq : e * star e = star e * e := sub_eq_zero.mp hdiff
  have hPQ : (e * star e) * (star e * e) = 0 := by
    calc (e * star e) * (star e * e) = e * star (e * e) * e := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hee, star_zero, mul_zero, zero_mul]
  have hPsq : (e * star e) * (e * star e) = e * star e := by
    calc (e * star e) * (e * star e) = (e * star e) * (1 - star e * e) := by
          rw [eq_sub_of_add_eq hsum]
      _ = e * star e - (e * star e) * (star e * e) := by rw [mul_sub, mul_one]
      _ = e * star e := by rw [hPQ, sub_zero]
  have hPzero : e * star e = 0 := by
    calc e * star e = (e * star e) * (e * star e) := hPsq.symm
      _ = (e * star e) * (star e * e) := by nth_rw 2 [heq]
      _ = 0 := hPQ
  exact hP0 hPzero

end BoundedSystem
