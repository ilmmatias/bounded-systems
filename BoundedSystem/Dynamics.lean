module

public import BoundedSystem.System
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
This module develops inner `*-derivations`, holomorphic exponentials, and unitary Heisenberg
automorphisms for any `BoundedSystem`:

- Inner `*-derivations` `innerDeriv H : x ↦ Complex.I • (H * x - x * H)`.
- Holomorphic exponential `holoEvol H = exp (-H)` and coupled KMS factorization
  `holoEvol (S H + Complex.I • T H) = holoEvol (S H) * unitaryEvol (-T H)` for commuting dissipative
  and gauge parts (`holoEvol_kms_factor`).
- Unitary exponential `unitaryEvol H = exp (Complex.I • H)`, group composition for commuting
  generators (`unitaryEvol_add_of_commute`), and inner Heisenberg `*-automorphism`
  `heisenbergEvol H hH : B.Alg ≃⋆ₐ[ℂ] B.Alg`.
- Normality characterization `innerDeriv (symGenOf e) (fluxGenOf e) = 0 ↔ e * star e = star e * e`
  (`innerDeriv_symGenOf_fluxGenOf_eq_zero_iff`).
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

section HolomorphicAndUnitaryEvolution

variable {B : BoundedSystem.{u}}

/-- Holomorphic exponential `exp (-H)`. -/
noncomputable def holoEvol (H : B.Alg) : B.Alg :=
  NormedSpace.exp (-H)

@[simp]
theorem holoEvol_zero : holoEvol (0 : B.Alg) = 1 := by
  simp [holoEvol, NormedSpace.exp_zero]

/-- Semigroup law for commuting operator images `S H` and `T H`. -/
theorem holoEvol_add_of_commute (S T : B.Alg →L[ℂ] B.Alg) {H : B.Alg}
    (hcomm : Commute (S H) (T H)) :
    holoEvol (S H + T H) = holoEvol (S H) * holoEvol (T H) := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  unfold holoEvol
  rw [neg_add, NormedSpace.exp_add_of_commute hcomm.neg_left.neg_right]

theorem holoEvol_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (H : B.Alg) :
    Φ (holoEvol H) = holoEvol (Φ H) := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  have hcont : Continuous Φ := (starAlgHomCLM Φ).continuous
  unfold holoEvol
  calc Φ (NormedSpace.exp (-H))
      = Φ.toRingHom (NormedSpace.exp (-H)) := rfl
    _ = NormedSpace.exp (Φ.toRingHom (-H)) := map_exp _ hcont _
    _ = NormedSpace.exp (-Φ H) := by change NormedSpace.exp (Φ (-H)) = _; rw [map_neg]

/-- Unitary exponential `exp (Complex.I • H)`. -/
noncomputable def unitaryEvol (H : B.Alg) : B.Alg :=
  holoEvol (-(Complex.I • H))

@[simp]
theorem unitaryEvol_zero : unitaryEvol (0 : B.Alg) = 1 := by
  simp [unitaryEvol]

/-- `holoEvol (S H + Complex.I • T H)` factors into the dissipative exponential `holoEvol (S H)` and
the unitary rotation `unitaryEvol (-T H)` whenever `S H` and `T H` commute. -/
theorem holoEvol_kms_factor (S T : B.Alg →L[ℂ] B.Alg) {H : B.Alg}
    (hcomm : Commute (S H) (T H)) :
    holoEvol (S H + Complex.I • T H) = holoEvol (S H) * unitaryEvol (-T H) := by
  have h := holoEvol_add_of_commute S (Complex.I • T) (H := H) (hcomm.smul_right Complex.I)
  change holoEvol (S H + Complex.I • T H) = holoEvol (S H) * holoEvol (Complex.I • T H) at h
  rw [h]
  congr 1
  unfold unitaryEvol
  rw [smul_neg, neg_neg]

/-- Group law for commuting generators `S H` and `T H`. -/
theorem unitaryEvol_add_of_commute (S T : B.Alg →L[ℂ] B.Alg) {H : B.Alg}
    (hcomm : Commute (S H) (T H)) :
    unitaryEvol (S H + T H) = unitaryEvol (S H) * unitaryEvol (T H) := by
  unfold unitaryEvol
  rw [smul_add, neg_add]
  have h := holoEvol_add_of_commute (-(Complex.I • S)) (-(Complex.I • T)) (H := H)
    ((hcomm.smul_left Complex.I).smul_right Complex.I |>.neg_left.neg_right)
  simpa only [neg_apply, smul_apply] using h

theorem unitaryEvol_mul_neg (H : B.Alg) : unitaryEvol H * unitaryEvol (-H) = 1 := by
  have h := unitaryEvol_add_of_commute (1 : B.Alg →L[ℂ] B.Alg) (-1 : B.Alg →L[ℂ] B.Alg) (H := H)
    ((Commute.refl H).neg_right)
  change unitaryEvol (H + -H) = unitaryEvol H * unitaryEvol (-H) at h
  rw [← h, add_neg_cancel, unitaryEvol_zero]

theorem unitaryEvol_neg_mul (H : B.Alg) : unitaryEvol (-H) * unitaryEvol H = 1 := by
  have h := unitaryEvol_add_of_commute (-1 : B.Alg →L[ℂ] B.Alg) (1 : B.Alg →L[ℂ] B.Alg) (H := H)
    ((Commute.refl H).neg_left)
  change unitaryEvol (-H + H) = unitaryEvol (-H) * unitaryEvol H at h
  rw [← h, neg_add_cancel, unitaryEvol_zero]

@[simp]
theorem star_unitaryEvol {H : B.Alg} (hH : IsSelfAdjoint H) :
    star (unitaryEvol H) = unitaryEvol (-H) := by
  unfold unitaryEvol holoEvol
  rw [neg_neg, star_exp, star_smul, hH.star_eq, Complex.star_def, Complex.conj_I, neg_smul,
    smul_neg, neg_neg]

theorem star_unitaryEvol_mul_self {H : B.Alg} (hH : IsSelfAdjoint H) :
    star (unitaryEvol H) * unitaryEvol H = 1 := by
  rw [star_unitaryEvol hH, unitaryEvol_neg_mul]

theorem unitaryEvol_mul_star_self {H : B.Alg} (hH : IsSelfAdjoint H) :
    unitaryEvol H * star (unitaryEvol H) = 1 := by
  rw [star_unitaryEvol hH, unitaryEvol_mul_neg]

theorem unitaryEvol_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (H : B.Alg) :
    Φ (unitaryEvol H) = unitaryEvol (Φ H) := by
  unfold unitaryEvol
  rw [holoEvol_starAlgHom, map_neg, map_smul]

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

/-- `holoEvol V * holoEvol (-V) = 1`. -/
theorem holoEvol_mul_neg (V : B.Alg) : holoEvol V * holoEvol (-V) = 1 := by
  have h := holoEvol_add_of_commute (1 : B.Alg →L[ℂ] B.Alg) (-1 : B.Alg →L[ℂ] B.Alg)
    ((Commute.refl V).neg_right)
  change holoEvol (V + -V) = holoEvol V * holoEvol (-V) at h
  rw [add_neg_cancel, holoEvol_zero] at h
  exact h.symm

/-- `holoEvol (-V) * holoEvol V = 1`. -/
theorem holoEvol_neg_mul (V : B.Alg) : holoEvol (-V) * holoEvol V = 1 := by
  simpa [neg_neg] using holoEvol_mul_neg (-V)

/-- The ring inverse of `holoEvol V` is `holoEvol (-V)`. -/
theorem ringInverse_holoEvol (V : B.Alg) : Ring.inverse (holoEvol V) = holoEvol (-V) :=
  Ring.inverse_unit ⟨holoEvol V, holoEvol (-V), holoEvol_mul_neg V, holoEvol_neg_mul V⟩

end HolomorphicAndUnitaryEvolution

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- For any `e : B.Alg`, `innerDeriv (symGenOf e) (fluxGenOf e) = 0` if and only if `e` is normal
(`e * star e = star e * e`). -/
theorem innerDeriv_symGenOf_fluxGenOf_eq_zero_iff (e : B.Alg) :
    innerDeriv (symGenOf e) (fluxGenOf e) = 0 ↔ e * star e = star e * e := by
  have hprod : symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e =
      ((-2 : ℂ) * Complex.I) • (e * star e - star e * e) := by
    rw [symGenOf, fluxGenOf, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have h1' : (e + star e) * (e - star e) - (e - star e) * (e + star e) =
        (-2 : ℂ) • (e * star e - star e * e) := by
      rw [neg_smul, two_smul]; noncomm_ring
    rw [h1', smul_smul, mul_comm Complex.I]
  have hne : ((-2 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  constructor
  · intro h0
    change Complex.I • (symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e) = 0 at h0
    have hsub : symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e = 0 :=
      (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    rw [hsub] at hprod
    exact sub_eq_zero.mp ((smul_eq_zero.mp hprod.symm).resolve_left hne)
  · intro hnorm
    change Complex.I • (symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e) = 0
    rw [hprod, hnorm, sub_self, smul_zero, smul_zero]

end BoundedSystem
