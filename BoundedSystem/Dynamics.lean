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
  generators (`unitaryEvol_add_of_commute`, `heisenbergEvol_add_of_commute`), and inner Heisenberg
  `*-automorphism` `heisenbergEvol H hH : B.Alg ≃⋆ₐ[ℂ] B.Alg`.
- Nonzero inner derivation witness `exists_nonzero_innerDeriv`.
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

/-- Holomorphic exponential `exp (-H)` for `H : B.Alg`. -/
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

/-- Unitary exponential `exp (Complex.I • H)` for `H : B.Alg`. -/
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

/-- Group law for Heisenberg automorphisms of commuting self-adjoint generators `S H` and `T H`. -/
theorem heisenbergEvol_add_of_commute (S T : B.Alg →L[ℂ] B.Alg) {H : B.Alg}
    (hS : IsSelfAdjoint (S H)) (hT : IsSelfAdjoint (T H)) (hcomm : Commute (S H) (T H)) :
    (heisenbergEvol (T H) hT).trans (heisenbergEvol (S H) hS) =
      heisenbergEvol (S H + T H) (hS.add hT) := by
  ext x
  change unitaryEvol (S H) * (unitaryEvol (T H) * x * unitaryEvol (-T H)) * unitaryEvol (-S H) =
    unitaryEvol (S H + T H) * x * unitaryEvol (-(S H + T H))
  have h1 := unitaryEvol_add_of_commute S T hcomm
  have h2 := unitaryEvol_add_of_commute (-T) (-S) (hcomm.symm.neg_left.neg_right)
  change unitaryEvol (-T H + -S H) = unitaryEvol (-T H) * unitaryEvol (-S H) at h2
  have hneg : -(S H + T H) = -T H + -S H := by abel
  rw [h1, hneg, h2]
  simp only [mul_assoc]

end HolomorphicAndUnitaryEvolution

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits an element `e` whose self-adjoint symmetric and flux parts satisfy
`innerDeriv (symGenOf e) (fluxGenOf e) ≠ 0`. -/
theorem exists_nonzero_innerDeriv :
    ∃ e : B.Alg,
      IsSelfAdjoint (symGenOf e) ∧ IsSelfAdjoint (fluxGenOf e) ∧
      innerDeriv (symGenOf e) (fluxGenOf e) ≠ 0 := by
  rcases B.exists_not_commute with ⟨a, ha⟩
  have hne_ab : ∃ b : B.Alg, a * b ≠ b * a := by
    by_contra h; push Not at h
    exact ha (ContinuousLinearMap.ext fun b ↦ sub_eq_zero.mpr (h b))
  rcases hne_ab with ⟨b, hab⟩
  by_contra h
  push Not at h
  have hnormal : ∀ x : B.Alg, x * star x = star x * x := fun x ↦ by
    have h0 := h x (isSelfAdjoint_symGenOf x) (isSelfAdjoint_fluxGenOf x)
    change Complex.I • (symGenOf x * fluxGenOf x - fluxGenOf x * symGenOf x) = 0 at h0
    have hsub : symGenOf x * fluxGenOf x - fluxGenOf x * symGenOf x = 0 :=
      (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    have hprod : symGenOf x * fluxGenOf x - fluxGenOf x * symGenOf x =
        ((-2 : ℂ) * Complex.I) • (x * star x - star x * x) := by
      rw [symGenOf, fluxGenOf, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      have h1' : (x + star x) * (x - star x) - (x - star x) * (x + star x) =
          (-2 : ℂ) • (x * star x - star x * x) := by
        rw [neg_smul, two_smul]; noncomm_ring
      rw [h1', smul_smul, mul_comm Complex.I]
    rw [hsub] at hprod
    have hne : ((-2 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact sub_eq_zero.mp ((smul_eq_zero.mp hprod.symm).resolve_left hne)
  have hsa_comm : ∀ u v : B.Alg, IsSelfAdjoint u → IsSelfAdjoint v → u * v = v * u := by
    intro u v hu hv
    have hn := hnormal (u + Complex.I • v)
    have hst : star (u + Complex.I • v) = u - Complex.I • v := by
      rw [star_add, star_smul, hu.star_eq, hv.star_eq, Complex.star_def, Complex.conj_I, neg_smul,
        sub_eq_add_neg]
    rw [hst] at hn
    have h1 : (u + Complex.I • v) * (u - Complex.I • v) -
        (u - Complex.I • v) * (u + Complex.I • v) =
        ((-2 : ℂ) * Complex.I) • (u * v - v * u) := by
      have hexp : (u + Complex.I • v) * (u - Complex.I • v) -
          (u - Complex.I • v) * (u + Complex.I • v) =
          (-2 : ℂ) • (Complex.I • (u * v - v * u)) := by
        rw [neg_smul, two_smul]
        simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
          smul_add]
        abel
      rw [hexp, smul_smul]
    rw [sub_eq_zero.mpr hn] at h1
    have hne : ((-2 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1.symm).resolve_left hne)
  have hdecomp : ∀ x : B.Alg,
      x = ((2 : ℂ)⁻¹) • symGenOf x - ((2 : ℂ)⁻¹ * Complex.I) • fluxGenOf x := fun x ↦ by
    rw [symGenOf, fluxGenOf, smul_smul, smul_add, smul_sub]
    have hI2 : (2 : ℂ)⁻¹ * Complex.I * Complex.I = -(2 : ℂ)⁻¹ := by
      rw [mul_assoc, Complex.I_mul_I]; ring
    rw [hI2, neg_smul, neg_smul]
    have hadd : ((2 : ℂ)⁻¹ • x + (2 : ℂ)⁻¹ • star x) -
        (-((2 : ℂ)⁻¹ • x) - -((2 : ℂ)⁻¹ • star x)) = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • x := by
      rw [add_smul]; abel
    rw [hadd, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
  have ha1 := isSelfAdjoint_symGenOf a
  have ha2 := isSelfAdjoint_fluxGenOf a
  have hb1 := isSelfAdjoint_symGenOf b
  have hb2 := isSelfAdjoint_fluxGenOf b
  have c11 := hsa_comm _ _ ha1 hb1
  have c12 := hsa_comm _ _ ha1 hb2
  have c21 := hsa_comm _ _ ha2 hb1
  have c22 := hsa_comm _ _ ha2 hb2
  apply hab
  rw [hdecomp a, hdecomp b]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, c11, c12, c21, c22, smul_sub,
    smul_smul]
  ring_nf
  abel

end BoundedSystem
