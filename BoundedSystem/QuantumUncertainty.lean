module

public import BoundedSystem.DoobSchur

/-!
This module derives dispersion and Robertson-Schrödinger uncertainty inequalities for any
`BoundedSystem`:

- Dispersion `opDispersion E x = E (star x * x) - E (star x) * E x` and its `*-endomorphism`
  covariance (`opDispersion_starAlgHom`).
- For any Kadison-Schwarz map `E`, any linear operator `T`, and any centered self-adjoint pair
  `(x, T x)` (`E x = 0`, `E (T x) = 0`),
  `0 ≤ opDispersion E x + opDispersion E (T x) + Complex.I • E (adOp x (T x))`, coupling the
  dispersions to the commutator `adOp x (T x)`.
-/

@[expose] public section

open scoped ComplexOrder
open BoundedSystem

universe u

section QuantumUncertainty

variable {B : BoundedSystem.{u}}

/-- Dispersion `E (star x * x) - E (star x) * E x` for a linear operator `E`. -/
def opDispersion (E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  E (star x * x) - E (star x) * E x

theorem opDispersion_one {E : B.Alg →L[ℂ] B.Alg} (hE1 : E 1 = 1) :
    opDispersion E 1 = 0 := by
  simp [opDispersion, hE1]

/-- Covariance of `opDispersion` under a `*-endomorphism` `Φ` intertwining `E` and `E'`. -/
theorem opDispersion_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {E E' : B.Alg →L[ℂ] B.Alg}
    (hE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E) (x : B.Alg) :
    opDispersion E' (Φ x) = Φ (opDispersion E x) := by
  have hE' : ∀ a : B.Alg, E' (Φ a) = Φ (E a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hE
  unfold opDispersion
  rw [← map_star Φ, ← map_mul Φ, hE' (star x * x), hE' (star x), hE' x, map_sub Φ, map_mul Φ]

/-- For any `*-preserving` idempotent Kadison-Schwarz projection `E`, any `*-preserving` operator
`T` preserving `ker E` (`E ∘ T ∘ (1 - E) = 0`), and any self-adjoint element `x`, the centered pair
`((1 - E) x, T ((1 - E) x))` satisfies the Robertson-Schrödinger commutator uncertainty
inequality. -/
theorem opDispersion_commutator_uncertainty {E T : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0) (hEstar : IsStarPreserving E) (hKS : IsKadisonSchwarz E)
    (hTstar : IsStarPreserving T) (hET : E.comp (T.comp (1 - E)) = 0)
    {x : B.Alg} (hx : IsSelfAdjoint x) :
    (0 : B.Alg) ≤
      opDispersion E ((1 - E) x) + opDispersion E (T ((1 - E) x)) +
        Complex.I • E (adOp ((1 - E) x) (T ((1 - E) x))) := by
  set y : B.Alg := (1 - E) x
  have hy : IsSelfAdjoint y := by
    change star (x - E x) = x - E x
    rw [star_sub, hx.star_eq, ← hEstar x, hx.star_eq]
  have hTy : IsSelfAdjoint (T y) := by
    change star (T y) = T y
    rw [← hTstar y, hy.star_eq]
  have hEy : E y = 0 := congrArg (fun S : B.Alg →L[ℂ] B.Alg ↦ S x) hE
  have hETy : E (T y) = 0 := congrArg (fun S : B.Alg →L[ℂ] B.Alg ↦ S x) hET
  let z : B.Alg := y + Complex.I • T y
  have hEz : E z = 0 := by
    dsimp only [z]; rw [map_add, map_smul, hEy, hETy, smul_zero, add_zero]
  have hstarz : star z = y - Complex.I • T y := by
    dsimp only [z]
    rw [star_add, star_smul, hy.star_eq, hTy.star_eq, Complex.star_def, Complex.conj_I, neg_smul,
      sub_eq_add_neg]
  have hEsz : E (star z) = 0 := by
    rw [hstarz, map_sub, map_smul, hEy, hETy, smul_zero, sub_zero]
  have hdisp_z : (0 : B.Alg) ≤ E (star z * z) := by
    have h0 : (0 : B.Alg) ≤ E (star z * z) - E (star z) * E z := sub_nonneg.mpr (hKS z)
    rwa [hEsz, hEz, mul_zero, sub_zero] at h0
  have hprod : star z * z =
      star y * y + star (T y) * T y + Complex.I • adOp y (T y) := by
    rw [hstarz, hy.star_eq, hTy.star_eq]
    dsimp only [z]
    change (y - Complex.I • T y) * (y + Complex.I • T y) =
      y * y + T y * T y + Complex.I • (y * T y - T y * y)
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_one_smul, smul_sub]
    abel
  have hdisp_y : opDispersion E y = E (star y * y) := by
    unfold opDispersion; rw [hy.star_eq, hEy, mul_zero, sub_zero]
  have hdisp_Ty : opDispersion E (T y) = E (star (T y) * T y) := by
    unfold opDispersion; rw [hTy.star_eq, hETy, mul_zero, sub_zero]
  rw [hprod, map_add, map_add, map_smul] at hdisp_z
  rwa [hdisp_y, hdisp_Ty]

/-- An operator `T` has central range when `adOp (T a) = 0` for all `a : B.Alg`. -/
def IsCentralRange (T : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ a : B.Alg, adOp (T a) = 0

/-- Because `B.Alg` has trivial center (`B.trivial_center`), any operator `T` with central range
maps into scalar multiples of `1`, so its dispersion `opDispersion E (T x)` vanishes identically
under every unital operator `E` (`E 1 = 1`). -/
theorem opDispersion_eq_zero_of_centralRange {E T : B.Alg →L[ℂ] B.Alg} (hE1 : E 1 = 1)
    (hT : IsCentralRange T) (x : B.Alg) :
    opDispersion E (T x) = 0 := by
  obtain ⟨ψ, _, hψ_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hψ1 : ψ 1 = 1 := by simpa using hψ_one
  have hxc : T x = ψ (T x) • (1 : B.Alg) := (B.trivial_center (T x) ψ hψ1).mp (hT x)
  unfold opDispersion
  rw [hxc, star_smul, star_one, smul_mul_smul_comm, mul_one, map_smul, map_smul, map_smul, hE1,
    smul_mul_smul_comm, mul_one, sub_self]

/-- Every `BoundedSystem` has a nonzero central-range operator `T : B.Alg →L[ℂ] B.Alg`
(`IsCentralRange T` and `T x ≠ 0`). -/
theorem exists_centralRange_nontrivial :
    ∃ (T : B.Alg →L[ℂ] B.Alg) (x : B.Alg), IsCentralRange T ∧ T x ≠ 0 := by
  obtain ⟨ω, _, hω_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hω1 : ω 1 = 1 := by simpa using hω_one
  let T : B.Alg →L[ℂ] B.Alg := ω.smulRight (1 : B.Alg)
  refine ⟨T, 1, fun y ↦ ?_, ?_⟩
  · exact (B.trivial_center (T y) ω hω1).mpr (by
      change ω y • (1 : B.Alg) = ω (ω y • (1 : B.Alg)) • (1 : B.Alg)
      rw [map_smul, hω1, smul_eq_mul, mul_one])
  · change ω 1 • (1 : B.Alg) ≠ 0
    rw [hω1, one_smul]
    exact one_ne_zero

end QuantumUncertainty
