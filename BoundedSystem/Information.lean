module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet

/-!
This module constructs pinching and refinement conditional expectation channels on a
`BoundedSystem`:

- `projPinchPosMap Φ hP` (`x ↦ star P * x * P + star (Φ P) * x * Φ P`) is a unital positive channel
  preserving any state whose centralizer contains `P` when `P + Φ P = 1`.
- `refinePinchPosMap Φ hP E` (`x ↦ star P * E x * P + star (Φ P) * x * Φ P`) refines a channel `E`
  inside the corner `P`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralInformation

variable {B : BoundedSystem.{u}}

/-- Positive pinching channel `x ↦ star P * x * P + star (Φ P) * x * Φ P` for a projection `P` and
`*-automorphism` `Φ`. -/
def projPinchPosMap (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P : B.Alg} (_hP : IsProjection P) :
    B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap :=
    { toFun := fun x ↦ star P * x * P + star (Φ P) * x * Φ P
      map_add' := fun x y ↦ by simp only [mul_add, add_mul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add] }
  monotone' := fun x y hxy ↦ by
    have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hsub
    rcases hsub with ⟨w, hw⟩
    have h1 : (0 : B.Alg) ≤ star P * (y - x) * P := by
      have h : star P * (y - x) * P = star (w * P) * (w * P) := by
        rw [hw, star_mul]; simp only [mul_assoc]
      rw [h]; exact star_mul_self_nonneg _
    have h2 : (0 : B.Alg) ≤ star (Φ P) * (y - x) * Φ P := by
      have h : star (Φ P) * (y - x) * Φ P = star (w * Φ P) * (w * Φ P) := by
        rw [hw, star_mul]; simp only [mul_assoc]
      rw [h]; exact star_mul_self_nonneg _
    have hd : (star P * y * P + star (Φ P) * y * Φ P) - (star P * x * P + star (Φ P) * x * Φ P) =
        star P * (y - x) * P + star (Φ P) * (y - x) * Φ P := by
      simp only [mul_sub, sub_mul]; abel
    change star P * x * P + star (Φ P) * x * Φ P ≤ star P * y * P + star (Φ P) * y * Φ P
    exact sub_nonneg.mp (by rw [hd]; exact add_nonneg h1 h2)

/-- `projPinchPosMap Φ hP` is unital whenever `P + Φ P = 1`. -/
theorem projPinchPosMap_one (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P : B.Alg} (hP : IsProjection P)
    (hsum : P + Φ P = 1) :
    projPinchPosMap Φ hP 1 = 1 := by
  change star P * 1 * P + star (Φ P) * 1 * Φ P = 1
  rw [mul_one, mul_one, hP.1, ← map_star, ← map_mul, hP.1, hsum]

/-- Positive refinement channel `x ↦ star P * E x * P + star (Φ P) * x * Φ P` applying `E` inside
`P`. -/
def refinePinchPosMap (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P : B.Alg} (hP : IsProjection P)
    (E : B.Alg →ₚ[ℂ] B.Alg) : B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap :=
    { toFun := fun x ↦ star P * E x * P + star (Φ P) * x * Φ P
      map_add' := fun x y ↦ by simp only [map_add, mul_add, add_mul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, map_smul, mul_smul_comm, smul_mul_assoc, smul_add] }
  monotone' := fun x y hxy ↦ by
    have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
    have hEsub : (0 : B.Alg) ≤ E (y - x) := by
      have := E.monotone hxy; rw [map_sub]; exact sub_nonneg.mpr this
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hEsub hsub
    rcases hEsub with ⟨v, hv⟩
    rcases hsub with ⟨w, hw⟩
    have h1 : (0 : B.Alg) ≤ star P * E (y - x) * P := by
      have h : star P * E (y - x) * P = star (v * P) * (v * P) := by
        rw [hv, star_mul, hP.2.star_eq]; simp only [mul_assoc]
      rw [h]; exact star_mul_self_nonneg _
    have h2 : (0 : B.Alg) ≤ star (Φ P) * (y - x) * Φ P := by
      have h : star (Φ P) * (y - x) * Φ P = star (w * Φ P) * (w * Φ P) := by
        rw [hw, star_mul]; simp only [mul_assoc]
      rw [h]; exact star_mul_self_nonneg _
    have hd : (star P * E y * P + star (Φ P) * y * Φ P) -
        (star P * E x * P + star (Φ P) * x * Φ P) =
        star P * E (y - x) * P + star (Φ P) * (y - x) * Φ P := by
      simp only [map_sub, mul_sub, sub_mul]; abel
    change star P * E x * P + star (Φ P) * x * Φ P ≤ star P * E y * P + star (Φ P) * y * Φ P
    exact sub_nonneg.mp (by rw [hd]; exact add_nonneg h1 h2)

/-- `refinePinchPosMap Φ hP E` is unital when `E 1 = 1` and `P + Φ P = 1`. -/
theorem refinePinchPosMap_one (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P : B.Alg} (hP : IsProjection P)
    (hsum : P + Φ P = 1) {E : B.Alg →ₚ[ℂ] B.Alg} (hE1 : E 1 = 1) :
    refinePinchPosMap Φ hP E 1 = 1 := by
  change star P * E 1 * P + star (Φ P) * 1 * Φ P = 1
  rw [hE1, mul_one, mul_one, hP.1, ← map_star, ← map_mul, hP.1, hsum]

end GeneralInformation
