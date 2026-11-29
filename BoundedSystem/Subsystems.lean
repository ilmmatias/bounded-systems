module

public import BoundedSystem.Dynamics

/-!
This module formalizes algebraic projections and subsystem compression defects on a `*-ring` and
on `B.Alg`:

- `IsProjection P` (`P * P = P ∧ IsSelfAdjoint P`) and orthogonal complement `1 - P`.
- Compression defect identity for any isometry `U`:
  `P - (P * U * P)† * (P * U * P) = ((1 - P) * U * P)† * ((1 - P) * U * P)`.
- In any C⋆-algebra, `P * U * P` is isometric on `P` if and only if `(1 - P) * U * P = 0`.
- When `B.fwd = 0`, all elements of `B.Alg` commute.
-/

@[expose] public section

universe u

section AlgebraicProjections

variable {A : Type*} [Ring A] [StarRing A]

/-- An algebraic orthogonal projection `P` in a `*-ring`: `P * P = P` and `star P = P`. -/
def IsProjection (P : A) : Prop :=
  P * P = P ∧ IsSelfAdjoint P

theorem IsProjection.complement {P : A} (hP : IsProjection P) : IsProjection (1 - P) := by
  refine ⟨?_, ?_⟩
  · calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P - P + P := by rw [hP.1]
      _ = 1 - P := by abel
  · change star (1 - P) = 1 - P
    rw [star_sub, star_one, hP.2.star_eq]

theorem IsProjection.mul_complement {P : A} (hP : IsProjection P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.1, sub_self]

theorem IsProjection.complement_mul {P : A} (hP : IsProjection P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.1, sub_self]

theorem projection_compression_defect {P U : A} (hP : IsProjection P) (hU : star U * U = 1) :
    P - star (P * U * P) * (P * U * P) = star ((1 - P) * U * P) * ((1 - P) * U * P) := by
  have hPc := hP.complement
  have h1 : star (P * U * P) * (P * U * P) = P * star U * P * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc P P, hP.1]
  have h2 : star ((1 - P) * U * P) * ((1 - P) * U * P) = P * star U * (1 - P) * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq, hPc.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc (1 - P) (1 - P), hPc.1]
  rw [h1, h2]
  calc
    P - P * star U * P * U * P
      = P * (star U * U) * P - P * star U * P * U * P := by rw [hU, mul_one, hP.1]
    _ = P * star U * (1 - P) * U * P := by noncomm_ring

theorem projection_compression_isometric_iff {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    {P U : R} (hP : IsProjection P) (hU : star U * U = 1) :
    star (P * U * P) * (P * U * P) = P ↔ (1 - P) * U * P = 0 := by
  constructor
  · intro hiso
    have hdef := projection_compression_defect hP hU
    rw [hiso, sub_self] at hdef
    have hnorm : ‖(1 - P) * U * P‖ * ‖(1 - P) * U * P‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, ← hdef, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
  · intro hleak
    have hdef := projection_compression_defect hP hU
    rw [hleak, star_zero, zero_mul, sub_eq_zero] at hdef
    exact hdef.symm

end AlgebraicProjections

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem commute_of_fwd_eq_zero (hf : B.fwd = 0) (P H : B.Alg) : Commute P H := by
  rcases B.exists_smul_one_of_fwd_eq_zero hf P with ⟨cP, rfl⟩
  rcases B.exists_smul_one_of_fwd_eq_zero hf H with ⟨cH, rfl⟩
  change (cP • (1 : B.Alg)) * (cH • 1) = (cH • 1) * (cP • 1)
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm cP cH]

end BoundedSystem
