module

public import BoundedSystem.Subsystems

/-!
This module develops compressed Heisenberg channels, two-Kraus decompositions, and decoherence
defects on a `*-ring` and on `B.Alg`:

- Compressed Heisenberg map `compressedHeisenberg P U X = P * (star U * X * U) * P`.
- Two-Kraus decomposition for observables commuting with a projection `P`.
- Positive decoherence defect `Φ(star X * X) - star (Φ X) * Φ X = star D * D` for unitary `U`.
- State expectation conservation under commuting Heisenberg evolution.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section KrausAndDecoherence

variable {A : Type*} [Ring A] [StarRing A]

def compressedHeisenberg (P U X : A) : A :=
  P * (star U * X * U) * P

theorem compressedHeisenberg_two_kraus {P U X : A} (hP : IsProjection P) (hcomm : Commute P X) :
    compressedHeisenberg P U X =
      star (P * U * P) * X * (P * U * P) +
        star ((1 - P) * U * P) * X * ((1 - P) * U * P) := by
  have hPc := hP.complement
  have h1 : star (P * U * P) * X * (P * U * P) = P * star U * (P * X) * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc P X, hcomm.eq, mul_assoc X P (P * (U * P)), ← mul_assoc P P, hP.1,
        ← mul_assoc X P, ← hcomm.eq, mul_assoc]
  have h2 : star ((1 - P) * U * P) * X * ((1 - P) * U * P) =
      P * star U * ((1 - P) * X) * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq, hPc.2.star_eq]
    have hcommc : Commute (1 - P) X := (Commute.one_left X).sub_left hcomm
    simp only [mul_assoc]
    rw [← mul_assoc (1 - P) X, hcommc.eq, mul_assoc X (1 - P) ((1 - P) * (U * P)),
        ← mul_assoc (1 - P) (1 - P), hPc.1, ← mul_assoc X (1 - P), ← hcommc.eq, mul_assoc]
  rw [h1, h2, compressedHeisenberg]
  noncomm_ring

theorem compressedHeisenberg_decoherence_defect {P U X : A}
    (hP : IsProjection P) (hU : U * star U = 1) :
    compressedHeisenberg P U (star X * X) -
        star (compressedHeisenberg P U X) * compressedHeisenberg P U X =
      star ((1 - P) * star U * X * U * P) * ((1 - P) * star U * X * U * P) := by
  have hPc := hP.complement
  have hlhs1 : compressedHeisenberg P U (star X * X) =
      P * star U * star X * (U * star U) * X * U * P := by
    rw [hU, mul_one, compressedHeisenberg]
    simp only [mul_assoc]
  have hlhs2 : star (compressedHeisenberg P U X) * compressedHeisenberg P U X =
      P * star U * star X * U * P * star U * X * U * P := by
    rw [compressedHeisenberg, star_mul, star_mul, star_mul, star_mul, star_star, hP.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc P P, hP.1]
  have hrhs : star ((1 - P) * star U * X * U * P) * ((1 - P) * star U * X * U * P) =
      P * star U * star X * U * (1 - P) * star U * X * U * P := by
    rw [star_mul, star_mul, star_mul, star_mul, star_star, hP.2.star_eq, hPc.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc (1 - P) (1 - P), hPc.1]
  rw [hlhs1, hlhs2, hrhs]
  noncomm_ring

end KrausAndDecoherence

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem state_heisenbergEvol_eq_of_commute (ω : B.Alg →ₚ[ℂ] ℂ)
    {H P : B.Alg} (hH : IsSelfAdjoint H) (hcomm : Commute H P) (t : ℝ) :
    ω (B.heisenbergEvol H hH t P) = ω P := by
  rw [B.heisenbergEvol_eq_of_commute hH hcomm t]

end BoundedSystem
