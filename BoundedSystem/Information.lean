module

public import BoundedSystem.LocalNet

/-!
This module develops compressed Heisenberg channels, two-Kraus decompositions, and decoherence
defects on a `*-ring`, on `B.Alg`, and on the canonical causal-layer local nets:

- Compressed Heisenberg map `compressedHeisenberg P U X = P * (star U * X * U) * P`.
- Two-Kraus decomposition for observables commuting with a projection `P`.
- Positive decoherence defect `Φ(star X * X) - star (Φ X) * Φ X = star D * D` for unitary `U`,
  vanishing whenever `U` and `X` commute with `P`.
- Specialization to `B.pastLayerNet` and `B.futureLayerNet`: every observable localized in
  `B.pastLayerNet.region I` commutes with `B.pastRegionProj I` and admits the exact two-Kraus
  decomposition.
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

theorem compressedHeisenberg_decoherence_zero_of_commute {P U X : A}
    (hP : IsProjection P) (hU1 : U * star U = 1) (hU2 : star U * U = 1)
    (hPU : Commute P U) (hPX : Commute P X) :
    compressedHeisenberg P U (star X * X) -
      star (compressedHeisenberg P U X) * compressedHeisenberg P U X = 0 := by
  rw [compressedHeisenberg_decoherence_defect hP hU1]
  have hPsU : P * star U = star U * P := by
    calc
      P * star U = (star U * U) * P * star U := by rw [hU2, one_mul]
      _ = star U * (U * P) * star U := by simp only [mul_assoc]
      _ = star U * (P * U) * star U := by rw [hPU.eq]
      _ = star U * P * (U * star U) := by simp only [mul_assoc]
      _ = star U * P := by rw [hU1, mul_one]
  have hcU : (1 - P) * star U = star U * (1 - P) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hPsU]
  have hcX : (1 - P) * X = X * (1 - P) := ((Commute.one_left X).sub_left hPX).eq
  have hU' : (1 - P) * U = U * (1 - P) := ((Commute.one_left U).sub_left hPU).eq
  have hD : (1 - P) * star U * X * U * P = 0 := by
    calc
      (1 - P) * star U * X * U * P
        = star U * ((1 - P) * X) * U * P := by rw [hcU]; simp only [mul_assoc]
      _ = star U * X * ((1 - P) * U) * P := by rw [hcX]; simp only [mul_assoc]
      _ = star U * X * U * ((1 - P) * P) := by rw [hU']; simp only [mul_assoc]
      _ = 0 := by rw [hP.complement_mul, mul_zero]
  rw [hD, star_zero, zero_mul]

end KrausAndDecoherence

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem commute_of_mem_localizedSubalgebra {P : B.Alg} (hP : IsProjection P) {x : B.Alg}
    (hx : x ∈ B.localizedSubalgebra P hP) : Commute P x := by
  rcases hx with ⟨c, hla, hra⟩
  have hl : x - P * x = c • (1 - P) := by rw [← hla, sub_mul, one_mul]
  have hr : x - x * P = c • (1 - P) := by rw [← hra, mul_sub, mul_one]
  exact sub_right_inj.mp (hl.trans hr.symm)

theorem pastRegion_two_kraus (I : Finset ℕ) (U : B.Alg) {X : B.Alg}
    (hX : X ∈ B.pastLayerNet.region I) :
    compressedHeisenberg (B.pastRegionProj I) U X =
      star (B.pastRegionProj I * U * B.pastRegionProj I) * X *
          (B.pastRegionProj I * U * B.pastRegionProj I) +
        star ((1 - B.pastRegionProj I) * U * B.pastRegionProj I) * X *
          ((1 - B.pastRegionProj I) * U * B.pastRegionProj I) :=
  compressedHeisenberg_two_kraus (B.isProjection_pastRegionProj I)
    (B.commute_of_mem_localizedSubalgebra (B.isProjection_pastRegionProj I) hX)

theorem futureRegion_two_kraus (I : Finset ℕ) (U : B.Alg) {X : B.Alg}
    (hX : X ∈ B.futureLayerNet.region I) :
    compressedHeisenberg (B.futureRegionProj I) U X =
      star (B.futureRegionProj I * U * B.futureRegionProj I) * X *
          (B.futureRegionProj I * U * B.futureRegionProj I) +
        star ((1 - B.futureRegionProj I) * U * B.futureRegionProj I) * X *
          ((1 - B.futureRegionProj I) * U * B.futureRegionProj I) :=
  compressedHeisenberg_two_kraus (B.isProjection_futureRegionProj I)
    (B.commute_of_mem_localizedSubalgebra (B.isProjection_futureRegionProj I) hX)

theorem state_heisenbergEvol_eq_of_commute (ω : B.Alg →ₚ[ℂ] ℂ)
    {H P : B.Alg} (hH : IsSelfAdjoint H) (hcomm : Commute H P) (t : ℝ) :
    ω (B.heisenbergEvol H hH t P) = ω P := by
  rw [B.heisenbergEvol_eq_of_commute hH hcomm t]

end BoundedSystem
