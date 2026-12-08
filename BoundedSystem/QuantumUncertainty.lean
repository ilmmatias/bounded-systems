module

public import BoundedSystem.Dissipation

/-!
This module develops dispersion and commutator uncertainty identities for any `BoundedSystem`:

- Dispersion `opDispersion E x = E (star x * x) - star (E x) * E x` for a linear operator
  `E : B.Alg →L[ℂ] B.Alg`, proving nonnegativity under the Kadison-Schwarz inequality and vanishing
  on unital `*-endomorphisms`.
- `exists_uncertainty_commutator_witness` constructs a unital pinching operator `E` and nilpotent
  element `e` with nonzero, nonnegative dispersion `opDispersion E e` and nonzero commutator
  `adOp (symGenOf e) (fluxGenOf e)`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralUncertainty

variable {B : BoundedSystem.{u}}

/-- Dispersion `E (star x * x) - star (E x) * E x` of a linear operator `E`. -/
def opDispersion (E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  E (star x * x) - star (E x) * E x

/-- `opDispersion E 1 = 0` for any unital operator `E`. -/
theorem opDispersion_one {E : B.Alg →L[ℂ] B.Alg} (hE1 : E 1 = 1) :
    opDispersion E 1 = 0 := by
  unfold opDispersion
  rw [star_one, one_mul, hE1, star_one, one_mul, sub_self]

/-- Nonnegativity `0 ≤ opDispersion E x` under the Kadison-Schwarz inequality. -/
theorem opDispersion_nonneg {E : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hKS : star (E x) * E x ≤ E (star x * x)) :
    (0 : B.Alg) ≤ opDispersion E x :=
  sub_nonneg.mpr hKS

/-- Every unital `*-endomorphism` has zero dispersion. -/
theorem opDispersion_starAlgHom (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    opDispersion (starAlgHomCLM α) x = 0 := by
  unfold opDispersion
  change α (star x * x) - star (α x) * α x = 0
  rw [map_mul, map_star, sub_self]

end GeneralUncertainty

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a unital pinching operator `E` and a nonzero nilpotent element `e`
with nonzero, nonnegative dispersion `opDispersion E e = star e * e` and nonzero commutator
`adOp (symGenOf e) (fluxGenOf e)`. -/
theorem exists_uncertainty_commutator_witness :
    ∃ (E : B.Alg →L[ℂ] B.Alg) (e : B.Alg),
      E 1 = 1 ∧
      opDispersion E e = star e * e ∧
      (0 : B.Alg) ≤ opDispersion E e ∧
      opDispersion E e ≠ 0 ∧
      adOp (symGenOf e) (fluxGenOf e) ≠ 0 := by
  rcases B.exists_square_zero_step with ⟨e, hene, hinv, hmul, hsum⟩
  have hee : e * e = 0 := by
    have h1 : (1 : B.Alg) - e * e = 1 := by
      calc (1 : B.Alg) - e * e = (1 - e) * (1 + e) := by noncomm_ring
        _ = (1 - e) * Ring.inverse (1 - e) := by rw [hinv]
        _ = 1 := hmul
    exact sub_eq_self.mp h1
  let P : B.Alg := e * star e
  let Q : B.Alg := star e * e
  have hPQ : P * Q = 0 := by
    calc P * Q = e * star (e * e) * e := by dsimp only [P, Q]; rw [star_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hee, star_zero, mul_zero, zero_mul]
  have hQP : Q * P = 0 := by
    calc Q * P = star e * (e * e) * star e := by dsimp only [P, Q]; simp only [mul_assoc]
      _ = 0 := by rw [hee, mul_zero, zero_mul]
  have hPQ_sum : P + Q = 1 := hsum
  have hPsq : P * P = P := by
    calc P * P = P * (1 - Q) := by nth_rw 2 [eq_sub_of_add_eq hPQ_sum]
      _ = P - P * Q := by rw [mul_sub, mul_one]
      _ = P := by rw [hPQ, sub_zero]
  have hQsq : Q * Q = Q := by
    calc Q * Q = Q * (1 - P) := by nth_rw 2 [eq_sub_of_add_eq' hPQ_sum]
      _ = Q - Q * P := by rw [mul_sub, mul_one]
      _ = Q := by rw [hQP, sub_zero]
  let E : B.Alg →L[ℂ] B.Alg :=
    (leftMulCLM P).comp (rightMulCLM P) + (leftMulCLM Q).comp (rightMulCLM Q)
  have hE1 : E 1 = 1 := by
    change P * (1 * P) + Q * (1 * Q) = 1
    rw [one_mul, one_mul, hPsq, hQsq]; exact hsum
  have hEe : E e = 0 := by
    change P * (e * P) + Q * (e * Q) = 0
    have heP : e * P = 0 := by dsimp only [P]; rw [← mul_assoc, hee, zero_mul]
    have hQe : Q * e = 0 := by dsimp only [Q]; rw [mul_assoc, hee, mul_zero]
    rw [heP, mul_zero, zero_add, ← mul_assoc, hQe, zero_mul]
  have hEQ : E Q = Q := by
    change P * (Q * P) + Q * (Q * Q) = Q
    rw [hQP, mul_zero, zero_add, hQsq, hQsq]
  have hdisp : opDispersion E e = Q := by
    unfold opDispersion
    rw [hEe, star_zero, zero_mul, sub_zero]
    exact hEQ
  have hQne : Q ≠ 0 := fun h0 ↦ hene (star_mul_self_eq_zero.mp h0)
  have hcomm : adOp (symGenOf e) (fluxGenOf e) =
      ((-2 : ℂ) * Complex.I) • (e * star e - star e * e) := by
    change (e + star e) * (Complex.I • (e - star e)) -
      (Complex.I • (e - star e)) * (e + star e) = _
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have h1' : (e + star e) * (e - star e) - (e - star e) * (e + star e) =
        (-2 : ℂ) • (e * star e - star e * e) := by
      rw [neg_smul, two_smul]; noncomm_ring
    rw [h1', smul_smul, mul_comm Complex.I]
  have hcomm_ne : adOp (symGenOf e) (fluxGenOf e) ≠ 0 := by
    rw [hcomm]
    intro h0
    have hdiff : P - Q = 0 :=
      (smul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hPQ_eq : P = Q := sub_eq_zero.mp hdiff
    have hQ0 : Q = 0 := by
      calc Q = Q * Q := hQsq.symm
        _ = Q * P := by nth_rw 2 [← hPQ_eq]
        _ = 0 := hQP
    exact hQne hQ0
  exact ⟨E, e, hE1, hdisp, by rw [hdisp]; exact star_mul_self_nonneg e,
    by rw [hdisp]; exact hQne, hcomm_ne⟩

end BoundedSystem
