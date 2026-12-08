module

public import BoundedSystem.QuantumUncertainty
public import BoundedSystem.Fractional
public import BoundedSystem.SpectralSymmetry

/-!
This module develops Heisenberg mechanics, Pauli-Clifford triples, and pinching decoherence channels
for any `BoundedSystem`:

- `heisenbergEvol_self` shows that unitary Heisenberg evolution fixes its own Hamiltonian `H`.
- `exists_pauli_clifford_generators` constructs a self-adjoint involutive triple
  `(X, rotY X, rotZ X)` satisfying cyclic Pauli multiplication and anticommutation laws.
- `exists_decoherence_pinching_channel` constructs a unital pinching operator
  `E : B.Alg →L[ℂ] B.Alg` annihilating off-diagonal elements while fixing the diagonal element.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralQuantumMechanics

variable {B : BoundedSystem.{u}}

/-- Heisenberg evolution fixes its own Hamiltonian `H`. -/
theorem heisenbergEvol_self {H : B.Alg} (hH : IsSelfAdjoint H) :
    heisenbergEvol H hH H = H := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  change unitaryEvol H * H * unitaryEvol (-H) = H
  have hcomm : Commute (unitaryEvol H) H := by
    unfold unitaryEvol
    exact (Commute.refl H).smul_left Complex.I |>.exp_left
  rw [hcomm.eq, mul_assoc, unitaryEvol_mul_neg, mul_one]

end GeneralQuantumMechanics

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` carries a self-adjoint involution `X` and inner `*-automorphisms`
`rotY, rotZ : B.Alg ≃⋆ₐ[ℂ] B.Alg` whose triple `(X, rotY X, rotZ X)` satisfies the Pauli-Clifford
involution, cyclic multiplication, and anticommutation laws. -/
theorem exists_pauli_clifford_generators :
    ∃ (rotY rotZ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X : B.Alg),
      IsSelfAdjoint X ∧
      IsSelfAdjoint (rotY X) ∧
      IsSelfAdjoint (rotZ X) ∧
      star X * X = 1 ∧
      star (rotY X) * rotY X = 1 ∧
      star (rotZ X) * rotZ X = 1 ∧
      X * rotY X = (-Complex.I) • rotZ X ∧
      rotZ X * X = (-Complex.I) • rotY X ∧
      X * rotY X + rotY X * X = 0 := by
  rcases B.exists_square_zero_step with ⟨e, _, hinv, hmul, hsum⟩
  have hee : e * e = 0 := by
    have h1 : (1 : B.Alg) - e * e = 1 := by
      calc (1 : B.Alg) - e * e = (1 - e) * (1 + e) := by noncomm_ring
        _ = (1 - e) * Ring.inverse (1 - e) := by rw [hinv]
        _ = 1 := hmul
    exact sub_eq_self.mp h1
  set X : B.Alg := symGenOf e
  set Y : B.Alg := fluxGenOf e
  set Z : B.Alg := e * star e - star e * e
  have hstar_sq : star e * star e = 0 := by rw [← star_mul, hee, star_zero]
  have hX : IsSelfAdjoint X := isSelfAdjoint_symGenOf e
  have hY : IsSelfAdjoint Y := isSelfAdjoint_fluxGenOf e
  have hZ : IsSelfAdjoint Z := by
    change star (e * star e - star e * e) = e * star e - star e * e
    rw [star_sub, star_mul, star_mul, star_star]
  have hPe : (e * star e) * e = e := by
    calc (e * star e) * e = (e * star e + star e * e) * e - star e * (e * e) := by noncomm_ring
      _ = 1 * e - star e * 0 := by rw [hsum, hee]
      _ = e := by simp
  have heQ : e * (star e * e) = e := by
    calc e * (star e * e) = e * (e * star e + star e * e) - (e * e) * star e := by noncomm_ring
      _ = e * 1 - 0 * star e := by rw [hsum, hee]
      _ = e := by simp
  have hQe : (star e * e) * e = 0 := by rw [mul_assoc, hee, mul_zero]
  have hPs : (e * star e) * star e = 0 := by
    rw [mul_assoc, ← star_mul, hee, star_zero, mul_zero]
  have hQs : (star e * e) * star e = star e := by
    have h := congrArg star heQ; simpa [star_mul, mul_assoc] using h
  have hXsq : X * X = 1 := by
    change (e + star e) * (e + star e) = 1
    calc (e + star e) * (e + star e) = e * e + e * star e + star e * e + star e * star e := by
          noncomm_ring
      _ = e * star e + star e * e := by rw [hee, hstar_sq, zero_add, add_zero]
      _ = 1 := hsum
  have hYsq : Y * Y = 1 := by
    change (Complex.I • (e - star e)) * (Complex.I • (e - star e)) = 1
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
    have hdiff : (e - star e) * (e - star e) = -(e * star e + star e * e) := by
      calc (e - star e) * (e - star e) = e * e - e * star e - star e * e + star e * star e := by
            noncomm_ring
        _ = -(e * star e + star e * e) := by rw [hee, hstar_sq, zero_sub, add_zero]; abel
    rw [hdiff, hsum, neg_neg]
  have hPQ : (e * star e) * (star e * e) = 0 := by
    calc (e * star e) * (star e * e) = e * star (e * e) * e := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hee, star_zero, mul_zero, zero_mul]
  have hQP : (star e * e) * (e * star e) = 0 := by
    calc (star e * e) * (e * star e) = star e * (e * e) * star e := by simp only [mul_assoc]
      _ = 0 := by rw [hee, mul_zero, zero_mul]
  have hZsq : Z * Z = 1 := by
    change (e * star e - star e * e) * (e * star e - star e * e) = 1
    calc (e * star e - star e * e) * (e * star e - star e * e)
        = (e * star e + star e * e) * (e * star e + star e * e)
          - 2 • ((e * star e) * (star e * e) + (star e * e) * (e * star e)) := by
            rw [two_smul]; noncomm_ring
      _ = 1 * 1 - 2 • (0 + 0) := by rw [hsum, hPQ, hQP]
      _ = 1 := by simp
  have hXY : X * Y = (-Complex.I) • Z := by
    change (e + star e) * (Complex.I • (e - star e)) = (-Complex.I) • (e * star e - star e * e)
    rw [mul_smul_comm, neg_smul]
    have h1 : (e + star e) * (e - star e) = -(e * star e - star e * e) := by
      calc (e + star e) * (e - star e) = e * e - e * star e + star e * e - star e * star e := by
            noncomm_ring
        _ = -(e * star e - star e * e) := by rw [hee, hstar_sq]; abel
    rw [h1, smul_neg]
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hX.star_eq, hY.star_eq, star_smul, hZ.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hZX : Z * X = (-Complex.I) • Y := by
    change (e * star e - star e * e) * (e + star e) = (-Complex.I) • (Complex.I • (e - star e))
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    calc (e * star e - star e * e) * (e + star e)
        = (e * star e) * e + (e * star e) * star e - (star e * e) * e - (star e * e) * star e := by
          noncomm_ring
      _ = e - star e := by rw [hPe, hPs, hQe, hQs]; abel
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ.star_eq, hX.star_eq, star_smul, hY.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hantiXY : X * Y + Y * X = 0 := by rw [hXY, hYX, neg_smul, neg_add_cancel]
  have hantiXZ : X * Z + Z * X = 0 := by rw [hXZ, hZX, neg_smul, add_neg_cancel]
  let mkSwap : ∀ (A : B.Alg), IsSelfAdjoint A → A * A = 1 → X * A + A * X = 0 →
      { Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg // Φ X = A } := fun A hA hAsq hanti ↦ by
    let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    have hc_star : star c = c := by
      dsimp only [c]; rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hc_sq : c * c = (2 : ℂ)⁻¹ := by
      dsimp only [c]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    let U : B.Alg := c • (X + A)
    have hUsa : star U = U := by
      dsimp only [U]; rw [star_smul, hc_star, star_add, hX.star_eq, hA.star_eq]
    have hUsq : U * U = 1 := by
      dsimp only [U]
      rw [smul_mul_smul_comm, hc_sq]
      have h1 : (X + A) * (X + A) = (2 : ℂ) • (1 : B.Alg) := by
        calc (X + A) * (X + A) = X * X + (X * A + A * X) + A * A := by noncomm_ring
          _ = 1 + 0 + 1 := by rw [hXsq, hanti, hAsq]
          _ = (2 : ℂ) • (1 : B.Alg) := by rw [add_zero, two_smul]
      rw [h1, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    have hAX : A * X = -(X * A) := eq_neg_of_add_eq_zero_right hanti
    have hUXU : U * X * U = A := by
      dsimp only [U]
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hc_sq]
      have h1 : (X + A) * X * (X + A) = (2 : ℂ) • A := by
        calc (X + A) * X * (X + A)
            = (X * X) * X + (X * X) * A + A * (X * X) + (A * X) * A := by noncomm_ring
          _ = 1 * X + 1 * A + A * 1 + (-(X * A)) * A := by rw [hXsq, hAX]
          _ = X + A + A - X * (A * A) := by rw [one_mul, one_mul, mul_one, neg_mul, mul_assoc]; abel
          _ = (2 : ℂ) • A := by rw [hAsq, mul_one, two_smul]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    refine ⟨{ toFun := fun x ↦ U * x * U
              invFun := fun x ↦ U * x * U
              left_inv := fun x ↦ by
                calc U * (U * x * U) * U = (U * U) * x * (U * U) := by simp only [mul_assoc]
                  _ = x := by rw [hUsq, one_mul, mul_one]
              right_inv := fun x ↦ by
                calc U * (U * x * U) * U = (U * U) * x * (U * U) := by simp only [mul_assoc]
                  _ = x := by rw [hUsq, one_mul, mul_one]
              map_mul' := fun x y ↦ by
                calc U * (x * y) * U = U * x * (U * U) * y * U := by
                      rw [hUsq, mul_one]; simp only [mul_assoc]
                  _ = (U * x * U) * (U * y * U) := by simp only [mul_assoc]
              map_add' := fun x y ↦ by rw [mul_add, add_mul]
              map_smul' := fun r x ↦
                (congrArg (· * U) (mul_smul_comm r U x)).trans (smul_mul_assoc r (U * x) U)
              map_star' := fun x ↦ by simp only [star_mul, hUsa, mul_assoc] }, hUXU⟩
  rcases mkSwap Y hY hYsq hantiXY with ⟨rotY, hrotY⟩
  rcases mkSwap Z hZ hZsq hantiXZ with ⟨rotZ, hrotZ⟩
  refine ⟨rotY, rotZ, X, hX, by rwa [hrotY], by rwa [hrotZ],
    by rwa [hX.star_eq], by rw [hrotY, hY.star_eq]; exact hYsq,
    by rw [hrotZ, hZ.star_eq]; exact hZsq,
    by rw [hrotY, hrotZ]; exact hXY,
    by rw [hrotY, hrotZ]; exact hZX,
    by rw [hrotY]; exact hantiXY⟩

/-- Every `BoundedSystem` admits a unital pinching channel `E : B.Alg →L[ℂ] B.Alg` annihilating the
off-diagonal elements `symGenOf e`, `fluxGenOf e` while fixing the diagonal element
`e * star e - star e * e`. -/
theorem exists_decoherence_pinching_channel :
    ∃ (E : B.Alg →L[ℂ] B.Alg) (e : B.Alg),
      E 1 = 1 ∧
      E (symGenOf e) = 0 ∧
      E (fluxGenOf e) = 0 ∧
      E (e * star e - star e * e) = e * star e - star e * e ∧
      e * star e - star e * e ≠ 0 := by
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
  have hEse : E (star e) = 0 := by
    change P * (star e * P) + Q * (star e * Q) = 0
    have hPs : P * star e = 0 := by
      dsimp only [P]; rw [mul_assoc, ← star_mul, hee, star_zero, mul_zero]
    have hsQ : star e * Q = 0 := by
      dsimp only [Q]; rw [← mul_assoc, ← star_mul, hee, star_zero, zero_mul]
    rw [← mul_assoc, hPs, zero_mul, zero_add, hsQ, mul_zero]
  have hEP : E P = P := by
    change P * (P * P) + Q * (P * Q) = P
    rw [hPsq, hPsq, hPQ, mul_zero, add_zero]
  have hEQ : E Q = Q := by
    change P * (Q * P) + Q * (Q * Q) = Q
    rw [hQP, mul_zero, zero_add, hQsq, hQsq]
  have hZne : P - Q ≠ 0 := by
    intro h0
    have hPQ_eq : P = Q := sub_eq_zero.mp h0
    have hQ0 : Q = 0 := by
      calc Q = Q * Q := hQsq.symm
        _ = Q * P := by nth_rw 2 [← hPQ_eq]
        _ = 0 := hQP
    exact hene (star_mul_self_eq_zero.mp hQ0)
  refine ⟨E, e, hE1, ?_, ?_, ?_, hZne⟩
  · change E (e + star e) = 0; rw [map_add, hEe, hEse, add_zero]
  · change E (Complex.I • (e - star e)) = 0; rw [map_smul, map_sub, hEe, hEse, sub_zero, smul_zero]
  · change E (P - Q) = P - Q; rw [map_sub, hEP, hEQ]

end BoundedSystem
