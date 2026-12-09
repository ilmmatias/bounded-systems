module

public import BoundedSystem.QuantumUncertainty
public import BoundedSystem.Fractional
public import BoundedSystem.SpectralSymmetry
public import BoundedSystem.Dynamics

/-!
This module develops Heisenberg mechanics and Pauli-Clifford triples for any `BoundedSystem`:

- `heisenbergEvol_self` shows that unitary Heisenberg evolution fixes its own Hamiltonian `H`.
- `heisenbergEvol_commutes_holoEvol` shows that Heisenberg evolution fixes `holoEvol (S H)`
  whenever `H` commutes with `S H`.
- `exists_pauli_clifford_generators` constructs a self-adjoint involutive triple
  `(X, rotY X, rotZ X)` satisfying cyclic Pauli multiplication and anticommutation laws.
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
    unfold unitaryEvol holoEvol
    rw [neg_neg]
    exact ((Commute.refl H).smul_left Complex.I).exp_left
  rw [hcomm.eq, mul_assoc, unitaryEvol_mul_neg, mul_one]

/-- Heisenberg evolution fixes `holoEvol (S H)` whenever `H` commutes with `S H`. -/
theorem heisenbergEvol_commutes_holoEvol (S : B.Alg →L[ℂ] B.Alg) {H : B.Alg}
    (hH : IsSelfAdjoint H) (hcomm : Commute H (S H)) :
    heisenbergEvol H hH (holoEvol (S H)) = holoEvol (S H) := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  change unitaryEvol H * holoEvol (S H) * unitaryEvol (-H) = holoEvol (S H)
  have hcomm' : Commute (unitaryEvol H) (holoEvol (S H)) := by
    unfold unitaryEvol holoEvol
    rw [neg_neg]
    exact ((hcomm.smul_left Complex.I).neg_right).exp
  rw [hcomm'.eq, mul_assoc, unitaryEvol_mul_neg, mul_one]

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
        _ = -(e * star e + star e * e) := by rw [hee, hstar_sq]; abel
    rw [hdiff, neg_neg, hsum]
  have hZsq : Z * Z = 1 := by
    have hPQ : (e * star e) * (star e * e) = 0 := by
      rw [mul_assoc, ← mul_assoc (star e) (star e) e, hstar_sq, zero_mul, mul_zero]
    have hQP : (star e * e) * (e * star e) = 0 := by
      rw [mul_assoc, ← mul_assoc e e (star e), hee, zero_mul, mul_zero]
    have hPP : (e * star e) * (e * star e) = e * star e := by
      calc (e * star e) * (e * star e) = ((e * star e) * e) * star e := by simp only [mul_assoc]
        _ = e * star e := by rw [hPe]
    have hQQ : (star e * e) * (star e * e) = star e * e := by
      calc (star e * e) * (star e * e) = ((star e * e) * star e) * e := by simp only [mul_assoc]
        _ = star e * e := by rw [hQs]
    change (e * star e - star e * e) * (e * star e - star e * e) = 1
    calc (e * star e - star e * e) * (e * star e - star e * e)
        = (e * star e) * (e * star e) - (e * star e) * (star e * e) -
          (star e * e) * (e * star e) + (star e * e) * (star e * e) := by noncomm_ring
      _ = e * star e + star e * e := by rw [hPP, hPQ, hQP, hQQ]; abel
      _ = 1 := hsum
  have hXY : X * Y = (-Complex.I) • Z := by
    change (e + star e) * (Complex.I • (e - star e)) = (-Complex.I) • (e * star e - star e * e)
    rw [mul_smul_comm]
    have h1 : (e + star e) * (e - star e) = -(e * star e - star e * e) := by
      calc (e + star e) * (e - star e) = e * e - e * star e + star e * e - star e * star e := by
            noncomm_ring
        _ = -(e * star e - star e * e) := by rw [hee, hstar_sq]; abel
    rw [h1, smul_neg, neg_smul]
  have hYX : Y * X = Complex.I • Z := by
    change (Complex.I • (e - star e)) * (e + star e) = Complex.I • (e * star e - star e * e)
    rw [smul_mul_assoc]
    have h1 : (e - star e) * (e + star e) = e * star e - star e * e := by
      calc (e - star e) * (e + star e) = e * e + e * star e - star e * e - star e * star e := by
            noncomm_ring
        _ = e * star e - star e * e := by rw [hee, hstar_sq]; abel
    rw [h1]
  have hantiXY : X * Y + Y * X = 0 := by rw [hXY, hYX, neg_smul, neg_add_cancel]
  have hZX : Z * X = (-Complex.I) • Y := by
    change (e * star e - star e * e) * (e + star e) = (-Complex.I) • (Complex.I • (e - star e))
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    calc (e * star e - star e * e) * (e + star e)
        = (e * star e) * e + (e * star e) * star e -
          (star e * e) * e - (star e * e) * star e := by noncomm_ring
      _ = e - star e := by rw [hPe, hPs, hQe, hQs]; abel
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hX.star_eq, hZ.star_eq, star_smul, hY.star_eq, Complex.star_def, map_neg,
      Complex.conj_I, neg_neg] at h
    exact h
  have hantiXZ : X * Z + Z * X = 0 := by rw [hXZ, hZX, neg_smul, add_neg_cancel]
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc_star : star c = c := by
    dsimp only [c]; rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hc_sq : c * c = (2 : ℂ)⁻¹ := by
    dsimp only [c]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have mkSwap : ∀ A : B.Alg, IsSelfAdjoint A → A * A = 1 → X * A + A * X = 0 →
      ∃ Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg, Φ X = A := by
    intro A hAsa hAsq hanti
    let U : B.Alg := c • (X + A)
    have hUsa : star U = U := by
      dsimp only [U]; rw [star_smul, hc_star, star_add, hX.star_eq, hAsa.star_eq]
    have hUsq : U * U = 1 := by
      dsimp only [U]
      rw [smul_mul_smul_comm, hc_sq]
      have h1 : (X + A) * (X + A) = (2 : ℂ) • (1 : B.Alg) := by
        calc (X + A) * (X + A) = X * X + (X * A + A * X) + A * A := by noncomm_ring
          _ = 1 + 0 + 1 := by rw [hXsq, hanti, hAsq]
          _ = (2 : ℂ) • (1 : B.Alg) := by rw [add_zero, two_smul]
      rw [h1, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    have hUXU : U * X * U = A := by
      dsimp only [U]
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hc_sq]
      have hAX : A * X = -(X * A) := eq_neg_of_add_eq_zero_right hanti
      have h1 : (X + A) * X * (X + A) = (2 : ℂ) • A := by
        calc (X + A) * X * (X + A)
            = (X * X + A * X) * (X + A) := by noncomm_ring
          _ = (1 - X * A) * (X + A) := by rw [hXsq, hAX, ← sub_eq_add_neg]
          _ = X + A - X * (A * X) - X * (A * A) := by noncomm_ring
          _ = X + A - X * (-(X * A)) - X * 1 := by rw [hAX, hAsq]
          _ = X + A + (X * X) * A - X := by noncomm_ring
          _ = X + A + 1 * A - X := by rw [hXsq]
          _ = (2 : ℂ) • A := by rw [one_mul, two_smul]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    exact ⟨{ toFun := fun x ↦ U * x * U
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

end BoundedSystem
