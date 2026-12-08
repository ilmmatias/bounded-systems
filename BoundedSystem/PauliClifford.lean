module

public import BoundedSystem.Dynamics

/-!
This module constructs an internal centralizer Pauli triple on any `BoundedSystem`:

- `exists_pauli_triple` builds an invariant normalized state `ω`, symmetries `(flipAut, signAut)`,
  and a self-adjoint Pauli triple `(X, Y, Z)` in `stateCentralizer ω` satisfying the Clifford
  anticommutation, product, parity, and vanishing-expectation identities.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` contains an invariant normalized state `ω`, symmetries `(flipAut, signAut)`, and a
centralizer self-adjoint Pauli triple `(X, Y, Z)` satisfying the Clifford anticommutation, product,
parity, and vanishing-expectation identities. -/
theorem exists_pauli_triple :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (flipAut signAut rotY rotZ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X : B.Alg),
      ω 1 = 1 ∧
      pullbackPosMap flipAut.toStarAlgHom ω = ω ∧
      pullbackPosMap signAut.toStarAlgHom ω = ω ∧
      X ∈ stateCentralizer ω ∧ rotY X ∈ stateCentralizer ω ∧ rotZ X ∈ stateCentralizer ω ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint (rotY X) ∧ IsSelfAdjoint (rotZ X) ∧
      star X * X = 1 ∧ star (rotY X) * rotY X = 1 ∧ star (rotZ X) * rotZ X = 1 ∧
      X * rotY X = (-Complex.I) • rotZ X ∧
      rotZ X * X = (-Complex.I) • rotY X ∧
      X * rotY X + rotY X * X = 0 ∧
      rotZ X * X + X * rotZ X = 0 ∧
      flipAut X = X ∧ flipAut (rotY X) = -rotY X ∧ flipAut (rotZ X) = -rotZ X ∧
      signAut X = X ∧ signAut (rotY X) = rotY X ∧ signAut (rotZ X) = rotZ X ∧
      ω X = 0 ∧ ω (rotY X) = 0 ∧ ω (rotZ X) = 0 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, _, e, _, _, hω1, _, _, _, _, _, _, _, _, _,
      hP, hQ, hsum, _, _, _, _, hcP, hcQ, hce, hωPQ, _, hωe⟩
  have hPsq : (e * star e) * (e * star e) = e * star e := by simpa only [hP.2.star_eq] using hP.1
  have hQsq : (star e * e) * (star e * e) = star e * e := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq_e : star e * e = 1 - e * star e := eq_sub_of_add_eq' hsum
  have hQP_e : (star e * e) * (e * star e) = 0 := by rw [hQeq_e, sub_mul, one_mul, hPsq, sub_self]
  have he_pi : (e * star e) * e = e := by
    have h0 : ((1 - e * star e) * e) * star ((1 - e * star e) * e) = 0 := by
      rw [star_mul, star_sub, star_one, hP.2.star_eq]
      calc (1 - e * star e) * e * (star e * (1 - e * star e))
          = (1 - e * star e) * (e * star e) * (1 - e * star e) := by simp only [mul_assoc]
        _ = 0 := by rw [← hQeq_e, hQP_e, zero_mul]
    have hn : ‖star ((1 - e * star e) * e)‖ * ‖star ((1 - e * star e) * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, star_star, h0, norm_zero]
    rw [norm_star] at hn
    have h1 : (1 - e * star e) * e = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have he_Q : e * (star e * e) = e := by
    have h0 : star (e * (1 - star e * e)) * (e * (1 - star e * e)) = 0 := by
      rw [star_mul, star_sub, star_one, hQ.2.star_eq]
      calc (1 - star e * e) * star e * (e * (1 - star e * e))
          = (1 - star e * e) * (star e * e) * (1 - star e * e) := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hQsq, sub_self, zero_mul]
    have hn : ‖e * (1 - star e * e)‖ * ‖e * (1 - star e * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    have h1 : e * (1 - star e * e) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have he_sq : e * e = 0 := by
    calc e * e = (e * (star e * e)) * ((e * star e) * e) := by rw [he_Q, he_pi]
      _ = e * ((star e * e) * (e * star e)) * e := by simp only [mul_assoc]
      _ = 0 := by rw [hQP_e, mul_zero, zero_mul]
  set P := e * star e
  set Q := star e * e
  have hes : e * star e = P := rfl
  have hse : star e * e = Q := rfl
  have hPQ : P * Q = 0 := by
    calc (e * star e) * (star e * e) = e * (star (e * e)) * e := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 0 := by rw [he_sq, star_zero, mul_zero, zero_mul]
  have hQP : Q * P = 0 := by
    calc (star e * e) * (e * star e) = star e * (e * e) * star e := by simp only [mul_assoc]
      _ = 0 := by rw [he_sq, mul_zero, zero_mul]
  have hPe : P * e = e := he_pi
  have heQ : e * Q = e := by
    have heP : e * P = 0 := by rw [← mul_assoc, he_sq, zero_mul]
    calc e * Q = e * (P + Q) := by rw [mul_add, heP, zero_add]
      _ = e := by rw [hsum, mul_one]
  let X : B.Alg := symGenOf e
  let Y : B.Alg := fluxGenOf e
  let Z : B.Alg := P - Q
  have hX_sa : IsSelfAdjoint X := isSelfAdjoint_symGenOf e
  have hY_sa : IsSelfAdjoint Y := isSelfAdjoint_fluxGenOf e
  have hZ_sa : IsSelfAdjoint Z := hP.2.sub hQ.2
  have he2 : e * e = 0 := by
    calc e * e = (e * Q) * (P * e) := by rw [heQ, hPe]
      _ = e * (Q * P) * e := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  have hX_sq : X * X = 1 := by
    change (e + star e) * (e + star e) = 1
    rw [add_mul, mul_add, mul_add, he2, hes2, hes, hse, zero_add, add_zero, hsum]
  have hY_sq : Y * Y = 1 := by
    change (Complex.I • (e - star e)) * (Complex.I • (e - star e)) = 1
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub, he2, hes2,
      hes, hse, zero_sub, sub_zero]
    calc -(-P - Q) = P + Q := by abel
      _ = 1 := hsum
  have hZ_sq : Z * Z = 1 := by
    dsimp only [Z]
    rw [sub_mul, mul_sub, mul_sub, hPsq, hQsq, hPQ, hQP,
      sub_zero, zero_sub, sub_neg_eq_add, hsum]
  have hXY : X * Y = (-Complex.I) • Z := by
    change (e + star e) * (Complex.I • (e - star e)) = (-Complex.I) • Z
    rw [mul_smul_comm, add_mul, mul_sub, mul_sub, he2, hes2, hes, hse, zero_sub, sub_zero,
      neg_smul, ← smul_neg]
    congr 1; dsimp only [Z]; abel
  have hQe : Q * e = 0 := by
    calc Q * e = Q * (P * e) := by rw [hPe]
      _ = (Q * P) * e := by rw [← mul_assoc]
      _ = 0 := by rw [hQP, zero_mul]
  have hPes : P * star e = 0 := by
    calc P * star e = P * star (e * Q) := by rw [heQ]
      _ = (P * Q) * star e := by rw [star_mul, hQ.2.star_eq, ← mul_assoc]
      _ = 0 := by rw [hPQ, zero_mul]
  have hQes : Q * star e = star e := by
    have h := congrArg star heQ
    rwa [star_mul, hQ.2.star_eq] at h
  have hZX : Z * X = (-Complex.I) • Y := by
    change (P - Q) * (e + star e) = (-Complex.I) • (Complex.I • (e - star e))
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, sub_mul, mul_add, mul_add,
      hPe, hPes, hQe, hQes, add_zero, zero_add]
  have hXYanti : X * Y + Y * X = 0 := by
    have hYX : Y * X = Complex.I • Z := by
      have h := congrArg star hXY
      rw [star_mul, hX_sa.star_eq, hY_sa.star_eq, star_smul, hZ_sa.star_eq, star_neg,
        Complex.star_def, Complex.conj_I, neg_neg] at h
      exact h
    rw [hXY, hYX, neg_smul, neg_add_cancel]
  have hZXanti : Z * X + X * Z = 0 := by
    have hXZ : X * Z = Complex.I • Y := by
      have h := congrArg star hZX
      rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq, star_neg,
        Complex.star_def, Complex.conj_I, neg_neg] at h
      exact h
    rw [hZX, hXZ, neg_smul, neg_add_cancel]
  have hX_cent : X ∈ stateCentralizer ω := add_mem hce (star_mem hce)
  have hY_cent : Y ∈ stateCentralizer ω := SMulMemClass.smul_mem _ (sub_mem hce (star_mem hce))
  have hZ_cent : Z ∈ stateCentralizer ω := sub_mem hcP hcQ
  have hX_sq' : star X * X = 1 := by rw [hX_sa.star_eq]; exact hX_sq
  have hY_sq' : star Y * Y = 1 := by rw [hY_sa.star_eq]; exact hY_sq
  have hZ_sq' : star Z * Z = 1 := by rw [hZ_sa.star_eq]; exact hZ_sq
  have hX_sqR : X * star X = 1 := by rw [hX_sa.star_eq]; exact hX_sq
  let flipAut : B.Alg ≃⋆ₐ[ℂ] B.Alg := innerStarAlgEquiv hX_sq' hX_sqR
  let signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg := StarAlgEquiv.refl ℂ B.Alg
  have hωflip : ∀ a : B.Alg, ω (flipAut a) = ω a := fun a ↦ by
    change ω (X * a * star X) = ω a
    rw [hX_sa.star_eq, mul_assoc, hX_cent (a * X), mul_assoc, hX_sq, mul_one]
  have hflipX : flipAut X = X := by
    change X * X * star X = X
    rw [hX_sq, one_mul, hX_sa.star_eq]
  have hflipY : flipAut Y = -Y := by
    change X * Y * star X = -Y
    rw [hX_sa.star_eq, eq_neg_of_add_eq_zero_left hXYanti, neg_mul, mul_assoc, hX_sq, mul_one]
  have hflipZ : flipAut Z = -Z := by
    change X * Z * star X = -Z
    rw [hX_sa.star_eq, eq_neg_of_add_eq_zero_right hZXanti, neg_mul, mul_assoc, hX_sq, mul_one]
  have hωX : ω X = 0 := by
    change ω (e + star e) = 0
    have hωes : ω (star e) = 0 := by
      have h := congrArg star hωe
      rwa [← posMap_star ω, star_zero] at h
    rw [map_add, hωe, hωes, add_zero]
  have hωY : ω Y = 0 := by
    change ω (Complex.I • (e - star e)) = 0
    have hωes : ω (star e) = 0 := by
      have h := congrArg star hωe
      rwa [← posMap_star ω, star_zero] at h
    rw [map_smul, map_sub, hωe, hωes, sub_self, smul_zero]
  have hωZ : ω Z = 0 := by
    change ω (P - Q) = 0
    rw [map_sub, hωPQ, sub_self]
  have hmk_rot : ∀ (A : B.Alg), IsSelfAdjoint A → A * A = 1 → X * A + A * X = 0 →
      ∃ rot : B.Alg ≃⋆ₐ[ℂ] B.Alg, rot X = A := fun A hAsa hAsq hanti ↦ by
    let U : B.Alg := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + A)
    have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ) = 1 := by
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h2; norm_num at h2
      field_simp [hne]; rw [sq]; exact h2.symm
    have hUsq : U * U = 1 := by
      dsimp only [U]
      have hsum_sq : (X + A) * (X + A) = (2 : ℂ) • (1 : B.Alg) := by
        rw [add_mul, mul_add X, mul_add A, hX_sq, hAsq, two_smul]
        calc 1 + X * A + (A * X + 1) = (1 + 1) + (X * A + A * X) := by abel
          _ = 1 + 1 := by rw [hanti, add_zero]
      rw [smul_mul_smul_comm, hsum_sq, smul_smul, hsqrt2, one_smul]
    have hUsa : star U = U := by
      dsimp only [U]
      rw [star_smul, star_add, hX_sa.star_eq, hAsa.star_eq,
        show star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ by simp]
    let rot : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
      innerStarAlgEquiv (by rw [hUsa]; exact hUsq) (by rw [hUsa]; exact hUsq)
    refine ⟨rot, ?_⟩
    change U * X * star U = A
    rw [hUsa]; dsimp only [U]
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
    have hAXA : A * X * A = -X := by
      rw [eq_neg_of_add_eq_zero_right hanti, neg_mul, mul_assoc, hAsq, mul_one]
    have hmid : (X + A) * X * (X + A) = (2 : ℂ) • A := by
      calc (X + A) * X * (X + A) = (1 + A * X) * (X + A) := by rw [add_mul, hX_sq]
        _ = (1 * X + 1 * A) + (A * X * X + A * X * A) := by
              rw [add_mul, mul_add 1, mul_add (A * X)]
        _ = (X + A) + (A + -X) := by rw [one_mul, one_mul, mul_assoc, hX_sq, mul_one, hAXA]
        _ = (2 : ℂ) • A := by rw [two_smul]; abel
    rw [hmid, smul_smul, hsqrt2, one_smul]
  rcases hmk_rot Y hY_sa hY_sq hXYanti with ⟨rotY, hrotY⟩
  rcases hmk_rot Z hZ_sa hZ_sq (by rw [add_comm]; exact hZXanti) with ⟨rotZ, hrotZ⟩
  refine ⟨ω, flipAut, signAut, rotY, rotZ, X, hω1,
    by ext a; exact hωflip a, by ext a; rfl,
    hX_cent, by rwa [hrotY], by rwa [hrotZ],
    hX_sa, by rwa [hrotY], by rwa [hrotZ],
    by rw [hX_sa.star_eq]; exact hX_sq,
    by rw [hrotY, hY_sa.star_eq]; exact hY_sq,
    by rw [hrotZ, hZ_sa.star_eq]; exact hZ_sq,
    by rw [hrotY, hrotZ]; exact hXY,
    by rw [hrotY, hrotZ]; exact hZX,
    by rw [hrotY]; exact hXYanti,
    by rw [hrotZ]; exact hZXanti,
    hflipX, by rw [hrotY]; exact hflipY, by rw [hrotZ]; exact hflipZ,
    rfl, rfl, rfl,
    hωX, by rw [hrotY]; exact hωY, by rw [hrotZ]; exact hωZ⟩

end BoundedSystem
