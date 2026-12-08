module

public import BoundedSystem.Dynamics

/-!
This module derives non-Abelian Yang-Mills gauge theory for any `BoundedSystem`:

- Curvature `fieldStrength D E = D ∘ E - E ∘ D` for linear covariant derivatives
  `D, E : B.Alg →L[ℂ] B.Alg`, proving antisymmetry, vanishing on commuting operators, and the
  Jacobi-Bianchi identity (`bianchi_identity`).
- Yang-Mills current `ymCurrent D E = fieldStrength D (fieldStrength D E)` and Yang-Mills density
  `ymDensity D E x = star (fieldStrength D E x) * fieldStrength D E x` with nonnegativity, symmetry,
  and `*-endomorphism` covariance.
- `exists_yang_mills_euler_lagrange_and_bianchi` constructs Pauli covariant derivatives satisfying
  the Bianchi identity with nonzero curvature, nonzero, nonnegative Yang-Mills density, and nonzero
  Yang-Mills current.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralYangMills

variable {B : BoundedSystem.{u}}

/-- Curvature `D ∘ E - E ∘ D` of two linear covariant derivatives `D, E : B.Alg →L[ℂ] B.Alg`. -/
noncomputable def fieldStrength (D E : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  D.comp E - E.comp D

theorem fieldStrength_antisymm (D E : B.Alg →L[ℂ] B.Alg) :
    fieldStrength E D = -fieldStrength D E := by
  unfold fieldStrength; abel

theorem fieldStrength_self (D : B.Alg →L[ℂ] B.Alg) :
    fieldStrength D D = 0 := by
  unfold fieldStrength; exact sub_self _

theorem fieldStrength_eq_zero_iff (D E : B.Alg →L[ℂ] B.Alg) :
    fieldStrength D E = 0 ↔ D.comp E = E.comp D :=
  sub_eq_zero

/-- Bianchi identity `F(D, F(E, G)) + F(E, F(G, D)) + F(G, F(D, E)) = 0` for any three linear
operators `D, E, G`. -/
theorem bianchi_identity (D E G : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    fieldStrength D (fieldStrength E G) x +
      fieldStrength E (fieldStrength G D) x +
      fieldStrength G (fieldStrength D E) x = 0 := by
  change (D (E (G x) - G (E x)) - (E (G (D x)) - G (E (D x)))) +
      (E (G (D x) - D (G x)) - (G (D (E x)) - D (G (E x)))) +
      (G (D (E x) - E (D x)) - (D (E (G x)) - E (D (G x)))) = 0
  simp only [map_sub]
  abel

/-- Yang-Mills current `fieldStrength D (fieldStrength D E)`. -/
noncomputable def ymCurrent (D E : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  fieldStrength D (fieldStrength D E)

/-- Yang-Mills Lagrangian density `star (fieldStrength D E x) * fieldStrength D E x`. -/
noncomputable def ymDensity (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  star (fieldStrength D E x) * fieldStrength D E x

theorem ymDensity_nonneg (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    (0 : B.Alg) ≤ ymDensity D E x :=
  star_mul_self_nonneg _

theorem ymDensity_symm (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    ymDensity E D x = ymDensity D E x := by
  unfold ymDensity
  rw [fieldStrength_antisymm]
  change star (-(fieldStrength D E x)) * (-(fieldStrength D E x)) = _
  rw [star_neg, neg_mul_neg]

theorem ymDensity_eq_zero_of_commute {D E : B.Alg →L[ℂ] B.Alg}
    (h : D.comp E = E.comp D) (x : B.Alg) :
    ymDensity D E x = 0 := by
  unfold ymDensity
  rw [(fieldStrength_eq_zero_iff D E).mpr h]
  change star (0 : B.Alg) * 0 = 0
  simp

/-- Covariance of `ymDensity` under any `*-endomorphism` `Φ` intertwining the operators. -/
theorem ymDensity_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {D E D' E' : B.Alg →L[ℂ] B.Alg}
    (hD : D'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp D)
    (hE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E) (x : B.Alg) :
    ymDensity D' E' (Φ x) = Φ (ymDensity D E x) := by
  have hD' : ∀ a : B.Alg, D' (Φ a) = Φ (D a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hD
  have hE' : ∀ a : B.Alg, E' (Φ a) = Φ (E a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hE
  have hF : fieldStrength D' E' (Φ x) = Φ (fieldStrength D E x) := by
    change D' (E' (Φ x)) - E' (D' (Φ x)) = Φ (D (E x) - E (D x))
    rw [hE' x, hD' (E x), hD' x, hE' (D x), map_sub]
  unfold ymDensity
  rw [hF, map_mul, map_star]

end GeneralYangMills

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits Pauli covariant derivatives
`(adOp (symGenOf e), adOp (fluxGenOf e), adOp (e * star e - star e * e))` satisfying the Bianchi
identity with nonzero curvature, nonzero, nonnegative Yang-Mills density, and nonzero Yang-Mills
current. -/
theorem exists_yang_mills_euler_lagrange_and_bianchi :
    ∃ e : B.Alg,
      IsSelfAdjoint (symGenOf e) ∧
      IsSelfAdjoint (fluxGenOf e) ∧
      IsSelfAdjoint (e * star e - star e * e) ∧
      fieldStrength (adOp (symGenOf e)) (adOp (fluxGenOf e)) ≠ 0 ∧
      (0 : B.Alg) ≤ ymDensity (adOp (symGenOf e)) (adOp (fluxGenOf e)) (symGenOf e) ∧
      ymDensity (adOp (symGenOf e)) (adOp (fluxGenOf e)) (symGenOf e) ≠ 0 ∧
      ymCurrent (adOp (symGenOf e)) (adOp (fluxGenOf e)) ≠ 0 ∧
      fieldStrength (adOp (symGenOf e))
          (fieldStrength (adOp (fluxGenOf e)) (adOp (e * star e - star e * e))) +
        fieldStrength (adOp (fluxGenOf e))
          (fieldStrength (adOp (e * star e - star e * e)) (adOp (symGenOf e))) +
        fieldStrength (adOp (e * star e - star e * e))
          (fieldStrength (adOp (symGenOf e)) (adOp (fluxGenOf e))) = 0 := by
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
  have heP : e * (e * star e) = 0 := by rw [← mul_assoc, hee, zero_mul]
  have hPs : (e * star e) * star e = 0 := by
    rw [mul_assoc, ← star_mul, hee, star_zero, mul_zero]
  have hsQ : star e * (star e * e) = 0 := by
    rw [← mul_assoc, ← star_mul, hee, star_zero, zero_mul]
  have hsP : star e * (e * star e) = star e := by
    have h := congrArg star hPe; simpa [star_mul, mul_assoc] using h
  have hQs : (star e * e) * star e = star e := by
    have h := congrArg star heQ; simpa [star_mul, mul_assoc] using h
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
  have hYsq : star Y * Y = 1 := by
    rw [hY.star_eq]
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
  have hFX : fieldStrength (adOp X) (adOp Y) X = (-4 : ℂ) • Y := by
    change X * (Y * X - X * Y) - (Y * X - X * Y) * X -
      (Y * (X * X - X * X) - (X * X - X * X) * Y) = (-4 : ℂ) • Y
    rw [sub_self, mul_zero, zero_mul, sub_self, sub_zero, hYX, hXY, neg_smul, sub_neg_eq_add,
      ← two_smul ℂ, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, hXZ, hZX, neg_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul,
      smul_smul]
    congr 1
    calc (2 : ℂ) * Complex.I * 2 * Complex.I = 4 * (Complex.I * Complex.I) := by ring
      _ = -4 := by rw [Complex.I_mul_I]; ring
  have hdens : ymDensity (adOp X) (adOp Y) X = (16 : ℂ) • (1 : B.Alg) := by
    unfold ymDensity
    rw [hFX, star_smul, smul_mul_smul_comm, hYsq]
    congr 1; simp; norm_num
  have hdens_ne : ymDensity (adOp X) (adOp Y) X ≠ 0 := by
    rw [hdens]
    intro h0
    exact one_ne_zero ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hF_ne : fieldStrength (adOp X) (adOp Y) ≠ 0 := fun h0 ↦
    hdens_ne (by unfold ymDensity; rw [h0]; change star (0 : B.Alg) * 0 = 0; simp)
  have hcurX : ymCurrent (adOp X) (adOp Y) X = ((8 : ℂ) * Complex.I) • Z := by
    change adOp X (fieldStrength (adOp X) (adOp Y) X) -
      fieldStrength (adOp X) (adOp Y) (adOp X X) = ((8 : ℂ) * Complex.I) • Z
    have hXX : adOp X X = 0 := by change X * X - X * X = 0; exact sub_self _
    rw [hFX, hXX, map_zero, sub_zero]
    change X * ((-4 : ℂ) • Y) - ((-4 : ℂ) • Y) * X = _
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hXY, hYX, ← sub_smul, smul_smul]
    congr 1; ring
  have hcur_ne : ymCurrent (adOp X) (adOp Y) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T X) h0
    change ymCurrent (adOp X) (adOp Y) X = 0 at h1
    rw [hcurX] at h1
    have hZ0 : Z = 0 :=
      (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    rw [hZ0, mul_zero] at hZsq
    exact one_ne_zero hZsq.symm
  exact ⟨e, hX, hY, hZ, hF_ne, ymDensity_nonneg _ _ _, hdens_ne, hcur_ne,
    by ext x; exact bianchi_identity (adOp X) (adOp Y) (adOp Z) x⟩

end BoundedSystem
