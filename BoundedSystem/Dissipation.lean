module

public import BoundedSystem.Dynamics
public import BoundedSystem.Entropy
public import BoundedSystem.Foliation
public import BoundedSystem.Information

/-!
This module develops the GKSL / Lindblad dissipative layer for any `BoundedSystem`:

- Markov dissipator `markovDissipator Φ X = Φ X - X` for a positive linear map
  `Φ : B.Alg →ₚ[ℂ] B.Alg` and generator
  `lindbladGen H Φ X = innerDeriv H X + markovDissipator Φ X`, with unitality, additivity, and
  `*-preservation`.
- Algebraic carré du champ `carreDuChamp H Φ X Y`, Leibniz cancellation of `H`, Kadison–Schwarz
  positivity `0 ≤ carreDuChamp H Φ X X` (including `projPinch_kadison_schwarz`), and the
  multiplicative identity `carreDuChamp H Φ X Y = star (Φ X - X) * (Φ Y - Y)`.
- GNS seminorm dissipation: Dirichlet-form lower bound and non-positive decay
  `(ω (X * lindbladGen H Φ X)).re ≤ 0` (vanishing iff `Φ X = X` for faithful `ω`) for any
  `ω`-invariant `*-preserving` Kadison–Schwarz channel `Φ`, equality
  `(ω (X * lindbladGen H Φ X)).re = -gnsNormSq ω (X - Φ X)` for `ω`-symmetric idempotent channels,
  and inductive multi-channel closure `lindblad_add_channel`.
- Existence witness `BoundedSystem.exists_open_quantum_lindblad_witness`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralDissipation

variable {B : BoundedSystem.{u}}

/-- Every unital `*-endomorphism` `α : B.Alg →⋆ₐ[ℂ] B.Alg` packaged as a positive linear map. -/
def starAlgHomPosMap (α : B.Alg →⋆ₐ[ℂ] B.Alg) : B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap := α.toLinearMap
  monotone' := by
    intro x y hxy
    rw [StarOrderedRing.le_iff] at hxy
    rcases hxy with ⟨p, hp, rfl⟩
    change α x ≤ α (x + p)
    rw [map_add]
    have hfp : (0 : B.Alg) ≤ α p := by
      induction hp using AddSubmonoid.closure_induction with
      | mem _ hs =>
        rcases hs with ⟨s, rfl⟩
        rw [map_mul, map_star]
        exact star_mul_self_nonneg (α s)
      | zero => rw [map_zero]
      | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
    exact le_add_of_nonneg_right hfp

theorem starAlgHomPosMap_apply (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    starAlgHomPosMap α x = α x := rfl

/-- Markov / GKSL dissipator `Φ X - X` of a positive linear map `Φ : B.Alg →ₚ[ℂ] B.Alg`. -/
def markovDissipator (Φ : B.Alg →ₚ[ℂ] B.Alg) (X : B.Alg) : B.Alg :=
  Φ X - X

/-- Combined unitary + dissipative GKSL / Lindblad generator
`lindbladGen H Φ X = innerDeriv H X + markovDissipator Φ X`. -/
noncomputable def lindbladGen (H : B.Alg) (Φ : B.Alg →ₚ[ℂ] B.Alg) (X : B.Alg) : B.Alg :=
  innerDeriv H X + markovDissipator Φ X

/-- Algebraic carré du champ `L(X* Y) - L(X)* Y - X* L(Y)` of `lindbladGen H Φ`. -/
noncomputable def carreDuChamp (H : B.Alg) (Φ : B.Alg →ₚ[ℂ] B.Alg) (X Y : B.Alg) : B.Alg :=
  lindbladGen H Φ (star X * Y) - star (lindbladGen H Φ X) * Y - star X * lindbladGen H Φ Y

theorem markovDissipator_one {Φ : B.Alg →ₚ[ℂ] B.Alg} (hΦ1 : Φ 1 = 1) :
    markovDissipator Φ 1 = 0 := by
  rw [markovDissipator, hΦ1, sub_self]

theorem lindbladGen_one (H : B.Alg) {Φ : B.Alg →ₚ[ℂ] B.Alg} (hΦ1 : Φ 1 = 1) :
    lindbladGen H Φ 1 = 0 := by
  rw [lindbladGen, innerDeriv_one, markovDissipator_one hΦ1, add_zero]

theorem markovDissipator_add (Φ : B.Alg →ₚ[ℂ] B.Alg) (X Y : B.Alg) :
    markovDissipator Φ (X + Y) = markovDissipator Φ X + markovDissipator Φ Y := by
  unfold markovDissipator
  rw [map_add]
  abel

theorem lindbladGen_add (H : B.Alg) (Φ : B.Alg →ₚ[ℂ] B.Alg) (X Y : B.Alg) :
    lindbladGen H Φ (X + Y) = lindbladGen H Φ X + lindbladGen H Φ Y := by
  rw [lindbladGen, lindbladGen, lindbladGen, map_add, markovDissipator_add]
  abel

theorem markovDissipator_star {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x)) (X : B.Alg) :
    star (markovDissipator Φ X) = markovDissipator Φ (star X) := by
  unfold markovDissipator
  rw [star_sub, hΦstar]

theorem lindbladGen_star {H : B.Alg} (hH : IsSelfAdjoint H) {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x)) (X : B.Alg) :
    star (lindbladGen H Φ X) = lindbladGen H Φ (star X) := by
  rw [lindbladGen, lindbladGen, star_add, innerDeriv_star hH, markovDissipator_star hΦstar]

/-- For a `*-preserving` channel `Φ`, `H` cancels by the Leibniz rule, splitting
`carreDuChamp H Φ X X` into the Kadison–Schwarz defect and `star (Φ X - X) * (Φ X - X)`. -/
theorem carreDuChamp_eq_kadison_schwarz {H : B.Alg} (hH : IsSelfAdjoint H) {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x)) (X : B.Alg) :
    carreDuChamp H Φ X X =
      (Φ (star X * X) - Φ (star X) * Φ X) + star (Φ X - X) * (Φ X - X) := by
  unfold carreDuChamp lindbladGen
  rw [innerDeriv_mul, star_add (innerDeriv H X), innerDeriv_star hH, markovDissipator_star hΦstar]
  have hcancel :
      (innerDeriv H (star X) * X + star X * innerDeriv H X + markovDissipator Φ (star X * X)) -
        (innerDeriv H (star X) + markovDissipator Φ (star X)) * X -
        star X * (innerDeriv H X + markovDissipator Φ X) =
      markovDissipator Φ (star X * X) - markovDissipator Φ (star X) * X -
        star X * markovDissipator Φ X := by
    simp only [add_mul, mul_add]
    abel
  rw [hcancel]
  unfold markovDissipator
  rw [star_sub, hΦstar]
  noncomm_ring

/-- Operator positivity `0 ≤ carreDuChamp H Φ X X` for a `*-preserving` Kadison–Schwarz
channel `Φ`. -/
theorem carreDuChamp_self_nonneg {H : B.Alg} (hH : IsSelfAdjoint H) {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hKS : ∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a)) (X : B.Alg) :
    (0 : B.Alg) ≤ carreDuChamp H Φ X X := by
  rw [carreDuChamp_eq_kadison_schwarz hH hΦstar]
  exact add_nonneg (sub_nonneg.mpr (hKS X)) (star_mul_self_nonneg (Φ X - X))

/-- Complementary projective pinching `projPinch P Q` satisfies the Kadison–Schwarz inequality. -/
theorem projPinch_kadison_schwarz {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hsum : P + Q = 1) (hPQ : P * Q = 0) (a : B.Alg) :
    projPinch P Q (star a) * projPinch P Q a ≤ projPinch P Q (star a * a) := by
  have hQP : Q * P = 0 := by
    have h := congrArg star hPQ
    simpa [star_mul, hP.2.star_eq, hQ.2.star_eq] using h
  have hdiff : projPinch P Q (star a * a) - projPinch P Q (star a) * projPinch P Q a =
      star (Q * a * P) * (Q * a * P) + star (P * a * Q) * (P * a * Q) := by
    unfold projPinch
    have hsum' : star a * a = star a * (P + Q) * a := by rw [hsum, mul_one]
    have h1 : P * (star a * a) * P = P * star a * P * (P * a * P) +
        star (Q * a * P) * (Q * a * P) := by
      calc P * (star a * a) * P
          = P * (star a * (P + Q) * a) * P := by rw [← hsum']
        _ = P * star a * P * a * P + P * star a * Q * a * P := by
              simp only [mul_add, add_mul, mul_assoc]
        _ = P * star a * P * (P * a * P) + star (Q * a * P) * (Q * a * P) := by
              simp only [star_mul, hP.2.star_eq, hQ.2.star_eq, mul_assoc]
              rw [← mul_assoc P P (a * P), hP.1, ← mul_assoc Q Q (a * P), hQ.1]
    have h2 : Q * (star a * a) * Q = Q * star a * Q * (Q * a * Q) +
        star (P * a * Q) * (P * a * Q) := by
      calc Q * (star a * a) * Q
          = Q * (star a * (P + Q) * a) * Q := by rw [← hsum']
        _ = Q * star a * P * a * Q + Q * star a * Q * a * Q := by
              simp only [mul_add, add_mul, mul_assoc]
        _ = Q * star a * Q * (Q * a * Q) + star (P * a * Q) * (P * a * Q) := by
              rw [add_comm]
              simp only [star_mul, hP.2.star_eq, hQ.2.star_eq, mul_assoc]
              rw [← mul_assoc Q Q (a * Q), hQ.1, ← mul_assoc P P (a * Q), hP.1]
    have hmul : (P * star a * P + Q * star a * Q) * (P * a * P + Q * a * Q) =
        P * star a * P * (P * a * P) + Q * star a * Q * (Q * a * Q) := by
      rw [add_mul, mul_add, mul_add]
      have hc1 : P * star a * P * (Q * a * Q) = 0 := by
        calc P * star a * P * (Q * a * Q) = P * star a * (P * Q) * a * Q := by
              simp only [mul_assoc]
          _ = 0 := by rw [hPQ, mul_zero, zero_mul, zero_mul]
      have hc2 : Q * star a * Q * (P * a * P) = 0 := by
        calc Q * star a * Q * (P * a * P) = Q * star a * (Q * P) * a * P := by
              simp only [mul_assoc]
          _ = 0 := by rw [hQP, mul_zero, zero_mul, zero_mul]
      rw [hc1, hc2, add_zero, zero_add]
    rw [h1, h2, hmul]
    abel
  exact sub_nonneg.mp
    (by rw [hdiff]; exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))

/-- For any multiplicative `*-preserving` channel `Φ`, the unitary part `H` cancels by the Leibniz
rule, leaving `carreDuChamp H Φ X Y = star (Φ X - X) * (Φ Y - Y)`. -/
theorem carreDuChamp_eq_of_mul {H : B.Alg} (hH : IsSelfAdjoint H) {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hΦmul : ∀ a b : B.Alg, Φ (a * b) = Φ a * Φ b) (X Y : B.Alg) :
    carreDuChamp H Φ X Y = star (Φ X - X) * (Φ Y - Y) := by
  unfold carreDuChamp lindbladGen
  rw [innerDeriv_mul, star_add (innerDeriv H X), innerDeriv_star hH, markovDissipator_star hΦstar]
  have hcancel :
      (innerDeriv H (star X) * Y + star X * innerDeriv H Y + markovDissipator Φ (star X * Y)) -
        (innerDeriv H (star X) + markovDissipator Φ (star X)) * Y -
        star X * (innerDeriv H Y + markovDissipator Φ Y) =
      markovDissipator Φ (star X * Y) - markovDissipator Φ (star X) * Y -
        star X * markovDissipator Φ Y := by
    simp only [add_mul, mul_add]
    abel
  rw [hcancel]
  unfold markovDissipator
  rw [hΦmul, ← hΦstar, star_sub]
  noncomm_ring

theorem carreDuChamp_self_nonneg_of_mul {H : B.Alg} (hH : IsSelfAdjoint H) {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hΦmul : ∀ a b : B.Alg, Φ (a * b) = Φ a * Φ b) (X : B.Alg) :
    (0 : B.Alg) ≤ carreDuChamp H Φ X X := by
  rw [carreDuChamp_eq_of_mul hH hΦstar hΦmul]
  exact star_mul_self_nonneg (Φ X - X)

theorem carreDuChamp_eq_zero_iff_of_mul {H : B.Alg} (hH : IsSelfAdjoint H) {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hΦmul : ∀ a b : B.Alg, Φ (a * b) = Φ a * Φ b) (X : B.Alg) :
    carreDuChamp H Φ X X = 0 ↔ Φ X = X := by
  rw [carreDuChamp_eq_of_mul hH hΦstar hΦmul]
  constructor
  · intro h0
    have hn : ‖Φ X - X‖ * ‖Φ X - X‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))
  · intro hfix
    rw [sub_eq_zero.mpr hfix, star_zero, zero_mul]

/-- Any `ω`-invariant channel `Φ` leaves `ω` stationary under `markovDissipator Φ`. -/
theorem posMap_markovDissipator_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (X : B.Alg) :
    ω (markovDissipator Φ X) = 0 := by
  rw [markovDissipator, map_sub, hinv, sub_self]

/-- For centralizer `H` and `ω`-invariant `Φ`, `ω (lindbladGen H Φ X) = 0` for every `X`. -/
theorem posMap_lindbladGen_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg} {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (X : B.Alg) :
    ω (lindbladGen H Φ X) = 0 := by
  unfold lindbladGen
  rw [map_add, innerDeriv_apply, map_smul, map_sub, hH_cent X, sub_self, smul_zero,
    posMap_markovDissipator_eq_zero hinv, add_zero]

/-- Dirichlet-form lower bound `gnsNormSq ω (Φ X - X) ≤ (ω (carreDuChamp H Φ X X)).re` for an
`ω`-invariant `*-preserving` Kadison–Schwarz channel `Φ`. -/
theorem gnsNormSq_sub_le_re_posMap_carreDuChamp {ω : B.Alg →ₚ[ℂ] ℂ} {H X : B.Alg}
    {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (hX : IsSelfAdjoint X)
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hKS : ∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a)) :
    gnsNormSq ω (Φ X - X) ≤ (ω (carreDuChamp H Φ X X)).re := by
  have hΦX_sa : star (Φ X) = Φ X := by rw [hΦstar, hX.star_eq]
  have hsub_sa : star (Φ X - X) = Φ X - X := by rw [star_sub, hΦX_sa, hX.star_eq]
  have hks_re : (ω (Φ X * Φ X)).re ≤ (ω (X * X)).re := by
    have hle : Φ X * Φ X ≤ Φ (X * X) := by simpa [hX.star_eq] using hKS X
    have hωle : (ω (Φ X * Φ X)).re ≤ (ω (Φ (X * X))).re :=
      (Complex.le_def.mp (ω.mono hle)).1
    rwa [hinv (X * X)] at hωle
  have hcross : (ω (Φ X * X)).re = (ω (X * Φ X)).re := by
    have hst : star (X * Φ X) = Φ X * X := by rw [star_mul, hΦX_sa, hX.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  have hnorm : gnsNormSq ω (Φ X - X) =
      (ω (Φ X * Φ X)).re - (ω (Φ X * X)).re - (ω (X * Φ X)).re + (ω (X * X)).re := by
    unfold gnsNormSq
    rw [hsub_sa, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re]
    ring
  have hH0 : ω (innerDeriv H (X * X)) = 0 := by
    rw [innerDeriv_apply, map_smul, map_sub, hH_cent (X * X), sub_self, smul_zero]
  have hsymH : (ω (innerDeriv H X * X)).re = (ω (X * innerDeriv H X)).re := by
    have hst : star (X * innerDeriv H X) = innerDeriv H X * X := by
      rw [star_mul, innerDeriv_star hH, hX.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  have hHre : (ω (X * innerDeriv H X)).re = 0 := by
    have h := congrArg Complex.re hH0
    rw [innerDeriv_mul H X X, map_add, Complex.add_re, Complex.zero_re] at h
    linarith
  have hsymL : (ω (star (lindbladGen H Φ X) * X)).re = (ω (X * lindbladGen H Φ X)).re := by
    have hst : star (X * lindbladGen H Φ X) = star (lindbladGen H Φ X) * X := by
      rw [star_mul, hX.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  have hLre : (ω (X * lindbladGen H Φ X)).re = (ω (X * Φ X)).re - (ω (X * X)).re := by
    rw [lindbladGen, markovDissipator, mul_add, mul_sub, map_add, map_sub,
      Complex.add_re, Complex.sub_re, hHre, zero_add]
  have hcdc_re : (ω (carreDuChamp H Φ X X)).re =
      -((ω (X * lindbladGen H Φ X)).re + (ω (X * lindbladGen H Φ X)).re) := by
    unfold carreDuChamp
    rw [map_sub, map_sub, posMap_lindbladGen_eq_zero hH_cent hinv, hX.star_eq,
      Complex.sub_re, Complex.sub_re, Complex.zero_re, zero_sub, hsymL]
    ring
  rw [hnorm, hcdc_re, hLre, hcross]
  linarith

/-- For centralizer self-adjoint `H`, self-adjoint `X`, and an `ω`-symmetric idempotent
`*-preserving` channel `Φ`, `(ω (X * lindbladGen H Φ X)).re = -gnsNormSq ω (X - Φ X)`. -/
theorem re_posMap_mul_lindbladGen {ω : B.Alg →ₚ[ℂ] ℂ} {H X : B.Alg} {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (hX : IsSelfAdjoint X)
    (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hsym : ∀ a b : B.Alg, ω (a * Φ b) = ω (Φ a * b))
    (hidem : ∀ x : B.Alg, Φ (Φ x) = Φ x) :
    (ω (X * lindbladGen H Φ X)).re = -gnsNormSq ω (X - Φ X) := by
  have hH0 : ω (innerDeriv H (X * X)) = 0 := by
    rw [innerDeriv_apply, map_smul, map_sub, hH_cent (X * X), sub_self, smul_zero]
  have hleib : innerDeriv H (X * X) = innerDeriv H X * X + X * innerDeriv H X :=
    innerDeriv_mul H X X
  have hsymH : (ω (innerDeriv H X * X)).re = (ω (X * innerDeriv H X)).re := by
    have hst : star (X * innerDeriv H X) = innerDeriv H X * X := by
      rw [star_mul, innerDeriv_star hH, hX.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  have h0re : (ω (innerDeriv H X * X)).re + (ω (X * innerDeriv H X)).re = 0 := by
    have h := congrArg Complex.re hH0
    rw [hleib, map_add, Complex.add_re, Complex.zero_re] at h
    exact h
  have hHre : (ω (X * innerDeriv H X)).re = 0 := by linarith
  have hΦX_sa : star (Φ X) = Φ X := by rw [hΦstar, hX.star_eq]
  have hsub_sa : star (X - Φ X) = X - Φ X := by rw [star_sub, hX.star_eq, hΦX_sa]
  have h1 : ω (Φ X * X) = ω (X * Φ X) := (hsym X X).symm
  have h2 : ω (Φ X * Φ X) = ω (X * Φ X) := by rw [← hsym X (Φ X), hidem X]
  have hsq : ω (star (X - Φ X) * (X - Φ X)) = ω (X * X) - ω (X * Φ X) := by
    rw [hsub_sa, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, h1, h2]
    ring
  have hdiss : ω (X * markovDissipator Φ X) = ω (X * Φ X) - ω (X * X) := by
    rw [markovDissipator, mul_sub, map_sub]
  have hre_diss : (ω (X * markovDissipator Φ X)).re = -gnsNormSq ω (X - Φ X) := by
    unfold gnsNormSq
    rw [hsq, hdiss, Complex.sub_re, Complex.sub_re]
    ring
  rw [lindbladGen, mul_add, map_add, Complex.add_re, hHre, zero_add, hre_diss]

/-- `(ω (X * lindbladGen H Φ X)).re ≤ 0` for centralizer self-adjoint `H`, self-adjoint `X`, and
an `ω`-invariant `*-preserving` Kadison–Schwarz channel `Φ`. -/
theorem re_posMap_mul_lindbladGen_nonpos {ω : B.Alg →ₚ[ℂ] ℂ} {H X : B.Alg} {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (hX : IsSelfAdjoint X)
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hKS : ∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a)) :
    (ω (X * lindbladGen H Φ X)).re ≤ 0 := by
  have hlb := gnsNormSq_sub_le_re_posMap_carreDuChamp hH_cent hH hX hinv hΦstar hKS
  have hnn : 0 ≤ gnsNormSq ω (Φ X - X) := gnsNormSq_nonneg ω (Φ X - X)
  have hsymL : (ω (star (lindbladGen H Φ X) * X)).re = (ω (X * lindbladGen H Φ X)).re := by
    have hst : star (X * lindbladGen H Φ X) = star (lindbladGen H Φ X) * X := by
      rw [star_mul, hX.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  unfold carreDuChamp at hlb
  rw [map_sub, map_sub, posMap_lindbladGen_eq_zero hH_cent hinv, hX.star_eq,
    Complex.sub_re, Complex.sub_re, Complex.zero_re, zero_sub, hsymL] at hlb
  linarith

/-- For faithful `ω`, centralizer self-adjoint `H`, self-adjoint `X`, and an `ω`-invariant
`*-preserving` Kadison–Schwarz channel `Φ`, `(ω (X * lindbladGen H Φ X)).re = 0 ↔ Φ X = X`. -/
theorem re_posMap_mul_lindbladGen_eq_zero_iff {ω : B.Alg →ₚ[ℂ] ℂ} {H X : B.Alg}
    {Φ : B.Alg →ₚ[ℂ] B.Alg} (hfaith : IsFaithful ω)
    (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H) (hX : IsSelfAdjoint X)
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hKS : ∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a)) :
    (ω (X * lindbladGen H Φ X)).re = 0 ↔ Φ X = X := by
  have hlb := gnsNormSq_sub_le_re_posMap_carreDuChamp hH_cent hH hX hinv hΦstar hKS
  have hsymL : (ω (star (lindbladGen H Φ X) * X)).re = (ω (X * lindbladGen H Φ X)).re := by
    have hst : star (X * lindbladGen H Φ X) = star (lindbladGen H Φ X) * X := by
      rw [star_mul, hX.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  have hcdc_eq : (ω (carreDuChamp H Φ X X)).re =
      -(ω (X * lindbladGen H Φ X)).re - (ω (X * lindbladGen H Φ X)).re := by
    unfold carreDuChamp
    rw [map_sub, map_sub, posMap_lindbladGen_eq_zero hH_cent hinv, hX.star_eq,
      Complex.sub_re, Complex.sub_re, Complex.zero_re, zero_sub, hsymL]
  constructor
  · intro h0
    have hnn : 0 ≤ gnsNormSq ω (Φ X - X) := gnsNormSq_nonneg ω (Φ X - X)
    have hpur0 : gnsNormSq ω (Φ X - X) = 0 := by linarith
    have him0 : (ω (star (Φ X - X) * (Φ X - X))).im = 0 :=
      (Complex.nonneg_iff.mp (ω.map_nonneg (star_mul_self_nonneg (Φ X - X)))).2.symm
    exact sub_eq_zero.mp (hfaith (Φ X - X) (Complex.ext hpur0 him0))
  · intro hfix
    have hH0 : ω (innerDeriv H (X * X)) = 0 := by
      rw [innerDeriv_apply, map_smul, map_sub, hH_cent (X * X), sub_self, smul_zero]
    have hsymH : (ω (innerDeriv H X * X)).re = (ω (X * innerDeriv H X)).re := by
      have hst : star (X * innerDeriv H X) = innerDeriv H X * X := by
        rw [star_mul, innerDeriv_star hH, hX.star_eq]
      rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
    have hHre : (ω (X * innerDeriv H X)).re = 0 := by
      have h := congrArg Complex.re hH0
      rw [innerDeriv_mul H X X, map_add, Complex.add_re, Complex.zero_re] at h
      linarith
    rw [lindbladGen, markovDissipator, hfix, sub_self, add_zero, hHre]

/-- For faithful `ω`, centralizer self-adjoint `H`, self-adjoint `X`, and an `ω`-invariant
`*-preserving` Kadison–Schwarz channel `Φ`, `Φ X ≠ X` implies
`0 < (ω (carreDuChamp H Φ X X)).re`. -/
theorem re_posMap_carreDuChamp_pos {ω : B.Alg →ₚ[ℂ] ℂ} {H X : B.Alg} {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hfaith : IsFaithful ω) (hH_cent : H ∈ stateCentralizer ω) (hH : IsSelfAdjoint H)
    (hX : IsSelfAdjoint X) (hinv : ∀ x : B.Alg, ω (Φ x) = ω x)
    (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hKS : ∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a)) (hne : Φ X ≠ X) :
    0 < (ω (carreDuChamp H Φ X X)).re := by
  have hlb := gnsNormSq_sub_le_re_posMap_carreDuChamp hH_cent hH hX hinv hΦstar hKS
  have hnn : 0 ≤ gnsNormSq ω (Φ X - X) := gnsNormSq_nonneg ω (Φ X - X)
  have hpos : 0 < gnsNormSq ω (Φ X - X) := by
    refine lt_of_le_of_ne hnn fun h0 ↦ hne ?_
    have him0 : (ω (star (Φ X - X) * (Φ X - X))).im = 0 :=
      (Complex.nonneg_iff.mp (ω.map_nonneg (star_mul_self_nonneg (Φ X - X)))).2.symm
    exact sub_eq_zero.mp (hfaith (Φ X - X) (Complex.ext h0.symm him0))
  exact lt_of_lt_of_le hpos hlb

/-- Adding an `ω`-symmetric idempotent `*-preserving` channel `Φ` to `Y` subtracts
`gnsNormSq ω (X - Φ X)` from `(ω (X * Y)).re`. -/
theorem lindblad_add_channel {ω : B.Alg →ₚ[ℂ] ℂ} {Y X : B.Alg} {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hX : IsSelfAdjoint X) (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hsym : ∀ a b : B.Alg, ω (a * Φ b) = ω (Φ a * b)) (hidem : ∀ x : B.Alg, Φ (Φ x) = Φ x) :
    (ω (X * (Y + markovDissipator Φ X))).re = (ω (X * Y)).re - gnsNormSq ω (X - Φ X) := by
  have hL := re_posMap_mul_lindbladGen (zero_mem (stateCentralizer ω)) (star_zero B.Alg) hX
    hΦstar hsym hidem
  have hL' : (ω (X * markovDissipator Φ X)).re = -gnsNormSq ω (X - Φ X) := by
    simpa [lindbladGen, innerDeriv_apply] using hL
  rw [mul_add, map_add, Complex.add_re, hL']
  ring

/-- When `(ω (X * Y)).re ≤ 0`, adding an `ω`-invariant `*-preserving` Kadison–Schwarz channel `Φ`
yields `(ω (X * (Y + markovDissipator Φ X))).re = 0` iff `(ω (X * Y)).re = 0` and `Φ X = X`. -/
theorem lindblad_add_channel_eq_zero_iff {ω : B.Alg →ₚ[ℂ] ℂ} {Y X : B.Alg} {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hfaith : IsFaithful ω) (hX : IsSelfAdjoint X)
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (hΦstar : ∀ x : B.Alg, star (Φ x) = Φ (star x))
    (hKS : ∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a))
    (hY : (ω (X * Y)).re ≤ 0) :
    (ω (X * (Y + markovDissipator Φ X))).re = 0 ↔ (ω (X * Y)).re = 0 ∧ Φ X = X := by
  have hle : (ω (X * markovDissipator Φ X)).re ≤ 0 := by
    simpa [lindbladGen, innerDeriv_apply] using
      re_posMap_mul_lindbladGen_nonpos (zero_mem (stateCentralizer ω)) (star_zero B.Alg) hX
        hinv hΦstar hKS
  have hiff : (ω (X * markovDissipator Φ X)).re = 0 ↔ Φ X = X := by
    simpa [lindbladGen, innerDeriv_apply] using
      re_posMap_mul_lindbladGen_eq_zero_iff hfaith (zero_mem (stateCentralizer ω))
        (star_zero B.Alg) hX hinv hΦstar hKS
  rw [mul_add, map_add, Complex.add_re]
  constructor
  · intro h0
    have hY0 : (ω (X * Y)).re = 0 := by linarith
    have hM0 : (ω (X * markovDissipator Φ X)).re = 0 := by linarith
    exact ⟨hY0, hiff.mp hM0⟩
  · rintro ⟨hY0, hfix⟩
    rw [hY0, hiff.mpr hfix, add_zero]

end GeneralDissipation

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a normalized faithful state `ω`, a centralizer Hamiltonian `H`,
a unital `ω`-invariant `ω`-symmetric idempotent Kadison–Schwarz channel `Φ`, and a self-adjoint
observable `X` with nontrivial unitary evolution, nontrivial dissipation,
`0 ≤ carreDuChamp H Φ X X`, `0 < (ω (carreDuChamp H Φ X X)).re`, and
`(ω (X * lindbladGen H Φ X)).re = -gnsNormSq ω (X - Φ X) < 0`. -/
theorem exists_open_quantum_lindblad_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (H X : B.Alg) (Φ : B.Alg →ₚ[ℂ] B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      H ∈ stateCentralizer ω ∧ IsSelfAdjoint H ∧
      IsSelfAdjoint X ∧
      Φ 1 = 1 ∧ (∀ y : B.Alg, star (Φ y) = Φ (star y)) ∧
      (∀ y : B.Alg, Φ (Φ y) = Φ y) ∧ (∀ y : B.Alg, ω (Φ y) = ω y) ∧
      (∀ a b : B.Alg, ω (a * Φ b) = ω (Φ a * b)) ∧
      (∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a)) ∧
      innerDeriv H X ≠ 0 ∧
      markovDissipator Φ X ≠ 0 ∧
      (0 : B.Alg) ≤ carreDuChamp H Φ X X ∧
      0 < (ω (carreDuChamp H Φ X X)).re ∧
      (ω (X * lindbladGen H Φ X)).re = -gnsNormSq ω (X - Φ X) ∧
      (ω (X * lindbladGen H Φ X)).re < 0 := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, _, P, Q, e, _, hω1, hfaith, _, _, _, _, hP, hQ, hPQ, hsum, he_star, hstar_e, he_sq,
      hP_cent, hQ_cent, _, _, hωP_pos, _⟩
  let H : B.Alg := P - Q
  let X : B.Alg := e + star e
  have hH_cent : H ∈ stateCentralizer ω := sub_mem hP_cent hQ_cent
  have hH_sa : IsSelfAdjoint H := by
    change star (P - Q) = P - Q; rw [star_sub, hP.2.star_eq, hQ.2.star_eq]
  have hX_sa : IsSelfAdjoint X := by
    change star (e + star e) = e + star e; rw [star_add, star_star, add_comm]
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
  have hPe : P * e = e := by
    have hQe : Q * e = 0 := by rw [← hstar_e, mul_assoc, he_sq, mul_zero]
    calc P * e = (P + Q) * e := by rw [add_mul, hQe, add_zero]
      _ = e := by rw [hsum, one_mul]
  have hPse : P * star e = 0 := by
    have heP : e * P = 0 := by rw [← he_star, ← mul_assoc, he_sq, zero_mul]
    have h := congrArg star heP; simpa [star_mul, hP.2.star_eq] using h
  have hPX : P * X = e := by dsimp only [X]; rw [mul_add, hPe, hPse, add_zero]
  have hXP : X * P = star e := by
    have h := congrArg star hPX; simpa [star_mul, hP.2.star_eq, hX_sa.star_eq] using h
  have hcomm_ne : P * X - X * P ≠ 0 := by
    rw [hPX, hXP]; intro h0
    have heq : e = star e := sub_eq_zero.mp h0
    exact hP_ne0 (by rw [← he_star, ← heq, he_sq])
  have hH_eq : H = (2 : ℂ) • P - 1 := by
    have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
    dsimp only [H]; rw [hQeq, two_smul]; abel
  have hcomm_HX : H * X - X * H = (2 : ℂ) • (P * X - X * P) := by
    rw [hH_eq]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hderiv_ne : innerDeriv H X ≠ 0 := by
    rw [innerDeriv_apply, hcomm_HX, smul_smul]
    intro h0
    have hne : Complex.I * (2 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by norm_num)
    exact hcomm_ne ((smul_eq_zero.mp h0).resolve_left hne)
  let Φ : B.Alg →ₚ[ℂ] B.Alg := projPinchPosMap hP hQ
  have hΦ1 : Φ 1 = 1 := projPinch_one hP hQ hsum
  have hΦinv : ∀ y : B.Alg, ω (Φ y) = ω y := posMap_projPinch hP hQ hsum hP_cent
  have hΦstar : ∀ y : B.Alg, star (Φ y) = Φ (star y) := projPinch_star hP hQ
  have hΦidem : ∀ y : B.Alg, Φ (Φ y) = Φ y := projPinch_idem hP hQ hPQ
  have hΦsym : ∀ a b : B.Alg, ω (a * Φ b) = ω (Φ a * b) := fun a b ↦ by
    change ω (a * projPinch P Q b) = ω (projPinch P Q a * b)
    have h1' := posMap_star_mul_projPinch hP hQ hsum hPQ hP_cent (star a) b
    rw [projPinch_star hP hQ, star_star] at h1'
    have h2' := posMap_star_mul_projPinch hP hQ hsum hPQ hP_cent b (star a)
    have h2s := congrArg star h2'
    rw [← posMap_star ω, ← posMap_star ω, star_mul, star_mul, star_star, star_star,
      projPinch_star hP hQ, star_star] at h2s
    rw [h2s, ← h1']
  have hpinch_ne : Φ X ≠ X := by
    intro hfix
    have hcomm : Commute P X := (projPinch_eq_self_iff_commute hP hQ hsum hPQ X).mp hfix
    exact hcomm_ne (sub_eq_zero.mpr hcomm.eq)
  have hdiss_ne : markovDissipator Φ X ≠ 0 := sub_ne_zero.mpr hpinch_ne
  have hΦKS : ∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a) :=
    projPinch_kadison_schwarz hP hQ hsum hPQ
  have hcdc_nn : (0 : B.Alg) ≤ carreDuChamp H Φ X X :=
    carreDuChamp_self_nonneg hH_sa hΦstar hΦKS X
  have hcdc_pos : 0 < (ω (carreDuChamp H Φ X X)).re :=
    re_posMap_carreDuChamp_pos hfaith hH_cent hH_sa hX_sa hΦinv hΦstar hΦKS hpinch_ne
  have hdecay_eq : (ω (X * lindbladGen H Φ X)).re = -gnsNormSq ω (X - Φ X) :=
    re_posMap_mul_lindbladGen hH_cent hH_sa hX_sa hΦstar hΦsym hΦidem
  have hdecay_neg : (ω (X * lindbladGen H Φ X)).re < 0 := by
    have hle := re_posMap_mul_lindbladGen_nonpos hH_cent hH_sa hX_sa hΦinv hΦstar hΦKS
    have hne0 : (ω (X * lindbladGen H Φ X)).re ≠ 0 := fun h0 ↦
      hpinch_ne ((re_posMap_mul_lindbladGen_eq_zero_iff hfaith hH_cent hH_sa hX_sa hΦinv hΦstar
        hΦKS).mp h0)
    exact lt_of_le_of_ne hle hne0
  exact ⟨ω, H, X, Φ, hω1, hfaith, hH_cent, hH_sa, hX_sa,
    hΦ1, hΦstar, hΦidem, hΦinv, hΦsym, hΦKS, hderiv_ne, hdiss_ne,
    hcdc_nn, hcdc_pos, hdecay_eq, hdecay_neg⟩

end BoundedSystem
