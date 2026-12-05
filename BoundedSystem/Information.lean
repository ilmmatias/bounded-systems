module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet

/-!
This module derives quantum channels, decoherence defects, and projective pinching on
`BoundedSystem`:

- Compressed Heisenberg dynamics `compressedHeisenberg P U X = P * (star U * X * U) * P` with
  two-Kraus decomposition and non-negative decoherence defect vanishing under commutativity.
- Complementary projective pinching `projPinch P Q x = P * x * P + Q * x * Q` and its positive
  linear map `projPinchPosMap hP hQ`, which is unital, star-preserving, idempotent, state-preserving
  on `stateCentralizer ω`, fixes the commutant of `P`, and sends off-diagonal square-zero
  propagators `dirPropagator f` to `1`.
- Inductive projective pinching `refinePinch P E x = P * x * P + (1 - P) * E x * (1 - P)` and its
  positive linear map `refinePinchPosMap hP E`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section KrausAndDecoherence

variable {B : BoundedSystem.{u}}

def compressedHeisenberg (P U X : B.Alg) : B.Alg :=
  P * (star U * X * U) * P

theorem compressedHeisenberg_two_kraus {P Q U X : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hsum : P + Q = 1) (hcomm : Commute P X) :
    compressedHeisenberg P U X =
      star (P * U * P) * X * (P * U * P) +
        star (Q * U * P) * X * (Q * U * P) := by
  have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
  have hcommQ : Commute Q X := by rw [hQeq]; exact (Commute.one_left X).sub_left hcomm
  have h1 : star (P * U * P) * X * (P * U * P) = P * star U * (P * X) * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc P X, hcomm.eq, mul_assoc X P (P * (U * P)), ← mul_assoc P P, hP.1,
        ← mul_assoc X P, ← hcomm.eq, mul_assoc]
  have h2 : star (Q * U * P) * X * (Q * U * P) = P * star U * (Q * X) * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq, hQ.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc Q X, hcommQ.eq, mul_assoc X Q (Q * (U * P)), ← mul_assoc Q Q, hQ.1,
        ← mul_assoc X Q, ← hcommQ.eq, mul_assoc]
  rw [h1, h2, compressedHeisenberg]
  calc P * (star U * X * U) * P = P * star U * ((P + Q) * X) * U * P := by
        rw [hsum, one_mul]; simp only [mul_assoc]
    _ = P * star U * (P * X) * U * P + P * star U * (Q * X) * U * P := by noncomm_ring

theorem compressedHeisenberg_decoherence_defect {P Q U X : B.Alg}
    (hP : IsProjection P) (hsum : P + Q = 1) (hU : U * star U = 1) :
    compressedHeisenberg P U (star X * X) -
        star (compressedHeisenberg P U X) * compressedHeisenberg P U X =
      star (Q * star U * X * U * P) * (Q * star U * X * U * P) := by
  have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
  subst hQeq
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

theorem compressedHeisenberg_decoherence_zero_of_commute {P U X : B.Alg}
    (hP : IsProjection P) (hU1 : U * star U = 1) (hU2 : star U * U = 1)
    (hPU : Commute P U) (hPX : Commute P X) :
    compressedHeisenberg P U (star X * X) -
      star (compressedHeisenberg P U X) * compressedHeisenberg P U X = 0 := by
  rw [compressedHeisenberg_decoherence_defect hP (by abel : P + (1 - P) = 1) hU1]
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

/-- Any element in `localizedSubalgebra P hP` admits the corner compression formula. -/
theorem localizedSubalgebra_two_kraus
    {P Q U X : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q) (hsum : P + Q = 1)
    (hX : X ∈ localizedSubalgebra P hP) :
    compressedHeisenberg P U X =
      star (P * U * P) * X * (P * U * P) +
        star (Q * U * P) * X * (Q * U * P) :=
  compressedHeisenberg_two_kraus hP hQ hsum (commute_of_mem_localizedSubalgebra hP hX).symm

/-- Inductive projective pinching `x ↦ P * x * P + (1 - P) * E x * (1 - P)`, refining the `(1 - P)`
corner by a positive linear map `E`. -/
def refinePinch (P : B.Alg) (E : B.Alg →ₚ[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  P * x * P + (1 - P) * E x * (1 - P)

theorem refinePinch_one {P : B.Alg} (hP : IsProjection P) {E : B.Alg →ₚ[ℂ] B.Alg}
    (hE1 : E 1 = 1) : refinePinch P E 1 = 1 := by
  simp only [refinePinch, hE1, mul_one, hP.1, hP.complement.1, add_sub_cancel]

theorem refinePinch_add (P : B.Alg) (E : B.Alg →ₚ[ℂ] B.Alg) (x y : B.Alg) :
    refinePinch P E (x + y) = refinePinch P E x + refinePinch P E y := by
  simp only [refinePinch, map_add, mul_add, add_mul]; abel

theorem refinePinch_star {P : B.Alg} (hP : IsProjection P) {E : B.Alg →ₚ[ℂ] B.Alg}
    (hEstar : ∀ u : B.Alg, E (star u) = star (E u)) (x : B.Alg) :
    refinePinch P E (star x) = star (refinePinch P E x) := by
  simp only [refinePinch, hEstar, star_add, star_mul, hP.2.star_eq, hP.complement.2.star_eq,
    mul_assoc]

end KrausAndDecoherence

section ProjPinchingRing

variable {B : BoundedSystem.{u}}

/-- Projective pinching `P * x * P + Q * x * Q` along complementary projections `P, Q`. -/
def projPinch (P Q x : B.Alg) : B.Alg :=
  P * x * P + Q * x * Q

theorem projPinch_zero (P Q : B.Alg) : projPinch P Q 0 = 0 := by
  simp [projPinch]

theorem projPinch_add (P Q x y : B.Alg) :
    projPinch P Q (x + y) = projPinch P Q x + projPinch P Q y := by
  unfold projPinch; noncomm_ring

theorem projPinch_one {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hsum : P + Q = 1) : projPinch P Q 1 = 1 := by
  unfold projPinch
  rw [mul_one, mul_one, hP.1, hQ.1, hsum]

theorem projPinch_star {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q) (x : B.Alg) :
    star (projPinch P Q x) = projPinch P Q (star x) := by
  unfold projPinch
  rw [star_add, star_mul, star_mul, star_mul, star_mul, hP.2.star_eq, hQ.2.star_eq,
    mul_assoc, mul_assoc]

theorem isSelfAdjoint_projPinch {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    {x : B.Alg} (hx : IsSelfAdjoint x) : IsSelfAdjoint (projPinch P Q x) := by
  change star (projPinch P Q x) = projPinch P Q x
  rw [projPinch_star hP hQ, hx.star_eq]

theorem proj_mul_projPinch {P Q : B.Alg} (hP : IsProjection P) (horth : P * Q = 0) (x : B.Alg) :
    P * projPinch P Q x = P * x * P := by
  unfold projPinch
  calc P * (P * x * P + Q * x * Q)
      = (P * P) * x * P + (P * Q) * x * Q := by noncomm_ring
    _ = P * x * P := by rw [hP.1, horth, zero_mul, zero_mul, add_zero]

theorem projPinch_mul_proj {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (horth : P * Q = 0) (x : B.Alg) :
    projPinch P Q x * P = P * x * P := by
  have hQP : Q * P = 0 := by
    have h := congrArg star horth; simpa [star_mul, hP.2.star_eq, hQ.2.star_eq] using h
  unfold projPinch
  rw [add_mul, mul_assoc (P * x) P P, hP.1, mul_assoc (Q * x) Q P, hQP, mul_zero, add_zero]

theorem commute_proj_projPinch {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (horth : P * Q = 0) (x : B.Alg) :
    Commute P (projPinch P Q x) := by
  change P * projPinch P Q x = projPinch P Q x * P
  rw [proj_mul_projPinch hP horth, projPinch_mul_proj hP hQ horth]

theorem projPinch_idem {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (horth : P * Q = 0) (x : B.Alg) :
    projPinch P Q (projPinch P Q x) = projPinch P Q x := by
  have hQP : Q * P = 0 := by
    have h := congrArg star horth; simpa [star_mul, hP.2.star_eq, hQ.2.star_eq] using h
  unfold projPinch
  have h1 : P * (P * x * P + Q * x * Q) * P = P * x * P := by
    calc P * (P * x * P + Q * x * Q) * P
        = (P * P) * x * (P * P) + (P * Q) * x * (Q * P) := by noncomm_ring
      _ = P * x * P := by rw [hP.1, horth, zero_mul, zero_mul, add_zero]
  have h2 : Q * (P * x * P + Q * x * Q) * Q = Q * x * Q := by
    calc Q * (P * x * P + Q * x * Q) * Q
        = (Q * P) * x * (P * Q) + (Q * Q) * x * (Q * Q) := by noncomm_ring
      _ = Q * x * Q := by rw [hQP, hQ.1, zero_mul, zero_mul, zero_add]
  rw [h1, h2]

theorem projPinch_eq_self_iff_commute {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hsum : P + Q = 1) (horth : P * Q = 0) (x : B.Alg) :
    projPinch P Q x = x ↔ Commute P x := by
  constructor
  · intro heq; rw [← heq]; exact commute_proj_projPinch hP hQ horth x
  · intro hcomm
    have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
    have hc : Commute Q x := by rw [hQeq]; exact (Commute.one_left x).sub_left hcomm
    unfold projPinch
    rw [hcomm.eq, mul_assoc, hP.1, hc.eq, mul_assoc, hQ.1, ← mul_add, hsum, mul_one]

theorem projPinch_dirPropagator_eq_one {P Q f : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hsum : P + Q = 1) (hsq : f * f = 0) (h1 : P * f * P = 0) (h2 : Q * f * Q = 0) :
    projPinch P Q (dirPropagator f) = 1 := by
  rw [dirPropagator_eq_one_add_of_sq_eq_zero hsq, projPinch_add, projPinch_one hP hQ hsum]
  unfold projPinch; rw [h1, h2, add_zero, add_zero]

theorem aut_projPinch_of_fixed (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P Q : B.Alg}
    (hfixP : Φ P = P) (hfixQ : Φ Q = Q) (x : B.Alg) :
    Φ (projPinch P Q x) = projPinch P Q (Φ x) := by
  unfold projPinch
  rw [map_add, map_mul, map_mul, map_mul, map_mul, hfixP, hfixQ]

/-- Projective pinching `x ↦ P * x * P + Q * x * Q` packaged as a positive linear map. -/
def projPinchPosMap {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q) :
    B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap :=
    { toFun := projPinch P Q
      map_add' := fun x y ↦ projPinch_add P Q x y
      map_smul' := fun c x ↦ by
        change projPinch P Q (c • x) = c • projPinch P Q x
        unfold projPinch; simp only [mul_smul_comm, smul_mul_assoc, smul_add] }
  monotone' := by
    intro x y hxy
    rw [StarOrderedRing.le_iff] at hxy
    rcases hxy with ⟨p, hp, rfl⟩
    change projPinch P Q x ≤ projPinch P Q (x + p)
    rw [projPinch_add]
    have hfp : (0 : B.Alg) ≤ projPinch P Q p := by
      induction hp using AddSubmonoid.closure_induction with
      | mem _ hs =>
        rcases hs with ⟨s, rfl⟩
        unfold projPinch
        have h1 : P * (star s * s) * P = star (s * P) * (s * P) := by
          rw [star_mul, hP.2.star_eq]; simp only [mul_assoc]
        have h2 : Q * (star s * s) * Q = star (s * Q) * (s * Q) := by
          rw [star_mul, hQ.2.star_eq]; simp only [mul_assoc]
        rw [h1, h2]
        exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)
      | zero => rw [projPinch_zero]
      | add _ _ _ _ ha hb => rw [projPinch_add]; exact add_nonneg ha hb
    exact le_add_of_nonneg_right hfp

theorem projPinchPosMap_apply {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (x : B.Alg) : projPinchPosMap hP hQ x = projPinch P Q x := rfl

theorem posMap_projPinch {P Q : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hP : IsProjection P) (hQ : IsProjection Q) (hsum : P + Q = 1)
    (hcent : P ∈ stateCentralizer ω) (x : B.Alg) :
    ω (projPinch P Q x) = ω x := by
  have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
  have hQ_cent : Q ∈ stateCentralizer ω := by rw [hQeq]; exact sub_mem (one_mem _) hcent
  unfold projPinch
  rw [map_add, mul_assoc P x P, hcent (x * P), mul_assoc x P P, hP.1,
    mul_assoc Q x Q, hQ_cent (x * Q), mul_assoc x Q Q, hQ.1,
    ← map_add, ← mul_add, hsum, mul_one]

theorem posMap_star_mul_projPinch {P Q : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hP : IsProjection P) (hQ : IsProjection Q) (hsum : P + Q = 1) (horth : P * Q = 0)
    (hcent : P ∈ stateCentralizer ω) (x y : B.Alg) :
    ω (star (projPinch P Q x) * y) = ω (star (projPinch P Q x) * projPinch P Q y) := by
  rw [← posMap_projPinch hP hQ hsum hcent (star (projPinch P Q x) * y)]
  congr 1
  have hcomm : Commute P (star (projPinch P Q x)) := by
    rw [projPinch_star hP hQ]; exact commute_proj_projPinch hP hQ horth (star x)
  have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
  have hcommQ : Commute Q (star (projPinch P Q x)) := by
    have h := (Commute.one_left (star (projPinch P Q x))).sub_left hcomm
    rwa [← hQeq] at h
  change P * (star (projPinch P Q x) * y) * P + Q * (star (projPinch P Q x) * y) * Q =
    star (projPinch P Q x) * (P * y * P + Q * y * Q)
  rw [mul_add]
  have h1 : P * (star (projPinch P Q x) * y) * P = star (projPinch P Q x) * (P * y * P) := by
    calc P * (star (projPinch P Q x) * y) * P
        = (P * star (projPinch P Q x)) * y * P := by simp only [mul_assoc]
      _ = (star (projPinch P Q x) * P) * y * P := by rw [hcomm.eq]
      _ = star (projPinch P Q x) * (P * y * P) := by simp only [mul_assoc]
  have h2 : Q * (star (projPinch P Q x) * y) * Q = star (projPinch P Q x) * (Q * y * Q) := by
    calc Q * (star (projPinch P Q x) * y) * Q
        = (Q * star (projPinch P Q x)) * y * Q := by simp only [mul_assoc]
      _ = (star (projPinch P Q x) * Q) * y * Q := by rw [hcommQ.eq]
      _ = star (projPinch P Q x) * (Q * y * Q) := by simp only [mul_assoc]
  rw [h1, h2]

/-- Inductive projective pinching `x ↦ P * x * P + (1 - P) * E x * (1 - P)` packaged as a positive
linear map. -/
def refinePinchPosMap {P : B.Alg} (hP : IsProjection P) (E : B.Alg →ₚ[ℂ] B.Alg) :
    B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap :=
    { toFun := refinePinch P E
      map_add' := refinePinch_add P E
      map_smul' := fun c x ↦ by
        change refinePinch P E (c • x) = c • refinePinch P E x
        unfold refinePinch
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_add] }
  monotone' := by
    intro x y hxy
    rw [StarOrderedRing.le_iff] at hxy
    rcases hxy with ⟨p, hp, rfl⟩
    change refinePinch P E x ≤ refinePinch P E (x + p)
    rw [refinePinch_add]
    have hconj : ∀ (Q a : B.Alg), IsProjection Q → (0 : B.Alg) ≤ a →
        (0 : B.Alg) ≤ Q * a * Q := fun Q a hQ ha ↦ by
      rw [StarOrderedRing.nonneg_iff] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem _ hs =>
        rcases hs with ⟨s, rfl⟩
        have h1 : Q * (star s * s) * Q = star (s * Q) * (s * Q) := by
          rw [star_mul, hQ.2.star_eq]; simp only [mul_assoc]
        rw [h1]
        exact star_mul_self_nonneg _
      | zero => simp
      | add _ _ _ _ ha hb =>
        rw [mul_add, add_mul]
        exact add_nonneg ha hb
    have hp_nn : (0 : B.Alg) ≤ p := StarOrderedRing.nonneg_iff.mpr hp
    have h1 : (0 : B.Alg) ≤ P * p * P := hconj P p hP hp_nn
    have h2 : (0 : B.Alg) ≤ (1 - P) * E p * (1 - P) :=
      hconj (1 - P) (E p) hP.complement (E.map_nonneg hp_nn)
    exact le_add_of_nonneg_right (add_nonneg h1 h2)

theorem refinePinchPosMap_apply {P : B.Alg} (hP : IsProjection P) (E : B.Alg →ₚ[ℂ] B.Alg)
    (x : B.Alg) : refinePinchPosMap hP E x = refinePinch P E x := rfl

theorem refinePinchPosMap_one {P : B.Alg} (hP : IsProjection P) {E : B.Alg →ₚ[ℂ] B.Alg}
    (hE1 : E 1 = 1) : refinePinchPosMap hP E 1 = 1 :=
  refinePinch_one hP hE1

/-- If `E` is a `P`-bimodule map preserving `ω` and `P ∈ stateCentralizer ω`, then
`refinePinchPosMap hP E` preserves `ω`. -/
theorem posMap_refinePinchPosMap {P : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ} {E : B.Alg →ₚ[ℂ] B.Alg}
    (hP : IsProjection P) (hcent : P ∈ stateCentralizer ω)
    (hEω : ∀ y : B.Alg, ω (E y) = ω y)
    (hEL : ∀ y : B.Alg, E (P * y) = P * E y)
    (hER : ∀ y : B.Alg, E (y * P) = E y * P) (x : B.Alg) :
    ω (refinePinchPosMap hP E x) = ω x := by
  have hEQ : ∀ y : B.Alg, E ((1 - P) * y * (1 - P)) = (1 - P) * E y * (1 - P) := fun y ↦ by
    have h1 : E ((1 - P) * y) = (1 - P) * E y := by
      rw [sub_mul, one_mul, map_sub, hEL, sub_mul, one_mul]
    have h2 : E ((1 - P) * y * (1 - P)) = E ((1 - P) * y) * (1 - P) := by
      rw [mul_sub, mul_one, map_sub, hER, mul_sub, mul_one]
    rw [h2, h1]
  change ω (P * x * P + (1 - P) * E x * (1 - P)) = ω x
  rw [map_add, ← hEQ x, hEω, ← map_add]
  exact posMap_projPinch hP hP.complement (add_sub_cancel _ _) hcent x

/-- If `E` is an idempotent `P`-bimodule map, then `refinePinchPosMap hP E` is idempotent. -/
theorem refinePinchPosMap_idempotent {P : B.Alg} {E : B.Alg →ₚ[ℂ] B.Alg}
    (hP : IsProjection P) (hEidem : ∀ y : B.Alg, E (E y) = E y)
    (hEL : ∀ y : B.Alg, E (P * y) = P * E y)
    (hER : ∀ y : B.Alg, E (y * P) = E y * P) (x : B.Alg) :
    refinePinchPosMap hP E (refinePinchPosMap hP E x) = refinePinchPosMap hP E x := by
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.1, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.1, sub_self]
  have hEQ : ∀ y : B.Alg, E ((1 - P) * y * (1 - P)) = (1 - P) * E y * (1 - P) := fun y ↦ by
    have h1 : E ((1 - P) * y) = (1 - P) * E y := by
      rw [sub_mul, one_mul, map_sub, hEL, sub_mul, one_mul]
    have h2 : E ((1 - P) * y * (1 - P)) = E ((1 - P) * y) * (1 - P) := by
      rw [mul_sub, mul_one, map_sub, hER, mul_sub, mul_one]
    rw [h2, h1]
  change P * (P * x * P + (1 - P) * E x * (1 - P)) * P +
      (1 - P) * E (P * x * P + (1 - P) * E x * (1 - P)) * (1 - P) =
    P * x * P + (1 - P) * E x * (1 - P)
  have h1 : P * (P * x * P + (1 - P) * E x * (1 - P)) * P = P * x * P := by
    rw [mul_add, add_mul]
    have ha : P * (P * x * P) * P = P * x * P := by
      calc P * (P * x * P) * P = (P * P) * x * (P * P) := by simp only [mul_assoc]
        _ = P * x * P := by rw [hP.1]
    have hb : P * ((1 - P) * E x * (1 - P)) * P = 0 := by
      calc P * ((1 - P) * E x * (1 - P)) * P = (P * (1 - P)) * E x * (1 - P) * P := by
            simp only [mul_assoc]
        _ = 0 := by rw [hPQ, zero_mul, zero_mul, zero_mul]
    rw [ha, hb, add_zero]
  have h2 : (1 - P) * E (P * x * P + (1 - P) * E x * (1 - P)) * (1 - P) =
      (1 - P) * E x * (1 - P) := by
    rw [map_add, hER, hEL, hEQ, mul_add, add_mul]
    have ha : (1 - P) * (P * E x * P) * (1 - P) = 0 := by
      calc (1 - P) * (P * E x * P) * (1 - P) = ((1 - P) * P) * E x * P * (1 - P) := by
            simp only [mul_assoc]
        _ = 0 := by rw [hQP, zero_mul, zero_mul, zero_mul]
    have hb : (1 - P) * ((1 - P) * E (E x) * (1 - P)) * (1 - P) =
        (1 - P) * E x * (1 - P) := by
      rw [hEidem]
      calc (1 - P) * ((1 - P) * E x * (1 - P)) * (1 - P)
          = ((1 - P) * (1 - P)) * E x * ((1 - P) * (1 - P)) := by simp only [mul_assoc]
        _ = (1 - P) * E x * (1 - P) := by rw [hP.complement.1]
    rw [ha, hb, zero_add]
  rw [h1, h2]

end ProjPinchingRing
