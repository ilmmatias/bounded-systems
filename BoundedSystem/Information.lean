module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet

/-!
This module derives quantum channels, decoherence defects, and binary projective pinching on
`BoundedSystem`:

- Compressed Heisenberg dynamics `compressedHeisenberg P U X = P * (star U * X * U) * P` with
  two-Kraus decomposition and non-negative decoherence defect vanishing under commutativity.
- Binary projective pinching `binaryPinch P x = P * x * P + (1 - P) * x * (1 - P)` and its positive
  linear map `binaryPinchPosMap hP`, which is unital, star-preserving, idempotent, state-preserving
  on `stateCentralizer ω`, fixes the commutant of `P`, and sends off-diagonal square-zero
  propagators `dirPropagator f` to `1`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section KrausAndDecoherence

variable {B : BoundedSystem.{u}}

def compressedHeisenberg (P U X : B.Alg) : B.Alg :=
  P * (star U * X * U) * P

theorem compressedHeisenberg_two_kraus {P U X : B.Alg} (hP : IsProjection P) (hcomm : Commute P X) :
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

theorem compressedHeisenberg_decoherence_defect {P U X : B.Alg}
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

theorem compressedHeisenberg_decoherence_zero_of_commute {P U X : B.Alg}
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

/-- Any element in `localizedSubalgebra P hP` admits the two-Kraus compression formula. -/
theorem localizedSubalgebra_two_kraus
    {P U X : B.Alg} (hP : IsProjection P) (hX : X ∈ localizedSubalgebra P hP) :
    compressedHeisenberg P U X =
      star (P * U * P) * X * (P * U * P) +
        star ((1 - P) * U * P) * X * ((1 - P) * U * P) :=
  compressedHeisenberg_two_kraus hP (commute_of_mem_localizedSubalgebra hP hX).symm

/-- Ternary projective pinching `P₁ * x * P₁ + P₂ * x * P₂ + P₃ * x * P₃` for a 3-way partition of
unity. -/
def ternaryPinch (P₁ P₂ P₃ x : B.Alg) : B.Alg :=
  P₁ * x * P₁ + P₂ * x * P₂ + P₃ * x * P₃

theorem ternaryPinch_one {P₁ P₂ P₃ : B.Alg} (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂)
    (hP₃ : IsProjection P₃) (hsum : P₁ + P₂ + P₃ = 1) :
    ternaryPinch P₁ P₂ P₃ 1 = 1 := by
  simp only [ternaryPinch, mul_one, hP₁.1, hP₂.1, hP₃.1, hsum]

theorem ternaryPinch_add (P₁ P₂ P₃ x y : B.Alg) :
    ternaryPinch P₁ P₂ P₃ (x + y) = ternaryPinch P₁ P₂ P₃ x + ternaryPinch P₁ P₂ P₃ y := by
  simp only [ternaryPinch, mul_add, add_mul]; abel

theorem ternaryPinch_star {P₁ P₂ P₃ : B.Alg} (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂)
    (hP₃ : IsProjection P₃) (x : B.Alg) :
    ternaryPinch P₁ P₂ P₃ (star x) = star (ternaryPinch P₁ P₂ P₃ x) := by
  simp only [ternaryPinch, star_add, star_mul, hP₁.2.star_eq, hP₂.2.star_eq, hP₃.2.star_eq,
    mul_assoc]

theorem ternaryPinch_idempotent {P₁ P₂ P₃ : B.Alg} (hP₁ : IsProjection P₁)
    (hP₂ : IsProjection P₂) (hP₃ : IsProjection P₃)
    (h12 : P₁ * P₂ = 0) (h13 : P₁ * P₃ = 0) (h23 : P₂ * P₃ = 0) (x : B.Alg) :
    ternaryPinch P₁ P₂ P₃ (ternaryPinch P₁ P₂ P₃ x) = ternaryPinch P₁ P₂ P₃ x := by
  have h21 : P₂ * P₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, hP₁.2.star_eq, hP₂.2.star_eq] using h
  have h31 : P₃ * P₁ = 0 := by
    have h := congrArg star h13; simpa [star_mul, hP₁.2.star_eq, hP₃.2.star_eq] using h
  have h32 : P₃ * P₂ = 0 := by
    have h := congrArg star h23; simpa [star_mul, hP₂.2.star_eq, hP₃.2.star_eq] using h
  have hdiag : ∀ P : B.Alg, IsProjection P → P * (P * x * P) * P = P * x * P := fun P hP ↦ by
    calc P * (P * x * P) * P = (P * P) * x * (P * P) := by simp only [mul_assoc]
      _ = P * x * P := by rw [hP.1]
  have hkill : ∀ P Q : B.Alg, P * Q = 0 → P * (Q * x * Q) * P = 0 := fun P Q hPQ ↦ by
    calc P * (Q * x * Q) * P = (P * Q) * x * Q * P := by simp only [mul_assoc]
      _ = 0 := by rw [hPQ, zero_mul, zero_mul, zero_mul]
  dsimp only [ternaryPinch]
  simp only [mul_add, add_mul, hdiag P₁ hP₁, hdiag P₂ hP₂, hdiag P₃ hP₃,
    hkill P₁ P₂ h12, hkill P₁ P₃ h13, hkill P₂ P₁ h21, hkill P₂ P₃ h23,
    hkill P₃ P₁ h31, hkill P₃ P₂ h32]
  abel

end KrausAndDecoherence

section ProjPinchingRing

variable {B : BoundedSystem.{u}}

/-- Binary projective pinching `P * x * P + (1 - P) * x * (1 - P)` on `B.Alg`. -/
def binaryPinch (P x : B.Alg) : B.Alg :=
  P * x * P + (1 - P) * x * (1 - P)

theorem binaryPinch_zero (P : B.Alg) : binaryPinch P 0 = 0 := by
  simp [binaryPinch]

theorem binaryPinch_add (P x y : B.Alg) :
    binaryPinch P (x + y) = binaryPinch P x + binaryPinch P y := by
  unfold binaryPinch; noncomm_ring

theorem binaryPinch_one {P : B.Alg} (hP : IsProjection P) : binaryPinch P 1 = 1 := by
  unfold binaryPinch
  rw [mul_one, mul_one, hP.1, hP.complement.1]; abel

theorem binaryPinch_star {P : B.Alg} (hP : IsProjection P) (x : B.Alg) :
    star (binaryPinch P x) = binaryPinch P (star x) := by
  unfold binaryPinch
  rw [star_add, star_mul, star_mul, star_mul, star_mul, hP.2.star_eq, hP.complement.2.star_eq,
    mul_assoc, mul_assoc]

theorem isSelfAdjoint_binaryPinch {P : B.Alg} (hP : IsProjection P) {x : B.Alg}
    (hx : IsSelfAdjoint x) : IsSelfAdjoint (binaryPinch P x) := by
  change star (binaryPinch P x) = binaryPinch P x
  rw [binaryPinch_star hP, hx.star_eq]

theorem proj_mul_binaryPinch {P : B.Alg} (hP : IsProjection P) (x : B.Alg) :
    P * binaryPinch P x = P * x * P := by
  unfold binaryPinch
  calc P * (P * x * P + (1 - P) * x * (1 - P))
      = (P * P) * x * P + (P * (1 - P)) * x * (1 - P) := by noncomm_ring
    _ = P * x * P := by rw [hP.1, hP.mul_complement, zero_mul, zero_mul, add_zero]

theorem binaryPinch_mul_proj {P : B.Alg} (hP : IsProjection P) (x : B.Alg) :
    binaryPinch P x * P = P * x * P := by
  unfold binaryPinch
  rw [add_mul, mul_assoc (P * x) P P, hP.1, mul_assoc ((1 - P) * x) (1 - P) P, hP.complement_mul,
    mul_zero, add_zero]

theorem commute_proj_binaryPinch {P : B.Alg} (hP : IsProjection P) (x : B.Alg) :
    Commute P (binaryPinch P x) := by
  change P * binaryPinch P x = binaryPinch P x * P
  rw [proj_mul_binaryPinch hP, binaryPinch_mul_proj hP]

theorem binaryPinch_idem {P : B.Alg} (hP : IsProjection P) (x : B.Alg) :
    binaryPinch P (binaryPinch P x) = binaryPinch P x := by
  unfold binaryPinch
  have h1 : P * (P * x * P + (1 - P) * x * (1 - P)) * P = P * x * P := by
    calc P * (P * x * P + (1 - P) * x * (1 - P)) * P
        = (P * P) * x * (P * P) + (P * (1 - P)) * x * ((1 - P) * P) := by noncomm_ring
      _ = P * x * P := by rw [hP.1, hP.mul_complement, zero_mul, zero_mul, add_zero]
  have h2 : (1 - P) * (P * x * P + (1 - P) * x * (1 - P)) * (1 - P) = (1 - P) * x * (1 - P) := by
    calc (1 - P) * (P * x * P + (1 - P) * x * (1 - P)) * (1 - P)
        = ((1 - P) * P) * x * (P * (1 - P)) +
            ((1 - P) * (1 - P)) * x * ((1 - P) * (1 - P)) := by noncomm_ring
      _ = (1 - P) * x * (1 - P) := by
            rw [hP.complement_mul, hP.complement.1, zero_mul, zero_mul, zero_add]
  rw [h1, h2]

theorem binaryPinch_eq_self_iff_commute {P : B.Alg} (hP : IsProjection P) (x : B.Alg) :
    binaryPinch P x = x ↔ Commute P x := by
  constructor
  · intro heq; rw [← heq]; exact commute_proj_binaryPinch hP x
  · intro hcomm
    unfold binaryPinch
    have hc : Commute (1 - P) x := (Commute.one_left x).sub_left hcomm
    rw [hcomm.eq, mul_assoc, hP.1, hc.eq, mul_assoc, hP.complement.1, ← mul_add,
      add_sub_cancel, mul_one]

theorem binaryPinch_dirPropagator_eq_one {P f : B.Alg} (hP : IsProjection P)
    (hsq : f * f = 0) (h1 : P * f * P = 0) (h2 : (1 - P) * f * (1 - P) = 0) :
    binaryPinch P (dirPropagator f) = 1 := by
  rw [dirPropagator_eq_one_add_of_sq_eq_zero hsq, binaryPinch_add, binaryPinch_one hP]
  unfold binaryPinch; rw [h1, h2, add_zero, add_zero]

theorem aut_binaryPinch_of_fixed (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P : B.Alg}
    (hfix : Φ P = P) (x : B.Alg) :
    Φ (binaryPinch P x) = binaryPinch P (Φ x) := by
  unfold binaryPinch
  rw [map_add, map_mul, map_mul, map_mul, map_mul, map_sub, map_one, hfix]

/-- Binary projective pinching packaged as a positive linear map on `B.Alg`. -/
def binaryPinchPosMap {P : B.Alg} (hP : IsProjection P) : B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap :=
    { toFun := binaryPinch P
      map_add' := fun x y ↦ binaryPinch_add P x y
      map_smul' := fun c x ↦ by
        change binaryPinch P (c • x) = c • binaryPinch P x
        unfold binaryPinch; simp only [mul_smul_comm, smul_mul_assoc, smul_add] }
  monotone' := by
    intro x y hxy
    rw [StarOrderedRing.le_iff] at hxy
    rcases hxy with ⟨p, hp, rfl⟩
    change binaryPinch P x ≤ binaryPinch P (x + p)
    rw [binaryPinch_add]
    have hfp : (0 : B.Alg) ≤ binaryPinch P p := by
      induction hp using AddSubmonoid.closure_induction with
      | mem _ hs =>
        rcases hs with ⟨s, rfl⟩
        unfold binaryPinch
        have h1 : P * (star s * s) * P = star (s * P) * (s * P) := by
          rw [star_mul, hP.2.star_eq]; simp only [mul_assoc]
        have h2 : (1 - P) * (star s * s) * (1 - P) = star (s * (1 - P)) * (s * (1 - P)) := by
          rw [star_mul, hP.complement.2.star_eq]; simp only [mul_assoc]
        rw [h1, h2]
        exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)
      | zero => rw [binaryPinch_zero]
      | add _ _ _ _ ha hb => rw [binaryPinch_add]; exact add_nonneg ha hb
    exact le_add_of_nonneg_right hfp

theorem binaryPinchPosMap_apply {P : B.Alg} (hP : IsProjection P) (x : B.Alg) :
    binaryPinchPosMap hP x = binaryPinch P x := rfl

theorem posMap_binaryPinch {P : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hP : IsProjection P) (hcent : P ∈ stateCentralizer ω) (x : B.Alg) :
    ω (binaryPinch P x) = ω x := by
  have hQ_cent : 1 - P ∈ stateCentralizer ω := sub_mem (one_mem _) hcent
  unfold binaryPinch
  rw [map_add, mul_assoc P x P, hcent (x * P), mul_assoc x P P, hP.1,
    mul_assoc (1 - P) x (1 - P), hQ_cent (x * (1 - P)), mul_assoc x (1 - P) (1 - P),
    hP.complement.1, ← map_add, ← mul_add, add_sub_cancel, mul_one]

theorem posMap_star_mul_binaryPinch {P : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hP : IsProjection P) (hcent : P ∈ stateCentralizer ω) (x y : B.Alg) :
    ω (star (binaryPinch P x) * y) = ω (star (binaryPinch P x) * binaryPinch P y) := by
  rw [← posMap_binaryPinch hP hcent (star (binaryPinch P x) * y)]
  congr 1
  have hcomm : Commute P (star (binaryPinch P x)) := by
    rw [binaryPinch_star hP]; exact commute_proj_binaryPinch hP (star x)
  have hcommQ : Commute (1 - P) (star (binaryPinch P x)) :=
    (Commute.one_left _).sub_left hcomm
  change P * (star (binaryPinch P x) * y) * P +
      (1 - P) * (star (binaryPinch P x) * y) * (1 - P) =
    star (binaryPinch P x) * (P * y * P + (1 - P) * y * (1 - P))
  rw [mul_add]
  have h1 : P * (star (binaryPinch P x) * y) * P = star (binaryPinch P x) * (P * y * P) := by
    calc P * (star (binaryPinch P x) * y) * P
        = (P * star (binaryPinch P x)) * y * P := by simp only [mul_assoc]
      _ = (star (binaryPinch P x) * P) * y * P := by rw [hcomm.eq]
      _ = star (binaryPinch P x) * (P * y * P) := by simp only [mul_assoc]
  have h2 : (1 - P) * (star (binaryPinch P x) * y) * (1 - P) =
      star (binaryPinch P x) * ((1 - P) * y * (1 - P)) := by
    calc (1 - P) * (star (binaryPinch P x) * y) * (1 - P)
        = ((1 - P) * star (binaryPinch P x)) * y * (1 - P) := by simp only [mul_assoc]
      _ = (star (binaryPinch P x) * (1 - P)) * y * (1 - P) := by rw [hcommQ.eq]
      _ = star (binaryPinch P x) * ((1 - P) * y * (1 - P)) := by simp only [mul_assoc]
  rw [h1, h2]

end ProjPinchingRing
