module

public import BoundedSystem.Dynamics
public import BoundedSystem.Entropy
public import BoundedSystem.Foliation
public import BoundedSystem.Information

/-!
This module develops generator-level Lindblad dynamics and quadratic carré du champ forms on a
`BoundedSystem`:

- `starAlgHomPosMap α` lifts any `*-endomorphism` `α` to a unital positive map.
- `markovDissipator Φ X = Φ X - X` and `lindbladGen δ Φ X = δ X + (Φ X - X)` for a derivation
  generator `δ : B.Alg →L[ℂ] B.Alg` and unital positive channel `Φ : B.Alg →ₚ[ℂ] B.Alg`.
- `carreDuChamp L X` is the quadratic carré du champ form of a generator `L : B.Alg →L[ℂ] B.Alg`,
  which is non-negative whenever `L = δ + (Φ - 1)` for a `*-derivation` `δ` and Kadison-Schwarz
  channel `Φ`.
- `exists_open_quantum_lindblad_witness` packages a faithful state, derivation generator, and
  pinching channel with positive dissipation on a non-commuting elements.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralDissipation

variable {B : BoundedSystem.{u}}

/-- Markov dissipator `Φ X - X` of a positive map `Φ`. -/
def markovDissipator (Φ : B.Alg →ₚ[ℂ] B.Alg) (X : B.Alg) : B.Alg :=
  Φ X - X

/-- Generator-level Lindblad operator `δ X + (Φ X - X)` for a derivation `δ` and channel `Φ`. -/
noncomputable def lindbladGen (δ : B.Alg →L[ℂ] B.Alg) (Φ : B.Alg →ₚ[ℂ] B.Alg) (X : B.Alg) :
    B.Alg :=
  δ X + (Φ X - X)

/-- Quadratic carré du champ `L(X* X) - X* L(X) - L(X*) X` of a bounded linear generator `L`. -/
def carreDuChamp (L : B.Alg →L[ℂ] B.Alg) (X : B.Alg) : B.Alg :=
  L (star X * X) - star X * L X - L (star X) * X

/-- `markovDissipator Φ 1 = 0` when `Φ 1 = 1`. -/
theorem markovDissipator_one {Φ : B.Alg →ₚ[ℂ] B.Alg} (hΦ1 : Φ 1 = 1) :
    markovDissipator Φ 1 = 0 := by
  simp [markovDissipator, hΦ1]

/-- `lindbladGen δ Φ 1 = 0` when `δ 1 = 0` and `Φ 1 = 1`. -/
theorem lindbladGen_one {δ : B.Alg →L[ℂ] B.Alg} {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hδ1 : δ 1 = 0) (hΦ1 : Φ 1 = 1) : lindbladGen δ Φ 1 = 0 := by
  simp [lindbladGen, hδ1, hΦ1]

/-- `markovDissipator Φ` commutes with `star` when `Φ` commutes with `star`. -/
theorem markovDissipator_star {Φ : B.Alg →ₚ[ℂ] B.Alg} {X : B.Alg}
    (hΦstar : Φ (star X) = star (Φ X)) :
    markovDissipator Φ (star X) = star (markovDissipator Φ X) := by
  simp [markovDissipator, hΦstar, star_sub]

/-- `lindbladGen δ Φ` commutes with `star` when `δ` and `Φ` commute with `star` at `X`. -/
theorem lindbladGen_star {δ : B.Alg →L[ℂ] B.Alg} {Φ : B.Alg →ₚ[ℂ] B.Alg} {X : B.Alg}
    (hδstar : δ (star X) = star (δ X))
    (hΦstar : Φ (star X) = star (Φ X)) :
    lindbladGen δ Φ (star X) = star (lindbladGen δ Φ X) := by
  simp [lindbladGen, hδstar, hΦstar, star_add, star_sub]

/-- For a generator `L` matching `lindbladGen δ Φ` at `X`, `star X`, `star X * X`,
`carreDuChamp L X` splits into the Kadison-Schwarz defect plus a square. -/
theorem carreDuChamp_eq_kadison_schwarz {L δ : B.Alg →L[ℂ] B.Alg} {Φ : B.Alg →ₚ[ℂ] B.Alg}
    {X : B.Alg}
    (hL1 : L (star X * X) = lindbladGen δ Φ (star X * X))
    (hL2 : L X = lindbladGen δ Φ X)
    (hL3 : L (star X) = lindbladGen δ Φ (star X))
    (hder : δ (star X * X) = δ (star X) * X + star X * δ X)
    (hΦstar : Φ (star X) = star (Φ X)) :
    carreDuChamp L X =
      (Φ (star X * X) - star (Φ X) * Φ X) + star (Φ X - X) * (Φ X - X) := by
  unfold carreDuChamp
  rw [hL1, hL2, hL3]
  unfold lindbladGen
  rw [hder, hΦstar, star_sub]
  noncomm_ring

/-- For `L = lindbladGen δ Φ` with a derivation `δ` and Kadison-Schwarz channel `Φ`,
`0 ≤ carreDuChamp L X`. -/
theorem carreDuChamp_self_nonneg {L δ : B.Alg →L[ℂ] B.Alg} {Φ : B.Alg →ₚ[ℂ] B.Alg} {X : B.Alg}
    (hL1 : L (star X * X) = lindbladGen δ Φ (star X * X))
    (hL2 : L X = lindbladGen δ Φ X)
    (hL3 : L (star X) = lindbladGen δ Φ (star X))
    (hder : δ (star X * X) = δ (star X) * X + star X * δ X)
    (hΦstar : Φ (star X) = star (Φ X))
    (hks : star (Φ X) * Φ X ≤ Φ (star X * X)) :
    (0 : B.Alg) ≤ carreDuChamp L X := by
  rw [carreDuChamp_eq_kadison_schwarz hL1 hL2 hL3 hder hΦstar]
  exact add_nonneg (sub_nonneg.mpr hks) (star_mul_self_nonneg (Φ X - X))

/-- `ω (markovDissipator Φ X) = 0` for any `Φ`-invariant state `ω`. -/
theorem posMap_markovDissipator_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →ₚ[ℂ] B.Alg}
    (hinv : posMapComp Φ ω = ω) (X : B.Alg) :
    ω (markovDissipator Φ X) = 0 := by
  have h : ω (Φ X) = ω X := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ X) hinv
  simp [markovDissipator, map_sub, h]

/-- `ω (lindbladGen δ Φ X) = 0` when `ω ∘ δ = 0` and `ω ∘ Φ = ω`. -/
theorem posMap_lindbladGen_eq_zero {ω : B.Alg →ₚ[ℂ] ℂ} {δ : B.Alg →L[ℂ] B.Alg}
    {Φ : B.Alg →ₚ[ℂ] B.Alg} (hδ : (posMapCLM ω).comp δ = 0)
    (hinv : posMapComp Φ ω = ω) (X : B.Alg) :
    ω (lindbladGen δ Φ X) = 0 := by
  have h1 : ω (δ X) = 0 := congrArg (fun f : StrongDual ℂ B.Alg ↦ f X) hδ
  have h2 : ω (Φ X) = ω X := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ X) hinv
  simp [lindbladGen, map_add, map_sub, h1, h2]

end GeneralDissipation

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a faithful normalized state `ω`, a bounded generator `L` matching a unital pinching
Lindblad operator `lindbladGen δ Φ`, and an element `X` with positive carré du champ and negative
dissipative rate `(ω (star X * L X)).re < 0`. -/
theorem exists_open_quantum_lindblad_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (L δ : B.Alg →L[ℂ] B.Alg) (Φ : B.Alg →ₚ[ℂ] B.Alg) (X : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      δ 1 = 0 ∧ Φ 1 = 1 ∧
      L X = lindbladGen δ Φ X ∧
      L (star X) = lindbladGen δ Φ (star X) ∧
      L (star X * X) = lindbladGen δ Φ (star X * X) ∧
      (posMapCLM ω).comp δ = 0 ∧
      posMapComp Φ ω = ω ∧
      (0 : B.Alg) ≤ carreDuChamp L X ∧
      0 < (ω (carreDuChamp L X)).re ∧
      (ω (star X * L X)).re < 0 := by
  rcases B.exists_strict_pinch_gnsNormSq_drop with
    ⟨ω, flipAut, X, hP, hω1, hfaith, hP_cent, hsum, hdrop⟩
  set P := X * star X
  let Q : B.Alg := flipAut P
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hQsa : star Q = Q := by dsimp only [Q]; rw [← map_star, hP.2.star_eq]
  have hQsq : Q * Q = Q := by dsimp only [Q]; rw [← map_mul, hPsq]
  have hPQ : P * Q = 0 := by
    have h := congrArg (P * ·) hsum; rw [mul_add, mul_one, hPsq] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hQP : Q * P = 0 := by
    have h := congrArg (· * P) hsum; rw [add_mul, one_mul, hPsq] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  let δ : B.Alg →L[ℂ] B.Alg := 0
  let Φ : B.Alg →ₚ[ℂ] B.Alg := projPinchPosMap flipAut hP
  let L : B.Alg →L[ℂ] B.Alg :=
    LinearMap.mkContinuous
      { toFun := fun a ↦ Φ a - a
        map_add' := fun a b ↦ by rw [map_add]; abel
        map_smul' := fun c a ↦ by simp only [RingHom.id_apply, map_smul, smul_sub] }
      (‖P‖ * ‖P‖ + ‖Q‖ * ‖Q‖ + 1)
      fun a ↦ by
        have h1 : ‖P * a * P‖ ≤ ‖P‖ * ‖P‖ * ‖a‖ := by
          calc ‖P * a * P‖ ≤ ‖P * a‖ * ‖P‖ := norm_mul_le _ _
            _ ≤ (‖P‖ * ‖a‖) * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ = ‖P‖ * ‖P‖ * ‖a‖ := by ring
        have h2 : ‖Q * a * Q‖ ≤ ‖Q‖ * ‖Q‖ * ‖a‖ := by
          calc ‖Q * a * Q‖ ≤ ‖Q * a‖ * ‖Q‖ := norm_mul_le _ _
            _ ≤ (‖Q‖ * ‖a‖) * ‖Q‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ = ‖Q‖ * ‖Q‖ * ‖a‖ := by ring
        change ‖star P * a * P + star Q * a * Q - a‖ ≤ _
        rw [hP.2.star_eq, hQsa]
        calc ‖P * a * P + Q * a * Q - a‖
            ≤ ‖P * a * P + Q * a * Q‖ + ‖a‖ := norm_sub_le _ _
          _ ≤ (‖P * a * P‖ + ‖Q * a * Q‖) + ‖a‖ := by linarith [norm_add_le (P * a * P) (Q * a * Q)]
          _ ≤ (‖P‖ * ‖P‖ * ‖a‖ + ‖Q‖ * ‖Q‖ * ‖a‖) + ‖a‖ := by linarith
          _ = (‖P‖ * ‖P‖ + ‖Q‖ * ‖Q‖ + 1) * ‖a‖ := by ring
  have hL : ∀ a : B.Alg, L a = lindbladGen δ Φ a := fun a ↦ by
    change Φ a - a = (0 : B.Alg) + (Φ a - a); rw [zero_add]
  have hΦstar : ∀ a : B.Alg, Φ (star a) = star (Φ a) := fun a ↦ by
    change star P * star a * P + star Q * star a * Q = star (star P * a * P + star Q * a * Q)
    simp only [star_add, star_mul, hP.2.star_eq, hQsa, mul_assoc]
  have hder : ∀ a b : B.Alg, δ (a * b) = δ a * b + a * δ b := fun _ _ ↦ by simp [δ]
  have hδstar : ∀ a : B.Alg, δ (star a) = star (δ a) := fun _ ↦ by simp [δ]
  have hδ0 : ∀ a : B.Alg, ω (δ a) = 0 := fun _ ↦ by simp [δ]
  have hinv : ∀ a : B.Alg, ω (Φ a) = ω a := fun a ↦ by
    change ω (star P * a * P + star Q * a * Q) = ω a
    rw [hP.2.star_eq, hQsa]
    have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
    have hQ_cent : Q ∈ stateCentralizer ω := by rw [hQeq]; exact sub_mem (one_mem _) hP_cent
    rw [map_add, mul_assoc P a P, hP_cent (a * P), mul_assoc a P P, hPsq,
      mul_assoc Q a Q, hQ_cent (a * Q), mul_assoc a Q Q, hQsq,
      ← map_add, ← mul_add, hsum, mul_one]
  have hks : ∀ a : B.Alg, star (Φ a) * Φ a ≤ Φ (star a * a) := fun a ↦ by
    have hdiff : Φ (star a * a) - star (Φ a) * Φ a =
        star (Q * a * P) * (Q * a * P) + star (P * a * Q) * (P * a * Q) := by
      rw [← hΦstar a]
      change (star P * (star a * a) * P + star Q * (star a * a) * Q) -
        (star P * star a * P + star Q * star a * Q) * (star P * a * P + star Q * a * Q) = _
      rw [hP.2.star_eq, hQsa]
      have ha1 : star (Q * a * P) * (Q * a * P) = P * star a * Q * a * P := by
        simp only [star_mul, hP.2.star_eq, hQsa, mul_assoc]; rw [← mul_assoc Q Q, hQsq]
      have ha2 : star (P * a * Q) * (P * a * Q) = Q * star a * P * a * Q := by
        simp only [star_mul, hP.2.star_eq, hQsa, mul_assoc]; rw [← mul_assoc P P, hPsq]
      rw [ha1, ha2]
      have hmul : (P * star a * P + Q * star a * Q) * (P * a * P + Q * a * Q) =
          P * star a * P * a * P + Q * star a * Q * a * Q := by
        have hc1 : (P * star a * P) * (Q * a * Q) = 0 := by
          calc (P * star a * P) * (Q * a * Q) = P * star a * (P * Q) * a * Q := by
                simp only [mul_assoc]
            _ = 0 := by rw [hPQ, mul_zero, zero_mul, zero_mul]
        have hc2 : (Q * star a * Q) * (P * a * P) = 0 := by
          calc (Q * star a * Q) * (P * a * P) = Q * star a * (Q * P) * a * P := by
                simp only [mul_assoc]
            _ = 0 := by rw [hQP, mul_zero, zero_mul, zero_mul]
        have hd1 : (P * star a * P) * (P * a * P) = P * star a * P * a * P := by
          calc (P * star a * P) * (P * a * P) = P * star a * (P * P) * a * P := by
                simp only [mul_assoc]
            _ = P * star a * P * a * P := by rw [hPsq]
        have hd2 : (Q * star a * Q) * (Q * a * Q) = Q * star a * Q * a * Q := by
          calc (Q * star a * Q) * (Q * a * Q) = Q * star a * (Q * Q) * a * Q := by
                simp only [mul_assoc]
            _ = Q * star a * Q * a * Q := by rw [hQsq]
        rw [add_mul, mul_add, mul_add, hc1, hc2, hd1, hd2, add_zero, zero_add]
      rw [hmul]
      have hs1 : P * (star a * a) * P = P * star a * P * a * P + P * star a * Q * a * P := by
        calc P * (star a * a) * P = P * star a * (P + Q) * a * P := by
              rw [hsum, mul_one]; simp only [mul_assoc]
          _ = P * star a * P * a * P + P * star a * Q * a * P := by noncomm_ring
      have hs2 : Q * (star a * a) * Q = Q * star a * P * a * Q + Q * star a * Q * a * Q := by
        calc Q * (star a * a) * Q = Q * star a * (P + Q) * a * Q := by
              rw [hsum, mul_one]; simp only [mul_assoc]
          _ = Q * star a * P * a * Q + Q * star a * Q * a * Q := by noncomm_ring
      rw [hs1, hs2]; abel
    exact sub_nonneg.mp (by
      rw [hdiff]; exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))
  have hδ0' : (posMapCLM ω).comp δ = 0 := by ext a; exact hδ0 a
  have hinv' : posMapComp Φ ω = ω := by ext a; exact hinv a
  have hnn : (0 : B.Alg) ≤ carreDuChamp L X :=
    carreDuChamp_self_nonneg (hL _) (hL _) (hL _) (hder _ _) (hΦstar X) (hks X)
  have hpos : 0 < (ω (carreDuChamp L X)).re := by
    rw [carreDuChamp_eq_kadison_schwarz (hL _) (hL _) (hL _) (hder _ _) (hΦstar X), map_add,
      map_sub, hinv (star X * X), Complex.add_re, Complex.sub_re]
    have hsq_nn : 0 ≤ (ω (star (Φ X - X) * (Φ X - X))).re :=
      (Complex.le_def.mp (posMap_nonneg ω (star_mul_self_nonneg _))).1
    change 0 < gnsNormSq ω X - gnsNormSq ω (Φ X) + _
    linarith
  have hrate : (ω (carreDuChamp L X)).re = -2 * (ω (star X * L X)).re := by
    have hzero : ω (L (star X * X)) = 0 := by
      rw [hL]; exact posMap_lindbladGen_eq_zero hδ0' hinv' (star X * X)
    have hconj : ω (L (star X) * X) = star (ω (star X * L X)) := by
      rw [← posMap_star ω, star_mul, star_star, hL (star X), hL X,
        lindbladGen_star (hδstar X) (hΦstar X)]
    unfold carreDuChamp
    rw [map_sub, map_sub, hzero, hconj, Complex.sub_re, Complex.sub_re, Complex.zero_re,
      RCLike.star_def, Complex.conj_re]
    ring
  exact ⟨ω, L, δ, Φ, X, hω1, hfaith, rfl, projPinchPosMap_one flipAut hP hsum,
    hL X, hL (star X), hL (star X * X), hδ0', hinv', hnn, hpos, by linarith⟩

end BoundedSystem
