module

public import BoundedSystem.Dynamics

/-!
This module develops Lindblad dynamics and quadratic carré du champ forms for any `BoundedSystem`:

- `markovDissipator Φ X = Φ X - X` and `lindbladGen δ Φ X = δ X + (Φ X - X)` for linear operators
  `δ Φ : B.Alg →L[ℂ] B.Alg`.
- `carreDuChamp L X` is the quadratic carré du champ form of a linear operator `L`, which is
  nonnegative whenever `L = δ + (Φ - 1)` for a `*-derivation` `δ` and Kadison-Schwarz operator `Φ`.
- `exists_open_quantum_lindblad_witness` constructs a unital pinching Lindblad operator on `B.Alg`
  with nonzero, nonnegative carré du champ on a nilpotent step.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralDissipation

variable {B : BoundedSystem.{u}}

/-- Markov dissipator `Φ X - X` of a linear operator `Φ`. -/
def markovDissipator (Φ : B.Alg →L[ℂ] B.Alg) (X : B.Alg) : B.Alg :=
  Φ X - X

/-- Lindblad operator `δ X + (Φ X - X)` for linear operators `δ` and `Φ`. -/
def lindbladGen (δ Φ : B.Alg →L[ℂ] B.Alg) (X : B.Alg) : B.Alg :=
  δ X + (Φ X - X)

/-- Quadratic carré du champ `L(X* X) - X* L(X) - L(X*) X` of a linear operator `L`. -/
def carreDuChamp (L : B.Alg →L[ℂ] B.Alg) (X : B.Alg) : B.Alg :=
  L (star X * X) - star X * L X - L (star X) * X

/-- `markovDissipator Φ 1 = 0` when `Φ 1 = 1`. -/
theorem markovDissipator_one {Φ : B.Alg →L[ℂ] B.Alg} (hΦ1 : Φ 1 = 1) :
    markovDissipator Φ 1 = 0 := by
  simp [markovDissipator, hΦ1]

/-- `lindbladGen δ Φ 1 = 0` when `δ 1 = 0` and `Φ 1 = 1`. -/
theorem lindbladGen_one {δ Φ : B.Alg →L[ℂ] B.Alg} (hδ1 : δ 1 = 0) (hΦ1 : Φ 1 = 1) :
    lindbladGen δ Φ 1 = 0 := by
  simp [lindbladGen, hδ1, hΦ1]

/-- `markovDissipator Φ` commutes with `star` when `Φ` commutes with `star` at `X`. -/
theorem markovDissipator_star {Φ : B.Alg →L[ℂ] B.Alg} {X : B.Alg}
    (hΦstar : Φ (star X) = star (Φ X)) :
    markovDissipator Φ (star X) = star (markovDissipator Φ X) := by
  simp [markovDissipator, hΦstar, star_sub]

/-- `lindbladGen δ Φ` commutes with `star` when `δ` and `Φ` commute with `star` at `X`. -/
theorem lindbladGen_star {δ Φ : B.Alg →L[ℂ] B.Alg} {X : B.Alg}
    (hδstar : δ (star X) = star (δ X))
    (hΦstar : Φ (star X) = star (Φ X)) :
    lindbladGen δ Φ (star X) = star (lindbladGen δ Φ X) := by
  simp [lindbladGen, hδstar, hΦstar, star_add, star_sub]

/-- For a linear operator `L` matching `lindbladGen δ Φ` at `X`, `star X`, `star X * X`,
`carreDuChamp L X` splits into the Kadison-Schwarz defect plus a square. -/
theorem carreDuChamp_eq_kadison_schwarz {L δ Φ : B.Alg →L[ℂ] B.Alg} {X : B.Alg}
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

/-- For `L = lindbladGen δ Φ` with a derivation `δ` and Kadison-Schwarz operator `Φ`,
`0 ≤ carreDuChamp L X`. -/
theorem carreDuChamp_self_nonneg {L δ Φ : B.Alg →L[ℂ] B.Alg} {X : B.Alg}
    (hL1 : L (star X * X) = lindbladGen δ Φ (star X * X))
    (hL2 : L X = lindbladGen δ Φ X)
    (hL3 : L (star X) = lindbladGen δ Φ (star X))
    (hder : δ (star X * X) = δ (star X) * X + star X * δ X)
    (hΦstar : Φ (star X) = star (Φ X))
    (hks : star (Φ X) * Φ X ≤ Φ (star X * X)) :
    (0 : B.Alg) ≤ carreDuChamp L X := by
  rw [carreDuChamp_eq_kadison_schwarz hL1 hL2 hL3 hder hΦstar]
  exact add_nonneg (sub_nonneg.mpr hks) (star_mul_self_nonneg (Φ X - X))

end GeneralDissipation

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a unital pinching operator `Φ`, a conservative operator
`L = Φ - 1` matching `lindbladGen 0 Φ`, and a nonzero nilpotent step `X` whose carré du champ
`carreDuChamp L X` is nonzero and nonnegative. -/
theorem exists_open_quantum_lindblad_witness :
    ∃ (L δ Φ : B.Alg →L[ℂ] B.Alg) (X : B.Alg),
      δ 1 = 0 ∧ Φ 1 = 1 ∧ L 1 = 0 ∧
      L X = lindbladGen δ Φ X ∧
      L (star X) = lindbladGen δ Φ (star X) ∧
      L (star X * X) = lindbladGen δ Φ (star X * X) ∧
      (0 : B.Alg) ≤ carreDuChamp L X ∧
      carreDuChamp L X ≠ 0 := by
  rcases B.exists_square_zero_step with ⟨X, hXne, hinv, hmul, hsum⟩
  have hXX : X * X = 0 := by
    have h1 : (1 : B.Alg) - X * X = 1 := by
      calc (1 : B.Alg) - X * X = (1 - X) * (1 + X) := by noncomm_ring
        _ = (1 - X) * Ring.inverse (1 - X) := by rw [hinv]
        _ = 1 := hmul
    exact sub_eq_self.mp h1
  let P : B.Alg := X * star X
  let Q : B.Alg := star X * X
  have hPQ : P * Q = 0 := by
    calc P * Q = X * star (X * X) * X := by dsimp only [P, Q]; rw [star_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hXX, star_zero, mul_zero, zero_mul]
  have hQP : Q * P = 0 := by
    calc Q * P = star X * (X * X) * star X := by dsimp only [P, Q]; simp only [mul_assoc]
      _ = 0 := by rw [hXX, mul_zero, zero_mul]
  have hPQ_sum : P + Q = 1 := hsum
  have hPsq : P * P = P := by
    calc P * P = P * (1 - Q) := by nth_rw 2 [eq_sub_of_add_eq hPQ_sum]
      _ = P - P * Q := by rw [mul_sub, mul_one]
      _ = P := by rw [hPQ, sub_zero]
  have hQsq : Q * Q = Q := by
    calc Q * Q = Q * (1 - P) := by nth_rw 2 [eq_sub_of_add_eq' hPQ_sum]
      _ = Q - Q * P := by rw [mul_sub, mul_one]
      _ = Q := by rw [hQP, sub_zero]
  let Φ : B.Alg →L[ℂ] B.Alg :=
    (leftMulCLM P).comp (rightMulCLM P) +
    (leftMulCLM Q).comp (rightMulCLM Q)
  let δ : B.Alg →L[ℂ] B.Alg := 0
  let L : B.Alg →L[ℂ] B.Alg := Φ - 1
  have hΦ1 : Φ 1 = 1 := by
    change P * (1 * P) + Q * (1 * Q) = 1
    rw [one_mul, one_mul, hPsq, hQsq]; exact hsum
  have hL1 : L 1 = 0 := by change Φ 1 - 1 = 0; rw [hΦ1, sub_self]
  have hL : ∀ a : B.Alg, L a = lindbladGen δ Φ a := fun a ↦ by
    change Φ a - a = (0 : B.Alg) + (Φ a - a); rw [zero_add]
  have hΦX : Φ X = 0 := by
    change P * (X * P) + Q * (X * Q) = 0
    have hXP : X * P = 0 := by dsimp only [P]; rw [← mul_assoc, hXX, zero_mul]
    have hQX : Q * X = 0 := by dsimp only [Q]; rw [mul_assoc, hXX, mul_zero]
    rw [hXP, mul_zero, zero_add, ← mul_assoc, hQX, zero_mul]
  have hΦsX : Φ (star X) = 0 := by
    change P * (star X * P) + Q * (star X * Q) = 0
    have hPsX : P * star X = 0 := by
      dsimp only [P]; rw [mul_assoc, ← star_mul, hXX, star_zero, mul_zero]
    have hsXQ : star X * Q = 0 := by
      dsimp only [Q]; rw [← mul_assoc, ← star_mul, hXX, star_zero, zero_mul]
    rw [← mul_assoc, hPsX, zero_mul, zero_add, hsXQ, mul_zero]
  have hΦQ : Φ Q = Q := by
    change P * (Q * P) + Q * (Q * Q) = Q
    rw [hQP, mul_zero, zero_add, hQsq, hQsq]
  have hcdc : carreDuChamp L X = (2 : ℂ) • Q := by
    unfold carreDuChamp
    change (Φ Q - Q) - star X * (Φ X - X) - (Φ (star X) - star X) * X = (2 : ℂ) • Q
    rw [hΦQ, hΦX, hΦsX, sub_self, zero_sub, zero_sub, zero_sub, mul_neg, neg_mul, neg_neg,
      sub_neg_eq_add, two_smul]
  have hQne : Q ≠ 0 := fun h0 ↦ hXne (star_mul_self_eq_zero.mp h0)
  have hcdc_nn : (0 : B.Alg) ≤ carreDuChamp L X := by
    rw [hcdc]
    have h2 : (0 : ℂ) ≤ (2 : ℂ) := by norm_num
    exact smul_nonneg h2 (star_mul_self_nonneg X)
  have hcdc_ne : carreDuChamp L X ≠ 0 := by
    rw [hcdc]
    intro h0
    exact hQne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  exact ⟨L, δ, Φ, X, rfl, hΦ1, hL1, hL X, hL (star X), hL (star X * X), hcdc_nn, hcdc_ne⟩

end BoundedSystem
