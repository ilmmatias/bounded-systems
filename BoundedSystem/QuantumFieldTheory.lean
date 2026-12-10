module

public import BoundedSystem.MartinLevy
public import BoundedSystem.Dynamics

/-!
This module derives the Dyson-Schwinger resolvent equation, Schur visible-sector reduction,
Mori-Zwanzig two-point covariance, and perturbation theory for any `BoundedSystem`:

- Two-point function `opTwoPoint R x = star x * R x` and its `*-endomorphism` covariance
  (`opTwoPoint_starAlgHom`).
- Second resolvent / Dyson-Schwinger identities (`dyson_schwinger_resolvent_left`,
  `dyson_schwinger_resolvent_right`) relating `markovResolvent S (L + V)` and `markovResolvent S L`
  for arbitrary shift operator `S`, free operator `L`, and interaction `V`.
- Two-point Dyson perturbation equation (`opTwoPoint_dyson_eq`), Schur visible-sector two-point
  reduction (`opTwoPoint_schur_visible_eq`, `opTwoPoint_schur_dyson_eq`), and Mori-Zwanzig
  one-way-cut vanishing and `*-endomorphism` covariance (`opTwoPoint_moriZwanzig_oneWayCut`,
  `opTwoPoint_moriZwanzig_starAlgHom`).
-/

@[expose] public section

open scoped ComplexOrder
open BoundedSystem

universe u

section QuantumFieldTheory

variable {B : BoundedSystem.{u}}

/-- Two-point function `star x * R x` for a linear resolvent/propagator `R`. -/
def opTwoPoint (R : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  star x * R x

/-- Covariance of `opTwoPoint` under any `*-endomorphism` `Φ` intertwining `R` and `R'`. -/
theorem opTwoPoint_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {R R' : B.Alg →L[ℂ] B.Alg}
    (hR : R'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp R) (x : B.Alg) :
    opTwoPoint R' (Φ x) = Φ (opTwoPoint R x) := by
  have hR' : ∀ a : B.Alg, R' (Φ a) = Φ (R a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hR
  unfold opTwoPoint
  rw [← map_star Φ, hR' x, ← map_mul Φ]

/-- Left Dyson-Schwinger equation `R(L + V) - R(L) = R(L) ∘ V ∘ R(L + V)` for
`R = markovResolvent S`. -/
theorem dyson_schwinger_resolvent_left {S Sinv L V : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp L‖ < 1) (hLV : ‖Sinv.comp (L + V)‖ < 1) :
    markovResolvent S (L + V) - markovResolvent S L =
      (markovResolvent S L).comp (V.comp (markovResolvent S (L + V))) := by
  have hR0 := markovResolvent_spec_of_norm_lt hSL hSR hL
  have hR1 := markovResolvent_spec_of_norm_lt hSL hSR hLV
  ext x
  have h1 : markovResolvent S L ((S - L) (markovResolvent S (L + V) x)) =
      markovResolvent S (L + V) x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent S (L + V) x)) hR0.1
  have h2 : (S - (L + V)) (markovResolvent S (L + V) x) = x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hR1.2.1
  have hdiff : (S - L) (markovResolvent S (L + V) x) -
      (S - (L + V)) (markovResolvent S (L + V) x) = V (markovResolvent S (L + V) x) := by
    change (S (markovResolvent S (L + V) x) - L (markovResolvent S (L + V) x)) -
      (S (markovResolvent S (L + V) x) -
        (L (markovResolvent S (L + V) x) + V (markovResolvent S (L + V) x))) = _
    abel
  change markovResolvent S (L + V) x - markovResolvent S L x =
    markovResolvent S L (V (markovResolvent S (L + V) x))
  rw [← hdiff, map_sub, h1, h2]

/-- Right Dyson-Schwinger equation `R(L + V) - R(L) = R(L + V) ∘ V ∘ R(L)` for
`R = markovResolvent S`. -/
theorem dyson_schwinger_resolvent_right {S Sinv L V : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp L‖ < 1) (hLV : ‖Sinv.comp (L + V)‖ < 1) :
    markovResolvent S (L + V) - markovResolvent S L =
      (markovResolvent S (L + V)).comp (V.comp (markovResolvent S L)) := by
  have hR0 := markovResolvent_spec_of_norm_lt hSL hSR hL
  have hR1 := markovResolvent_spec_of_norm_lt hSL hSR hLV
  ext x
  have h1 : markovResolvent S (L + V) ((S - (L + V)) (markovResolvent S L x)) =
      markovResolvent S L x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent S L x)) hR1.1
  have h2 : (S - L) (markovResolvent S L x) = x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hR0.2.1
  have hdiff : (S - L) (markovResolvent S L x) -
      (S - (L + V)) (markovResolvent S L x) = V (markovResolvent S L x) := by
    change (S (markovResolvent S L x) - L (markovResolvent S L x)) -
      (S (markovResolvent S L x) -
        (L (markovResolvent S L x) + V (markovResolvent S L x))) = _
    abel
  change markovResolvent S (L + V) x - markovResolvent S L x =
    markovResolvent S (L + V) (V (markovResolvent S L x))
  rw [← hdiff, map_sub, h2, h1]

/-- Two-point Dyson perturbation equation
`opTwoPoint R x - opTwoPoint R₀ x = star x * R₀ (V (R x))`. -/
theorem opTwoPoint_dyson_eq {S Sinv L V : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp L‖ < 1) (hLV : ‖Sinv.comp (L + V)‖ < 1) (x : B.Alg) :
    opTwoPoint (markovResolvent S (L + V)) x - opTwoPoint (markovResolvent S L) x =
      star x * markovResolvent S L (V (markovResolvent S (L + V) x)) := by
  have hds := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x)
    (dyson_schwinger_resolvent_left hSL hSR hL hLV)
  change markovResolvent S (L + V) x - markovResolvent S L x =
    markovResolvent S L (V (markovResolvent S (L + V) x)) at hds
  unfold opTwoPoint
  rw [← mul_sub, hds]

/-- Projecting the full resolvent onto an idempotent visible sector `E` (`E ∘ (1 - E) = 0`)
commuting with `S` agrees with the two-point function of the Schur-complement effective operator
`dynSchurGen E S L`. -/
theorem opTwoPoint_schur_visible_eq {E S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0) (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hES : E.comp S = S.comp E) (hL : ‖Sinv.comp L‖ < 1)
    (hD : ‖Sinv.comp ((1 - E).comp (L.comp (1 - E)))‖ < 1)
    (hS : ‖Sinv.comp (dynSchurGen E S L)‖ < 1) (x : B.Alg) :
    opTwoPoint (E.comp ((markovResolvent S L).comp E)) x =
      opTwoPoint (E.comp ((markovResolvent S (dynSchurGen E S L)).comp E)) x := by
  unfold opTwoPoint
  change star x * E (markovResolvent S L (E x)) =
    star x * E (markovResolvent S (dynSchurGen E S L) (E x))
  rw [dynSchur_visible_resolvent_eq hE hSL hSR hES hL hD hS x]

/-- Two-point Dyson equation driven by the Schur-complement self-energy `dynSchurSelfEnergy E S L`
perturbing the bare visible operator `E ∘ L ∘ E`. -/
theorem opTwoPoint_schur_dyson_eq {E S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hELE : ‖Sinv.comp (E.comp (L.comp E))‖ < 1)
    (hS : ‖Sinv.comp (dynSchurGen E S L)‖ < 1) (x : B.Alg) :
    opTwoPoint (markovResolvent S (dynSchurGen E S L)) x -
        opTwoPoint (markovResolvent S (E.comp (L.comp E))) x =
      star x * markovResolvent S (E.comp (L.comp E))
        (dynSchurSelfEnergy E S L (markovResolvent S (dynSchurGen E S L) x)) :=
  opTwoPoint_dyson_eq hSL hSR hELE hS x

/-- Under a one-way causal cut `E ∘ L ∘ (1 - E) = 0`, the Mori-Zwanzig memory-kernel two-point
function vanishes identically. -/
theorem opTwoPoint_moriZwanzig_oneWayCut {E T L : B.Alg →L[ℂ] B.Alg}
    (hcut : E.comp (L.comp (1 - E)) = 0) (x : B.Alg) :
    opTwoPoint (moriZwanzigKernel E T L) x = 0 := by
  unfold opTwoPoint
  rw [moriZwanzigKernel_oneWayCut hcut x, mul_zero]

/-- Covariance of the Mori-Zwanzig two-point function under any `*-endomorphism` `Φ` intertwining
`(E, T, L)` with `(E', T', L')`. -/
theorem opTwoPoint_moriZwanzig_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {E E' T T' L L' : B.Alg →L[ℂ] B.Alg}
    (hE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E)
    (hT : T'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp T)
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    opTwoPoint (moriZwanzigKernel E' T' L') (Φ x) =
      Φ (opTwoPoint (moriZwanzigKernel E T L) x) := by
  let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
  have hE' : ∀ y : B.Alg, E' (Φ y) = Φ (E y) := fun y ↦
    congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U y) hE
  have hT' : ∀ y : B.Alg, T' (Φ y) = Φ (T y) := fun y ↦
    congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U y) hT
  have hL' : ∀ y : B.Alg, L' (Φ y) = Φ (L y) := fun y ↦
    congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U y) hL
  have hQ' : ∀ y : B.Alg, (1 - E') (Φ y) = Φ ((1 - E) y) := fun y ↦ by
    change Φ y - E' (Φ y) = Φ (y - E y)
    rw [hE', map_sub]
  let A : B.Alg →L[ℂ] B.Alg := (1 - E).comp (T.comp (1 - E))
  let A' : B.Alg →L[ℂ] B.Alg := (1 - E').comp (T'.comp (1 - E'))
  have hA : ∀ y : B.Alg, A' (Φ y) = Φ (A y) := fun y ↦ by
    change (1 - E') (T' ((1 - E') (Φ y))) = Φ ((1 - E) (T ((1 - E) y)))
    rw [hQ', hT', hQ']
  have hpow : ∀ (n : ℕ) (y : B.Alg), (A' ^ n) (Φ y) = Φ ((A ^ n) y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ, pow_succ]
      change (A' ^ k) (A' (Φ y)) = Φ ((A ^ k) (A y))
      rw [hA, ih]
  have hsemi : ∀ y : B.Alg, markovSemigroup A' (Φ y) = Φ (markovSemigroup A y) := by
    intro y
    unfold markovSemigroup
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hsA : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (A ^ n)) := by
      simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A
    have hsA' : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (A' ^ n)) := by
      simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A'
    have hevA : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (A ^ n)) y =
        ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • (A ^ n)) y :=
      ((ContinuousLinearMap.apply ℂ B.Alg y).hasSum hsA.hasSum).tsum_eq.symm
    have hevA' : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (A' ^ n)) (Φ y) =
        ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • (A' ^ n)) (Φ y) :=
      ((ContinuousLinearMap.apply ℂ B.Alg (Φ y)).hasSum hsA'.hasSum).tsum_eq.symm
    have hsAy : Summable (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹) • (A ^ n)) y) :=
      ((ContinuousLinearMap.apply ℂ B.Alg y).hasSum hsA.hasSum).summable
    have hΦsum : Φ (∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • (A ^ n)) y) =
        ∑' n : ℕ, Φ ((((n.factorial : ℂ)⁻¹) • (A ^ n)) y) :=
      ((starAlgHomCLM Φ).hasSum hsAy.hasSum).tsum_eq.symm
    rw [hevA, hevA', hΦsum]
    congr 1; ext n
    change ((n.factorial : ℂ)⁻¹) • (A' ^ n) (Φ y) = Φ (((n.factorial : ℂ)⁻¹) • (A ^ n) y)
    rw [map_smul, hpow]
  have hmz : (moriZwanzigKernel E' T' L').comp (starAlgHomCLM Φ) =
      (starAlgHomCLM Φ).comp (moriZwanzigKernel E T L) := by
    ext y
    change E' (L' ((1 - E') (markovSemigroup A' ((1 - E') (L' (E' (Φ y))))))) =
      Φ (E (L ((1 - E) (markovSemigroup A ((1 - E) (L (E y)))))))
    rw [hE', hL', hQ', hsemi, hQ', hL', hE']
  exact opTwoPoint_starAlgHom hmz x

end QuantumFieldTheory
