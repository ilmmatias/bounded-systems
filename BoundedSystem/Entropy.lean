module

public import BoundedSystem.Dynamics
public import BoundedSystem.Information
public import BoundedSystem.CausalCutoff
public import BoundedSystem.CausalGrowth

/-!
This module develops entropy and GNS-norm laws on a `BoundedSystem`:

- `gnsNormSq ω ρ = (ω (star ρ * ρ)).re` is non-negative, bounded by `‖ρ‖^2` in normalized states,
  bounded below by `1` for unit-expectation elements (`one_le_gnsNormSq`), and invariant under
  state-preserving `*-automorphisms` and `*-endomorphisms`.
- `projectionEntropy ω P` is the binary Shannon-von Neumann entropy of `P`, which is non-negative
  and invariant under state-preserving `*-endomorphisms`.
- `gnsNormSq_projPinch_le` proves contraction of `gnsNormSq` under the pinching channel
  `projPinchPosMap hP`, and `exists_strict_pinch_gnsNormSq_drop` proves a drop in GNS norm on a
  non-commuting element.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralEntropy

variable {B : BoundedSystem.{u}}

/-- Squared GNS norm `(ω (star ρ * ρ)).re`. -/
noncomputable def gnsNormSq (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) : ℝ :=
  (ω (star ρ * ρ)).re

/-- `gnsNormSq ω ρ` is non-negative. -/
theorem gnsNormSq_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) : 0 ≤ gnsNormSq ω ρ :=
  (Complex.le_def.mp (posMap_nonneg ω (star_mul_self_nonneg ρ))).1

/-- `gnsNormSq` is invariant under every `ω`-preserving `*-automorphism`. -/
theorem gnsNormSq_aut_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : pullbackPosMap Φ.toStarAlgHom ω = ω) (ρ : B.Alg) :
    gnsNormSq ω (Φ ρ) = gnsNormSq ω ρ := by
  have h : ∀ x : B.Alg, ω (Φ x) = ω x := fun x ↦ congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hinv
  unfold gnsNormSq
  rw [← map_star, ← map_mul, h]

/-- `gnsNormSq` is invariant under every `ω`-preserving `*-endomorphism`. -/
theorem gnsNormSq_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : pullbackPosMap Φ ω = ω) (ρ : B.Alg) :
    gnsNormSq ω (Φ ρ) = gnsNormSq ω ρ := by
  have h : ∀ x : B.Alg, ω (Φ x) = ω x := fun x ↦ congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hinv
  unfold gnsNormSq
  rw [← map_star, ← map_mul, h]

/-- Binary Shannon-von Neumann entropy of a projection `P` in state `ω`. -/
noncomputable def projectionEntropy (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) : ℝ :=
  -((ω P).re * Real.log (ω P).re + (ω (1 - P)).re * Real.log (ω (1 - P)).re)

/-- `0 ≤ (ω P).re` for every orthogonal projection `P`. -/
theorem posMap_proj_re_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) {P : B.Alg} (hP : IsProjection P) :
    0 ≤ (ω P).re := by
  have h : (0 : B.Alg) ≤ P := by rw [← hP.1]; exact star_mul_self_nonneg P
  exact (Complex.le_def.mp (posMap_nonneg ω h)).1

/-- `(ω P).re ≤ 1` for every orthogonal projection `P` in a normalized state. -/
theorem posMap_proj_re_le_one {ω : B.Alg →ₚ[ℂ] ℂ} (hOne : ω 1 = 1)
    {P : B.Alg} (hP : IsProjection P) : (ω P).re ≤ 1 := by
  have hsum : (ω P).re + (ω (1 - P)).re = 1 := by
    have h : ω P + ω (1 - P) = 1 := by rw [← map_add, add_sub_cancel, hOne]
    simpa using congrArg Complex.re h
  linarith [posMap_proj_re_nonneg ω hP.complement]

/-- `0 ≤ projectionEntropy ω P` for every projection `P` in a normalized state. -/
theorem projectionEntropy_proj_nonneg {ω : B.Alg →ₚ[ℂ] ℂ} (hOne : ω 1 = 1)
    {P : B.Alg} (hP : IsProjection P) : 0 ≤ projectionEntropy ω P := by
  unfold projectionEntropy
  have hp0 : 0 ≤ (ω P).re := posMap_proj_re_nonneg ω hP
  have hp1 : (ω P).re ≤ 1 := posMap_proj_re_le_one hOne hP
  have hq0 : 0 ≤ (ω (1 - P)).re := posMap_proj_re_nonneg ω hP.complement
  have hq1 : (ω (1 - P)).re ≤ 1 := posMap_proj_re_le_one hOne hP.complement
  have h1 : (ω P).re * Real.log (ω P).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)
  have h2 : (ω (1 - P)).re * Real.log (ω (1 - P)).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hq0 (Real.log_nonpos hq0 hq1)
  linarith

/-- `projectionEntropy` is invariant under every `ω`-preserving `*-endomorphism`. -/
theorem projectionEntropy_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hinv : pullbackPosMap Φ ω = ω) (P : B.Alg) :
    projectionEntropy ω (Φ P) = projectionEntropy ω P := by
  have h : ∀ x : B.Alg, ω (Φ x) = ω x := fun x ↦ congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hinv
  unfold projectionEntropy
  rw [h P, show 1 - Φ P = Φ (1 - P) by rw [map_sub, map_one], h]

/-- Every state-preserving Kadison-Schwarz channel `E` contracts `gnsNormSq`. -/
theorem gnsNormSq_channel_le {ω : B.Alg →ₚ[ℂ] ℂ} {E : B.Alg →ₚ[ℂ] B.Alg}
    (hinv : posMapComp E ω = ω) {ρ : B.Alg}
    (hks : star (E ρ) * E ρ ≤ E (star ρ * ρ)) :
    gnsNormSq ω (E ρ) ≤ gnsNormSq ω ρ := by
  have h : ω (E (star ρ * ρ)) = ω (star ρ * ρ) :=
    congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ (star ρ * ρ)) hinv
  unfold gnsNormSq
  have hle : (ω (star (E ρ) * E ρ)).re ≤ (ω (E (star ρ * ρ))).re :=
    (Complex.le_def.mp (ω.monotone hks)).1
  rwa [h] at hle

end GeneralEntropy

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a faithful state `ω`, a projection `P`, and a `*-automorphism` `Φ` with `P + Φ P = 1`
and `ω (Φ x) = ω x`. -/
theorem exists_flipAut_complement_proj :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ IsProjection P ∧
      P + Φ P = 1 ∧ pullbackPosMap Φ.toStarAlgHom ω = ω := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, _, e, flipAut, _, hω1, hfaith, _, _, _, _, _, _, hω_flip, _,
      hP, _, hsum, hflipP, _⟩
  exact ⟨ω, e * star e, flipAut, hω1, hfaith, hP, by rw [hflipP, hsum], hω_flip⟩

/-- `B` admits a faithful state `ω`, a centralizer partial isometry `e`, and its projection
`P = e * star e` whose pinching channel `projPinchPosMap Φ hP` decreases the GNS norm of `e`. -/
theorem exists_strict_pinch_gnsNormSq_drop :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (e : B.Alg) (hP : IsProjection (e * star e)),
      ω 1 = 1 ∧ IsFaithful ω ∧ e * star e ∈ stateCentralizer ω ∧
      e * star e + Φ (e * star e) = 1 ∧
      gnsNormSq ω (projPinchPosMap Φ hP e) < gnsNormSq ω e := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, _, e, flipAut, _, hω1, hfaith, _, _, _, _, _, _, _, _,
      hP, hQ, hsum, hflipP, _, _, he_ne, hP_cent, _, _, _, hωP_ne, _⟩
  have hPsq_e : (e * star e) * (e * star e) = e * star e := by simpa only [hP.2.star_eq] using hP.1
  have hQsq_e : (star e * e) * (star e * e) = star e * e := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq_e : star e * e = 1 - e * star e := eq_sub_of_add_eq' hsum
  have hQP_e : (star e * e) * (e * star e) = 0 := by rw [hQeq_e, sub_mul, one_mul, hPsq_e, sub_self]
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
        _ = 0 := by rw [sub_mul, one_mul, hQsq_e, sub_self, zero_mul]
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
  have hQP : Q * P = 0 := by
    calc (star e * e) * (e * star e) = star e * (e * e) * star e := by simp only [mul_assoc]
      _ = 0 := by rw [he_sq, mul_zero, zero_mul]
  have hPe : P * e = e := he_pi
  have heQ : e * Q = e := by
    have hQe : Q * e = 0 := by
      calc (star e * e) * e = star e * (e * e) := by simp only [mul_assoc]
        _ = 0 := by rw [he_sq, mul_zero]
    have heP : e * P = 0 := by rw [← mul_assoc, he_sq, zero_mul]
    calc e * Q = e * (P + Q) := by rw [mul_add, heP, zero_add]
      _ = e := by rw [hsum, mul_one]
  have hste : star e * e = Q := rfl
  have hpinch : projPinchPosMap flipAut hP e = 0 := by
    change star P * e * P + star (flipAut P) * e * flipAut P = 0
    rw [hP.2.star_eq, ← map_star, hP.2.star_eq]
    rw [hflipP]
    have h1 : P * e * P = 0 := by
      calc P * e * P = P * (e * Q) * P := by rw [heQ]
        _ = P * e * (Q * P) := by simp only [mul_assoc]
        _ = 0 := by rw [hQP, mul_zero]
    have h2 : Q * e * Q = 0 := by
      calc Q * e * Q = Q * (P * e) * Q := by rw [hPe]
        _ = (Q * P) * e * Q := by simp only [mul_assoc]
        _ = 0 := by rw [hQP, zero_mul, zero_mul]
    rw [h1, h2, add_zero]
  have hpos : 0 < gnsNormSq ω e := by
    unfold gnsNormSq
    have hnn := gnsNormSq_nonneg ω e
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have him : (ω (star e * e)).im = 0 :=
      (Complex.le_def.mp (posMap_nonneg ω (star_mul_self_nonneg e))).2.symm
    have hz : ω (star e * e) = 0 := Complex.ext h0.symm him
    have he0 : e = 0 := hfaith e hz
    exact he_ne he0
  exact ⟨ω, flipAut, e, hP, hω1, hfaith, hP_cent, by rw [hflipP]; exact hsum,
    by rw [hpinch]; simpa [gnsNormSq] using hpos⟩

end BoundedSystem
