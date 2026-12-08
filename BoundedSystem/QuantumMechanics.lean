module

public import BoundedSystem.DoobSchur
public import BoundedSystem.QuantumUncertainty

/-!
This module derives C⋆-algebraic quantum mechanics for a `BoundedSystem`:

- `gnsOrbitMap ω` embeds `B.Alg` densely into the GNS Hilbert space `ω.GNS`.
- `IsDensityState ω ρ` characterizes centralizer density elements `ρ : B.Alg`.
- `bornProb ω P = (ω P).re` defines the Born probability of a projection `P` in any state `ω`,
  satisfying bounds in `[0, 1]`, complementation, and invariance under `ω`-preserving
  `*-endomorphisms`.
- `ludersState ω P hP hpos` constructs the Lüders post-measurement state for any projection `P` with
  `0 < (ω P).re`, proving normalization, repeatability, complement vanishing, idempotence, and
  automorphism covariance.
- `exists_asymmetric_powers_quantum_mechanics_witness` constructs a faithful asymmetric state,
  non-centralizer projection, Lüders collapse, measurement disturbance, and uncertainty saturation.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

universe u

section GeneralQuantumMechanics

variable {B : BoundedSystem.{u}}

/-- A positive element in a C⋆-algebra is self-adjoint. -/
theorem isSelfAdjoint_of_nonneg {x : B.Alg} (hx : 0 ≤ x) : IsSelfAdjoint x := by
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hx
  rcases hx with ⟨y, rfl⟩
  exact IsSelfAdjoint.star_mul_self y

/-- GNS orbit map `a ↦ π_ω(a) Ω_ω` from `B.Alg` into the GNS Hilbert space `ω.GNS`. -/
noncomputable def gnsOrbitMap (ω : B.Alg →ₚ[ℂ] ℂ) : B.Alg →ₗ[ℂ] ω.GNS where
  toFun a := ω.gnsStarAlgHom a (gnsCyclicVector ω)
  map_add' a b := by rw [map_add, add_apply]
  map_smul' c a := by rw [map_smul, smul_apply, RingHom.id_apply]

theorem gnsOrbitMap_apply (ω : B.Alg →ₚ[ℂ] ℂ) (a : B.Alg) :
    gnsOrbitMap ω a = ω.gnsStarAlgHom a (gnsCyclicVector ω) :=
  rfl

theorem gnsOrbitMap_denseRange (ω : B.Alg →ₚ[ℂ] ℂ) : DenseRange (gnsOrbitMap ω) :=
  gns_cyclicVector_denseRange ω

/-- A density state element `ρ` relative to `ω` lies in `stateCentralizer ω`, is positive, and
satisfies `ω ρ = 1`. -/
def IsDensityState (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) : Prop :=
  ρ ∈ stateCentralizer ω ∧ 0 ≤ ρ ∧ ω ρ = 1

theorem IsDensityState.mem_centralizer {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    ρ ∈ stateCentralizer ω :=
  hρ.1

theorem IsDensityState.nonneg {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    0 ≤ ρ :=
  hρ.2.1

theorem IsDensityState.posMap_eq_one {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    ω ρ = 1 :=
  hρ.2.2

theorem IsDensityState.isSelfAdjoint {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    IsSelfAdjoint ρ :=
  isSelfAdjoint_of_nonneg hρ.nonneg

theorem IsDensityState.ne_zero {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg} (hρ : IsDensityState ω ρ) :
    ρ ≠ 0 := by
  intro h
  have h1 := hρ.posMap_eq_one
  rw [h, map_zero] at h1
  exact zero_ne_one h1

theorem isDensityState_one {ω : B.Alg →ₚ[ℂ] ℂ} (hOne : ω 1 = 1) : IsDensityState ω 1 :=
  ⟨one_mem _, by
    have h1 : (1 : B.Alg) = star (1 : B.Alg) * 1 := by simp
    rw [h1]
    exact star_mul_self_nonneg 1, hOne⟩

/-- Born probability `(ω P).re` of a projection `P` in a state `ω`. -/
noncomputable def bornProb (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) : ℝ :=
  (ω P).re

theorem bornProb_zero (ω : B.Alg →ₚ[ℂ] ℂ) : bornProb ω 0 = 0 := by
  unfold bornProb
  rw [map_zero, Complex.zero_re]

theorem bornProb_one {ω : B.Alg →ₚ[ℂ] ℂ} (hOne : ω 1 = 1) : bornProb ω 1 = 1 := by
  unfold bornProb
  rw [hOne, Complex.one_re]

theorem bornProb_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) {P : B.Alg} (hP : IsProjection P) :
    0 ≤ bornProb ω P := by
  unfold bornProb
  have hnn : (0 : B.Alg) ≤ P := by rw [← hP.1]; exact star_mul_self_nonneg P
  exact (Complex.le_def.mp (posMap_nonneg ω hnn)).1

theorem bornProb_complement {ω : B.Alg →ₚ[ℂ] ℂ} (hOne : ω 1 = 1) (P : B.Alg) :
    bornProb ω P + bornProb ω (1 - P) = 1 := by
  unfold bornProb
  rw [← Complex.add_re, ← map_add, add_sub_cancel, hOne, Complex.one_re]

theorem bornProb_le_one {ω : B.Alg →ₚ[ℂ] ℂ} (hOne : ω 1 = 1) {P : B.Alg} (hP : IsProjection P) :
    bornProb ω P ≤ 1 := by
  have hcomp := bornProb_complement hOne P
  have hnn := bornProb_nonneg ω hP.complement
  linarith

/-- Any `ω`-preserving unital `*-endomorphism` `Φ` preserves `bornProb ω`. -/
theorem bornProb_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hΦ : pullbackPosMap Φ ω = ω) (P : B.Alg) :
    bornProb ω (Φ P) = bornProb ω P := by
  have h : ω (Φ P) = ω P := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ P) hΦ
  unfold bornProb
  rw [h]

/-- Any `ω`-preserving unital `*-endomorphism` `Φ` preserves `stateVariance ω`. -/
theorem stateVariance_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    (hΦ : pullbackPosMap Φ ω = ω) (x : B.Alg) :
    stateVariance ω (Φ x) = stateVariance ω x := by
  have h : ∀ a : B.Alg, ω (Φ a) = ω a := fun a ↦ congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ a) hΦ
  have hsub : Φ x - ω (Φ x) • (1 : B.Alg) = Φ (x - ω x • (1 : B.Alg)) := by
    rw [h x, map_sub, map_smul, map_one]
  unfold stateVariance
  rw [hsub, ← map_star, ← map_mul, h]

/-- Unital `*-homomorphisms` preserve projections. -/
theorem IsProjection.map (φ : B.Alg →⋆ₐ[ℂ] B.Alg) {P : B.Alg} (hP : IsProjection P) :
    IsProjection (φ P) :=
  ⟨by rw [← map_star, ← map_mul, hP.1], by rw [IsSelfAdjoint, ← map_star, hP.2.star_eq]⟩

/-- Lüders post-measurement state `a ↦ (ω P)⁻¹ * ω (star P * a * P)` for any state `ω` and
projection `P` with `0 < (ω P).re`. -/
noncomputable def ludersState (ω : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg) (hP : IsProjection P)
    (hpos : 0 < (ω P).re) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun a ↦ (ω P)⁻¹ * ω (star P * a * P)
      map_add' := fun a b ↦ by rw [mul_add, add_mul, map_add, mul_add]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
        ring }
  monotone' := fun x y hxy ↦ by
    have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hsub
    rcases hsub with ⟨w, hw⟩
    have hconj : (0 : B.Alg) ≤ star P * (y - x) * P := by
      have heq : star P * (y - x) * P = star (w * P) * (w * P) := by
        rw [hw, star_mul]; simp only [mul_assoc]
      rw [heq]; exact star_mul_self_nonneg _
    have hnn : (0 : ℂ) ≤ ω (star P * (y - x) * P) := posMap_nonneg ω hconj
    have hPnn : (0 : ℂ) ≤ ω P := posMap_nonneg ω (by rw [← hP.1]; exact star_mul_self_nonneg P)
    have hPim : (ω P).im = 0 := (Complex.le_def.mp hPnn).2.symm
    have hPeq : ω P = ((ω P).re : ℂ) := Complex.ext rfl (by simp [hPim])
    have hinv_nn : (0 : ℂ) ≤ (ω P)⁻¹ := by
      rw [hPeq, ← Complex.ofReal_inv, Complex.le_def]
      exact ⟨inv_nonneg.mpr hpos.le, rfl⟩
    have hd : (ω P)⁻¹ * ω (star P * y * P) - (ω P)⁻¹ * ω (star P * x * P) =
        (ω P)⁻¹ * ω (star P * (y - x) * P) := by
      rw [mul_sub, sub_mul, map_sub, mul_sub]
    change (ω P)⁻¹ * ω (star P * x * P) ≤ (ω P)⁻¹ * ω (star P * y * P)
    exact sub_nonneg.mp (by rw [hd]; exact mul_nonneg hinv_nn hnn)

/-- `ludersState ω P hP hpos` is normalized (`1 ↦ 1`). -/
theorem ludersState_one {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg} (hP : IsProjection P)
    (hpos : 0 < (ω P).re) :
    ludersState ω P hP hpos 1 = 1 := by
  have hne : ω P ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  change (ω P)⁻¹ * ω (star P * 1 * P) = 1
  rw [mul_one, hP.1, inv_mul_cancel₀ hne]

/-- Repeatability of Lüders collapse (`ludersState ω P hP hpos P = 1`). -/
theorem ludersState_self {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg} (hP : IsProjection P)
    (hpos : 0 < (ω P).re) :
    ludersState ω P hP hpos P = 1 := by
  have hne : ω P ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  change (ω P)⁻¹ * ω (star P * P * P) = 1
  rw [hP.1, show P * P = P by simpa only [hP.2.star_eq] using hP.1, inv_mul_cancel₀ hne]

/-- Complementary outcome vanishes after Lüders collapse. -/
theorem ludersState_complement {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg} (hP : IsProjection P)
    (hpos : 0 < (ω P).re) :
    ludersState ω P hP hpos (1 - P) = 0 := by
  rw [map_sub, ludersState_one hP hpos, ludersState_self hP hpos, sub_self]

/-- Idempotence of Lüders collapse on the same projection `P`. -/
theorem ludersState_idem {ω : B.Alg →ₚ[ℂ] ℂ} {P : B.Alg} (hP : IsProjection P)
    (hpos : 0 < (ω P).re) (hpos' : 0 < (ludersState ω P hP hpos P).re) :
    ludersState (ludersState ω P hP hpos) P hP hpos' = ludersState ω P hP hpos := by
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  ext a
  change (ludersState ω P hP hpos P)⁻¹ * ludersState ω P hP hpos (star P * a * P) =
    (ω P)⁻¹ * ω (star P * a * P)
  rw [ludersState_self hP hpos, inv_one, one_mul]
  change (ω P)⁻¹ * ω (star P * (star P * a * P) * P) = (ω P)⁻¹ * ω (star P * a * P)
  rw [hP.2.star_eq]
  have heq : P * (P * a * P) * P = P * a * P := by
    calc P * (P * a * P) * P = (P * P) * a * (P * P) := by simp only [mul_assoc]
      _ = P * a * P := by rw [hPsq]
  rw [heq]

/-- Automorphism covariance of `ludersState`. -/
theorem ludersState_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) {P : B.Alg}
    (hP : IsProjection P) (hpos : 0 < (pullbackPosMap Φ.toStarAlgHom ω P).re) :
    ludersState (pullbackPosMap Φ.toStarAlgHom ω) P hP hpos =
      pullbackPosMap Φ.toStarAlgHom (ludersState ω (Φ P) (hP.map Φ.toStarAlgHom) hpos) := by
  ext a
  change (ω (Φ P))⁻¹ * ω (Φ (star P * a * P)) =
    (ω (Φ P))⁻¹ * ω (star (Φ P) * Φ a * Φ P)
  rw [map_mul Φ, map_mul Φ, map_star Φ]

end GeneralQuantumMechanics

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a faithful non-tracial state `ω`, a projection `P ∉ stateCentralizer ω` with
complement `Q = 1 - P`, an asymmetric centralizer projection `A`, and self-adjoint elements
`X, Y, Z` exhibiting Lüders collapse, measurement disturbance, unitary flip dynamics via
`Z ∈ stateCentralizer ω`, and Robertson–Heisenberg uncertainty saturation in the post-measurement
state `ludersState ω P hP hposP`. -/
theorem exists_asymmetric_powers_quantum_mechanics_witness :
    ∃ (A : B.Alg) (flipAut Φ Ψ conjZ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
      (hP : IsProjection (Φ A)) (hposP : 0 < (ω (Φ A)).re)
      (hQ : IsProjection (1 - Φ A)) (hposQ : 0 < (ω (1 - Φ A)).re)
      (hposPP : 0 < (ludersState ω (Φ A) hP hposP (Φ A)).re),
      let ψ_P := ludersState ω (Φ A) hP hposP
      let ψ_Q := ludersState ω (1 - Φ A) hQ hposQ
      ω 1 = 1 ∧ IsFaithful ω ∧
      IsProjection A ∧ flipAut A = 1 - A ∧ 0 < (ω A).re ∧
      (ω A).re < (ω (1 - A)).re ∧ (ω (1 - A)).re < 1 ∧
      Φ A + (1 - Φ A) = 1 ∧ (ω (Φ A)).re < 1 ∧
      Φ A ∉ stateCentralizer ω ∧
      ψ_P 1 = 1 ∧ ψ_P (Φ A) = 1 ∧ ψ_P (1 - Φ A) = 0 ∧
      ψ_Q 1 = 1 ∧ ψ_Q (1 - Φ A) = 1 ∧ ψ_Q (Φ A) = 0 ∧
      ludersState ψ_P (Φ A) hP hposPP = ψ_P ∧
      ψ_P ≠ ω ∧
      ψ_P A ≠ ω A ∧
      (ω A).re < (ψ_P A).re ∧
      IsSelfAdjoint (Φ A - Φ (flipAut A)) ∧
      ω (Φ A - Φ (flipAut A)) = 0 ∧
      ψ_P (Φ A - Φ (flipAut A)) = 1 ∧
      ψ_P (Φ A - Φ (flipAut A)) ≠ ω (Φ A - Φ (flipAut A)) ∧
      IsSelfAdjoint (A - flipAut A) ∧
      A - flipAut A ∈ stateCentralizer ω ∧
      conjZ (Φ A) = 1 - Φ A ∧
      ψ_P (conjZ (Φ A)) = 0 ∧
      innerDeriv (A - flipAut A) (Φ A) ≠ 0 ∧
      IsSelfAdjoint (Ψ (A - flipAut A)) ∧
      |(ψ_P (Ψ (A - flipAut A) * (A - flipAut A))).im| =
        Real.sqrt (stateVariance ψ_P (Ψ (A - flipAut A)) *
          stateVariance ψ_P (A - flipAut A)) ∧
      ψ_P (Ψ (A - flipAut A) * (A - flipAut A) -
        (A - flipAut A) * Ψ (A - flipAut A)) ≠ 0 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω₀, _, e, flipAut, _, hω01, hfaith0, _, _, _, _, _, _, _, _,
      hA, hC, hsumAC, hflipA, _, _, _, hcA, hcC, _, hω0AC, _, hω0e⟩
  have hAsq_e : (e * star e) * (e * star e) = e * star e := by simpa only [hA.2.star_eq] using hA.1
  have hCsq_e : (star e * e) * (star e * e) = star e * e := by simpa only [hC.2.star_eq] using hC.1
  have hCeq_e : star e * e = 1 - e * star e := eq_sub_of_add_eq' hsumAC
  have hCA_e : (star e * e) * (e * star e) = 0 := by rw [hCeq_e, sub_mul, one_mul, hAsq_e, sub_self]
  have he_pi : (e * star e) * e = e := by
    have h0 : ((1 - e * star e) * e) * star ((1 - e * star e) * e) = 0 := by
      rw [star_mul, star_sub, star_one, hA.2.star_eq]
      calc (1 - e * star e) * e * (star e * (1 - e * star e))
          = (1 - e * star e) * (e * star e) * (1 - e * star e) := by simp only [mul_assoc]
        _ = 0 := by rw [← hCeq_e, hCA_e, zero_mul]
    have hn : ‖star ((1 - e * star e) * e)‖ * ‖star ((1 - e * star e) * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, star_star, h0, norm_zero]
    rw [norm_star] at hn
    have h1 : (1 - e * star e) * e = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have he_C : e * (star e * e) = e := by
    have h0 : star (e * (1 - star e * e)) * (e * (1 - star e * e)) = 0 := by
      rw [star_mul, star_sub, star_one, hC.2.star_eq]
      calc (1 - star e * e) * star e * (e * (1 - star e * e))
          = (1 - star e * e) * (star e * e) * (1 - star e * e) := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hCsq_e, sub_self, zero_mul]
    have hn : ‖e * (1 - star e * e)‖ * ‖e * (1 - star e * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    have h1 : e * (1 - star e * e) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have he_sq : e * e = 0 := by
    calc e * e = (e * (star e * e)) * ((e * star e) * e) := by rw [he_C, he_pi]
      _ = e * ((star e * e) * (e * star e)) * e := by simp only [mul_assoc]
      _ = 0 := by rw [hCA_e, mul_zero, zero_mul]
  set A := e * star e
  set C := star e * e
  have hes : e * star e = A := rfl
  have hse : star e * e = C := rfl
  have hAC : A * C = 0 := by
    calc (e * star e) * (star e * e) = e * (star (e * e)) * e := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 0 := by rw [he_sq, star_zero, mul_zero, zero_mul]
  have hCA : C * A = 0 := by
    calc (star e * e) * (e * star e) = star e * (e * e) * star e := by simp only [mul_assoc]
      _ = 0 := by rw [he_sq, mul_zero, zero_mul]
  have hAe : A * e = e := he_pi
  have heC : e * C = e := by
    have heA : e * A = 0 := by rw [← mul_assoc, he_sq, zero_mul]
    calc e * C = e * (A + C) := by rw [mul_add, heA, zero_add]
      _ = e := by rw [hsumAC, mul_one]
  have hAsq : A * A = A := by simpa only [hA.2.star_eq] using hA.1
  have hCsq : C * C = C := by simpa only [hC.2.star_eq] using hC.1
  have hCeq : C = 1 - A := eq_sub_of_add_eq' hsumAC
  have hω0A : ω₀ A = (2 : ℂ)⁻¹ := by
    have hs : ω₀ A + ω₀ C = 1 := by rw [← map_add, hsumAC, hω01]
    rw [← hω0AC] at hs
    have h2 : (2 : ℂ) * ω₀ A = 1 := by rw [two_mul]; exact hs
    have h := congrArg ((2 : ℂ)⁻¹ * ·) h2
    rwa [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, mul_one] at h
  have hω0C : ω₀ C = (2 : ℂ)⁻¹ := hω0AC.symm.trans hω0A
  let ω : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ ((2 : ℂ)⁻¹) * ω₀ (A * x * A) + ((3 : ℂ) / 2) * ω₀ (C * x * C)
          map_add' := fun x y ↦ by simp only [mul_add, add_mul, map_add]; ring
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := fun x y hxy ↦ by
        have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have hAnn : (0 : ℂ) ≤ ω₀ (A * (y - x) * A) := by
          rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hsub
          rcases hsub with ⟨w, hw⟩
          have heq : A * (y - x) * A = star (w * A) * (w * A) := by
            rw [hw, star_mul, hA.2.star_eq]; simp only [mul_assoc]
          rw [heq]; exact posMap_nonneg ω₀ (star_mul_self_nonneg _)
        have hCnn : (0 : ℂ) ≤ ω₀ (C * (y - x) * C) := by
          rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hsub
          rcases hsub with ⟨w, hw⟩
          have heq : C * (y - x) * C = star (w * C) * (w * C) := by
            rw [hw, star_mul, hC.2.star_eq]; simp only [mul_assoc]
          rw [heq]; exact posMap_nonneg ω₀ (star_mul_self_nonneg _)
        have hc1 : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
          rw [show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.le_def]
          exact ⟨by norm_num, rfl⟩
        have hc2 : (0 : ℂ) ≤ (3 : ℂ) / 2 := by
          rw [show ((3 : ℂ) / 2) = (((3 : ℝ) / 2 : ℝ) : ℂ) by norm_num, Complex.le_def]
          exact ⟨by norm_num, rfl⟩
        have hd : (((2 : ℂ)⁻¹) * ω₀ (A * y * A) + ((3 : ℂ) / 2) * ω₀ (C * y * C)) -
            (((2 : ℂ)⁻¹) * ω₀ (A * x * A) + ((3 : ℂ) / 2) * ω₀ (C * x * C)) =
            ((2 : ℂ)⁻¹) * ω₀ (A * (y - x) * A) + ((3 : ℂ) / 2) * ω₀ (C * (y - x) * C) := by
          simp only [mul_sub, sub_mul, map_sub]; ring
        change ((2 : ℂ)⁻¹) * ω₀ (A * x * A) + ((3 : ℂ) / 2) * ω₀ (C * x * C) ≤
          ((2 : ℂ)⁻¹) * ω₀ (A * y * A) + ((3 : ℂ) / 2) * ω₀ (C * y * C)
        exact sub_nonneg.mp (by
          rw [hd]; exact add_nonneg (mul_nonneg hc1 hAnn) (mul_nonneg hc2 hCnn)) }
  have hω1 : ω 1 = 1 := by
    change ((2 : ℂ)⁻¹) * ω₀ (A * 1 * A) + ((3 : ℂ) / 2) * ω₀ (C * 1 * C) = 1
    rw [mul_one, mul_one, hAsq, hCsq, hω0A, hω0C]
    norm_num
  have hfaith : IsFaithful ω := fun x hx ↦ by
    change ((2 : ℂ)⁻¹) * ω₀ (A * (star x * x) * A) +
      ((3 : ℂ) / 2) * ω₀ (C * (star x * x) * C) = 0 at hx
    have hAx : A * (star x * x) * A = star (x * A) * (x * A) := by
      rw [star_mul, hA.2.star_eq]; simp only [mul_assoc]
    have hCx : C * (star x * x) * C = star (x * C) * (x * C) := by
      rw [star_mul, hC.2.star_eq]; simp only [mul_assoc]
    rw [hAx, hCx] at hx
    have h1nn := Complex.le_def.mp (posMap_nonneg ω₀ (star_mul_self_nonneg (x * A)))
    have h2nn := Complex.le_def.mp (posMap_nonneg ω₀ (star_mul_self_nonneg (x * C)))
    have hre := congrArg Complex.re hx
    simp only [Complex.add_re, Complex.mul_re, Complex.zero_re,
      show ((2 : ℂ)⁻¹).re = 1 / 2 by norm_num, show ((2 : ℂ)⁻¹).im = 0 by norm_num,
      show ((3 : ℂ) / 2).re = 3 / 2 by norm_num, show ((3 : ℂ) / 2).im = 0 by norm_num,
      zero_mul, sub_zero] at hre
    have h1ge : 0 ≤ (ω₀ (star (x * A) * (x * A))).re := by simpa using h1nn.1
    have h2ge : 0 ≤ (ω₀ (star (x * C) * (x * C))).re := by simpa using h2nn.1
    have h1re : (ω₀ (star (x * A) * (x * A))).re = 0 := by linarith
    have h2re : (ω₀ (star (x * C) * (x * C))).re = 0 := by linarith
    have h1z : ω₀ (star (x * A) * (x * A)) = 0 := Complex.ext h1re h1nn.2.symm
    have h2z : ω₀ (star (x * C) * (x * C)) = 0 := Complex.ext h2re h2nn.2.symm
    have hxA : x * A = 0 := hfaith0 (x * A) h1z
    have hxC : x * C = 0 := hfaith0 (x * C) h2z
    calc x = x * (A + C) := by rw [hsumAC, mul_one]
      _ = x * A + x * C := mul_add x A C
      _ = 0 := by rw [hxA, hxC, add_zero]
  have hωA : ω A = (4 : ℂ)⁻¹ := by
    change ((2 : ℂ)⁻¹) * ω₀ (A * A * A) + ((3 : ℂ) / 2) * ω₀ (C * A * C) = (4 : ℂ)⁻¹
    rw [hAsq, hAsq, hCA, zero_mul, map_zero, mul_zero, add_zero, hω0A]
    norm_num
  have hωC : ω C = (3 : ℂ) / 4 := by
    change ((2 : ℂ)⁻¹) * ω₀ (A * C * A) + ((3 : ℂ) / 2) * ω₀ (C * C * C) = (3 : ℂ) / 4
    rw [hAC, zero_mul, map_zero, mul_zero, zero_add, hCsq, hCsq, hω0C]
    norm_num
  have hωA_re : (ω A).re = 1 / 4 := by rw [hωA]; norm_num
  have hωQ_re : (ω (1 - A)).re = 3 / 4 := by rw [← hCeq, hωC]; norm_num
  have hCe : C * e = 0 := by
    calc C * e = C * (A * e) := by rw [hAe]
      _ = (C * A) * e := by rw [← mul_assoc]
      _ = 0 := by rw [hCA, zero_mul]
  have hAeA : A * e * A = 0 := by
    calc A * e * A = A * (e * C) * A := by rw [heC]
      _ = (A * e) * (C * A) := by simp only [mul_assoc]
      _ = 0 := by rw [hCA, mul_zero]
  have hAesA : A * star e * A = 0 := by
    have h := congrArg star hAeA
    simpa [star_mul, hA.2.star_eq, mul_assoc] using h
  have hCeC : C * e * C = 0 := by rw [hCe, zero_mul]
  have hCesC : C * star e * C = 0 := by
    have h := congrArg star hCeC
    simpa [star_mul, hC.2.star_eq, mul_assoc] using h
  have hωe : ω e = 0 := by
    change ((2 : ℂ)⁻¹) * ω₀ (A * e * A) + ((3 : ℂ) / 2) * ω₀ (C * e * C) = 0
    rw [hAeA, hCeC, map_zero, mul_zero, mul_zero, add_zero]
  have hωes : ω (star e) = 0 := by
    change ((2 : ℂ)⁻¹) * ω₀ (A * star e * A) + ((3 : ℂ) / 2) * ω₀ (C * star e * C) = 0
    rw [hAesA, hCesC, map_zero, mul_zero, mul_zero, add_zero]
  have he2 : e * e = 0 := by
    calc e * e = (e * C) * (A * e) := by rw [heC, hAe]
      _ = e * (C * A) * e := by simp only [mul_assoc]
      _ = 0 := by rw [hCA, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  let X : B.Alg := e + star e
  let Y : B.Alg := Complex.I • (star e - e)
  let Z : B.Alg := A - C
  let P : B.Alg := ((2 : ℂ)⁻¹) • (1 + X)
  let Q : B.Alg := 1 - P
  have hX_sa : IsSelfAdjoint X := isSelfAdjoint_symGenOf e
  have hY_sa : IsSelfAdjoint Y := by
    change star (Complex.I • (star e - e)) = Complex.I • (star e - e)
    rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      neg_sub]
  have hZ_sa : IsSelfAdjoint Z := hA.2.sub hC.2
  have hXsq : X * X = 1 := by
    change (e + star e) * (e + star e) = 1
    rw [add_mul, mul_add, mul_add, he2, hes2, hes, hse, zero_add, add_zero, hsumAC]
  have hYsq : Y * Y = 1 := by
    change (Complex.I • (star e - e)) * (Complex.I • (star e - e)) = 1
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub, hes2, he2,
      hse, hes, zero_sub, sub_zero]
    calc -(-C - A) = A + C := by abel
      _ = 1 := hsumAC
  have hZsq : Z * Z = 1 := by
    dsimp only [Z]
    rw [sub_mul, mul_sub, mul_sub, hAsq, hCsq, hAC, hCA,
      sub_zero, zero_sub, sub_neg_eq_add, hsumAC]
  have hP_sa : IsSelfAdjoint P := by
    change star (((2 : ℂ)⁻¹) • (1 + X)) = ((2 : ℂ)⁻¹) • (1 + X)
    rw [star_smul, star_add, star_one, hX_sa.star_eq]
    simp
  have hP_idem : P * P = P := by
    have hsq1 : (1 + X) * (1 + X) = (2 : ℂ) • (1 + X) := by
      calc (1 + X) * (1 + X) = 1 + X + (X + X * X) := by noncomm_ring
        _ = (1 + X) + (1 + X) := by rw [hXsq]; abel
        _ = (2 : ℂ) • (1 + X) := (two_smul ℂ _).symm
    change ((2 : ℂ)⁻¹ • (1 + X)) * ((2 : ℂ)⁻¹ • (1 + X)) = (2 : ℂ)⁻¹ • (1 + X)
    rw [smul_mul_smul_comm, hsq1, smul_smul]; norm_num
  have hP : IsProjection P := ⟨by rw [hP_sa.star_eq]; exact hP_idem, hP_sa⟩
  have hQ : IsProjection Q := hP.complement
  have hPQ_sum : P + Q = 1 := add_sub_cancel P 1
  have hPQ_mul : P * Q = 0 := by rw [show Q = 1 - P from rfl, mul_sub, mul_one, hP_idem, sub_self]
  have hωX : ω X = 0 := by change ω (e + star e) = 0; rw [map_add, hωe, hωes, add_zero]
  have hωP : ω P = (2 : ℂ)⁻¹ := by
    change ω (((2 : ℂ)⁻¹) • (1 + X)) = (2 : ℂ)⁻¹
    rw [map_smul, map_add, hω1, hωX, add_zero, smul_eq_mul, mul_one]
  have hωQ : ω Q = (2 : ℂ)⁻¹ := by
    change ω (1 - P) = (2 : ℂ)⁻¹
    rw [map_sub, hω1, hωP]; norm_num
  have hposP : 0 < (ω P).re := by rw [hωP]; norm_num
  have hposQ : 0 < (ω Q).re := by rw [hωQ]; norm_num
  have hP_not_cent : P ∉ stateCentralizer ω := fun hcent ↦ by
    have h := hcent (star e)
    have hlhs : ω (P * star e) = (8 : ℂ)⁻¹ := by
      dsimp only [P, X]
      rw [smul_mul_assoc, add_mul, one_mul, add_mul, hes, hes2, add_zero, map_smul, map_add,
        hωes, hωA, zero_add, smul_eq_mul]
      norm_num
    have hrhs : ω (star e * P) = (3 : ℂ) / 8 := by
      dsimp only [P, X]
      rw [mul_smul_comm, mul_add, mul_one, mul_add, hse, hes2, add_zero, map_smul, map_add,
        hωes, hωC, zero_add, smul_eq_mul]
      norm_num
    rw [hlhs, hrhs] at h
    norm_num at h
  have hZ_cent : Z ∈ stateCentralizer ω := fun y ↦ by
    have hA_cent : A ∈ stateCentralizer ω := fun z ↦ by
      change ((2 : ℂ)⁻¹) * ω₀ (A * (A * z) * A) + ((3 : ℂ) / 2) * ω₀ (C * (A * z) * C) =
        ((2 : ℂ)⁻¹) * ω₀ (A * (z * A) * A) + ((3 : ℂ) / 2) * ω₀ (C * (z * A) * C)
      have h1 : A * (A * z) * A = A * z * A := by
        rw [← mul_assoc A A z, hAsq]
      have h2 : A * (z * A) * A = A * z * A := by
        calc A * (z * A) * A = A * z * (A * A) := by simp only [mul_assoc]
          _ = A * z * A := by rw [hAsq]
      have h3 : C * (A * z) * C = 0 := by rw [← mul_assoc C A z, hCA, zero_mul, zero_mul]
      have h4 : C * (z * A) * C = 0 := by
        calc C * (z * A) * C = C * z * (A * C) := by simp only [mul_assoc]
          _ = 0 := by rw [hAC, mul_zero]
      rw [h1, h2, h3, h4]
    have hC_cent : C ∈ stateCentralizer ω := by rw [hCeq]; exact sub_mem (one_mem _) hA_cent
    exact sub_mem hA_cent hC_cent y
  have hAes : A * star e = 0 := by
    have h := congrArg star hCe
    simpa [star_mul, hA.2.star_eq, hC.2.star_eq] using by
      calc A * star e = A * star (e * C) := by rw [heC]
        _ = (A * C) * star e := by rw [star_mul, hC.2.star_eq, ← mul_assoc]
        _ = 0 := by rw [hAC, zero_mul]
  have hCes : C * star e = star e := by
    have h := congrArg star heC
    rwa [star_mul, hC.2.star_eq] at h
  have hZX : Z * X = -X * Z := by
    have h1 : Z * X = e - star e := by
      dsimp only [Z, X]
      rw [sub_mul, mul_add, mul_add, hAe, hAes, hCe, hCes, add_zero, zero_add]
    have h2 : X * Z = star e - e := by
      have h := congrArg star h1
      rw [star_mul, hX_sa.star_eq, hZ_sa.star_eq, star_sub, star_star] at h
      exact h
    rw [h1, neg_mul, h2]; abel
  have hZPZ : Z * P * star Z = Q := by
    rw [hZ_sa.star_eq]
    dsimp only [P, Q]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, mul_one, add_mul, hZsq,
      hZX, neg_mul, neg_mul, mul_assoc, hZsq, mul_one]
    have hQ1 : (1 : B.Alg) - ((2 : ℂ)⁻¹) • (1 + X) = ((2 : ℂ)⁻¹) • (1 + -X) := by
      have h1' : (1 : B.Alg) = ((2 : ℂ)⁻¹) • (1 : B.Alg) + ((2 : ℂ)⁻¹) • (1 : B.Alg) := by
        rw [← add_smul]; norm_num
      calc (1 : B.Alg) - ((2 : ℂ)⁻¹) • (1 + X)
          = (((2 : ℂ)⁻¹) • (1 : B.Alg) + ((2 : ℂ)⁻¹) • (1 : B.Alg)) -
              (((2 : ℂ)⁻¹) • (1 : B.Alg) + ((2 : ℂ)⁻¹) • X) := by
            rw [← h1', smul_add]
        _ = ((2 : ℂ)⁻¹) • (1 : B.Alg) + ((2 : ℂ)⁻¹) • (-X) := by rw [smul_neg]; abel
        _ = ((2 : ℂ)⁻¹) • (1 + -X) := (smul_add _ _ _).symm
    rw [hQ1]
  have hXP : P * X * P = P := by
    have hPX : P * X = P := by
      dsimp only [P]
      rw [smul_mul_assoc, add_mul, one_mul, hXsq, add_comm]
    rw [hPX, hP_idem]
  have hψP_X : ludersState ω P hP hposP X = 1 := by
    change (ω P)⁻¹ * ω (star P * X * P) = 1
    rw [hP.2.star_eq, hXP, inv_mul_cancel₀ (by rw [hωP]; norm_num)]
  have hPAP : P * A * P = ((2 : ℂ)⁻¹) • P := by
    have heA : e * A = 0 := by
      calc e * A = (e * C) * A := by rw [heC]
        _ = e * (C * A) := by rw [mul_assoc]
        _ = 0 := by rw [hCA, mul_zero]
    have hesA : star e * A = star e := by
      have h' := congrArg star hAe; rwa [star_mul, hA.2.star_eq] at h'
    have hXA : X * A = star e := by dsimp only [X]; rw [add_mul, heA, hesA, zero_add]
    have hAX : A * X = e := by
      have h' := congrArg star hXA
      rwa [star_mul, hA.2.star_eq, hX_sa.star_eq, star_star] at h'
    have hXAX : X * A * X = C := by
      rw [hXA]; dsimp only [X]; rw [mul_add, hse, hes2, add_zero]
    calc P * A * P = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 + X) * A * (1 + X)) := by
          dsimp only [P]; rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
      _ = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • (A + e + (star e + C)) := by
          have hmid : (1 + X) * A * (1 + X) = A + e + (star e + C) := by
            calc (1 + X) * A * (1 + X) = A + A * X + (X * A + X * A * X) := by noncomm_ring
              _ = A + e + (star e + C) := by rw [hAX, hXAX, hXA]
          rw [hmid]
      _ = ((2 : ℂ)⁻¹) • P := by
          dsimp only [P]
          rw [show A + e + (star e + C) = (1 : B.Alg) + X by
            dsimp only [X]; rw [← hsumAC]; abel, ← smul_smul]
  have hψP_A : ludersState ω P hP hposP A = (2 : ℂ)⁻¹ := by
    change (ω P)⁻¹ * ω (star P * _ * P) = _; rw [ hP.2.star_eq, hPAP]
    have hsm : ω (((2 : ℂ)⁻¹) • P) = (2 : ℂ)⁻¹ * ω P := map_smul ω ((2 : ℂ)⁻¹) P
    rw [hsm, hωP]; norm_num
  have hψP_ne : ludersState ω P hP hposP ≠ ω := fun heq ↦ by
    have h := congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ f X) heq
    rw [hψP_X, hωX] at h
    exact one_ne_zero h
  have hψP_A_ne : ludersState ω P hP hposP A ≠ ω A := by
    rw [hψP_A, hωA]; norm_num
  have hψP_A_gt : (ω A).re < (ludersState ω P hP hposP A).re := by
    rw [hωA_re, hψP_A]; norm_num
  have hpinch_ne : star P * A * P + star Q * A * Q ≠ A := fun heq ↦ by
    rw [hP.2.star_eq, hQ.2.star_eq] at heq
    have hZA : Z * A = A := by dsimp only [Z]; rw [sub_mul, hAsq, hCA, sub_zero]
    have hAZ : A * Z = A := by dsimp only [Z]; rw [mul_sub, hAsq, hAC, sub_zero]
    have hZPZ' : Z * P * Z = Q := by rwa [hZ_sa.star_eq] at hZPZ
    have hQAQ : Q * A * Q = ((2 : ℂ)⁻¹) • Q := by
      calc Q * A * Q = (Z * P * Z) * A * (Z * P * Z) := by rw [hZPZ']
        _ = Z * P * (Z * A) * (Z * P * Z) := by simp only [mul_assoc]
        _ = Z * P * (A * Z) * P * Z := by rw [hZA]; simp only [mul_assoc]
        _ = Z * (P * A * P) * Z := by rw [hAZ]; simp only [mul_assoc]
        _ = ((2 : ℂ)⁻¹) • (Z * P * Z) := by rw [hPAP, mul_smul_comm, smul_mul_assoc]
        _ = ((2 : ℂ)⁻¹) • Q := by rw [hZPZ']
    have hpinch_val : P * A * P + Q * A * Q = ((2 : ℂ)⁻¹) • (1 : B.Alg) := by
      rw [hPAP, hQAQ, ← smul_add, hPQ_sum]
    rw [hpinch_val] at heq
    have hω_eq := congrArg ω heq
    rw [map_smul, hω1, hωA, smul_eq_mul, mul_one] at hω_eq
    norm_num at hω_eq
  have hinner_ne : innerDeriv Z P ≠ 0 := fun h0 ↦ by
    change Complex.I • (Z * P - P * Z) = 0 at h0
    have hcomm : Z * P = P * Z :=
      sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero)
    have hPQ_eq : P = Q := by
      rw [← hZPZ, hZ_sa.star_eq, hcomm, mul_assoc, hZsq, mul_one]
    have hP0 : P = 0 := by
      have h := hPQ_mul; rw [← hPQ_eq, hP_idem] at h; exact h
    rw [hP0, map_zero] at hωP
    norm_num at hωP
  have hYZ : Y * Z = Complex.I • X := by
    have heA : e * A = 0 := by
      calc e * A = (e * C) * A := by rw [heC]
        _ = e * (C * A) := by rw [mul_assoc]
        _ = 0 := by rw [hCA, mul_zero]
    have hesA : star e * A = star e := by
      have h' := congrArg star hAe; rwa [star_mul, hA.2.star_eq] at h'
    have hesC : star e * C = 0 := by
      have h' := congrArg star hCe; simpa [star_mul, hC.2.star_eq] using h'
    dsimp only [Y, Z, X]
    rw [smul_mul_assoc, sub_mul, mul_sub, mul_sub, hesA, hesC, heA, heC, sub_zero, zero_sub,
      sub_neg_eq_add, add_comm]
  have hZY : Z * Y = (-Complex.I) • X := by
    have h := congrArg star hYZ
    rw [star_mul, hY_sa.star_eq, hZ_sa.star_eq, star_smul, hX_sa.star_eq, Complex.star_def,
      Complex.conj_I] at h
    exact h
  have hYZ_anti : Y * Z + Z * Y = 0 := by rw [hYZ, hZY, neg_smul, add_neg_cancel]
  have hPZP : P * Z * P = 0 := by
    have h1 : P * Z = Z * Q := by
      have h := congrArg (fun x ↦ Z * x) hZPZ
      rw [hZ_sa.star_eq] at h
      calc P * Z = (Z * Z) * P * Z := by rw [hZsq, one_mul]
        _ = Z * (Z * P * Z) := by simp only [mul_assoc]
        _ = Z * Q := h
    calc P * Z * P = Z * (Q * P) := by rw [h1, mul_assoc]
      _ = 0 := by
        have hQP0 : Q * P = 0 := by
          rw [show Q = 1 - P from rfl, sub_mul, one_mul, hP_idem, sub_self]
        rw [hQP0, mul_zero]
  have hPYP : P * Y * P = 0 := by
    have hXY : X * Y = Complex.I • Z := by
      dsimp only [X, Y, Z]
      rw [mul_smul_comm, add_mul, mul_sub, mul_sub, hes, he2, hes2, hse, sub_zero, zero_sub]
      congr 1; abel
    have hYX : Y * X = (-Complex.I) • Z := by
      have h := congrArg star hXY
      rw [star_mul, hX_sa.star_eq, hY_sa.star_eq, star_smul, hZ_sa.star_eq, Complex.star_def,
        Complex.conj_I] at h
      exact h
    have hYP : Y * P = Q * Y := by
      dsimp only [P, Q]
      have hQ_eq : (1 : B.Alg) - ((2 : ℂ)⁻¹) • (1 + X) = ((2 : ℂ)⁻¹) • (1 - X) := by
        rw [smul_add, smul_sub]
        have h1' : (1 : B.Alg) = ((2 : ℂ)⁻¹) • (1 : B.Alg) + ((2 : ℂ)⁻¹) • (1 : B.Alg) := by
          rw [← add_smul]; norm_num
        calc (1 : B.Alg) - (((2 : ℂ)⁻¹) • 1 + ((2 : ℂ)⁻¹) • X)
            = (((2 : ℂ)⁻¹) • 1 + ((2 : ℂ)⁻¹) • 1) - (((2 : ℂ)⁻¹) • 1 + ((2 : ℂ)⁻¹) • X) := by
              rw [← h1']
          _ = ((2 : ℂ)⁻¹) • 1 - ((2 : ℂ)⁻¹) • X := by abel
      rw [hQ_eq, mul_smul_comm, mul_add, mul_one, hYX, smul_mul_assoc, sub_mul, one_mul, hXY,
        neg_smul, sub_eq_add_neg]
    calc P * Y * P = P * (Q * Y) := by rw [mul_assoc, hYP]
      _ = (P * Q) * Y := by rw [← mul_assoc]
      _ = 0 := by rw [hPQ_mul, zero_mul]
  have hψP_Y : ludersState ω P hP hposP Y = 0 := by
    change (ω P)⁻¹ * ω (star P * _ * P) = _; rw [ hP.2.star_eq, hPYP, map_zero, mul_zero]
  have hψP_Z : ludersState ω P hP hposP Z = 0 := by
    change (ω P)⁻¹ * ω (star P * _ * P) = _; rw [ hP.2.star_eq, hPZP, map_zero, mul_zero]
  have hsat : |(ludersState ω P hP hposP (Y * Z)).im| =
      Real.sqrt (stateVariance (ludersState ω P hP hposP) Y *
        stateVariance (ludersState ω P hP hposP) Z) := by
    have hvarY : stateVariance (ludersState ω P hP hposP) Y = 1 :=
      stateVariance_eq_one_of_centered_involution (ludersState_one hP hposP) hY_sa hψP_Y
        (by rw [hY_sa.star_eq]; exact hYsq)
    have hvarZ : stateVariance (ludersState ω P hP hposP) Z = 1 :=
      stateVariance_eq_one_of_centered_involution (ludersState_one hP hposP) hZ_sa hψP_Z
        (by rw [hZ_sa.star_eq]; exact hZsq)
    rw [hYZ, map_smul, hψP_X, smul_eq_mul, mul_one, hvarY, hvarZ, mul_one, Real.sqrt_one]
    simp
  have hcomm_ne : ludersState ω P hP hposP (Y * Z - Z * Y) ≠ 0 := by
    rw [hYZ, hZY, map_sub, map_smul, map_smul, hψP_X, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      sub_neg_eq_add]
    have h2I : Complex.I + Complex.I = (2 : ℂ) * Complex.I := by ring
    rw [h2I]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hposPP : 0 < (ludersState ω P hP hposP P).re := by rw [ludersState_self]; norm_num
  have hψP_Q : ludersState ω P hP hposP Q = 0 := ludersState_complement hP hposP
  have hψQ_P : ludersState ω Q hQ hposQ P = 0 := by
    have h1 : P = 1 - Q := by dsimp only [Q]; abel
    rw [h1]; exact ludersState_complement hQ hposQ
  have hU_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + Z)) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + Z)) =
      1 := by
    have hXZ_anti : X * Z + Z * X = 0 := by
      have h1 : A * star e = 0 := by
        have h := congrArg star (by rw [← mul_assoc, he_sq, zero_mul] : e * A = 0)
        simpa [star_mul, hA.2.star_eq] using h
      have h2 : C * star e = star e := by
        have h := congrArg star heC; rwa [star_mul, hC.2.star_eq] at h
      have h3 : star e * A = star e := by
        have h := congrArg star hAe; rwa [star_mul, hA.2.star_eq] at h
      have h4 : star e * C = 0 := by
        have h := congrArg star hCe; rwa [star_mul, hC.2.star_eq, star_zero] at h
      change (e + star e) * (A - C) + (A - C) * (e + star e) = 0
      rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add,
        hAe, hCe, heC, h1, h2, h3, h4,
        show e * A = 0 from by rw [← mul_assoc, he_sq, zero_mul]]
      abel
    have hsum_sq : (X + Z) * (X + Z) = (2 : ℂ) • (1 : B.Alg) := by
      rw [add_mul, mul_add X, mul_add Z, hXsq, hZsq, two_smul]
      calc 1 + X * Z + (Z * X + 1) = (1 + 1) + (X * Z + Z * X) := by abel
        _ = 1 + 1 := by rw [hXZ_anti, add_zero]
    rw [smul_mul_smul_comm, hsum_sq, smul_smul]
    have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ) = 1 := by
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h2; norm_num at h2
      field_simp [hne]; rw [sq]; exact h2.symm
    rw [hsqrt2, one_smul]
  have hU_sa : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + Z)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + Z) := by
    rw [star_smul, star_add, hX_sa.star_eq, hZ_sa.star_eq,
      show star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ by
        simp]
  let Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
    innerStarAlgEquiv (by rw [hU_sa]; exact hU_sq) (by rw [hU_sa]; exact hU_sq)
  have hΦA : Φ A = P := by
    have hA_eq : A = ((2 : ℂ)⁻¹) • (1 + Z) := by
      have h1 : (1 : B.Alg) + Z = (2 : ℂ) • A := by
        rw [← hsumAC, two_smul]; dsimp only [Z]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    have hΦZ : Φ Z = X := by
      change (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + Z)) * Z *
        star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + Z)) = X
      rw [hU_sa, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
      have hXZ_anti : X * Z + Z * X = 0 := by
        have h1 : A * star e = 0 := by
          have h := congrArg star (by rw [← mul_assoc, he_sq, zero_mul] : e * A = 0)
          simpa [star_mul, hA.2.star_eq] using h
        have h2 : C * star e = star e := by
          have h := congrArg star heC; rwa [star_mul, hC.2.star_eq] at h
        have h3 : star e * A = star e := by
          have h := congrArg star hAe; rwa [star_mul, hA.2.star_eq] at h
        have h4 : star e * C = 0 := by
          have h := congrArg star hCe; rwa [star_mul, hC.2.star_eq, star_zero] at h
        change (e + star e) * (A - C) + (A - C) * (e + star e) = 0
        rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add,
          hAe, hCe, heC, h1, h2, h3, h4,
          show e * A = 0 from by rw [← mul_assoc, he_sq, zero_mul]]
        abel
      have hmid : (X + Z) * Z * (X + Z) = (2 : ℂ) • X := by
        have hXZX : X * Z * X = -Z := by
          rw [eq_neg_of_add_eq_zero_left hXZ_anti, neg_mul, mul_assoc, hXsq, mul_one]
        calc (X + Z) * Z * (X + Z) = (X * Z + 1) * (X + Z) := by rw [add_mul, hZsq]
          _ = (X * Z * X + X * Z * Z) + (1 * X + 1 * Z) := by
                rw [add_mul, mul_add (X * Z), mul_add 1]
          _ = (-Z + X) + (X + Z) := by rw [hXZX, mul_assoc, hZsq, mul_one, one_mul, one_mul]
          _ = (2 : ℂ) • X := by rw [two_smul]; abel
      rw [hmid, smul_smul]
      have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ) = 1 := by
        have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at h2; norm_num at h2
        field_simp [hne]; rw [sq]; exact h2.symm
      rw [hsqrt2, one_smul]
    rw [hA_eq, map_smul, map_add, map_one, hΦZ]
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ) = 1 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h2; norm_num at h2
    field_simp [hne]; rw [sq]; exact h2.symm
  let W : B.Alg := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Z + Y)
  have hW_sa : star W = W := by
    dsimp only [W]
    rw [star_smul, star_add, hZ_sa.star_eq, hY_sa.star_eq,
      show star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ by simp]
  have hW_sq : W * W = 1 := by
    dsimp only [W]
    have hsum_sq : (Z + Y) * (Z + Y) = (2 : ℂ) • (1 : B.Alg) := by
      rw [add_mul, mul_add Z, mul_add Y, hZsq, hYsq, two_smul]
      calc 1 + Z * Y + (Y * Z + 1) = (1 + 1) + (Y * Z + Z * Y) := by abel
        _ = 1 + 1 := by rw [hYZ_anti, add_zero]
    rw [smul_mul_smul_comm, hsum_sq, smul_smul, hsqrt2, one_smul]
  let Ψ : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
    innerStarAlgEquiv (by rw [hW_sa]; exact hW_sq) (by rw [hW_sa]; exact hW_sq)
  have hΨZ : Ψ Z = Y := by
    change W * Z * star W = Y
    rw [hW_sa]; dsimp only [W]
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
    have hYZY : Y * Z * Y = -Z := by
      rw [eq_neg_of_add_eq_zero_left hYZ_anti, neg_mul, mul_assoc, hYsq, mul_one]
    have hmid : (Z + Y) * Z * (Z + Y) = (2 : ℂ) • Y := by
      calc (Z + Y) * Z * (Z + Y) = (1 + Y * Z) * (Z + Y) := by rw [add_mul, hZsq]
        _ = (1 * Z + 1 * Y) + (Y * Z * Z + Y * Z * Y) := by
              rw [add_mul, mul_add 1, mul_add (Y * Z)]
        _ = (Z + Y) + (Y + -Z) := by rw [one_mul, one_mul, mul_assoc, hZsq, mul_one, hYZY]
        _ = (2 : ℂ) • Y := by rw [two_smul]; abel
    rw [hmid, smul_smul, hsqrt2, one_smul]
  let conjZ : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
    innerStarAlgEquiv (by rw [hZ_sa.star_eq]; exact hZsq) (by rw [hZ_sa.star_eq]; exact hZsq)
  have hconjZP : conjZ P = Q := hZPZ
  have hflipA_eq : flipAut A = 1 - A := by rw [hflipA]; exact hCeq
  have hZ_eq : A - flipAut A = Z := by dsimp only [Z]; rw [hflipA]
  have hX_eq : P - (1 - P) = X := by
    dsimp only [P]
    rw [smul_add]
    have h1 : (2 : ℂ)⁻¹ • (1 : B.Alg) + (2 : ℂ)⁻¹ • (1 : B.Alg) = 1 := by
      rw [← add_smul]; norm_num
    have h2 : (2 : ℂ)⁻¹ • X + (2 : ℂ)⁻¹ • X = X := by
      rw [← add_smul]; norm_num
    calc (2 : ℂ)⁻¹ • (1 : B.Alg) + (2 : ℂ)⁻¹ • X -
        (1 - ((2 : ℂ)⁻¹ • (1 : B.Alg) + (2 : ℂ)⁻¹ • X))
        = ((2 : ℂ)⁻¹ • (1 : B.Alg) + (2 : ℂ)⁻¹ • (1 : B.Alg)) - 1 +
            ((2 : ℂ)⁻¹ • X + (2 : ℂ)⁻¹ • X) := by abel
      _ = X := by rw [h1, h2, sub_self, zero_add]
  have hP' : IsProjection (Φ A) := by rw [hΦA]; exact hP
  have hposP' : 0 < (ω (Φ A)).re := by rw [hΦA]; exact hposP
  have hQ' : IsProjection (1 - Φ A) := by rw [hΦA]; exact hQ
  have hposQ' : 0 < (ω (1 - Φ A)).re := by rw [hΦA]; exact hposQ
  have hposPP' : 0 < (ludersState ω (Φ A) hP' hposP' (Φ A)).re := by
    rw [ludersState_self]; norm_num
  have hψP_eq : ludersState ω (Φ A) hP' hposP' = ludersState ω P hP hposP := by
    ext x; simp [ludersState, hΦA]
  have hψQ_eq : ludersState ω (1 - Φ A) hQ' hposQ' = ludersState ω Q hQ hposQ := by
    ext x; simp [ludersState, hΦA, Q]
  have hΦflip : Φ (flipAut A) = 1 - P := by rw [hflipA_eq, map_sub, map_one, hΦA]
  refine ⟨A, flipAut, Φ, Ψ, conjZ, ω, hP', hposP', hQ', hposQ', hposPP', ?_⟩
  refine ⟨hω1, hfaith, hA, hflipA_eq, by rw [hωA_re]; norm_num, by rw [hωA_re, hωQ_re]; norm_num,
    by rw [hωQ_re]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΦA]; exact hPQ_sum
  · rw [hΦA, hωP]; norm_num
  · rw [hΦA]; exact hP_not_cent
  · rw [hψP_eq]; exact ludersState_one hP hposP
  · rw [hψP_eq, hΦA]; exact ludersState_self hP hposP
  · rw [hψP_eq, hΦA]; exact hψP_Q
  · rw [hψQ_eq]; exact ludersState_one hQ hposQ
  · rw [hψQ_eq, hΦA]; exact ludersState_self hQ hposQ
  · rw [hψQ_eq, hΦA]; exact hψQ_P
  · exact ludersState_idem hP' hposP' hposPP'
  · rw [hψP_eq]; exact hψP_ne
  · rw [hψP_eq]; exact hψP_A_ne
  · rw [hψP_eq]; exact hψP_A_gt
  · rw [hΦA, hΦflip, hX_eq]; exact hX_sa
  · rw [hΦA, hΦflip, hX_eq]; exact hωX
  · rw [hψP_eq, hΦA, hΦflip, hX_eq]; exact hψP_X
  · rw [hψP_eq, hΦA, hΦflip, hX_eq, hψP_X, hωX]; exact one_ne_zero
  · rw [hZ_eq]; exact hZ_sa
  · rw [hZ_eq]; exact hZ_cent
  · rw [hΦA]; exact hconjZP
  · rw [hψP_eq, hΦA, hconjZP]; exact hψP_Q
  · rw [hZ_eq, hΦA]; exact hinner_ne
  · rw [hZ_eq, hΨZ]; exact hY_sa
  · rw [hψP_eq, hZ_eq, hΨZ]; exact hsat
  · rw [hψP_eq, hZ_eq, hΨZ]; exact hcomm_ne

end BoundedSystem
