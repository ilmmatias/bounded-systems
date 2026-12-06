module

public import BoundedSystem.RGFlow
public import BoundedSystem.SpectralEngine
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
This module defines GNS spectral operators, spectral thermodynamics, resolvent-dressed states, the
diagonal Christensen–Ivan spectral triple, and the full-GNS `θ`-summable `(N, G)` spectral triple
for any `BoundedSystem`:

- GNS commutator `gnsComm`, spectral dimension `spectralDim`, and modular KMS inverse temperature
  `modularBeta` obeying `spectralDim * modularBeta = log ‖s₁ + s₂‖²`, `*-automorphism` invariance,
  `selfConsistentRG` conservation, monotone shifts under branch-weight changes, and three-step
  `scaleShift` dimensional flow (`exists_scaleShift_spectral_dim_flow_witness`).
- GNS vector states (`gnsVectorState`) and normalized resolvent-dressed states (`resolventState`)
  obeying unitary and `gnsIntertwiner` automorphism covariance.
- Diagonal Christensen–Ivan Haar-wavelet spectral triple witnesses on the commutative Cantor
  subspace `H_diag ⊂ ω.GNS` (`exists_christensen_ivan_spectral_triple_witness`,
  `exists_christensen_ivan_spectral_dimension_witness`).
- Full-GNS `θ`-summable `(N, G)` spectral triple on
  `V_n = span {π_ω(s_u s_v*) Ω : |u|, |v| ≤ n} = ⊕_{|k| ≤ n} (V_n ∩ H_k)` subsuming the UHF core
  as its `k = 0` sector (`Q₀₀, Q₁₀, Q₂₀`) alongside charged sectors `k = ±1` (`Q₁₁, Q₁m₁`), with
  injective non-surjective compact resolvent `R_D = (1 + N² + G²)^{-1/2}`, bounded directional
  commutators with `s₁, s₂, s₁*, s₂*`, and trace-class heat kernels `e^(-‖s‖(N² + G²))`
  (`exists_full_gns_theta_summable_spectral_triple_witness`).
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

section GNSOperators

/-- Commutator `[T, π_ω(a)]` of a bounded operator `T : ω.GNS →L[ℂ] ω.GNS` with the GNS
representation of `a : B.Alg`. -/
noncomputable def gnsComm (ω : B.Alg →ₚ[ℂ] ℂ) (T : ω.GNS →L[ℂ] ω.GNS) (a : B.Alg) :
    ω.GNS →L[ℂ] ω.GNS :=
  T.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp T

theorem gnsStarAlgHom_mul_apply {ω : B.Alg →ₚ[ℂ] ℂ} (a b : B.Alg) (v : ω.GNS) :
    ω.gnsStarAlgHom a (ω.gnsStarAlgHom b v) = ω.gnsStarAlgHom (a * b) v := by
  rw [map_mul]; rfl

theorem gns_inner_selfAdjoint_eq {ω : B.Alg →ₚ[ℂ] ℂ} {a b : B.Alg} (ha : IsSelfAdjoint a) :
    ⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ =
      ω (a * b) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, ha.star_eq, B.gnsStarAlgHom_mul_apply]
  exact gns_expectation ω (a * b)

/-- Christensen–Ivan spectral dimension `log ‖s₁ + s₂‖² / log (w₂ / w₁)` of a Cuntz pair `(s₁, s₂)`
in state `ω`, where `wᵢ = (ω (sᵢ * star sᵢ)).re`. On the diagonal Haar-wavelet filtration
(`rank Q_{n+1} = 2^n`, slice norm `(w₁ / w₂)^n`), this is the abscissa of convergence for
`p`-summability of `R_D`. -/
noncomputable def spectralDim (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) : ℝ :=
  Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) /
    Real.log ((ω (s₂ * star s₂)).re / (ω (s₁ * star s₁)).re)

/-- `spectralDim` is invariant under every `*-algebra` automorphism `Φ`. -/
theorem spectralDim_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) :
    B.spectralDim s₁ s₂ (pullbackPosMap Φ.toStarAlgHom ω) = B.spectralDim (Φ s₁) (Φ s₂) ω := by
  simp only [spectralDim, pullbackPosMap_apply, StarAlgEquiv.toStarAlgHom_apply, map_mul,
    map_star, ← map_add, StarAlgEquiv.norm_map]

/-- Any asymmetric Cuntz pair (`0 < w₁ < w₂`) has positive spectral dimension. -/
theorem spectralDim_pos {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hw1 : 0 < (ω (s₁ * star s₁)).re)
    (hw12 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re) :
    0 < B.spectralDim s₁ s₂ ω := by
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : IsProjection (s₁ * star s₁) :=
      ⟨by rw [mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul],
       by change star (s₁ * star s₁) = _; rw [star_mul, star_star]⟩
    have hmul : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
      have h : (s₁ * star s₁) * (s₁ * star s₁ + s₂ * star s₂) = s₁ * star s₁ := by
        rw [hsum, mul_one]
      rw [mul_add, hP1.1] at h
      exact add_left_cancel (by rw [add_zero]; exact h)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * ((s₁ * star s₁) * (s₂ * star s₂)) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hmul, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12
    simpa [star_mul, star_star] using h
  have hnorm2 : ‖s₁ + s₂‖ * ‖s₁ + s₂‖ = 2 := by
    have hstar : star (s₁ + s₂) * (s₁ + s₂) = (2 : ℂ) • (1 : B.Alg) := by
      rw [star_add, add_mul, mul_add, mul_add, h1, h12, h21, h2, add_zero, zero_add, two_smul]
    rw [← CStarRing.norm_star_mul_self, hstar, norm_smul, norm_one, mul_one]
    norm_num
  have hnum : 0 < Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) := by
    rw [hnorm2]; exact Real.log_pos one_lt_two
  have hden : 0 < Real.log ((ω (s₂ * star s₂)).re / (ω (s₁ * star s₁)).re) :=
    Real.log_pos ((one_lt_div hw1).mpr hw12)
  exact div_pos hnum hden

end GNSOperators

section SpectralThermodynamics

/-- Modular KMS inverse temperature `log (w₂ / w₁)` of a Cuntz pair `(s₁, s₂)` in state `ω`, where
`wᵢ = (ω (sᵢ * star sᵢ)).re`. -/
noncomputable def modularBeta (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) : ℝ :=
  Real.log ((ω (s₂ * star s₂)).re / (ω (s₁ * star s₁)).re)

/-- `modularBeta` is invariant under every `*-algebra` automorphism `Φ`. -/
theorem modularBeta_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) :
    B.modularBeta s₁ s₂ (pullbackPosMap Φ.toStarAlgHom ω) = B.modularBeta (Φ s₁) (Φ s₂) ω := by
  simp only [modularBeta, pullbackPosMap_apply, StarAlgEquiv.toStarAlgHom_apply, map_mul, map_star]

/-- Any asymmetric branch weighting (`0 < w₁ < w₂`) has positive modular inverse temperature. -/
theorem modularBeta_pos {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hw1 : 0 < (ω (s₁ * star s₁)).re)
    (hw12 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re) :
    0 < B.modularBeta s₁ s₂ ω :=
  Real.log_pos ((one_lt_div hw1).mpr hw12)

/-- Product identity `spectralDim * modularBeta = log ‖s₁ + s₂‖²` relating spectral dimension and
modular inverse temperature. -/
theorem spectralDim_mul_modularBeta {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hw1 : 0 < (ω (s₁ * star s₁)).re)
    (hw12 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re) :
    B.spectralDim s₁ s₂ ω * B.modularBeta s₁ s₂ ω = Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) := by
  have hβ : B.modularBeta s₁ s₂ ω ≠ 0 := (B.modularBeta_pos hw1 hw12).ne'
  rw [spectralDim, ← modularBeta, div_mul_cancel₀ _ hβ]

/-- Shifting weight toward the lighter branch (`w₁ < w₁' < w₂' < w₂`) lowers `modularBeta`. -/
theorem modularBeta_strictAnti_of_weight_lt {s₁ s₂ : B.Alg} {ω ω' : B.Alg →ₚ[ℂ] ℂ}
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (hω1 : ω 1 = 1) (hω'1 : ω' 1 = 1)
    (hw1 : 0 < (ω (s₁ * star s₁)).re)
    (hlt : (ω (s₁ * star s₁)).re < (ω' (s₁ * star s₁)).re)
    (hord : (ω' (s₁ * star s₁)).re < (ω' (s₂ * star s₂)).re) :
    B.modularBeta s₁ s₂ ω' < B.modularBeta s₁ s₂ ω := by
  have hsum_re : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), φ 1 = 1 →
      (φ (s₁ * star s₁)).re + (φ (s₂ * star s₂)).re = 1 := fun φ hφ1 ↦ by
    have h : φ (s₁ * star s₁) + φ (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hφ1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re h
  have hw'1 : 0 < (ω' (s₁ * star s₁)).re := lt_trans hw1 hlt
  have hw'2 : 0 < (ω' (s₂ * star s₂)).re := lt_trans hw'1 hord
  have h2lt : (ω' (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re := by
    linarith [hsum_re ω hω1, hsum_re ω' hω'1]
  have hrat : (ω' (s₂ * star s₂)).re / (ω' (s₁ * star s₁)).re <
      (ω (s₂ * star s₂)).re / (ω (s₁ * star s₁)).re := by
    rw [div_lt_div_iff₀ hw'1 hw1]
    nlinarith
  exact Real.log_lt_log (div_pos hw'2 hw'1) hrat

/-- Shifting weight toward the lighter branch (`w₁ < w₁' < w₂' < w₂`) increases `spectralDim`. -/
theorem spectralDim_strictMono_of_weight_lt {s₁ s₂ : B.Alg} {ω ω' : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1) (hω'1 : ω' 1 = 1)
    (hw1 : 0 < (ω (s₁ * star s₁)).re)
    (hlt : (ω (s₁ * star s₁)).re < (ω' (s₁ * star s₁)).re)
    (hord : (ω' (s₁ * star s₁)).re < (ω' (s₂ * star s₂)).re) :
    B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ω' := by
  have hβlt := B.modularBeta_strictAnti_of_weight_lt hsum hω1 hω'1 hw1 hlt hord
  have hw'1 : 0 < (ω' (s₁ * star s₁)).re := lt_trans hw1 hlt
  have hβ'_pos : 0 < B.modularBeta s₁ s₂ ω' := B.modularBeta_pos hw'1 hord
  have hβ_pos : 0 < B.modularBeta s₁ s₂ ω := lt_trans hβ'_pos hβlt
  have hnum_pos : 0 < Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) := by
    have hd_pos : 0 < B.spectralDim s₁ s₂ ω' := B.spectralDim_pos h1 h2 hsum hw'1 hord
    rw [← B.spectralDim_mul_modularBeta hw'1 hord]
    exact mul_pos hd_pos hβ'_pos
  change Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) / B.modularBeta s₁ s₂ ω <
    Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) / B.modularBeta s₁ s₂ ω'
  exact div_lt_div_of_pos_left hnum_pos hβ'_pos hβlt

/-- Self-consistent RG coarse-graining preserves `modularBeta`. -/
theorem modularBeta_selfConsistentRG {s₁ s₂ : B.Alg} {ψ : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hψ1 : ψ 1 = 1) :
    B.modularBeta s₁ s₂ (B.selfConsistentRG s₁ s₂ ψ) = B.modularBeta s₁ s₂ ψ := by
  simp only [modularBeta, B.selfConsistentRG_branch_left h1 h2 hsum hψ1,
    B.selfConsistentRG_branch_right h1 h2 hsum hψ1]

/-- Self-consistent RG coarse-graining preserves `spectralDim`. -/
theorem spectralDim_selfConsistentRG {s₁ s₂ : B.Alg} {ψ : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hψ1 : ψ 1 = 1) :
    B.spectralDim s₁ s₂ (B.selfConsistentRG s₁ s₂ ψ) = B.spectralDim s₁ s₂ ψ := by
  simp only [spectralDim, B.selfConsistentRG_branch_left h1 h2 hsum hψ1,
    B.selfConsistentRG_branch_right h1 h2 hsum hψ1]

/-- GNS vector functional `a ↦ ⟪v, π_ω(a) v⟫_ℂ` associated with a vector `v : ω.GNS`. -/
noncomputable def gnsVectorState (ω : B.Alg →ₚ[ℂ] ℂ) (v : ω.GNS) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun a ↦ ⟪v, ω.gnsStarAlgHom a v⟫_ℂ
      map_add' := fun a b ↦ by rw [map_add, add_apply, inner_add_right]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, map_smul, smul_apply, inner_smul_right, smul_eq_mul] }
  monotone' := by
    intro x y hxy
    rw [StarOrderedRing.le_iff] at hxy
    rcases hxy with ⟨p, hp, rfl⟩
    change ⟪v, ω.gnsStarAlgHom x v⟫_ℂ ≤ ⟪v, ω.gnsStarAlgHom (x + p) v⟫_ℂ
    rw [map_add, add_apply, inner_add_right]
    refine le_add_of_nonneg_right ?_
    induction hp using AddSubmonoid.closure_induction with
    | mem _ ha =>
      rcases ha with ⟨a, rfl⟩
      rw [map_mul, map_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      rw [Complex.le_def]
      exact ⟨by simpa [sq] using mul_nonneg (norm_nonneg _) (norm_nonneg _), by simp [sq]⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, add_apply, inner_add_right]
      exact add_nonneg ha hb

@[simp]
theorem gnsVectorState_apply (ω : B.Alg →ₚ[ℂ] ℂ) (v : ω.GNS) (a : B.Alg) :
    B.gnsVectorState ω v a = ⟪v, ω.gnsStarAlgHom a v⟫_ℂ :=
  rfl

theorem gnsVectorState_one (ω : B.Alg →ₚ[ℂ] ℂ) (v : ω.GNS) :
    B.gnsVectorState ω v 1 = ⟪v, v⟫_ℂ := by
  rw [gnsVectorState_apply, map_one, one_apply_eq_self]

theorem gnsVectorState_cyclicVector (ω : B.Alg →ₚ[ℂ] ℂ) :
    B.gnsVectorState ω (gnsCyclicVector ω) = ω := by
  ext a
  exact gns_expectation ω a

/-- Unitary gauge covariance of GNS vector states on a fixed GNS space. -/
theorem gnsVectorState_unitary_apply (ω : B.Alg →ₚ[ℂ] ℂ) (u : B.Alg) (v : ω.GNS) (a : B.Alg) :
    B.gnsVectorState ω (ω.gnsStarAlgHom u v) a = B.gnsVectorState ω v (star u * a * u) := by
  simp only [gnsVectorState_apply, map_mul, map_star, mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]

/-- Automorphism covariance of GNS vector states under `gnsIntertwiner`. -/
theorem gnsVectorState_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
    (v : (pullbackPosMap Φ.toStarAlgHom ω).GNS) :
    B.gnsVectorState (pullbackPosMap Φ.toStarAlgHom ω) v =
      pullbackPosMap Φ.toStarAlgHom (B.gnsVectorState ω (gnsIntertwiner Φ ω v)) := by
  ext a
  simp only [gnsVectorState_apply, pullbackPosMap_apply, StarAlgEquiv.toStarAlgHom_apply]
  rw [← gnsIntertwiner_intertwines Φ ω a v, LinearIsometryEquiv.inner_map_map]

/-- Normalized resolvent-dressed state `a ↦ (⟪R Ω_ω, R Ω_ω⟫_ℂ)⁻¹ * ⟪R Ω_ω, π_ω(a) (R Ω_ω)⟫_ℂ`
induced by a bounded resolvent `R : ω.GNS →L[ℂ] ω.GNS`. -/
noncomputable def resolventState (ω : B.Alg →ₚ[ℂ] ℂ) (R : ω.GNS →L[ℂ] ω.GNS) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun a ↦
        (⟪R (gnsCyclicVector ω), R (gnsCyclicVector ω)⟫_ℂ)⁻¹ *
          ⟪R (gnsCyclicVector ω), ω.gnsStarAlgHom a (R (gnsCyclicVector ω))⟫_ℂ
      map_add' := fun a b ↦ by
        rw [map_add, add_apply, inner_add_right, mul_add]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, map_smul, smul_apply, inner_smul_right, smul_eq_mul]
        ring }
  monotone' := by
    intro x y hxy
    let v : ω.GNS := R (gnsCyclicVector ω)
    have hle : B.gnsVectorState ω v x ≤ B.gnsVectorState ω v y :=
      (B.gnsVectorState ω v).monotone hxy
    have hdiff : (0 : ℂ) ≤ B.gnsVectorState ω v y - B.gnsVectorState ω v x := sub_nonneg.mpr hle
    have hnn_norm : (0 : ℝ) ≤ (‖v‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg ‖v‖)
    have hinv_eq : (⟪v, v⟫_ℂ)⁻¹ = (((‖v‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    change (⟪v, v⟫_ℂ)⁻¹ * B.gnsVectorState ω v x ≤ (⟪v, v⟫_ℂ)⁻¹ * B.gnsVectorState ω v y
    rw [← sub_nonneg, ← mul_sub, hinv_eq, Complex.le_def]
    rw [Complex.le_def] at hdiff
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hnn_norm hdiff.1
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hdiff.2,
        Complex.zero_im, mul_zero]

/-- Evaluating `resolventState ω (ω.gnsStarAlgHom r)` on any element `a : B.Alg`. -/
theorem resolventState_gnsStarAlgHom_apply (ω : B.Alg →ₚ[ℂ] ℂ) (r a : B.Alg) :
    B.resolventState ω (ω.gnsStarAlgHom r) a =
      (ω (star r * r))⁻¹ * ω (star r * a * r) := by
  change (⟪ω.gnsStarAlgHom r (gnsCyclicVector ω), ω.gnsStarAlgHom r (gnsCyclicVector ω)⟫_ℂ)⁻¹ *
      ⟪ω.gnsStarAlgHom r (gnsCyclicVector ω),
        ω.gnsStarAlgHom a (ω.gnsStarAlgHom r (gnsCyclicVector ω))⟫_ℂ = _
  have hden : ⟪ω.gnsStarAlgHom r (gnsCyclicVector ω),
      ω.gnsStarAlgHom r (gnsCyclicVector ω)⟫_ℂ = ω (star r * r) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, B.gnsStarAlgHom_mul_apply, gns_expectation]
  have hnum : ⟪ω.gnsStarAlgHom r (gnsCyclicVector ω),
      ω.gnsStarAlgHom a (ω.gnsStarAlgHom r (gnsCyclicVector ω))⟫_ℂ = ω (star r * a * r) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, B.gnsStarAlgHom_mul_apply, B.gnsStarAlgHom_mul_apply, gns_expectation]
  rw [hden, hnum]

/-- The unperturbed identity resolvent recovers `ω` (`resolventState ω (π_ω 1) = ω`). -/
theorem resolventState_gnsStarAlgHom_one {ω : B.Alg →ₚ[ℂ] ℂ} (hω1 : ω 1 = 1) :
    B.resolventState ω (ω.gnsStarAlgHom 1) = ω := by
  ext a
  rw [B.resolventState_gnsStarAlgHom_apply, star_one, one_mul, one_mul, mul_one, hω1, inv_one,
    one_mul]

/-- Any isometry `star u * u = 1` produces a normalized resolvent state. -/
theorem resolventState_gnsStarAlgHom_isometry_one {ω : B.Alg →ₚ[ℂ] ℂ} {u : B.Alg}
    (hω1 : ω 1 = 1) (hu : star u * u = 1) :
    B.resolventState ω (ω.gnsStarAlgHom u) 1 = 1 := by
  rw [B.resolventState_gnsStarAlgHom_apply, mul_one, hu, hω1, inv_one, mul_one]

/-- Automorphism covariance of `resolventState` on algebraically represented operators. -/
theorem resolventState_gnsStarAlgHom_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
    (r : B.Alg) :
    B.resolventState (pullbackPosMap Φ.toStarAlgHom ω)
        ((pullbackPosMap Φ.toStarAlgHom ω).gnsStarAlgHom r) =
      pullbackPosMap Φ.toStarAlgHom (B.resolventState ω (ω.gnsStarAlgHom (Φ r))) := by
  ext a
  simp only [B.resolventState_gnsStarAlgHom_apply, pullbackPosMap_apply,
    StarAlgEquiv.toStarAlgHom_apply, map_mul, map_star]

/-- Every `BoundedSystem` admits a generating Cuntz pair `(s₁, s₂)`, an asymmetric Powers fixed
point `ω`, and an excited state `ψ` whose `spectralDim` and `modularBeta` run monotonically across
three steps of `scaleShiftPullback` to the UV fixed point `ψ₃ = ω`. -/
theorem exists_scaleShift_spectral_dim_flow_witness :
    ∃ (s₁ s₂ : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤ ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧
      B.selfConsistentRG s₁ s₂ ω = ω ∧
      B.scaleShiftPullback s₁ s₂ ω = ω ∧
      let ψ₁ := B.scaleShiftPullback s₁ s₂ ψ
      let ψ₂ := B.scaleShiftPullback s₁ s₂ ψ₁
      let ψ₃ := B.scaleShiftPullback s₁ s₂ ψ₂
      ψ₃ = ω ∧
      0 < B.spectralDim s₁ s₂ ω ∧
      B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ₂ ∧
      B.spectralDim s₁ s₂ ψ₂ < B.spectralDim s₁ s₂ ψ₁ ∧
      B.spectralDim s₁ s₂ ψ₁ < B.spectralDim s₁ s₂ ψ ∧
      0 < B.modularBeta s₁ s₂ ψ ∧
      B.modularBeta s₁ s₂ ψ < B.modularBeta s₁ s₂ ψ₁ ∧
      B.modularBeta s₁ s₂ ψ₁ < B.modularBeta s₁ s₂ ψ₂ ∧
      B.modularBeta s₁ s₂ ψ₂ < B.modularBeta s₁ s₂ ω := by
  rcases B.exists_scaleShift_branch_flow_witness with
    ⟨s₁, s₂, ω, ψ, h1, h2, hsum, hgen, hω1, hψ1, hωfix, hωα, hψ3,
      hw0, h02, h21, h10, h0m, h01', h12', h2ω'⟩
  let ψ₁ := B.scaleShiftPullback s₁ s₂ ψ
  let ψ₂ := B.scaleShiftPullback s₁ s₂ ψ₁
  have hψ₁1 : ψ₁ 1 = 1 := B.scaleShiftPullback_one hsum hψ1
  have hψ₂1 : ψ₂ 1 = 1 := B.scaleShiftPullback_one hsum hψ₁1
  have hw2_pos : 0 < (ψ₂ (s₁ * star s₁)).re := lt_trans hw0 h02
  have hw1_pos : 0 < (ψ₁ (s₁ * star s₁)).re := lt_trans hw2_pos h21
  have hw_pos : 0 < (ψ (s₁ * star s₁)).re := lt_trans hw1_pos h10
  have hord2 : (ψ₂ (s₁ * star s₁)).re < (ψ₂ (s₂ * star s₂)).re :=
    lt_trans (lt_trans h21 h10) (lt_trans h0m (lt_trans h01' h12'))
  have hord1 : (ψ₁ (s₁ * star s₁)).re < (ψ₁ (s₂ * star s₂)).re :=
    lt_trans h10 (lt_trans h0m h01')
  have hordω : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re :=
    lt_trans h02 (lt_trans hord2 h2ω')
  refine ⟨s₁, s₂, ω, ψ, h1, h2, hsum, hgen, hω1, hψ1, hωfix, hωα, hψ3,
    B.spectralDim_pos h1 h2 hsum hw0 hordω,
    B.spectralDim_strictMono_of_weight_lt h1 h2 hsum hω1 hψ₂1 hw0 h02 hord2,
    B.spectralDim_strictMono_of_weight_lt h1 h2 hsum hψ₂1 hψ₁1 hw2_pos h21 hord1,
    B.spectralDim_strictMono_of_weight_lt h1 h2 hsum hψ₁1 hψ1 hw1_pos h10 h0m,
    B.modularBeta_pos hw_pos h0m,
    B.modularBeta_strictAnti_of_weight_lt hsum hψ₁1 hψ1 hw1_pos h10 h0m,
    B.modularBeta_strictAnti_of_weight_lt hsum hψ₂1 hψ₁1 hw2_pos h21 hord1,
    B.modularBeta_strictAnti_of_weight_lt hsum hω1 hψ₂1 hw0 h02 hord2⟩

end SpectralThermodynamics

section ChristensenIvan

/-- Every `BoundedSystem` admits an asymmetric RG-fixed state `ω` carrying a diagonal
Christensen–Ivan spectral triple on the commutative Cantor subspace `H_diag ⊂ ω.GNS`, with
orthogonal Haar-wavelet slices `Q₀, Q₁, Q₂`, self-adjoint compact resolvent
`R_D = ∑' N, (w₁ / w₂)^N • Q_N` vanishing on `H_diag⊥`, geometric slice decay
`0 < ‖R_D.comp Q₂‖ < ‖R_D.comp Q₁‖ < ‖R_D.comp Q₀‖ = 1`, UV commutation
`gnsComm ω Q₂ P₁ = 0`, and nontrivial commutator `gnsComm ω R_D P₁ ≠ 0`. -/
theorem exists_christensen_ivan_spectral_triple_witness :
    ∃ (s₁ s₂ P₁ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
      (Q₀ Q₁ Q₂ R_D : ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧
      ω 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      Q₀.comp Q₀ = Q₀ ∧ IsSelfAdjoint Q₀ ∧
      Q₁.comp Q₁ = Q₁ ∧ IsSelfAdjoint Q₁ ∧
      Q₂.comp Q₂ = Q₂ ∧ IsSelfAdjoint Q₂ ∧
      Q₀.comp Q₁ = 0 ∧ Q₀.comp Q₂ = 0 ∧ Q₁.comp Q₂ = 0 ∧
      IsSelfAdjoint R_D ∧
      ¬ Function.Surjective R_D ∧
      0 < ‖R_D.comp Q₂‖ ∧
      ‖R_D.comp Q₂‖ < ‖R_D.comp Q₁‖ ∧
      ‖R_D.comp Q₁‖ < ‖R_D.comp Q₀‖ ∧
      ‖R_D.comp Q₀‖ = 1 ∧
      ‖R_D.comp Q₁‖ = (ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re ∧
      ‖R_D.comp Q₂‖ = ‖R_D.comp Q₁‖ * ‖R_D.comp Q₁‖ ∧
      B.gnsComm ω Q₂ P₁ = 0 ∧
      B.gnsComm ω (R_D.comp Q₂) P₁ = 0 ∧
      B.gnsComm ω R_D P₁ ≠ 0 := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, _, ω, _, h1, h2, hsum, _, _, _, hω1, _, hw1_pos, hw1_lt_w2, _, hωfix, _⟩
  have hP₁_proj : IsProjection (s₁ * star s₁) :=
    ⟨by calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  rcases B.weighted_pair_kms h1 h2 hsum hωfix with ⟨hωc11, hωc22, _, _, _, _, _, _⟩
  rcases exists_haar_spectral_triple h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22 with
    ⟨Q₀, Q₁, Q₂, R_D, hQ0i, hQ0s, hQ1i, hQ1s, hQ2i, hQ2s, h01, h02, h12, hRDs, hnsurj,
      hn2p, hn21, hn10, hn0, hn1_eq, hn2_sq, hcq2, hcrdq2, hcrdne⟩
  exact ⟨s₁, s₂, s₁ * star s₁, ω, Q₀, Q₁, Q₂, R_D, h1, h2, hsum, hP₁_proj, rfl, hω1, hωfix,
    hw1_pos, hw1_lt_w2, hQ0i, hQ0s, hQ1i, hQ1s, hQ2i, hQ2s, h01, h02, h12, hRDs, hnsurj,
    hn2p, hn21, hn10, hn0, hn1_eq, hn2_sq, hcq2, hcrdq2, hcrdne⟩

/-- Every `BoundedSystem` admits a diagonal Christensen–Ivan spectral triple on `H_diag ⊂ ω.GNS`
with positive spectral dimension `d = B.spectralDim s₁ s₂ ω`, critical `p`-summability balance
`log ‖s₁ + s₂‖² + d * log ‖R_D.comp Q₁‖ = 0`, and supercritical decay at `d + 1`. -/
theorem exists_christensen_ivan_spectral_dimension_witness :
    ∃ (s₁ s₂ P₁ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
      (Q₀ Q₁ Q₂ R_D : ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧
      ω 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      Q₀.comp Q₀ = Q₀ ∧ IsSelfAdjoint Q₀ ∧
      Q₁.comp Q₁ = Q₁ ∧ IsSelfAdjoint Q₁ ∧
      Q₂.comp Q₂ = Q₂ ∧ IsSelfAdjoint Q₂ ∧
      Q₀.comp Q₁ = 0 ∧ Q₀.comp Q₂ = 0 ∧ Q₁.comp Q₂ = 0 ∧
      IsSelfAdjoint R_D ∧
      ¬ Function.Surjective R_D ∧
      0 < ‖R_D.comp Q₂‖ ∧
      ‖R_D.comp Q₂‖ < ‖R_D.comp Q₁‖ ∧
      ‖R_D.comp Q₁‖ < ‖R_D.comp Q₀‖ ∧
      ‖R_D.comp Q₀‖ = 1 ∧
      ‖R_D.comp Q₂‖ = ‖R_D.comp Q₁‖ * ‖R_D.comp Q₁‖ ∧
      B.gnsComm ω Q₂ P₁ = 0 ∧
      B.gnsComm ω (R_D.comp Q₂) P₁ = 0 ∧
      B.gnsComm ω R_D P₁ ≠ 0 ∧
      0 < B.spectralDim s₁ s₂ ω ∧
      Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) +
        B.spectralDim s₁ s₂ ω * Real.log ‖R_D.comp Q₁‖ = 0 ∧
      Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) +
        (B.spectralDim s₁ s₂ ω + 1) * Real.log ‖R_D.comp Q₁‖ < 0 := by
  rcases B.exists_christensen_ivan_spectral_triple_witness with
    ⟨s₁, s₂, P₁, ω, Q₀, Q₁, Q₂, R_D, h1, h2, hsum, hP₁, hP₁_eq, hω1, hωfix, hw1, hw12,
      hQ0i, hQ0s, hQ1i, hQ1s, hQ2i, hQ2s, h01, h02, h12, hRDs, hnsurj,
      hn2p, hn21, hn10, hn0, hn1_eq, hn2_sq, hcq2, hcrdq2, hcrdne⟩
  have hd_pos : 0 < B.spectralDim s₁ s₂ ω := B.spectralDim_pos h1 h2 hsum hw1 hw12
  have hden_pos : 0 < Real.log ((ω (s₂ * star s₂)).re / (ω (s₁ * star s₁)).re) :=
    Real.log_pos ((one_lt_div hw1).mpr hw12)
  have hlog_Q1 :
      Real.log ‖R_D.comp Q₁‖ = -Real.log ((ω (s₂ * star s₂)).re / (ω (s₁ * star s₁)).re) := by
    rw [hn1_eq, ← inv_div (ω (s₂ * star s₂)).re (ω (s₁ * star s₁)).re, Real.log_inv]
  have hcrit :
      Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) +
        B.spectralDim s₁ s₂ ω * Real.log ‖R_D.comp Q₁‖ = 0 := by
    rw [spectralDim, hlog_Q1]
    field_simp [hden_pos.ne']
    ring
  have hsuper :
      Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) +
        (B.spectralDim s₁ s₂ ω + 1) * Real.log ‖R_D.comp Q₁‖ < 0 := by
    have hneg : Real.log ‖R_D.comp Q₁‖ < 0 := by rw [hlog_Q1]; linarith
    linarith
  exact ⟨s₁, s₂, P₁, ω, Q₀, Q₁, Q₂, R_D, h1, h2, hsum, hP₁, hP₁_eq, hω1, hωfix, hw1, hw12,
    hQ0i, hQ0s, hQ1i, hQ1s, hQ2i, hQ2s, h01, h02, h12, hRDs, hnsurj,
    hn2p, hn21, hn10, hn0, hn2_sq, hcq2, hcrdq2, hcrdne, hd_pos, hcrit, hsuper⟩

end ChristensenIvan

section FullGNSThetaSummableTriple

/-- Every `BoundedSystem` admits an asymmetric Powers RG-fixed state `ω` carrying the full-GNS
`θ`-summable `(N, G)` spectral triple on
`V_n = span {π_ω(s_u s_v*) Ω : |u|, |v| ≤ n} = ⊕_{|k| ≤ n} (V_n ∩ H_k)`. It subsumes the UHF core as
its `k = 0` sector (`Q₀₀, Q₁₀, Q₂₀`) alongside charged sectors `k = ±1` (`Q₁₁, Q₁m₁`), with
self-adjoint injective non-surjective resolvent `R_D = (1 + N² + G²)^{-1/2}` fixing `Ω_ω`, bounded
directional commutators `C_s₁, C_s₂, C_s₁Star, C_s₂Star` satisfying
`(R_D.comp C_a).comp R_D = -gnsComm ω R_D a` on `ω.GNS`, and an injective trace-class heat kernel
`H_t = e^(-‖s‖(N² + G²))` with finite partition functional `τ_t` for every nonzero `s : B.Alg`. -/
theorem exists_full_gns_theta_summable_spectral_triple_witness :
    ∃ (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
      (Q₀₀ Q₁₀ Q₁₁ Q₁m₁ Q₂₀ R_D C_s₁ C_s₂ C_s₁Star C_s₂Star : ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤ ∧
      ω 1 = 1 ∧
      B.selfConsistentRG s₁ s₂ ω = ω ∧
      B.scaleShiftPullback s₁ s₂ ω = ω ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      (ω (s₂ * star s₂)).re < 1 ∧
      Q₀₀.comp Q₀₀ = Q₀₀ ∧ IsSelfAdjoint Q₀₀ ∧
      Q₁₀.comp Q₁₀ = Q₁₀ ∧ IsSelfAdjoint Q₁₀ ∧
      Q₁₁.comp Q₁₁ = Q₁₁ ∧ IsSelfAdjoint Q₁₁ ∧
      Q₁m₁.comp Q₁m₁ = Q₁m₁ ∧ IsSelfAdjoint Q₁m₁ ∧
      Q₂₀.comp Q₂₀ = Q₂₀ ∧ IsSelfAdjoint Q₂₀ ∧
      Q₀₀.comp Q₁₀ = 0 ∧ Q₀₀.comp Q₁₁ = 0 ∧ Q₀₀.comp Q₁m₁ = 0 ∧ Q₀₀.comp Q₂₀ = 0 ∧
      Q₁₀.comp Q₁₁ = 0 ∧ Q₁₀.comp Q₁m₁ = 0 ∧ Q₁₀.comp Q₂₀ = 0 ∧
      Q₁₁.comp Q₁m₁ = 0 ∧ Q₁₁.comp Q₂₀ = 0 ∧ Q₁m₁.comp Q₂₀ = 0 ∧
      IsSelfAdjoint R_D ∧
      Function.Injective R_D ∧
      ¬ Function.Surjective R_D ∧
      R_D (gnsCyclicVector ω) = gnsCyclicVector ω ∧
      B.resolventState ω R_D = ω ∧
      ‖R_D‖ = 1 ∧
      R_D.comp Q₀₀ = Q₀₀ ∧
      (∀ ξ : ω.GNS, ⟪ξ, R_D (Q₁₀ ξ)⟫_ℂ = ((‖R_D.comp Q₁₀‖ : ℝ) : ℂ) * ⟪ξ, Q₁₀ ξ⟫_ℂ) ∧
      (∀ ξ : ω.GNS, ⟪ξ, R_D (Q₂₀ ξ)⟫_ℂ = ((‖R_D.comp Q₂₀‖ : ℝ) : ℂ) * ⟪ξ, Q₂₀ ξ⟫_ℂ) ∧
      0 < ‖R_D.comp Q₂₀‖ ∧
      ‖R_D.comp Q₂₀‖ < ‖R_D.comp Q₁₀‖ * ‖R_D.comp Q₁₀‖ ∧
      ‖R_D.comp Q₁₀‖ * ‖R_D.comp Q₁₀‖ = (‖s₁ + s₂‖ * ‖s₁ + s₂‖)⁻¹ ∧
      ‖R_D.comp Q₂₀‖ < ‖R_D.comp Q₁₁‖ ∧
      ‖R_D.comp Q₁₁‖ = ‖R_D.comp Q₁m₁‖ ∧
      ‖R_D.comp Q₁₁‖ < ‖R_D.comp Q₁₀‖ ∧
      ‖R_D.comp Q₁₀‖ < ‖R_D.comp Q₀₀‖ ∧
      ‖R_D.comp Q₀₀‖ = 1 ∧
      (∀ ξ : ω.GNS,
        ⟪gnsCyclicVector ω, Q₀₀ ξ⟫_ℂ = ⟪gnsCyclicVector ω, ξ⟫_ℂ ∧
        ⟪Q₀₀ ξ, Q₀₀ ξ⟫_ℂ = star ⟪gnsCyclicVector ω, ξ⟫_ℂ * ⟪gnsCyclicVector ω, ξ⟫_ℂ) ∧
      Q₀₀ (ω.gnsStarAlgHom (s₁ * star s₁) (gnsCyclicVector ω)) +
        Q₁₀ (ω.gnsStarAlgHom (s₁ * star s₁) (gnsCyclicVector ω)) =
        ω.gnsStarAlgHom (s₁ * star s₁) (gnsCyclicVector ω) ∧
      Q₂₀ (ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) (gnsCyclicVector ω)) =
        ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) (gnsCyclicVector ω) ∧
      Q₂₀ (ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) (gnsCyclicVector ω)) =
        ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) (gnsCyclicVector ω) ∧
      (R_D.comp C_s₁).comp R_D = -B.gnsComm ω R_D s₁ ∧
      (R_D.comp C_s₂).comp R_D = -B.gnsComm ω R_D s₂ ∧
      (R_D.comp C_s₁Star).comp R_D = -B.gnsComm ω R_D (star s₁) ∧
      (R_D.comp C_s₂Star).comp R_D = -B.gnsComm ω R_D (star s₂) ∧
      C_s₁Star = -star C_s₁ ∧
      C_s₂Star = -star C_s₂ ∧
      C_s₁ ≠ 0 ∧ C_s₂ ≠ 0 ∧ C_s₁Star ≠ 0 ∧ C_s₂Star ≠ 0 ∧
      (∀ s : B.Alg, s ≠ 0 →
        ∃ (H_t : ω.GNS →L[ℂ] ω.GNS) (τ_t : B.Alg →ₚ[ℂ] ℂ),
          IsSelfAdjoint H_t ∧
          Function.Injective H_t ∧
          H_t.comp Q₀₀ = Q₀₀ ∧
          ‖H_t.comp Q₁₀‖ =
            NormedSpace.exp (-(‖s‖ * ((‖R_D.comp Q₁₀‖ * ‖R_D.comp Q₁₀‖)⁻¹ - 1))) ∧
          ‖H_t.comp Q₁₁‖ =
            NormedSpace.exp (-(‖s‖ * ((‖R_D.comp Q₁₁‖ * ‖R_D.comp Q₁₁‖)⁻¹ - 1))) ∧
          ‖H_t.comp Q₁m₁‖ =
            NormedSpace.exp (-(‖s‖ * ((‖R_D.comp Q₁m₁‖ * ‖R_D.comp Q₁m₁‖)⁻¹ - 1))) ∧
          ‖H_t.comp Q₂₀‖ =
            NormedSpace.exp (-(‖s‖ * ((‖R_D.comp Q₂₀‖ * ‖R_D.comp Q₂₀‖)⁻¹ - 1))) ∧
          (∀ ξ : ω.GNS, ⟪ξ, H_t (Q₁₀ ξ)⟫_ℂ = ((‖H_t.comp Q₁₀‖ : ℝ) : ℂ) * ⟪ξ, Q₁₀ ξ⟫_ℂ) ∧
          (∀ ξ : ω.GNS, ⟪ξ, H_t (Q₁₁ ξ)⟫_ℂ = ((‖H_t.comp Q₁₁‖ : ℝ) : ℂ) * ⟪ξ, Q₁₁ ξ⟫_ℂ) ∧
          (∀ ξ : ω.GNS, ⟪ξ, H_t (Q₁m₁ ξ)⟫_ℂ = ((‖H_t.comp Q₁m₁‖ : ℝ) : ℂ) * ⟪ξ, Q₁m₁ ξ⟫_ℂ) ∧
          (∀ ξ : ω.GNS, ⟪ξ, H_t (Q₂₀ ξ)⟫_ℂ = ((‖H_t.comp Q₂₀‖ : ℝ) : ℂ) * ⟪ξ, Q₂₀ ξ⟫_ℂ) ∧
          1 < (τ_t 1).re ∧
          (∀ a : B.Alg, 0 ≤ a → (ω a).re ≤ (τ_t a).re) ∧
          (∀ v : ω.GNS, 0 ≤ (⟪v, H_t v⟫_ℂ).re ∧ (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re * (⟪v, v⟫_ℂ).re) ∧
          (∀ a b : B.Alg, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
            (⟪ω.gnsStarAlgHom a (gnsCyclicVector ω),
                H_t (ω.gnsStarAlgHom a (gnsCyclicVector ω))⟫_ℂ +
              ⟪ω.gnsStarAlgHom b (gnsCyclicVector ω),
                H_t (ω.gnsStarAlgHom b (gnsCyclicVector ω))⟫_ℂ).re ≤ (τ_t 1).re)) := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, _, ω, _, h1, h2, hsum, hgen, _, _, hω1, _, hw1_pos, hw1_lt_w2, hw2_lt1, hωfix, _⟩
  rcases B.weighted_pair_kms h1 h2 hsum hωfix with
    ⟨hωc11, hωc22, hωc12, hωc21, hωL1, hωL2, _, _⟩
  rcases exists_full_gns_theta_spectral_triple h1 h2 hsum hgen hω1 hw1_pos hw1_lt_w2 hw2_lt1
      hωc11 hωc22 hωc12 hωc21 hωL1 hωL2 with
    ⟨Q₀₀, Q₁₀, Q₁₁, Q₁m₁, Q₂₀, R_D, C_s₁, C_s₂, C_s₁Star, C_s₂Star, h⟩
  rcases h with ⟨hQ00i, hQ00s, hQ10i, hQ10s, hQ11i, hQ11s, hQ1m1i, hQ1m1s, hQ20i, hQ20s, h⟩
  rcases h with ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, h⟩
  rcases h with ⟨hRDs, hRDi, hRDns, hRDΩ, hRDn, hRD00, hRD10q, hRD20q, h⟩
  rcases h with ⟨hn20p, hn20_10sq, hn10sq, hn20_11, hn11_1m1, hn11_10, hn10_00, hn00, h⟩
  rcases h with ⟨hQ00sp, hP1Q01, hQ20eR, hQ20eRs, h⟩
  rcases h with ⟨hCs1, hCs2, hCs1s, hCs2s, hCs1eq, hCs2eq, hCs1ne, hCs2ne, hCs1sne, hCs2sne, htheta⟩
  have hRDΩ' : R_D (gnsCyclicVector ω) = gnsCyclicVector ω := hRDΩ
  have hres_self : B.resolventState ω R_D = ω := by
    ext a
    change (⟪R_D (gnsCyclicVector ω), R_D (gnsCyclicVector ω)⟫_ℂ)⁻¹ *
      ⟪R_D (gnsCyclicVector ω), ω.gnsStarAlgHom a (R_D (gnsCyclicVector ω))⟫_ℂ = ω a
    rw [hRDΩ', gns_expectation ω a]
    have hnorm : ⟪gnsCyclicVector ω, gnsCyclicVector ω⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, gns_cyclicVector_norm_eq_one ω hω1]; simp
    rw [hnorm, inv_one, one_mul]
  exact ⟨s₁, s₂, ω, Q₀₀, Q₁₀, Q₁₁, Q₁m₁, Q₂₀, R_D, C_s₁, C_s₂, C_s₁Star, C_s₂Star,
    h1, h2, hsum, hgen, hω1, hωfix, B.scaleShiftPullback_fixed_of_rgFixed h1 h2 hsum hω1 hωfix,
    hw1_pos, hw1_lt_w2, hw2_lt1,
    hQ00i, hQ00s, hQ10i, hQ10s, hQ11i, hQ11s, hQ1m1i, hQ1m1s, hQ20i, hQ20s,
    ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10,
    hRDs, hRDi, hRDns, hRDΩ, hres_self, hRDn, hRD00, hRD10q, hRD20q,
    hn20p, hn20_10sq, hn10sq, hn20_11, hn11_1m1, hn11_10, hn10_00, hn00,
    hQ00sp, hP1Q01, hQ20eR, hQ20eRs,
    hCs1, hCs2, hCs1s, hCs2s, hCs1eq, hCs2eq, hCs1ne, hCs2ne, hCs1sne, hCs2sne, htheta⟩

end FullGNSThetaSummableTriple

end BoundedSystem
