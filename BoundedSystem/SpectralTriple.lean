module

public import BoundedSystem.RGFlow
public import BoundedSystem.SpectralEngine
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
This module defines GNS spectral operators, spectral thermodynamics, resolvent-dressed states, and
the GNS spectral-gap triple for a `BoundedSystem`:

- GNS commutator `gnsComm`, modular inverse temperature `modularBeta`, and spectral dimension
  `spectralDim` obeying `spectralDim * modularBeta = log (ω (T 1)).re`, `*-automorphism` covariance,
  monotone shifts under projection weight changes, and spectral-dimension flow
  (`exists_scale_endomorphism_spectral_dim_flow_witness`).
- GNS vector states (`gnsVectorState`) and normalized resolvent-dressed states (`resolventState`)
  obeying unitary and `gnsIntertwiner` automorphism covariance.
- GNS spectral-gap triple (`exists_gns_spectral_gap_triple_witness`) on an asymmetric RG-fixed state
  `ω` with self-adjoint injective resolvent `R_D` and bounded directional commutators.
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

end GNSOperators

section SpectralThermodynamics

/-- Modular KMS inverse temperature `log ((ω (1 - P)).re / (ω P).re)` of a projection `P` in state
`ω`. -/
noncomputable def modularBeta (P : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) : ℝ :=
  Real.log ((ω (1 - P)).re / (ω P).re)

/-- `modularBeta` is covariant under `*-algebra` automorphisms `Φ`. -/
theorem modularBeta_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) :
    B.modularBeta P (pullbackPosMap Φ.toStarAlgHom ω) = B.modularBeta (Φ P) ω := by
  simp only [modularBeta, pullbackPosMap_apply, StarAlgEquiv.toStarAlgHom_apply, map_sub, map_one]

/-- An asymmetric projection weighting `0 < (ω P).re < (ω (1 - P)).re` has positive modular inverse
temperature. -/
theorem modularBeta_pos {P : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hP : 0 < (ω P).re) (hlt : (ω P).re < (ω (1 - P)).re) :
    0 < B.modularBeta P ω :=
  Real.log_pos ((one_lt_div hP).mpr hlt)

/-- Shifting weight toward `P` lowers `modularBeta`. -/
theorem modularBeta_strictAnti_of_weight_lt {P : B.Alg} {ω φ : B.Alg →ₚ[ℂ] ℂ}
    (hω : ω 1 = 1) (hφ : φ 1 = 1) (hP : 0 < (ω P).re)
    (hlt : (ω P).re < (φ P).re) (hord : (φ P).re < (φ (1 - P)).re) :
    B.modularBeta P φ < B.modularBeta P ω := by
  have hsum_re : ∀ (ψ : B.Alg →ₚ[ℂ] ℂ), ψ 1 = 1 →
      (ψ P).re + (ψ (1 - P)).re = 1 := fun ψ hψ ↦ by
    have h : ψ P + ψ (1 - P) = 1 := by rw [← map_add, add_sub_cancel, hψ]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re h
  have hφP : 0 < (φ P).re := lt_trans hP hlt
  have hφQ : 0 < (φ (1 - P)).re := lt_trans hφP hord
  have hQlt : (φ (1 - P)).re < (ω (1 - P)).re := by
    linarith [hsum_re ω hω, hsum_re φ hφ]
  have hrat : (φ (1 - P)).re / (φ P).re < (ω (1 - P)).re / (ω P).re := by
    rw [div_lt_div_iff₀ hφP hP]
    nlinarith
  exact Real.log_lt_log (div_pos hφQ hφP) hrat

/-- Spectral dimension `Real.log (ω (T 1)).re / modularBeta P ω` determined by a transfer operator
`T`, projection `P`, and state `ω`. -/
noncomputable def spectralDim (T : B.Alg →L[ℂ] B.Alg) (P : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) : ℝ :=
  Real.log (ω (T 1)).re / B.modularBeta P ω

/-- An asymmetric projection weighting with `1 < (ω (T 1)).re` has positive spectral dimension. -/
theorem spectralDim_pos {T : B.Alg →L[ℂ] B.Alg} {P : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hT : 1 < (ω (T 1)).re) (hP : 0 < (ω P).re) (hlt : (ω P).re < (ω (1 - P)).re) :
    0 < B.spectralDim T P ω :=
  div_pos (Real.log_pos hT) (B.modularBeta_pos hP hlt)

/-- Product identity `spectralDim * modularBeta = log (ω (T 1)).re`. -/
theorem spectralDim_mul_modularBeta {T : B.Alg →L[ℂ] B.Alg} {P : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hP : 0 < (ω P).re) (hlt : (ω P).re < (ω (1 - P)).re) :
    B.spectralDim T P ω * B.modularBeta P ω = Real.log (ω (T 1)).re := by
  have hβ : B.modularBeta P ω ≠ 0 := (B.modularBeta_pos hP hlt).ne'
  rw [spectralDim, div_mul_cancel₀ _ hβ]

/-- Shifting weight toward `P` at fixed transfer weight `(φ (T 1)).re = (ω (T 1)).re` increases
`spectralDim`. -/
theorem spectralDim_strictMono_of_weight_lt {T : B.Alg →L[ℂ] B.Alg} {P : B.Alg}
    {ω φ : B.Alg →ₚ[ℂ] ℂ} (hT : 1 < (ω (T 1)).re) (hTeq : (φ (T 1)).re = (ω (T 1)).re)
    (hω : ω 1 = 1) (hφ : φ 1 = 1)
    (hP : 0 < (ω P).re) (hlt : (ω P).re < (φ P).re) (hord : (φ P).re < (φ (1 - P)).re) :
    B.spectralDim T P ω < B.spectralDim T P φ := by
  have hβlt := B.modularBeta_strictAnti_of_weight_lt hω hφ hP hlt hord
  have hφP : 0 < (φ P).re := lt_trans hP hlt
  have hβφ_pos : 0 < B.modularBeta P φ := B.modularBeta_pos hφP hord
  unfold spectralDim
  rw [hTeq]
  exact div_lt_div_of_pos_left (Real.log_pos hT) hβφ_pos hβlt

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

theorem gnsVectorState_one (ω : B.Alg →ₚ[ℂ] ℂ) (v : ω.GNS) :
    Real.sqrt (B.gnsVectorState ω v 1).re = ‖v‖ := by
  change Real.sqrt (⟪v, ω.gnsStarAlgHom 1 v⟫_ℂ).re = ‖v‖
  rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, pow_two]
  simp [Real.sqrt_mul_self (norm_nonneg v)]

theorem gnsVectorState_cyclicVector (ω : B.Alg →ₚ[ℂ] ℂ) :
    B.gnsVectorState ω (gnsCyclicVector ω) = ω := by
  ext a
  exact gns_expectation ω a

/-- Automorphism covariance of GNS vector states under `gnsIntertwiner`. -/
theorem gnsVectorState_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
    (v : (pullbackPosMap Φ.toStarAlgHom ω).GNS) :
    B.gnsVectorState (pullbackPosMap Φ.toStarAlgHom ω) v =
      pullbackPosMap Φ.toStarAlgHom (B.gnsVectorState ω (gnsIntertwiner Φ ω v)) := by
  ext a
  change ⟪v, (pullbackPosMap Φ.toStarAlgHom ω).gnsStarAlgHom a v⟫_ℂ =
    ⟪gnsIntertwiner Φ ω v, ω.gnsStarAlgHom (Φ a) (gnsIntertwiner Φ ω v)⟫_ℂ
  have h := congrArg (fun T ↦ T v) (gnsIntertwiner_intertwines Φ ω a)
  change gnsIntertwiner Φ ω ((pullbackPosMap Φ.toStarAlgHom ω).gnsStarAlgHom a v) =
    ω.gnsStarAlgHom (Φ a) (gnsIntertwiner Φ ω v) at h
  rw [← h, LinearIsometryEquiv.inner_map_map]

/-- Normalized resolvent-dressed state `a ↦ ⟪‖R Ω_ω‖⁻¹ • R Ω_ω, π_ω(a) (‖R Ω_ω‖⁻¹ • R Ω_ω)⟫_ℂ`
induced by a bounded resolvent `R : ω.GNS →L[ℂ] ω.GNS`. -/
noncomputable def resolventState (ω : B.Alg →ₚ[ℂ] ℂ) (R : ω.GNS →L[ℂ] ω.GNS) : B.Alg →ₚ[ℂ] ℂ :=
  B.gnsVectorState ω (((‖R (gnsCyclicVector ω)‖ : ℝ) : ℂ)⁻¹ • R (gnsCyclicVector ω))

/-- The identity resolvent recovers `ω`. -/
theorem resolventState_gnsStarAlgHom_one {ω : B.Alg →ₚ[ℂ] ℂ} (hω : ω 1 = 1) :
    B.resolventState ω (ω.gnsStarAlgHom 1) = ω := by
  ext a
  let v : ω.GNS := ω.gnsStarAlgHom 1 (gnsCyclicVector ω)
  have h1 : B.resolventState ω (ω.gnsStarAlgHom 1) a =
      (⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom a v⟫_ℂ := by
    change ⟪((‖v‖ : ℝ) : ℂ)⁻¹ • v, ω.gnsStarAlgHom a (((‖v‖ : ℝ) : ℂ)⁻¹ • v)⟫_ℂ = _
    rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      ← mul_assoc, ← mul_inv, ← sq, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hden : ⟪v, v⟫_ℂ = 1 := by
    dsimp only [v]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star]
    change ⟪gnsCyclicVector ω,
      (ω.gnsStarAlgHom (star 1) * ω.gnsStarAlgHom 1) (gnsCyclicVector ω)⟫_ℂ = 1
    rw [← map_mul, star_one, mul_one, gns_expectation, hω]
  have hnum : ⟪v, ω.gnsStarAlgHom a v⟫_ℂ = ω a := by
    dsimp only [v]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star]
    change ⟪gnsCyclicVector ω,
      (ω.gnsStarAlgHom (star 1) * ω.gnsStarAlgHom a * ω.gnsStarAlgHom 1)
        (gnsCyclicVector ω)⟫_ℂ = ω a
    rw [← map_mul, ← map_mul, star_one, one_mul, mul_one, gns_expectation]
  rw [h1, hden, inv_one, one_mul, hnum]

/-- An isometry `star u * u = 1` produces a normalized resolvent state. -/
theorem resolventState_gnsStarAlgHom_isometry_one {ω : B.Alg →ₚ[ℂ] ℂ} {u : B.Alg}
    (hω : ω 1 = 1) (hu : star u * u = 1) :
    B.resolventState ω (ω.gnsStarAlgHom u) 1 = 1 := by
  let v : ω.GNS := ω.gnsStarAlgHom u (gnsCyclicVector ω)
  have hden : ⟪v, v⟫_ℂ = 1 := by
    dsimp only [v]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star]
    change ⟪gnsCyclicVector ω,
      (ω.gnsStarAlgHom (star u) * ω.gnsStarAlgHom u) (gnsCyclicVector ω)⟫_ℂ = 1
    rw [← map_mul, hu, gns_expectation, hω]
  have h1 : B.resolventState ω (ω.gnsStarAlgHom u) 1 = (⟪v, v⟫_ℂ)⁻¹ * ⟪v, v⟫_ℂ := by
    change ⟪((‖v‖ : ℝ) : ℂ)⁻¹ • v, ω.gnsStarAlgHom 1 (((‖v‖ : ℝ) : ℂ)⁻¹ • v)⟫_ℂ = _
    rw [map_one, one_apply_eq_self, inner_smul_left, inner_smul_right, map_inv₀,
      Complex.conj_ofReal, ← mul_assoc, ← mul_inv, ← sq, inner_self_eq_norm_sq_to_K]
    rfl
  rw [h1, hden, inv_one, mul_one]

/-- Automorphism covariance of `resolventState` on algebraically represented operators. -/
theorem resolventState_gnsStarAlgHom_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
    (r : B.Alg) :
    B.resolventState (pullbackPosMap Φ.toStarAlgHom ω)
        ((pullbackPosMap Φ.toStarAlgHom ω).gnsStarAlgHom r) =
      pullbackPosMap Φ.toStarAlgHom (B.resolventState ω (ω.gnsStarAlgHom (Φ r))) := by
  have heval : ∀ (ψ : B.Alg →ₚ[ℂ] ℂ) (s a : B.Alg),
      B.resolventState ψ (ψ.gnsStarAlgHom s) a = (ψ (star s * s))⁻¹ * ψ (star s * a * s) := by
    intro ψ s a
    let v : ψ.GNS := ψ.gnsStarAlgHom s (gnsCyclicVector ψ)
    have h1 : B.resolventState ψ (ψ.gnsStarAlgHom s) a =
        (⟪v, v⟫_ℂ)⁻¹ * ⟪v, ψ.gnsStarAlgHom a v⟫_ℂ := by
      change ⟪((‖v‖ : ℝ) : ℂ)⁻¹ • v, ψ.gnsStarAlgHom a (((‖v‖ : ℝ) : ℂ)⁻¹ • v)⟫_ℂ = _
      rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        ← mul_assoc, ← mul_inv, ← sq, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hden : ⟪v, v⟫_ℂ = ψ (star s * s) := by
      dsimp only [v]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star]
      change ⟪gnsCyclicVector ψ,
        (ψ.gnsStarAlgHom (star s) * ψ.gnsStarAlgHom s) (gnsCyclicVector ψ)⟫_ℂ = ψ (star s * s)
      rw [← map_mul, gns_expectation]
    have hnum : ⟪v, ψ.gnsStarAlgHom a v⟫_ℂ = ψ (star s * a * s) := by
      dsimp only [v]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star]
      change ⟪gnsCyclicVector ψ,
        (ψ.gnsStarAlgHom (star s) * ψ.gnsStarAlgHom a * ψ.gnsStarAlgHom s)
          (gnsCyclicVector ψ)⟫_ℂ = ψ (star s * a * s)
      rw [← map_mul, ← map_mul, gns_expectation]
    rw [h1, hden, hnum]
  ext a
  simp only [heval, pullbackPosMap_apply, StarAlgEquiv.toStarAlgHom_apply, map_mul, map_star]

/-- `B` admits an RG-fixed asymmetric state `ω`, an excited state `ψ`, a non-surjective scale
endomorphism `α`, a coarse-graining left inverse `E`, a transfer operator `T`, and a projection `P`
such that `spectralDim T P` increases and `modularBeta P` decreases between `ω` and `ψ`. -/
theorem exists_scale_endomorphism_spectral_dim_flow_witness :
    ∃ (ω ψ : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (E : B.Alg →ₚ[ℂ] B.Alg)
      (T : B.Alg →L[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ ψ 1 = 1 ∧
      ¬ Function.Surjective α ∧
      E 1 = 1 ∧ posMapEndComp E (starAlgHomPosMap α) = starAlgHomPosMap (StarAlgHom.id ℂ B.Alg) ∧
      B.rgPullback E ω = ω ∧
      1 < (ω (T 1)).re ∧ (ψ (T 1)).re = (ω (T 1)).re ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      0 < B.spectralDim T P ω ∧
      B.spectralDim T P ω < B.spectralDim T P ψ ∧
      0 < B.modularBeta P ψ ∧
      B.modularBeta P ψ < B.modularBeta P ω := by
  rcases B.exists_asymmetric_rg_flow_witness with
    ⟨ω, _, α, E, T₀, P, hω1, _, _, hα_ns, hE1, hE_left, _, hω_fix,
      hT₀_ω, hP, hP0, hP1, hωP_pos, hωP_lt, _, _, _⟩
  let T : B.Alg →L[ℂ] B.Alg := ((ω (T₀ 1)).re : ℂ) • (1 : B.Alg →L[ℂ] B.Alg)
  have hT_ω : (ω (T 1)).re = (ω (T₀ 1)).re := by
    change (ω (((ω (T₀ 1)).re : ℂ) • (1 : B.Alg))).re = (ω (T₀ 1)).re
    rw [map_smul, hω1, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hT_gt : 1 < (ω (T 1)).re := by rwa [hT_ω]
  have hωP_ne : ω P ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
  have hQ : IsProjection (1 - P) := hP.complement
  have hωQ_pos : 0 < (ω (1 - P)).re := lt_trans hωP_pos hωP_lt
  have hωQ_ne : ω (1 - P) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hωQ_pos; exact lt_irrefl 0 hωQ_pos
  have hP_nn : (0 : B.Alg) ≤ P := by rw [← hP.1]; exact star_mul_self_nonneg P
  have hQ_nn : (0 : B.Alg) ≤ 1 - P := by rw [← hQ.1]; exact star_mul_self_nonneg (1 - P)
  have hωP_re : ω P = ((ω P).re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg ω hP_nn)).2.symm])
  have hωQ_re : ω (1 - P) = ((ω (1 - P)).re : ℂ) := by
    have hQim := (Complex.le_def.mp (posMap_nonneg ω hQ_nn)).2
    exact Complex.ext rfl (by simpa [Complex.ofReal_im] using hQim.symm)
  have hsum_re : (ω P).re + (ω (1 - P)).re = 1 := by
    have h : ω P + ω (1 - P) = 1 := by rw [← map_add, add_sub_cancel, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re h
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hQsq : (1 - P) * (1 - P) = 1 - P := by simpa only [hQ.2.star_eq] using hQ.1
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPsq, sub_self]
  let wP : ℝ := ((ω P).re + 1 / 2) / 2
  let wQ : ℝ := 1 - wP
  have hwP_gt : (ω P).re < wP := by dsimp only [wP]; linarith
  have hwP_lt_half : wP < 1 / 2 := by dsimp only [wP]; linarith
  have hwP_pos : 0 < wP := lt_trans hωP_pos hwP_gt
  have hwQ_pos : 0 < wQ := by dsimp only [wQ]; linarith
  let cP : ℝ := wP * (ω P).re⁻¹
  let cQ : ℝ := wQ * (ω (1 - P)).re⁻¹
  have hcP_pos : 0 < cP := mul_pos hwP_pos (inv_pos.mpr hωP_pos)
  have hcQ_pos : 0 < cQ := mul_pos hwQ_pos (inv_pos.mpr hωQ_pos)
  let ψ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ (cP : ℂ) * ω (P * x * P) + (cQ : ℂ) * ω ((1 - P) * x * (1 - P))
          map_add' := fun x y ↦ by simp only [mul_add, add_mul, map_add]; ring
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := fun x y hxy ↦ by
        have hconj : ∀ (R : B.Alg), IsProjection R → ∀ p : B.Alg,
            p ∈ AddSubmonoid.closure (Set.range fun a : B.Alg ↦ star a * a) →
            (0 : B.Alg) ≤ R * p * R := fun R hR p hp ↦ by
          induction hp using AddSubmonoid.closure_induction with
          | mem _ ha =>
            rcases ha with ⟨a, rfl⟩
            have heq : R * (star a * a) * R = star (a * R) * (a * R) := by
              rw [star_mul, hR.2.star_eq]; simp only [mul_assoc]
            rw [heq]; exact star_mul_self_nonneg _
          | zero => simp
          | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_nonneg ha hb
        have hscale : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → (0 : ℂ) ≤ z → (0 : ℂ) ≤ (r : ℂ) * z := by
          intro r z hr hz
          rw [Complex.le_def] at hz ⊢
          exact ⟨by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                    exact mul_nonneg hr hz.1,
                 by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
                      ← hz.2, Complex.zero_im, mul_zero]⟩
        rw [StarOrderedRing.le_iff] at hxy
        rcases hxy with ⟨p, hp, rfl⟩
        change (cP : ℂ) * ω (P * x * P) + (cQ : ℂ) * ω ((1 - P) * x * (1 - P)) ≤
          (cP : ℂ) * ω (P * (x + p) * P) + (cQ : ℂ) * ω ((1 - P) * (x + p) * (1 - P))
        have hsplit :
            (cP : ℂ) * ω (P * (x + p) * P) + (cQ : ℂ) * ω ((1 - P) * (x + p) * (1 - P)) =
            ((cP : ℂ) * ω (P * x * P) + (cQ : ℂ) * ω ((1 - P) * x * (1 - P))) +
              ((cP : ℂ) * ω (P * p * P) + (cQ : ℂ) * ω ((1 - P) * p * (1 - P))) := by
          simp only [mul_add, add_mul, map_add]; ring
        rw [hsplit]
        exact le_add_of_nonneg_right (add_nonneg
          (hscale cP _ hcP_pos.le (posMap_nonneg ω (hconj P hP p hp)))
          (hscale cQ _ hcQ_pos.le (posMap_nonneg ω (hconj (1 - P) hQ p hp)))) }
  have hcP_mul : (cP : ℂ) * ω P = (wP : ℂ) := by
    rw [hωP_re, ← Complex.ofReal_mul]
    congr 1; dsimp only [cP]; field_simp [hωP_pos.ne']
  have hcQ_mul : (cQ : ℂ) * ω (1 - P) = (wQ : ℂ) := by
    rw [hωQ_re, ← Complex.ofReal_mul]
    congr 1; dsimp only [cQ]; field_simp [hωQ_pos.ne']
  have hψ1 : ψ 1 = 1 := by
    change (cP : ℂ) * ω (P * 1 * P) + (cQ : ℂ) * ω ((1 - P) * 1 * (1 - P)) = 1
    rw [mul_one, mul_one, hPsq, hQsq, hcP_mul, hcQ_mul,
      ← Complex.ofReal_add]
    simp [wQ]
  have hψP : ψ P = (wP : ℂ) := by
    change (cP : ℂ) * ω (P * P * P) + (cQ : ℂ) * ω ((1 - P) * P * (1 - P)) = (wP : ℂ)
    rw [hPsq, hPsq, hQP, zero_mul, map_zero, mul_zero, add_zero, hcP_mul]
  have hψP_re : (ψ P).re = wP := by rw [hψP, Complex.ofReal_re]
  have hψQ_re : (ψ (1 - P)).re = wQ := by
    have h : ψ P + ψ (1 - P) = 1 := by rw [← map_add, add_sub_cancel, hψ1]
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, hψP_re] at hre
    dsimp only [wQ]; linarith
  have hψ_ord : (ψ P).re < (ψ (1 - P)).re := by rw [hψP_re, hψQ_re]; dsimp only [wQ]; linarith
  have hT_eq : (ψ (T 1)).re = (ω (T 1)).re := by
    change (ψ (((ω (T₀ 1)).re : ℂ) • (1 : B.Alg))).re = (ω (T 1)).re
    rw [map_smul, hψ1, smul_eq_mul, mul_one, Complex.ofReal_re, hT_ω]
  exact ⟨ω, ψ, α, E, T, P, hω1, hψ1, hα_ns, hE1, hE_left, hω_fix, hT_gt, hT_eq, hP, hP0, hP1,
    B.spectralDim_pos hT_gt hωP_pos hωP_lt,
    B.spectralDim_strictMono_of_weight_lt hT_gt hT_eq hω1 hψ1 hωP_pos (by rwa [hψP_re]) hψ_ord,
    B.modularBeta_pos (by rwa [hψP_re]) hψ_ord,
    B.modularBeta_strictAnti_of_weight_lt hω1 hψ1 hωP_pos (by rwa [hψP_re]) hψ_ord⟩

end SpectralThermodynamics

section SpectralGapTriple

/-- `B` admits an asymmetric RG-fixed state `ω`, a projection `P`, and a spectral-gap GNS triple
`(P_Ω, R_D, C_P)` on `ω.GNS` with self-adjoint injective `R_D`, `R_D Ω_ω = Ω_ω`,
`resolventState ω R_D = ω`, `‖R_D‖ = 1`, `R_D.comp P_Ω = P_Ω`, and bounded commutator
`(R_D.comp C_P).comp R_D = -gnsComm ω R_D P`. -/
theorem exists_gns_spectral_gap_triple_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (E : B.Alg →ₚ[ℂ] B.Alg)
      (T : B.Alg →L[ℂ] B.Alg) (P : B.Alg) (P_Ω R_D C_P : ω.GNS →L[ℂ] ω.GNS),
      ω 1 = 1 ∧
      ¬ Function.Surjective α ∧
      E 1 = 1 ∧ posMapEndComp E (starAlgHomPosMap α) = starAlgHomPosMap (StarAlgHom.id ℂ B.Alg) ∧
      B.rgPullback E ω = ω ∧
      1 < (ω (T 1)).re ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      0 < (ω P).re ∧ (ω P).re < (ω (1 - P)).re ∧ (ω (1 - P)).re < 1 ∧
      (star P_Ω).comp P_Ω = P_Ω ∧ IsSelfAdjoint P_Ω ∧ P_Ω (gnsCyclicVector ω) = gnsCyclicVector ω ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧
      R_D (gnsCyclicVector ω) = gnsCyclicVector ω ∧
      B.resolventState ω R_D = ω ∧ ‖R_D‖ = 1 ∧ R_D.comp P_Ω = P_Ω ∧
      (R_D.comp C_P).comp R_D = -B.gnsComm ω R_D P := by
  rcases B.exists_asymmetric_rg_flow_witness with
    ⟨ω, _, α, E, T, P, hω1, _, _, hα_ns, hE1, hE_left, _, hω_fix,
      hT_norm, hP, hP0, hP1, hωP_pos, hωP_lt, hωQ_lt, _, _⟩
  let u : B.Alg := (2 : ℂ) • P - 1
  have hu_star : star u = u := by
    dsimp only [u]
    rw [star_sub, star_smul, star_one, hP.2.star_eq]
    simp
  have hu_sq : star u * u = 1 := by
    rw [hu_star]; dsimp only [u]
    have hPP : P * P = P := (show P * P = P by simpa only [hP.2.star_eq] using hP.1)
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hPP, smul_smul]
    norm_num
    rw [show (4 : ℂ) • P - (2 : ℂ) • P - ((2 : ℂ) • P - 1) =
        ((4 : ℂ) - 2 - 2) • P + 1 by module]
    norm_num
  rcases exists_gns_spectral_gap_inner_fluctuation (ω := ω) (P := P) (u := u)
      hω1 hP.1 hP.2 hωP_pos hωP_lt hu_star hu_sq with
    ⟨P_Ω, R_D, _, _, _, C, hPΩ_i, hPΩ_s, hPΩ_Ω, hRD_sa, hRD_inj, hRD_Ω, hRD_n, hRD_PΩ,
      hC_id, _⟩
  have hRD_st : B.resolventState ω R_D = ω := by
    change R_D (gnsCyclicVector ω) = gnsCyclicVector ω at hRD_Ω
    ext a
    change ⟪((‖R_D (gnsCyclicVector ω)‖ : ℝ) : ℂ)⁻¹ • R_D (gnsCyclicVector ω),
      ω.gnsStarAlgHom a (((‖R_D (gnsCyclicVector ω)‖ : ℝ) : ℂ)⁻¹ • R_D (gnsCyclicVector ω))⟫_ℂ =
      ω a
    rw [hRD_Ω, gns_cyclicVector_norm_eq_one ω hω1, Complex.ofReal_one, inv_one, one_smul,
      gns_expectation ω a]
  exact ⟨ω, α, E, T, P, P_Ω, R_D, C P, hω1, hα_ns, hE1, hE_left, hω_fix, hT_norm, hP, hP0, hP1,
    hωP_pos, hωP_lt, hωQ_lt, hPΩ_i, hPΩ_s, hPΩ_Ω, hRD_sa, hRD_inj, hRD_Ω, hRD_st, hRD_n, hRD_PΩ,
    hC_id P⟩

end SpectralGapTriple

end BoundedSystem
