module

public import BoundedSystem.SpectralTriple

/-!
This module defines resolvent-form Connes inner fluctuations and constructs non-Abelian curved
inner fluctuations with resolvent-dressed state–geometry back-reaction on the full-GNS
`θ`-summable `(N, G)` spectral triple for any `BoundedSystem`:

- Resolvent-form Connes inner fluctuations (`connesFluctResolvent`) and inhomogeneous unitary gauge
  transformations (`connesGaugeTransform`) obeying the second resolvent identity, self-adjointness,
  `*-derivation` closure of bounded resolvent commutators, unitary gauge covariance
  `R_{D + A^u} = U R_{D + A} U*`, and `gnsIntertwiner` automorphism covariance.
- Pure-gauge unitary fluctuation invariance (`R_{D + U C_u} = U R_D U*`, `‖R_{D + U C_u}‖ = ‖R_D‖`)
  contrasted with a depth-2 non-Abelian curved Connes 1-form `A` having `⟪Ω_ω, A Ω_ω⟫.re < 0`,
  `‖R_D‖ < ‖R_{D + A}‖`, and unitary gauge covariance `R_{D + A^u} = U R_{D + A} U*`.
- Closed resolvent-dressed back-reaction (`ψ_A = resolventState ω R_{D + A}`) shifting branch
  weights, increasing `spectralDim`, lowering `modularBeta`, moving off the frozen-background RG
  fixed point, and selecting a distinct self-consistent IR fixed point `ω_A ≠ ω`
  (`exists_full_gns_inner_fluctuation_backreaction_witness`).
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

section InnerFluctuationLaws

/-- Resolvent-form Connes inner fluctuation `R_{D + A} = R_D ∘ (1 + A ∘ R_D)⁻¹` of a bounded
resolvent `R_D` by a bounded operator `A : ω.GNS →L[ℂ] ω.GNS`. -/
noncomputable def connesFluctResolvent (ω : B.Alg →ₚ[ℂ] ℂ)
    (R_D A : ω.GNS →L[ℂ] ω.GNS) : ω.GNS →L[ℂ] ω.GNS :=
  R_D.comp (Ring.inverse (1 + A.comp R_D))

/-- Inhomogeneous Connes unitary gauge transformation `A^u = U A U* + U [D, U*]` of a bounded inner
fluctuation `A` using `C_uStar = [D, U*]`. -/
noncomputable def connesGaugeTransform (ω : B.Alg →ₚ[ℂ] ℂ)
    (U C_uStar A : ω.GNS →L[ℂ] ω.GNS) : ω.GNS →L[ℂ] ω.GNS :=
  (U.comp A).comp (star U) + U.comp C_uStar

/-- Zero fluctuation leaves `connesFluctResolvent` invariant on algebraically represented
resolvents. -/
theorem connesFluctResolvent_gnsStarAlgHom_zero (ω : B.Alg →ₚ[ℂ] ℂ) (r : B.Alg) :
    B.connesFluctResolvent ω (ω.gnsStarAlgHom r) 0 = ω.gnsStarAlgHom r := by
  change ω.gnsStarAlgHom r * Ring.inverse (1 + 0 * ω.gnsStarAlgHom r) = ω.gnsStarAlgHom r
  rw [zero_mul, add_zero, Ring.inverse_one, mul_one]

/-- Resolvent fluctuation laws (formula, self-adjointness, and right and left second resolvent
identities) for algebraically represented `R_D = π_ω(r)` and `A = π_ω(a)` with two-sided inverse `m`
for `1 + a * r`. -/
theorem connesFluctResolvent_gnsStarAlgHom_laws {ω : B.Alg →ₚ[ℂ] ℂ} {r a m : B.Alg}
    (hr : IsSelfAdjoint r) (ha : IsSelfAdjoint a)
    (hL : m * (1 + a * r) = 1) (hR : (1 + a * r) * m = 1) :
    let R_D := ω.gnsStarAlgHom r
    let A := ω.gnsStarAlgHom a
    let R_A := B.connesFluctResolvent ω R_D A
    R_A = ω.gnsStarAlgHom (r * m) ∧
    IsSelfAdjoint R_A ∧
    R_A - R_D = -((R_D.comp A).comp R_A) ∧
    R_A - R_D = -((R_A.comp A).comp R_D) := by
  let R_D := ω.gnsStarAlgHom r
  let A := ω.gnsStarAlgHom a
  let M := ω.gnsStarAlgHom m
  have hML : M * (1 + A * R_D) = 1 := by
    dsimp only [M, A, R_D]
    rw [← map_mul, ← map_one ω.gnsStarAlgHom, ← map_add, ← map_mul, hL, map_one]
  have hMR : (1 + A * R_D) * M = 1 := by
    dsimp only [M, A, R_D]
    rw [← map_mul, ← map_one ω.gnsStarAlgHom, ← map_add, ← map_mul, hR, map_one]
  have hu : Ring.inverse (1 + A.comp R_D) = M := by
    let u : (ω.GNS →L[ℂ] ω.GNS)ˣ := ⟨1 + A.comp R_D, M, hMR, hML⟩
    change Ring.inverse (u : ω.GNS →L[ℂ] ω.GNS) = (↑u⁻¹ : ω.GNS →L[ℂ] ω.GNS)
    exact Ring.inverse_unit u
  have hRA_eq : B.connesFluctResolvent ω R_D A = ω.gnsStarAlgHom (r * m) := by
    rw [connesFluctResolvent, hu]; exact (map_mul ω.gnsStarAlgHom r m).symm
  have hRD_sa : IsSelfAdjoint R_D := by
    change star (ω.gnsStarAlgHom r) = ω.gnsStarAlgHom r; rw [← map_star, hr.star_eq]
  have hA_sa : IsSelfAdjoint A := by
    change star (ω.gnsStarAlgHom a) = ω.gnsStarAlgHom a; rw [← map_star, ha.star_eq]
  have hRA_sa : IsSelfAdjoint (B.connesFluctResolvent ω R_D A) := by
    rw [connesFluctResolvent, hu]
    have hMstar : star M * (1 + R_D * A) = 1 := by
      have h := congrArg star hMR
      rw [star_mul, star_add, star_one, star_mul, hRD_sa.star_eq, hA_sa.star_eq] at h
      exact h
    have hsym : (1 + R_D * A) * (R_D * M) = R_D := by
      calc (1 + R_D * A) * (R_D * M) = R_D * ((1 + A * R_D) * M) := by
            rw [add_mul, one_mul, add_mul, one_mul, mul_add]; simp only [mul_assoc]
        _ = R_D := by rw [hMR, mul_one]
    have heq : star M * R_D = R_D * M := by
      calc star M * R_D = star M * ((1 + R_D * A) * (R_D * M)) := by rw [hsym]
        _ = (star M * (1 + R_D * A)) * (R_D * M) := by simp only [mul_assoc]
        _ = R_D * M := by rw [hMstar, one_mul]
    change star (R_D * M) = R_D * M
    rw [star_mul, hRD_sa.star_eq]; exact heq
  have hres_r : B.connesFluctResolvent ω R_D A - R_D =
      -((R_D.comp A).comp (B.connesFluctResolvent ω R_D A)) := by
    rw [connesFluctResolvent, hu]
    change R_D * M - R_D = -(R_D * A * (R_D * M))
    calc R_D * M - R_D = R_D * M - R_D * ((1 + A * R_D) * M) := by rw [hMR, mul_one]
      _ = -(R_D * A * (R_D * M)) := by
            rw [add_mul, one_mul, mul_add, sub_add_eq_sub_sub, sub_self, zero_sub]
            simp only [mul_assoc]
  have hres_l : B.connesFluctResolvent ω R_D A - R_D =
      -(((B.connesFluctResolvent ω R_D A).comp A).comp R_D) := by
    have h := congrArg star hres_r
    change star (B.connesFluctResolvent ω R_D A - R_D) =
      star (-(R_D * A * B.connesFluctResolvent ω R_D A)) at h
    rw [star_sub, star_neg, star_mul, star_mul, hRA_sa.star_eq, hRD_sa.star_eq, hA_sa.star_eq] at h
    exact h
  exact ⟨hRA_eq, hRA_sa, hres_r, hres_l⟩

/-- Unitary gauge covariance `R_{D + A^u} = U R_{D + A} U*` and `‖R_{D + A^u}‖ = ‖R_{D + A}‖` of
resolvent-form Connes inner fluctuations on algebraically represented operators. -/
theorem connesFluctResolvent_gnsStarAlgHom_gaugeTransform {ω : B.Alg →ₚ[ℂ] ℂ}
    {r a m u c_u c_uStar : B.Alg}
    (hL : m * (1 + a * r) = 1) (hR : (1 + a * r) * m = 1)
    (hu1 : star u * u = 1) (hu2 : u * star u = 1)
    (hleib : c_u * star u + u * c_uStar = 0)
    (hCu : r * c_u * r = u * r - r * u)
    (hCuStar : r * c_uStar * r = star u * r - r * star u) :
    let R_D := ω.gnsStarAlgHom r
    let A := ω.gnsStarAlgHom a
    let U := ω.gnsStarAlgHom u
    let C_uStar := ω.gnsStarAlgHom c_uStar
    B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_uStar A) =
      (U.comp (B.connesFluctResolvent ω R_D A)).comp (star U) ∧
    ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_uStar A)‖ =
      ‖B.connesFluctResolvent ω R_D A‖ :=
  gnsStarAlgHom_fluctResolvent_gaugeTransform hL hR hu1 hu2 hleib hCu hCuStar

/-- `*-derivation` closure of algebraic resolvent commutators under `+`, `-`, `*`, and `star`. -/
theorem resolventComm_gnsStarAlgHom_derivation {ω : B.Alg →ₚ[ℂ] ℂ} {r a b c_a c_b : B.Alg}
    (hr : IsSelfAdjoint r)
    (ha : r * c_a * r = a * r - r * a) (hb : r * c_b * r = b * r - r * b) :
    let R_D := ω.gnsStarAlgHom r
    let C_a := ω.gnsStarAlgHom c_a
    let C_b := ω.gnsStarAlgHom c_b
    (R_D.comp (C_a + C_b)).comp R_D = -B.gnsComm ω R_D (a + b) ∧
    (R_D.comp (C_a - C_b)).comp R_D = -B.gnsComm ω R_D (a - b) ∧
    (R_D.comp (C_a.comp (ω.gnsStarAlgHom b) + (ω.gnsStarAlgHom a).comp C_b)).comp R_D =
      -B.gnsComm ω R_D (a * b) ∧
    (R_D.comp (-star C_a)).comp R_D = -B.gnsComm ω R_D (star a) := by
  have h1 : r * (c_a + c_b) * r = -(r * (a + b) - (a + b) * r) := by
    rw [mul_add, add_mul, ha, hb, add_mul, mul_add]; abel
  have h2 : r * (c_a - c_b) * r = -(r * (a - b) - (a - b) * r) := by
    rw [mul_sub, sub_mul, ha, hb, sub_mul, mul_sub]; abel
  have h3 : r * (c_a * b + a * c_b) * r = -(r * (a * b) - (a * b) * r) := by
    have hb' : b * r = r * b + r * c_b * r := by rw [hb]; abel
    calc r * (c_a * b + a * c_b) * r
        = r * c_a * (b * r) + r * a * c_b * r := by rw [mul_add, add_mul]; simp only [mul_assoc]
      _ = r * c_a * (r * b + r * c_b * r) + r * a * c_b * r := by rw [hb']
      _ = (r * c_a * r) * b + (r * c_a * r) * c_b * r + r * a * c_b * r := by
            rw [mul_add]; simp only [mul_assoc]
      _ = (a * r - r * a) * b + (a * r - r * a) * c_b * r + r * a * c_b * r := by rw [ha]
      _ = a * r * b - r * a * b + a * (r * c_b * r) := by
            rw [sub_mul, sub_mul, sub_mul]; simp only [mul_assoc]; abel
      _ = a * r * b - r * a * b + a * (b * r - r * b) := by rw [hb]
      _ = -(r * (a * b) - (a * b) * r) := by rw [mul_sub]; simp only [mul_assoc]; abel
  have h4 : r * (-star c_a) * r = -(r * star a - star a * r) := by
    have h := congrArg star ha
    rw [star_mul, star_mul, star_sub, star_mul, star_mul, hr.star_eq] at h
    calc r * (-star c_a) * r = -(r * (star c_a * r)) := by rw [mul_neg, neg_mul, mul_assoc]
      _ = -(r * star a - star a * r) := by rw [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg ω.gnsStarAlgHom h1
    simpa only [gnsComm, map_mul, map_add, map_sub, map_neg, ContinuousLinearMap.mul_def] using h
  · have h := congrArg ω.gnsStarAlgHom h2
    simpa only [gnsComm, map_mul, map_sub, map_neg, ContinuousLinearMap.mul_def] using h
  · have h := congrArg ω.gnsStarAlgHom h3
    simpa only [gnsComm, map_mul, map_add, map_sub, map_neg, ContinuousLinearMap.mul_def] using h
  · have h := congrArg ω.gnsStarAlgHom h4
    simpa only [gnsComm, map_mul, map_sub, map_neg, map_star, ContinuousLinearMap.mul_def] using h

/-- Automorphism covariance of `connesFluctResolvent` on algebraically represented operators. -/
theorem connesFluctResolvent_gnsStarAlgHom_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
    {r a m : B.Alg} (hL : m * (1 + a * r) = 1) (hR : (1 + a * r) * m = 1)
    (ξ : (pullbackPosMap Φ.toStarAlgHom ω).GNS) :
    gnsIntertwiner Φ ω
        (B.connesFluctResolvent (pullbackPosMap Φ.toStarAlgHom ω)
          ((pullbackPosMap Φ.toStarAlgHom ω).gnsStarAlgHom r)
          ((pullbackPosMap Φ.toStarAlgHom ω).gnsStarAlgHom a) ξ) =
      B.connesFluctResolvent ω (ω.gnsStarAlgHom (Φ r)) (ω.gnsStarAlgHom (Φ a))
        (gnsIntertwiner Φ ω ξ) := by
  have hinv_eq : ∀ {φ : B.Alg →ₚ[ℂ] ℂ} {r' a' m' : B.Alg},
      m' * (1 + a' * r') = 1 → (1 + a' * r') * m' = 1 →
      B.connesFluctResolvent φ (φ.gnsStarAlgHom r') (φ.gnsStarAlgHom a') =
        φ.gnsStarAlgHom (r' * m') := by
    intro φ r' a' m' hL' hR'
    have hML : φ.gnsStarAlgHom m' * (1 + φ.gnsStarAlgHom a' * φ.gnsStarAlgHom r') = 1 := by
      rw [← map_mul, ← map_one φ.gnsStarAlgHom, ← map_add, ← map_mul, hL', map_one]
    have hMR : (1 + φ.gnsStarAlgHom a' * φ.gnsStarAlgHom r') * φ.gnsStarAlgHom m' = 1 := by
      rw [← map_mul, ← map_one φ.gnsStarAlgHom, ← map_add, ← map_mul, hR', map_one]
    have hu : Ring.inverse (1 + (φ.gnsStarAlgHom a').comp (φ.gnsStarAlgHom r')) =
        φ.gnsStarAlgHom m' := by
      let u : (φ.GNS →L[ℂ] φ.GNS)ˣ :=
        ⟨1 + (φ.gnsStarAlgHom a').comp (φ.gnsStarAlgHom r'), φ.gnsStarAlgHom m', hMR, hML⟩
      change Ring.inverse (u : φ.GNS →L[ℂ] φ.GNS) = (↑u⁻¹ : φ.GNS →L[ℂ] φ.GNS)
      exact Ring.inverse_unit u
    rw [connesFluctResolvent, hu]; exact (map_mul φ.gnsStarAlgHom r' m').symm
  have hLΦ : Φ m * (1 + Φ a * Φ r) = 1 := by
    rw [← map_mul, ← map_one Φ, ← map_add, ← map_mul, hL, map_one]
  have hRΦ : (1 + Φ a * Φ r) * Φ m = 1 := by
    rw [← map_mul, ← map_one Φ, ← map_add, ← map_mul, hR, map_one]
  rw [hinv_eq hL hR, hinv_eq hLΦ hRΦ, ← map_mul Φ, gnsIntertwiner_intertwines]

end InnerFluctuationLaws

section InnerFluctuationsAndBackReaction

/-- Every `BoundedSystem` admits an asymmetric RG-fixed state `ω` and full-GNS `(N, G)` spectral
triple `(R_D, C_s₁, C_s₂, ...)` carrying a depth-1 pure-gauge unitary fluctuation `A_pg = U C_u`
(`‖R_{D + U C_u}‖ = ‖R_D‖ = 1`), a depth-2 non-Abelian curved Connes 1-form `A` with negative vacuum
coupling `⟪Ω_ω, A Ω_ω⟫.re < 0`, `‖R_D‖ < ‖R_{D + A}‖`, and unitary gauge covariance
`R_{D + A^u} = U R_{D + A} U*`, and a resolvent-dressed state `ψ_A = resolventState ω R_{D + A}`
shifting branch weights (`ω(P₁) < ψ_A(P₁) < ψ_A(P₂) < ω(P₂)`), increasing `spectralDim`, lowering
`modularBeta`, leaving the frozen-background fixed point, and selecting a distinct self-consistent
IR fixed point `ω_A ≠ ω`. -/
theorem exists_full_gns_inner_fluctuation_backreaction_witness :
    ∃ (s₁ s₂ u X Y : B.Alg) (ω ψ_A ω_A : B.Alg →ₚ[ℂ] ℂ)
      (Q₀₀ Q₁₀ Q₁₁ Q₁m₁ Q₂₀ R_D R_A U C_s₁ C_s₂ C_s₁Star C_s₂Star C_u C_X C_Y A M :
        ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤ ∧
      ω 1 = 1 ∧
      B.selfConsistentRG s₁ s₂ ω = ω ∧
      B.scaleShiftPullback s₁ s₂ ω = ω ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      (ω (s₂ * star s₂)).re < 1 ∧
      IsSelfAdjoint R_D ∧
      Function.Injective R_D ∧
      ¬ Function.Surjective R_D ∧
      R_D (gnsCyclicVector ω) = gnsCyclicVector ω ∧
      B.resolventState ω R_D = ω ∧
      ‖R_D‖ = 1 ∧
      (R_D.comp C_s₁).comp R_D = -B.gnsComm ω R_D s₁ ∧
      (R_D.comp C_s₂).comp R_D = -B.gnsComm ω R_D s₂ ∧
      (R_D.comp C_s₁Star).comp R_D = -B.gnsComm ω R_D (star s₁) ∧
      (R_D.comp C_s₂Star).comp R_D = -B.gnsComm ω R_D (star s₂) ∧
      C_s₁Star = -star C_s₁ ∧ C_s₂Star = -star C_s₂ ∧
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
                H_t (ω.gnsStarAlgHom b (gnsCyclicVector ω))⟫_ℂ).re ≤ (τ_t 1).re)) ∧
      u = s₁ * star s₂ + s₂ * star s₁ ∧
      star u = u ∧ u * u = 1 ∧
      U = ω.gnsStarAlgHom u ∧
      (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      (R_D.comp C_u).comp R_D = -B.gnsComm ω R_D u ∧
      B.connesFluctResolvent ω R_D (U.comp C_u) = (U.comp R_D).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (U.comp C_u)‖ = ‖R_D‖ ∧
      X = s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁ ∧
      Y = Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁) ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      (R_D.comp C_X).comp R_D = -B.gnsComm ω R_D X ∧
      (R_D.comp C_Y).comp R_D = -B.gnsComm ω R_D Y ∧
      IsSelfAdjoint A ∧
      M.comp (1 + A.comp R_D) = 1 ∧
      (1 + A.comp R_D).comp M = 1 ∧
      R_A = B.connesFluctResolvent ω R_D A ∧
      IsSelfAdjoint R_A ∧
      Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A).comp R_A) ∧
      R_A - R_D = -((R_A.comp A).comp R_D) ∧
      (⟪gnsCyclicVector ω, A (gnsCyclicVector ω)⟫_ℂ).re < 0 ∧
      ‖R_D‖ < ‖R_A‖ ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A) =
        (U.comp R_A).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A)‖ = ‖R_A‖ ∧
      ψ_A = B.resolventState ω R_A ∧
      ψ_A 1 = 1 ∧
      (ω (s₁ * star s₁)).re < (ψ_A (s₁ * star s₁)).re ∧
      (ψ_A (s₁ * star s₁)).re < (ψ_A (s₂ * star s₂)).re ∧
      (ψ_A (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
      0 < B.spectralDim s₁ s₂ ω ∧
      B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ_A ∧
      0 < B.modularBeta s₁ s₂ ψ_A ∧
      B.modularBeta s₁ s₂ ψ_A < B.modularBeta s₁ s₂ ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ_A ≠ ψ_A ∧
      ω_A 1 = 1 ∧
      B.selfConsistentRG s₁ s₂ ω_A = ω_A ∧
      B.scaleShiftPullback s₁ s₂ ω_A = ω_A ∧
      ω_A ≠ ω ∧
      ω_A (s₁ * star s₁) = ψ_A (s₁ * star s₁) ∧
      ω_A (s₂ * star s₂) = ψ_A (s₂ * star s₂) ∧
      B.spectralDim s₁ s₂ ω_A = B.spectralDim s₁ s₂ ψ_A ∧
      B.modularBeta s₁ s₂ ω_A = B.modularBeta s₁ s₂ ψ_A ∧
      B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ω_A ∧
      B.modularBeta s₁ s₂ ω_A < B.modularBeta s₁ s₂ ω := by
  rcases B.exists_full_gns_theta_summable_spectral_triple_witness with
    ⟨s₁, s₂, ω, Q₀₀, Q₁₀, Q₁₁, Q₁m₁, Q₂₀, R_D, C_s₁, C_s₂, C_s₁Star, C_s₂Star,
      h1, h2, hsum, hgen, hω1, hωsc, hωsh, hw1_pos, hw1_lt_w2, hw2_lt1,
      _, _, hQ10_idem, _, _, _, _, _, hQ20_idem, _, _, _, _, _, _, _, _, _, _, _,
      hRD_sa, hRD_inj, hRD_not_surj, hRD_Ω, hRD_state, hRD_norm,
      _, hRD_Q10_quad, hRD_Q20_quad, hμ2_pos, hμ2_lt_μ1sq, hμ1sq_eq, _, _, _, _, _,
      hQ00_spec, hP1_Q01, hQ20_eR, hQ20_eRstar,
      hCs₁_id, hCs₂_id, hCs₁Star_id, hCs₂Star_id, hCs₁Star_eq, hCs₂Star_eq,
      hCs₁_ne0, hCs₂_ne0, hCs₁Star_ne0, hCs₂Star_ne0, htheta⟩
  rcases B.weighted_pair_kms h1 h2 hsum hωsc with ⟨hωc11, _, _, _, _, _, _, _⟩
  rcases exists_full_gns_inner_fluctuation_perturbation h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hw2_lt1
      hωc11 hQ10_idem hQ20_idem hRD_sa hRD_inj hRD_Ω hRD_norm hRD_Q10_quad hRD_Q20_quad
      hμ2_pos hμ2_lt_μ1sq hμ1sq_eq hQ00_spec hP1_Q01 hQ20_eR hQ20_eRstar
      hCs₁_id hCs₂_id hCs₁Star_id hCs₂Star_id with
    ⟨u, X, Y, R_A, U, C_u, C_X, C_Y, A, M,
      hu_eq, hu_star, hu_sq, hU_eq, hU1, hU2, hCu_id, hpg1, hpg2,
      hX_eq, hY_eq, hX_sa, hY_sa, hC_X, hC_Y, hA_sa, hM_L, hM_R, hRA_eq, hRA_sa, hRA_inj,
      hres_r, hres_l, hA_vac_neg, hRD_lt_RA, hgauge1, hgauge2,
      hψA1, hψA_p1_gt, hψA_p1_lt_p2, hψA_p2_lt⟩
  let ψ_A : B.Alg →ₚ[ℂ] ℂ := B.resolventState ω R_A
  change ψ_A 1 = 1 at hψA1
  change (ω (s₁ * star s₁)).re < (ψ_A (s₁ * star s₁)).re at hψA_p1_gt
  change (ψ_A (s₁ * star s₁)).re < (ψ_A (s₂ * star s₂)).re at hψA_p1_lt_p2
  change (ψ_A (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re at hψA_p2_lt
  have hψA_p1_pos : 0 < (ψ_A (s₁ * star s₁)).re := lt_trans hw1_pos hψA_p1_gt
  have hψA_p2_pos : 0 < (ψ_A (s₂ * star s₂)).re := lt_trans hψA_p1_pos hψA_p1_lt_p2
  have hβ_lt : B.modularBeta s₁ s₂ ψ_A < B.modularBeta s₁ s₂ ω :=
    B.modularBeta_strictAnti_of_weight_lt hsum hω1 hψA1 hw1_pos hψA_p1_gt hψA_p1_lt_p2
  have hβ_ψA_pos : 0 < B.modularBeta s₁ s₂ ψ_A :=
    B.modularBeta_pos hψA_p1_pos hψA_p1_lt_p2
  have hdim_lt : B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ_A :=
    B.spectralDim_strictMono_of_weight_lt h1 h2 hsum hω1 hψA1 hw1_pos hψA_p1_gt hψA_p1_lt_p2
  have hdim_ω_pos : 0 < B.spectralDim s₁ s₂ ω :=
    B.spectralDim_pos h1 h2 hsum hw1_pos hw1_lt_w2
  have h21 : star s₂ * s₁ = 0 := by
    have hP1 : (s₁ * star s₁) * (s₁ * star s₁) = s₁ * star s₁ := by
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    have hprod : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
      have h := congrArg (fun x ↦ (s₁ * star s₁) * x) hsum
      rw [mul_add, mul_one, hP1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    have h12 : star s₁ * s₂ = 0 := by
      calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
            rw [h1, h2, one_mul, mul_one]
        _ = star s₁ * ((s₁ * star s₁) * (s₂ * star s₂)) * s₂ := by simp only [mul_assoc]
        _ = 0 := by rw [hprod, mul_zero, zero_mul]
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  have hnot_frozen : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ_A ≠ ψ_A := by
    intro hfix
    have hval := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ (φ (s₁ * star s₁)).re) hfix
    have hL : B.weightedCoarseMap s₁ s₂ ω (s₁ * star s₁) = ω (s₁ * star s₁) • (1 : B.Alg) := by
      rw [weightedCoarseMap_apply]
      have ha : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
        calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = 1 := by rw [h1, mul_one]
      have hb : star s₂ * (s₁ * star s₁) * s₂ = 0 := by
        calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul]
      rw [ha, hb, smul_zero, add_zero]
    rw [rgPullback_apply, hL, map_smul, hψA1, smul_eq_mul, mul_one] at hval
    linarith only [hval, hψA_p1_gt]
  rcases B.exists_unique_selfConsistentRG_ir_fixed_state h1 h2 hsum hgen hψA1
      hψA_p1_pos hψA_p2_pos with ⟨ω_A, ⟨hωA1, hωA_p1, hωA_p2, hωA_sc⟩, _⟩
  have hωA_ne : ω_A ≠ ω := fun heq ↦ by
    have h := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ (φ (s₁ * star s₁)).re) heq
    rw [hωA_p1] at h; linarith only [h, hψA_p1_gt]
  have hωA_dim : B.spectralDim s₁ s₂ ω_A = B.spectralDim s₁ s₂ ψ_A := by
    simp only [spectralDim, hωA_p1, hωA_p2]
  have hωA_β : B.modularBeta s₁ s₂ ω_A = B.modularBeta s₁ s₂ ψ_A := by
    simp only [modularBeta, hωA_p1, hωA_p2]
  exact ⟨s₁, s₂, u, X, Y, ω, ψ_A, ω_A, Q₀₀, Q₁₀, Q₁₁, Q₁m₁, Q₂₀, R_D, R_A, U,
    C_s₁, C_s₂, C_s₁Star, C_s₂Star, C_u, C_X, C_Y, A, M,
    h1, h2, hsum, hgen, hω1, hωsc, hωsh, hw1_pos, hw1_lt_w2, hw2_lt1,
    hRD_sa, hRD_inj, hRD_not_surj, hRD_Ω, hRD_state, hRD_norm,
    hCs₁_id, hCs₂_id, hCs₁Star_id, hCs₂Star_id, hCs₁Star_eq, hCs₂Star_eq,
    hCs₁_ne0, hCs₂_ne0, hCs₁Star_ne0, hCs₂Star_ne0, htheta,
    hu_eq, hu_star, hu_sq, hU_eq, hU1, hU2, hCu_id, hpg1, hpg2,
    hX_eq, hY_eq, hX_sa, hY_sa, hC_X, hC_Y,
    hA_sa, hM_L, hM_R, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hA_vac_neg, hRD_lt_RA,
    hgauge1, hgauge2,
    rfl, hψA1, hψA_p1_gt, hψA_p1_lt_p2, hψA_p2_lt,
    hdim_ω_pos, hdim_lt, hβ_ψA_pos, hβ_lt, hnot_frozen,
    hωA1, hωA_sc, B.scaleShiftPullback_fixed_of_rgFixed h1 h2 hsum hωA1 hωA_sc,
    hωA_ne, hωA_p1, hωA_p2, hωA_dim, hωA_β,
    by rwa [hωA_dim], by rwa [hωA_β]⟩

end InnerFluctuationsAndBackReaction

end BoundedSystem
