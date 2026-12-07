module

public import BoundedSystem.Entropy
public import BoundedSystem.SpectralTriple

/-!
This module defines resolvent-form Connes inner fluctuations, a `ℤ₂`-invariant Higgs double-well
potential, and a projection free-energy variational principle, and constructs non-Abelian gauge
plus charged Higgs inner fluctuations with direct trace-class heat-kernel spectral-action response
and state–geometry back-reaction on the full-GNS `θ`-summable `(N, G)` spectral triple for any
`BoundedSystem`:

- Resolvent-form Connes inner fluctuations (`connesFluctResolvent`), inhomogeneous unitary gauge
  transformations (`connesGaugeTransform`), GNS anticommutators (`gnsAnticomm`), and the
  `ℤ₂`-invariant Higgs double-well potential (`higgsPotential`) obeying the second resolvent
  identity, self-adjointness, `*-derivation` closure of bounded resolvent commutators, unitary gauge
  covariance `R_{D + A^u} = U R_{D + A} U*`, additive covariance of Higgs fluctuations
  (`connesGaugeTransform_gnsStarAlgHom_add`), odd-fluctuation parity conjugation
  (`connesFluctResolvent_gnsStarAlgHom_odd_conj`, `higgsPotential_gnsStarAlgHom_odd_symm`,
  `resolventState_gnsStarAlgHom_odd_neg`), and `gnsIntertwiner` automorphism covariance.
- Internal projection free-energy functional `projectionFreeEnergy` (built directly from
  `projectionEntropy` on arbitrary projections `P`, with `scaledBranchModHam s₁ h` set by an
  arbitrary nonzero internal element `h : B.Alg`) characterizing the minimizer on any nontrivial
  projection (`exists_projectionFreeEnergy_minimizer`) and the unique `selfConsistentRG`-fixed
  asymmetric Powers minimizer for any generating Cuntz pair
  (`exists_unique_scaled_freeEnergy_minimizer_powers_state`).
- Pure-gauge unitary fluctuation invariance (`R_{D + U C_u} = U R_D U*`, `‖R_{D + U C_u}‖ = ‖R_D‖`)
  contrasted with a depth-2 non-Abelian curved Connes 1-form `A` having `⟪Ω_ω, A Ω_ω⟫.re < 0`,
  `‖R_D‖ < ‖R_{D + A}‖`, and unitary gauge covariance `R_{D + A^u} = U R_{D + A} U*`, together with
  closed resolvent-dressed back-reaction (`exists_full_gns_inner_fluctuation_backreaction_witness`).
- Unified `k = 0` gauge and charged `k = ±1` NCG Higgs inner fluctuations on the free-energy
  selected Powers state `ω` for any nonzero `h : B.Alg`, carrying `ℤ₂`-invariant spontaneous
  symmetry breaking for `±Φ` (with `V(0) > 0`, `V(±Φ) = 0`, and opposite nonzero odd-element
  expectations), the operator square bound `R_A* R_A = M* R_D^2 M ≤ ‖M‖² R_D²`, and direct finite
  trace functionals `τ_A_true`, `τ_tot_true` (together with their unitary gauge transforms
  `τ_Au_true`, `τ_totu_true`, operator-trace localization, IR upper bounds, and non-proportionality
  to `ω`) for `H_A` and `H_tot` on all of `ω.GNS`
  (`exists_full_gns_higgs_and_heat_action_witness`).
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

/-- Adding an algebraically represented fluctuation `φ` (such as a Higgs scalar 1-form) shifts
`connesGaugeTransform` by unitary conjugation `U Φ U*`. -/
theorem connesGaugeTransform_gnsStarAlgHom_add (ω : B.Alg →ₚ[ℂ] ℂ)
    (u c_uStar a φ : B.Alg) :
    let U := ω.gnsStarAlgHom u
    let C_uStar := ω.gnsStarAlgHom c_uStar
    let A := ω.gnsStarAlgHom a
    let Φ := ω.gnsStarAlgHom φ
    B.connesGaugeTransform ω U C_uStar (A + Φ) =
      B.connesGaugeTransform ω U C_uStar A + (U.comp Φ).comp (star U) := by
  intro U C_uStar A Φ
  unfold connesGaugeTransform
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  abel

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

/-- Anticommutator `{T, π_ω(a)}` of a bounded operator `T : ω.GNS →L[ℂ] ω.GNS` with the GNS
representation of `a : B.Alg`. -/
noncomputable def gnsAnticomm (ω : B.Alg →ₚ[ℂ] ℂ) (T : ω.GNS →L[ℂ] ω.GNS) (a : B.Alg) :
    ω.GNS →L[ℂ] ω.GNS :=
  T.comp (ω.gnsStarAlgHom a) + (ω.gnsStarAlgHom a).comp T

/-- `ℤ₂`-invariant double-well potential on odd Higgs fluctuations `Φ`, defined from the squared
cyclic-vector resolvent norm `‖R_{D + Φ} Ω_ω‖²` and target scale `1 + ‖s_v‖`. -/
noncomputable def higgsPotential (ω : B.Alg →ₚ[ℂ] ℂ)
    (R_D : ω.GNS →L[ℂ] ω.GNS) (s_v : B.Alg) (Φ : ω.GNS →L[ℂ] ω.GNS) : ℝ :=
  ‖‖B.connesFluctResolvent ω R_D Φ (gnsCyclicVector ω)‖ *
      ‖B.connesFluctResolvent ω R_D Φ (gnsCyclicVector ω)‖ -
    (1 + ‖s_v‖)‖ *
  ‖‖B.connesFluctResolvent ω R_D Φ (gnsCyclicVector ω)‖ *
      ‖B.connesFluctResolvent ω R_D Φ (gnsCyclicVector ω)‖ -
    (1 + ‖s_v‖)‖

/-- `higgsPotential` is nonnegative for every algebraically represented fluctuation
`psi : B.Alg`. -/
theorem higgsPotential_gnsStarAlgHom_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (r s_v psi : B.Alg) :
    0 ≤ B.higgsPotential ω (ω.gnsStarAlgHom r) s_v (ω.gnsStarAlgHom psi) :=
  mul_self_nonneg _

/-- At the symmetric point `Φ = 0`, `higgsPotential` equals `‖s_v‖ * ‖s_v‖` whenever `π_ω(r)` fixes
the GNS cyclic vector (`ω ((r - 1)* (r - 1)) = 0`). -/
theorem higgsPotential_gnsStarAlgHom_zero_eq {ω : B.Alg →ₚ[ℂ] ℂ} (hω1 : ω 1 = 1) {r : B.Alg}
    (hr : ω (star (r - 1) * (r - 1)) = 0) (s_v : B.Alg) :
    B.higgsPotential ω (ω.gnsStarAlgHom r) s_v 0 = ‖s_v‖ * ‖s_v‖ := by
  have hr_Ω : ω.gnsStarAlgHom r (gnsCyclicVector ω) = gnsCyclicVector ω := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hsub : ω.gnsStarAlgHom r (gnsCyclicVector ω) - gnsCyclicVector ω =
        ω.gnsStarAlgHom (r - 1) (gnsCyclicVector ω) := by
      rw [map_sub, map_one, sub_apply, one_apply_eq_self]
    rw [hsub, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, B.gnsStarAlgHom_mul_apply, gns_expectation, hr]
  have h0 : B.connesFluctResolvent ω (ω.gnsStarAlgHom r) 0 (gnsCyclicVector ω) =
      gnsCyclicVector ω := by
    rw [connesFluctResolvent, ContinuousLinearMap.zero_comp, add_zero, Ring.inverse_one]
    change ω.gnsStarAlgHom r (gnsCyclicVector ω) = gnsCyclicVector ω
    exact hr_Ω
  unfold higgsPotential
  rw [h0, gns_cyclicVector_norm_eq_one ω hω1, one_mul, sub_add_eq_sub_sub, sub_self, zero_sub,
    norm_neg, Real.norm_of_nonneg (norm_nonneg s_v)]

/-- For any involutive `ℤ₂` grading `g` commuting with `r` and anticommuting with an invertible
fluctuation `psi`, `Γ R_{D + Ψ} Γ = R_{D - Ψ}` on the GNS representation. -/
theorem connesFluctResolvent_gnsStarAlgHom_odd_conj (ω : B.Alg →ₚ[ℂ] ℂ) {r g psi m : B.Alg}
    (hg_sq : g * g = 1) (hg_r : g * r = r * g) (hg_psi : g * psi = -(psi * g))
    (hL : m * (1 + psi * r) = 1) (hR : (1 + psi * r) * m = 1) :
    let R_D := ω.gnsStarAlgHom r
    let Γ := ω.gnsStarAlgHom g
    let Ψ := ω.gnsStarAlgHom psi
    (Γ.comp (B.connesFluctResolvent ω R_D Ψ)).comp Γ =
      B.connesFluctResolvent ω R_D (-Ψ) := by
  intro R_D Γ Ψ
  let M : ω.GNS →L[ℂ] ω.GNS := ω.gnsStarAlgHom m
  have hΓ_sq : Γ * Γ = 1 := by dsimp only [Γ]; rw [← map_mul, hg_sq, map_one]
  have hΓ_RD : Γ * R_D = R_D * Γ := by dsimp only [Γ, R_D]; rw [← map_mul, ← map_mul, hg_r]
  have hΓ_Ψ : Γ * Ψ = -(Ψ * Γ) := by
    dsimp only [Γ, Ψ]; rw [← map_mul, hg_psi, map_neg, map_mul]
  have hML : M * (1 + Ψ * R_D) = 1 := by
    dsimp only [M, Ψ, R_D]
    rw [← map_mul, ← map_one ω.gnsStarAlgHom, ← map_add, ← map_mul, hL, map_one]
  have hMR : (1 + Ψ * R_D) * M = 1 := by
    dsimp only [M, Ψ, R_D]
    rw [← map_mul, ← map_one ω.gnsStarAlgHom, ← map_add, ← map_mul, hR, map_one]
  let M_neg : ω.GNS →L[ℂ] ω.GNS := Γ * M * Γ
  have hconj : Γ * (1 + Ψ * R_D) * Γ = 1 + (-Ψ) * R_D := by
    calc Γ * (1 + Ψ * R_D) * Γ
        = Γ * Γ + (Γ * Ψ) * (R_D * Γ) := by noncomm_ring
      _ = 1 + (-(Ψ * Γ)) * (Γ * R_D) := by rw [hΓ_sq, hΓ_Ψ, hΓ_RD]
      _ = 1 - Ψ * (Γ * Γ) * R_D := by noncomm_ring
      _ = 1 + (-Ψ) * R_D := by rw [hΓ_sq]; noncomm_ring
  have hnegL : M_neg * (1 + (-Ψ) * R_D) = 1 := by
    dsimp only [M_neg]; rw [← hconj]
    calc Γ * M * Γ * (Γ * (1 + Ψ * R_D) * Γ)
        = Γ * M * (Γ * Γ) * (1 + Ψ * R_D) * Γ := by simp only [mul_assoc]
      _ = Γ * (M * (1 + Ψ * R_D)) * Γ := by rw [hΓ_sq, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hML, mul_one, hΓ_sq]
  have hnegR : (1 + (-Ψ) * R_D) * M_neg = 1 := by
    dsimp only [M_neg]; rw [← hconj]
    calc Γ * (1 + Ψ * R_D) * Γ * (Γ * M * Γ)
        = Γ * (1 + Ψ * R_D) * (Γ * Γ) * M * Γ := by simp only [mul_assoc]
      _ = Γ * ((1 + Ψ * R_D) * M) * Γ := by rw [hΓ_sq, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hMR, mul_one, hΓ_sq]
  have hinv_pos : Ring.inverse (1 + Ψ.comp R_D) = M := by
    let u : (ω.GNS →L[ℂ] ω.GNS)ˣ := ⟨1 + Ψ.comp R_D, M, hMR, hML⟩
    exact Ring.inverse_unit u
  have hinv_neg : Ring.inverse (1 + (-Ψ).comp R_D) = M_neg := by
    let u : (ω.GNS →L[ℂ] ω.GNS)ˣ := ⟨1 + (-Ψ).comp R_D, M_neg, hnegR, hnegL⟩
    exact Ring.inverse_unit u
  change Γ * (R_D * Ring.inverse (1 + Ψ.comp R_D)) * Γ = R_D * Ring.inverse (1 + (-Ψ).comp R_D)
  rw [hinv_pos, hinv_neg]
  dsimp only [M_neg]
  calc Γ * (R_D * M) * Γ = (Γ * R_D) * M * Γ := by simp only [mul_assoc]
    _ = R_D * (Γ * M * Γ) := by rw [hΓ_RD]; simp only [mul_assoc]

/-- `ℤ₂` invariance `V(Ψ) = V(-Ψ)` of `higgsPotential` on algebraically represented odd invertible
fluctuations `psi : B.Alg`. -/
theorem higgsPotential_gnsStarAlgHom_odd_symm {ω : B.Alg →ₚ[ℂ] ℂ} {r g psi m : B.Alg}
    (hg_sa : IsSelfAdjoint g) (hg_sq : g * g = 1) (hg_r : g * r = r * g)
    (hg_1 : ω (star (g - 1) * (g - 1)) = 0) (hg_psi : g * psi = -(psi * g))
    (hL : m * (1 + psi * r) = 1) (hR : (1 + psi * r) * m = 1) (s_v : B.Alg) :
    let R_D := ω.gnsStarAlgHom r
    let Ψ := ω.gnsStarAlgHom psi
    B.higgsPotential ω R_D s_v Ψ = B.higgsPotential ω R_D s_v (-Ψ) := by
  intro R_D Ψ
  let Γ : ω.GNS →L[ℂ] ω.GNS := ω.gnsStarAlgHom g
  have hΓ_sa : IsSelfAdjoint Γ := by
    change star (ω.gnsStarAlgHom g) = ω.gnsStarAlgHom g; rw [← map_star, hg_sa.star_eq]
  have hΓ_sq : Γ * Γ = 1 := by dsimp only [Γ]; rw [← map_mul, hg_sq, map_one]
  have hΓ_Ω : Γ (gnsCyclicVector ω) = gnsCyclicVector ω := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hsub : Γ (gnsCyclicVector ω) - gnsCyclicVector ω =
        ω.gnsStarAlgHom (g - 1) (gnsCyclicVector ω) := by
      dsimp only [Γ]; rw [map_sub, map_one, sub_apply, one_apply_eq_self]
    rw [hsub, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, B.gnsStarAlgHom_mul_apply, gns_expectation, hg_1]
  have hconj := B.connesFluctResolvent_gnsStarAlgHom_odd_conj ω hg_sq hg_r hg_psi hL hR
  have hvec : B.connesFluctResolvent ω R_D (-Ψ) (gnsCyclicVector ω) =
      Γ (B.connesFluctResolvent ω R_D Ψ (gnsCyclicVector ω)) := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (gnsCyclicVector ω)) hconj
    change Γ (B.connesFluctResolvent ω R_D Ψ (Γ (gnsCyclicVector ω))) =
      B.connesFluctResolvent ω R_D (-Ψ) (gnsCyclicVector ω) at h
    rw [hΓ_Ω] at h
    exact h.symm
  have hnorm_eq :
      ‖B.connesFluctResolvent ω R_D (-Ψ) (gnsCyclicVector ω)‖ =
        ‖B.connesFluctResolvent ω R_D Ψ (gnsCyclicVector ω)‖ := by
    rw [hvec]
    let v : ω.GNS := B.connesFluctResolvent ω R_D Ψ (gnsCyclicVector ω)
    have hsq : ‖Γ v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hi : ⟪Γ v, Γ v⟫_ℂ = ⟪v, v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          hΓ_sa.star_eq]
        change ⟪v, (Γ * Γ) v⟫_ℂ = ⟪v, v⟫_ℂ
        rw [hΓ_sq]; rfl
      have hre := congrArg Complex.re hi
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
      simpa only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
    nlinarith only [hsq, norm_nonneg (Γ v), norm_nonneg v]
  unfold higgsPotential
  rw [hnorm_eq]

/-- Any `g`-conjugate pair `g * r_pos * g = r_neg` assigns opposite resolvent-state expectations to
every `g`-odd element `a` (`g * a + a * g = 0`). -/
theorem resolventState_gnsStarAlgHom_odd_neg {ω : B.Alg →ₚ[ℂ] ℂ} {g r_pos r_neg a : B.Alg}
    (hg_sa : IsSelfAdjoint g) (hg_sq : g * g = 1) (hg_1 : ω (star (g - 1) * (g - 1)) = 0)
    (hconj : g * r_pos * g = r_neg) (hg_a : g * a + a * g = 0) :
    B.resolventState ω (ω.gnsStarAlgHom r_neg) a =
      -B.resolventState ω (ω.gnsStarAlgHom r_pos) a := by
  let Γ : ω.GNS →L[ℂ] ω.GNS := ω.gnsStarAlgHom g
  have hΓ_sa : IsSelfAdjoint Γ := by
    change star (ω.gnsStarAlgHom g) = ω.gnsStarAlgHom g; rw [← map_star, hg_sa.star_eq]
  have hΓ_sq : Γ * Γ = 1 := by dsimp only [Γ]; rw [← map_mul, hg_sq, map_one]
  have hΓ_Ω : Γ (gnsCyclicVector ω) = gnsCyclicVector ω := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hsub : Γ (gnsCyclicVector ω) - gnsCyclicVector ω =
        ω.gnsStarAlgHom (g - 1) (gnsCyclicVector ω) := by
      dsimp only [Γ]; rw [map_sub, map_one, sub_apply, one_apply_eq_self]
    rw [hsub, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, B.gnsStarAlgHom_mul_apply, gns_expectation, hg_1]
  have hvec : ω.gnsStarAlgHom r_neg (gnsCyclicVector ω) =
      Γ (ω.gnsStarAlgHom r_pos (gnsCyclicVector ω)) := by
    rw [← hconj, map_mul, map_mul]
    change Γ (ω.gnsStarAlgHom r_pos (Γ (gnsCyclicVector ω))) = _
    rw [hΓ_Ω]
  have hΓ_iso : ∀ v : ω.GNS, ⟪Γ v, Γ v⟫_ℂ = ⟪v, v⟫_ℂ := fun v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hΓ_sa.star_eq]
    change ⟪v, (Γ * Γ) v⟫_ℂ = ⟪v, v⟫_ℂ
    rw [hΓ_sq]; rfl
  have hΓ_anti : Γ.comp (ω.gnsStarAlgHom a) = -((ω.gnsStarAlgHom a).comp Γ) := by
    have ha' : g * a = -(a * g) := eq_neg_of_add_eq_zero_left hg_a
    dsimp only [Γ]
    change ω.gnsStarAlgHom g * ω.gnsStarAlgHom a = -(ω.gnsStarAlgHom a * ω.gnsStarAlgHom g)
    rw [← map_mul, ha', map_neg, map_mul]
  have hodd : ⟪ω.gnsStarAlgHom r_neg (gnsCyclicVector ω),
        ω.gnsStarAlgHom a (ω.gnsStarAlgHom r_neg (gnsCyclicVector ω))⟫_ℂ =
      -⟪ω.gnsStarAlgHom r_pos (gnsCyclicVector ω),
        ω.gnsStarAlgHom a (ω.gnsStarAlgHom r_pos (gnsCyclicVector ω))⟫_ℂ := by
    rw [hvec, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hΓ_sa.star_eq]
    have h1 :=
      congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (Γ (ω.gnsStarAlgHom r_pos (gnsCyclicVector ω))))
        hΓ_anti
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at h1
    have h2 : Γ (Γ (ω.gnsStarAlgHom r_pos (gnsCyclicVector ω))) =
        ω.gnsStarAlgHom r_pos (gnsCyclicVector ω) := by
      have h :=
        congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (ω.gnsStarAlgHom r_pos (gnsCyclicVector ω))) hΓ_sq
      change Γ (Γ (ω.gnsStarAlgHom r_pos (gnsCyclicVector ω))) =
        ω.gnsStarAlgHom r_pos (gnsCyclicVector ω) at h
      exact h
    rw [h1, h2, inner_neg_right]
  change (⟪ω.gnsStarAlgHom r_neg (gnsCyclicVector ω),
        ω.gnsStarAlgHom r_neg (gnsCyclicVector ω)⟫_ℂ)⁻¹ *
      ⟪ω.gnsStarAlgHom r_neg (gnsCyclicVector ω),
        ω.gnsStarAlgHom a (ω.gnsStarAlgHom r_neg (gnsCyclicVector ω))⟫_ℂ =
    -((⟪ω.gnsStarAlgHom r_pos (gnsCyclicVector ω),
        ω.gnsStarAlgHom r_pos (gnsCyclicVector ω)⟫_ℂ)⁻¹ *
      ⟪ω.gnsStarAlgHom r_pos (gnsCyclicVector ω),
        ω.gnsStarAlgHom a (ω.gnsStarAlgHom r_pos (gnsCyclicVector ω))⟫_ℂ)
  rw [hvec, hΓ_iso, ← hvec, hodd, mul_neg]

end InnerFluctuationLaws

section FreeEnergyVariationalPrinciple

/-- Scaled branch modular Hamiltonian `‖h‖ • (s₁ s₁*)` set by an internal nonzero element `h`. -/
noncomputable def scaledBranchModHam (s₁ h : B.Alg) : B.Alg :=
  ((‖h‖ : ℝ) : ℂ) • (s₁ * star s₁)

/-- Internal Helmholtz free-energy functional `F(φ) = (φ H_mod).re - projectionEntropy φ P` on the
state space of `B.Alg`. -/
noncomputable def projectionFreeEnergy (P H_mod : B.Alg) (φ : B.Alg →ₚ[ℂ] ℂ) : ℝ :=
  (φ H_mod).re - projectionEntropy φ P

/-- `scaledBranchModHam` is covariant under every `*-algebra` automorphism `Φ`. -/
theorem scaledBranchModHam_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (s₁ h : B.Alg) :
    Φ (B.scaledBranchModHam s₁ h) = B.scaledBranchModHam (Φ s₁) (Φ h) := by
  simp only [scaledBranchModHam, map_smul, map_mul, map_star, StarAlgEquiv.norm_map]

/-- `projectionFreeEnergy` is covariant under every `*-algebra` automorphism `Φ`. -/
theorem projectionFreeEnergy_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P H_mod : B.Alg)
    (φ : B.Alg →ₚ[ℂ] ℂ) :
    B.projectionFreeEnergy P H_mod (pullbackPosMap Φ.toStarAlgHom φ) =
      B.projectionFreeEnergy (Φ P) (Φ H_mod) φ := by
  simp only [projectionFreeEnergy, projectionEntropy, pullbackPosMap_apply,
    StarAlgEquiv.toStarAlgHom_apply]

/-- For any nontrivial projection `P` (`P ≠ 0`, `P ≠ 1`) and any nonzero internal element
`h : B.Alg`, there exists a state `ω` minimizing `projectionFreeEnergy P (((‖h‖ : ℝ) : ℂ) • P)`
over all states `φ` of `B.Alg`, with weight `(ω P).re = (1 + NormedSpace.exp ‖h‖)⁻¹`, equality iff
`φ P = ω P`, and lower free energy than every balanced state `φ P = φ (1 - P)`. -/
theorem exists_projectionFreeEnergy_minimizer {P h : B.Alg}
    (hP : IsProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) (hh : h ≠ 0) :
    let H_mod := ((‖h‖ : ℝ) : ℂ) • P
    ∃ ω : B.Alg →ₚ[ℂ] ℂ,
      ω 1 = 1 ∧
      0 < (ω P).re ∧
      (ω P).re < (ω (1 - P)).re ∧
      (ω (1 - P)).re < 1 ∧
      (ω P).re = (1 + NormedSpace.exp ‖h‖)⁻¹ ∧
      (ω (1 - P)).re = NormedSpace.exp ‖h‖ / (1 + NormedSpace.exp ‖h‖) ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
        B.projectionFreeEnergy P H_mod ω ≤ B.projectionFreeEnergy P H_mod φ ∧
        (B.projectionFreeEnergy P H_mod φ = B.projectionFreeEnergy P H_mod ω ↔ φ P = ω P)) ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → φ P = φ (1 - P) →
        B.projectionFreeEnergy P H_mod ω < B.projectionFreeEnergy P H_mod φ) := by
  intro H_mod
  have hβ_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  let β : ℝ := ‖h‖
  let eβ : ℝ := Real.exp β
  have heβ_gt1 : 1 < eβ := Real.one_lt_exp_iff.mpr hβ_pos
  have hden_pos : 0 < 1 + eβ := by linarith only [heβ_gt1]
  let w₁ : ℝ := (1 + eβ)⁻¹
  let w₂ : ℝ := eβ / (1 + eβ)
  have hw₁_pos : 0 < w₁ := inv_pos.mpr hden_pos
  have hw₂_pos : 0 < w₂ := div_pos (by linarith only [heβ_gt1]) hden_pos
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hden_pos.ne']
  have hw₁_lt_w₂ : w₁ < w₂ := by
    dsimp only [w₁, w₂]; rw [inv_eq_one_div]
    exact div_lt_div_of_pos_right heβ_gt1 hden_pos
  have hw₂_lt1 : w₂ < 1 := by linarith only [hw_sum, hw₁_pos]
  have hw₁_lt1 : w₁ < 1 := lt_trans hw₁_lt_w₂ hw₂_lt1
  let Q : B.Alg := 1 - P
  have hQ : IsProjection Q := hP.complement
  have hQ0 : Q ≠ 0 := fun h0 ↦ hP1 (sub_eq_zero.mp h0).symm
  have hQP : Q * P = 0 := by
    dsimp only [Q]; rw [sub_mul, one_mul, hP.1, sub_self]
  have hP_nonneg : (0 : B.Alg) ≤ P := by
    have hmul : star P * P = P := by rw [hP.2.star_eq, hP.1]
    rw [← hmul]; exact star_mul_self_nonneg P
  have hQ_nonneg : (0 : B.Alg) ≤ Q := by
    have hmul : star Q * Q = Q := by rw [hQ.2.star_eq, hQ.1]
    rw [← hmul]; exact star_mul_self_nonneg Q
  rcases B.exists_state with ⟨φ₀, _, hφ₀_faith⟩
  have hφ₀_proj : ∀ R : B.Alg, IsProjection R → R ≠ 0 →
      0 < (φ₀ R).re ∧ φ₀ R = ((φ₀ R).re : ℂ) := fun R hR hR0 ↦ by
    have hmul : star R * R = R := by rw [hR.2.star_eq, hR.1]
    have hR_nn : (0 : B.Alg) ≤ R := by rw [← hmul]; exact star_mul_self_nonneg R
    have hnn := Complex.le_def.mp (posMap_nonneg φ₀ hR_nn)
    have hreal : φ₀ R = ((φ₀ R).re : ℂ) := Complex.ext rfl (by simp [hnn.2.symm])
    have hne : φ₀ R ≠ 0 := fun h0 ↦ hR0 (hφ₀_faith R (by rw [hmul]; exact h0))
    have hre_ne : (φ₀ R).re ≠ 0 := fun h0 ↦ hne (by rw [hreal, h0, Complex.ofReal_zero])
    exact ⟨lt_of_le_of_ne hnn.1 hre_ne.symm, hreal⟩
  rcases hφ₀_proj P hP hP0 with ⟨hφP_pos, hφP_real⟩
  rcases hφ₀_proj Q hQ hQ0 with ⟨hφQ_pos, hφQ_real⟩
  let c₁ : ℝ := w₁ * (φ₀ P).re⁻¹
  let c₂ : ℝ := w₂ * (φ₀ Q).re⁻¹
  have hc₁_pos : 0 < c₁ := mul_pos hw₁_pos (inv_pos.mpr hφP_pos)
  have hc₂_pos : 0 < c₂ := mul_pos hw₂_pos (inv_pos.mpr hφQ_pos)
  let ω : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ (c₁ : ℂ) * φ₀ (P * x * P) + (c₂ : ℂ) * φ₀ (Q * x * Q)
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
          refine ⟨?_, ?_⟩
          · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact mul_nonneg hr hz.1
          · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hz.2,
              Complex.zero_im, mul_zero]
        rw [StarOrderedRing.le_iff] at hxy
        rcases hxy with ⟨p, hp, rfl⟩
        change (c₁ : ℂ) * φ₀ (P * x * P) + (c₂ : ℂ) * φ₀ (Q * x * Q) ≤
          (c₁ : ℂ) * φ₀ (P * (x + p) * P) + (c₂ : ℂ) * φ₀ (Q * (x + p) * Q)
        have hsplit :
            (c₁ : ℂ) * φ₀ (P * (x + p) * P) + (c₂ : ℂ) * φ₀ (Q * (x + p) * Q) =
            ((c₁ : ℂ) * φ₀ (P * x * P) + (c₂ : ℂ) * φ₀ (Q * x * Q)) +
              ((c₁ : ℂ) * φ₀ (P * p * P) + (c₂ : ℂ) * φ₀ (Q * p * Q)) := by
          simp only [mul_add, add_mul, map_add]; ring
        rw [hsplit]
        exact le_add_of_nonneg_right (add_nonneg
          (hscale c₁ _ hc₁_pos.le (posMap_nonneg φ₀ (hconj P hP p hp)))
          (hscale c₂ _ hc₂_pos.le (posMap_nonneg φ₀ (hconj Q hQ p hp)))) }
  have hc₁_mul : (c₁ : ℂ) * φ₀ P = (w₁ : ℂ) := by
    rw [hφP_real, ← Complex.ofReal_mul]
    congr 1; dsimp only [c₁]; field_simp [hφP_pos.ne']
  have hc₂_mul : (c₂ : ℂ) * φ₀ Q = (w₂ : ℂ) := by
    rw [hφQ_real, ← Complex.ofReal_mul]
    congr 1; dsimp only [c₂]; field_simp [hφQ_pos.ne']
  have hω1 : ω 1 = 1 := by
    change (c₁ : ℂ) * φ₀ (P * 1 * P) + (c₂ : ℂ) * φ₀ (Q * 1 * Q) = 1
    rw [mul_one, mul_one, hP.1, hQ.1, hc₁_mul, hc₂_mul, ← Complex.ofReal_add, hw_sum,
      Complex.ofReal_one]
  have hωP : ω P = (w₁ : ℂ) := by
    change (c₁ : ℂ) * φ₀ (P * P * P) + (c₂ : ℂ) * φ₀ (Q * P * Q) = (w₁ : ℂ)
    rw [hP.1, hP.1, hQP, zero_mul, map_zero, mul_zero, add_zero, hc₁_mul]
  have hωQ : ω (1 - P) = (w₂ : ℂ) := by
    rw [map_sub, hω1, hωP, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1; linarith only [hw_sum]
  have hωP_re : (ω P).re = w₁ := by rw [hωP, Complex.ofReal_re]
  have hωQ_re : (ω (1 - P)).re = w₂ := by rw [hωQ, Complex.ofReal_re]
  have hβ_log : β = Real.log w₂ - Real.log w₁ := by
    rw [← Real.log_div hw₂_pos.ne' hw₁_pos.ne']
    have hrat : w₂ / w₁ = Real.exp β := by dsimp only [w₁, w₂, eβ]; field_simp [hden_pos.ne']
    rw [hrat, Real.log_exp]
  have hstate_wts : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
      0 ≤ (φ P).re ∧ 0 ≤ 1 - (φ P).re ∧ φ P = ((φ P).re : ℂ) := fun φ hφ1 ↦ by
    have h1nn := Complex.le_def.mp (posMap_nonneg φ hP_nonneg)
    have h2nn := Complex.le_def.mp (posMap_nonneg φ hQ_nonneg)
    change 0 ≤ (φ (1 - P)).re ∧ _ at h2nn
    rw [map_sub, hφ1, Complex.sub_re, Complex.one_re] at h2nn
    exact ⟨h1nn.1, h2nn.1, Complex.ext rfl (by simp [h1nn.2.symm])⟩
  have hF_eval : ∀ φ : B.Alg →ₚ[ℂ] ℂ,
      B.projectionFreeEnergy P H_mod φ =
        β * (φ P).re + (φ P).re * Real.log (φ P).re +
          (1 - (φ P).re) * Real.log (1 - (φ P).re) := fun φ ↦ by
    dsimp only [projectionFreeEnergy, projectionEntropy, H_mod, β]
    rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    ring
  have hF_ω : B.projectionFreeEnergy P H_mod ω = Real.log w₂ := by
    rw [hF_eval ω, hωP_re, show 1 - w₁ = w₂ by linarith only [hw_sum], hβ_log]
    calc (Real.log w₂ - Real.log w₁) * w₁ + w₁ * Real.log w₁ + w₂ * Real.log w₂
        = (w₁ + w₂) * Real.log w₂ := by ring
      _ = Real.log w₂ := by rw [hw_sum, one_mul]
  have hvar : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
      B.projectionFreeEnergy P H_mod ω ≤ B.projectionFreeEnergy P H_mod φ ∧
      (B.projectionFreeEnergy P H_mod φ = B.projectionFreeEnergy P H_mod ω ↔ φ P = ω P) := by
    intro φ hφ1
    rcases hstate_wts φ hφ1 with ⟨hp_nn, hq_nn, hφP_real⟩
    set p : ℝ := (φ P).re
    set q : ℝ := 1 - p
    have hpq_sum : p + q = 1 := by dsimp only [q]; ring
    have hdiff : B.projectionFreeEnergy P H_mod φ - B.projectionFreeEnergy P H_mod ω =
        p * (Real.log p - Real.log w₁) + q * (Real.log q - Real.log w₂) := by
      rw [hF_eval φ, hF_ω, hβ_log]
      change (Real.log w₂ - Real.log w₁) * p + p * Real.log p + q * Real.log q - Real.log w₂ = _
      have h1' : (p + q) * Real.log w₂ = Real.log w₂ := by rw [hpq_sum, one_mul]
      linarith only [h1']
    have hstrict : p ≠ w₁ →
        B.projectionFreeEnergy P H_mod ω < B.projectionFreeEnergy P H_mod φ := fun hne ↦ by
      rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
      · have hq1 : q = 1 := by linarith only [hp0, hpq_sum]
        have hlt : Real.log w₂ < 0 := Real.log_neg hw₂_pos hw₂_lt1
        rw [← sub_pos, hdiff, ← hp0, hq1, zero_mul, zero_add, one_mul, Real.log_one, zero_sub]
        linarith only [hlt]
      · rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
        · have hp1 : p = 1 := by linarith only [hq0, hpq_sum]
          have hlt : Real.log w₁ < 0 := Real.log_neg hw₁_pos hw₁_lt1
          rw [← sub_pos, hdiff, hp1, ← hq0, zero_mul, add_zero, one_mul, Real.log_one, zero_sub]
          linarith only [hlt]
        · have h1_lt : Real.log (w₁ / p) < w₁ / p - 1 :=
            Real.log_lt_sub_one_of_pos (div_pos hw₁_pos hp_pos) (fun heq ↦
              hne (((div_eq_one_iff_eq hp_pos.ne').mp heq).symm))
          have h2_le : Real.log (w₂ / q) ≤ w₂ / q - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hw₂_pos hq_pos)
          have hm1 : p * Real.log (w₁ / p) < w₁ - p := by
            have h' := mul_lt_mul_of_pos_left h1_lt hp_pos
            have heq : p * (w₁ / p - 1) = w₁ - p := by field_simp [hp_pos.ne']
            linarith only [h', heq]
          have hm2 : q * Real.log (w₂ / q) ≤ w₂ - q := by
            have h' := mul_le_mul_of_nonneg_left h2_le hq_pos.le
            have heq : q * (w₂ / q - 1) = w₂ - q := by field_simp [hq_pos.ne']
            linarith only [h', heq]
          have hrew1 : p * (Real.log p - Real.log w₁) = -(p * Real.log (w₁ / p)) := by
            rw [Real.log_div hw₁_pos.ne' hp_pos.ne']; ring
          have hrew2 : q * (Real.log q - Real.log w₂) = -(q * Real.log (w₂ / q)) := by
            rw [Real.log_div hw₂_pos.ne' hq_pos.ne']; ring
          rw [← sub_pos, hdiff, hrew1, hrew2]
          linarith only [hm1, hm2, hw_sum, hpq_sum]
    have hle : B.projectionFreeEnergy P H_mod ω ≤ B.projectionFreeEnergy P H_mod φ := by
      by_cases heq : p = w₁
      · have hq_eq : q = w₂ := by linarith only [heq, hpq_sum, hw_sum]
        have hzero : B.projectionFreeEnergy P H_mod φ - B.projectionFreeEnergy P H_mod ω = 0 := by
          rw [hdiff, heq, hq_eq, sub_self, sub_self, mul_zero, mul_zero, add_zero]
        linarith only [hzero]
      · exact (hstrict heq).le
    refine ⟨hle, ⟨fun hFeq ↦ ?_, fun hP_eq ↦ ?_⟩⟩
    · have hp_eq : p = w₁ := by
        by_contra hne
        exact (hstrict hne).ne' hFeq
      rw [hφP_real, hωP, hp_eq]
    · have hp_eq : p = w₁ := by
        dsimp only [p]; rw [hP_eq, hωP_re]
      have hq_eq : q = w₂ := by linarith only [hp_eq, hpq_sum, hw_sum]
      have hzero : B.projectionFreeEnergy P H_mod φ - B.projectionFreeEnergy P H_mod ω = 0 := by
        rw [hdiff, hp_eq, hq_eq, sub_self, sub_self, mul_zero, mul_zero, add_zero]
      linarith only [hzero]
  have hsymm : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → φ P = φ (1 - P) →
      B.projectionFreeEnergy P H_mod ω < B.projectionFreeEnergy P H_mod φ := by
    intro φ hφ1 hsym
    have hne : φ P ≠ ω P := fun heq ↦ by
      have hre := congrArg Complex.re hsym
      rw [map_sub, hφ1, Complex.sub_re, Complex.one_re, heq, hωP_re] at hre
      linarith only [hre, hw_sum, hw₁_lt_w₂]
    exact lt_of_le_of_ne (hvar φ hφ1).1 (fun heq ↦ hne ((hvar φ hφ1).2.mp heq.symm))
  exact ⟨ω, hω1,
    by rw [hωP_re]; exact hw₁_pos,
    by rw [hωP_re, hωQ_re]; exact hw₁_lt_w₂,
    by rw [hωQ_re]; exact hw₂_lt1,
    by rw [hωP_re, ← Real.exp_eq_exp_ℝ],
    by rw [hωQ_re, ← Real.exp_eq_exp_ℝ],
    hvar, hsymm⟩

/-- For any generating Cuntz pair `(s₁, s₂)` and nonzero internal element `h : B.Alg`, the unique
`selfConsistentRG`-fixed state `ω` minimizing
`projectionFreeEnergy (s₁ * star s₁) (scaledBranchModHam s₁ h)` has branch weight
`(ω (s₁ * star s₁)).re = (1 + NormedSpace.exp ‖h‖)⁻¹`, modular inverse temperature
`modularBeta s₁ s₂ ω = ‖h‖`, and lower free energy than every state with a different branch weight
(including every balanced state `φ (s₁ * star s₁) = φ (s₂ * star s₂)`). -/
theorem exists_unique_scaled_freeEnergy_minimizer_powers_state {s₁ s₂ h : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    (hh : h ≠ 0) :
    let H_mod := B.scaledBranchModHam s₁ h
    ∃ ω : B.Alg →ₚ[ℂ] ℂ,
      ω 1 = 1 ∧
      B.selfConsistentRG s₁ s₂ ω = ω ∧
      B.scaleShiftPullback s₁ s₂ ω = ω ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      (ω (s₂ * star s₂)).re < 1 ∧
      (ω (s₁ * star s₁)).re = (1 + NormedSpace.exp ‖h‖)⁻¹ ∧
      (ω (s₂ * star s₂)).re = NormedSpace.exp ‖h‖ / (1 + NormedSpace.exp ‖h‖) ∧
      B.modularBeta s₁ s₂ ω = ‖h‖ ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
        B.projectionFreeEnergy (s₁ * star s₁) H_mod ω ≤
          B.projectionFreeEnergy (s₁ * star s₁) H_mod φ ∧
        (B.projectionFreeEnergy (s₁ * star s₁) H_mod φ =
            B.projectionFreeEnergy (s₁ * star s₁) H_mod ω ↔
          φ (s₁ * star s₁) = ω (s₁ * star s₁))) ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → B.selfConsistentRG s₁ s₂ φ = φ →
        B.projectionFreeEnergy (s₁ * star s₁) H_mod φ =
          B.projectionFreeEnergy (s₁ * star s₁) H_mod ω → φ = ω) ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → φ (s₁ * star s₁) = φ (s₂ * star s₂) →
        B.projectionFreeEnergy (s₁ * star s₁) H_mod ω <
          B.projectionFreeEnergy (s₁ * star s₁) H_mod φ) := by
  intro H_mod
  have hP1 : IsProjection (s₁ * star s₁) :=
    ⟨calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hP2_eq : s₂ * star s₂ = 1 - s₁ * star s₁ := by rw [← hsum]; abel
  have hP1_ne0 : s₁ * star s₁ ≠ 0 := fun h0 ↦ by
    have h' := congrArg (fun x : B.Alg ↦ star s₁ * x * s₁) h0
    have hl : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    rw [hl, mul_zero, zero_mul] at h'
    exact one_ne_zero h'
  have hP1_ne1 : s₁ * star s₁ ≠ 1 := fun h1' ↦ by
    have hP2_zero : s₂ * star s₂ = 0 := by rw [hP2_eq, h1', sub_self]
    have h' := congrArg (fun x : B.Alg ↦ star s₂ * x * s₂) hP2_zero
    have hl : star s₂ * (s₂ * star s₂) * s₂ = 1 := by
      calc star s₂ * (s₂ * star s₂) * s₂ = (star s₂ * s₂) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one]
    rw [hl, mul_zero, zero_mul] at h'
    exact one_ne_zero h'
  rcases B.exists_projectionFreeEnergy_minimizer hP1 hP1_ne0 hP1_ne1 hh with
    ⟨ω₀, hω₀1, hw1_pos, hw1_lt_w2, hw2_lt1, hw1_eq, hw2_eq, hvar0, hsymm0⟩
  rcases B.exists_unique_selfConsistentRG_ir_fixed_state h1 h2 hsum hgen hω₀1 hw1_pos
      (by rw [hP2_eq]; exact lt_trans hw1_pos hw1_lt_w2) with
    ⟨ω, ⟨hω1, hωP₁, hωP₂, hωsc⟩, hω_uniq⟩
  have hωsh : B.scaleShiftPullback s₁ s₂ ω = ω :=
    B.scaleShiftPullback_fixed_of_rgFixed h1 h2 hsum hω1 hωsc
  have hωP₁_re : (ω (s₁ * star s₁)).re = (ω₀ (s₁ * star s₁)).re := congrArg Complex.re hωP₁
  have hωP₂_re : (ω (s₂ * star s₂)).re = (ω₀ (1 - s₁ * star s₁)).re := by
    rw [hωP₂, hP2_eq]
  have hβ_eq : B.modularBeta s₁ s₂ ω = ‖h‖ := by
    rw [modularBeta, hωP₁_re, hωP₂_re, hw1_eq, hw2_eq, ← Real.exp_eq_exp_ℝ]
    have hden_pos : 0 < 1 + Real.exp ‖h‖ := by linarith only [Real.exp_pos ‖h‖]
    have hrat : Real.exp ‖h‖ / (1 + Real.exp ‖h‖) / (1 + Real.exp ‖h‖)⁻¹ = Real.exp ‖h‖ := by
      field_simp [hden_pos.ne']
    rw [hrat, Real.log_exp]
  have hF_eq : B.projectionFreeEnergy (s₁ * star s₁) H_mod ω =
      B.projectionFreeEnergy (s₁ * star s₁) H_mod ω₀ :=
    (hvar0 ω hω1).2.mpr hωP₁
  have hvar : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
      B.projectionFreeEnergy (s₁ * star s₁) H_mod ω ≤
        B.projectionFreeEnergy (s₁ * star s₁) H_mod φ ∧
      (B.projectionFreeEnergy (s₁ * star s₁) H_mod φ =
          B.projectionFreeEnergy (s₁ * star s₁) H_mod ω ↔
        φ (s₁ * star s₁) = ω (s₁ * star s₁)) := fun φ hφ1 ↦ by
    rw [hF_eq, hωP₁]; exact hvar0 φ hφ1
  have huniq : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → B.selfConsistentRG s₁ s₂ φ = φ →
      B.projectionFreeEnergy (s₁ * star s₁) H_mod φ =
        B.projectionFreeEnergy (s₁ * star s₁) H_mod ω → φ = ω := by
    intro φ hφ1 hφsc hFeq
    have hP1' : φ (s₁ * star s₁) = ω (s₁ * star s₁) := (hvar φ hφ1).2.mp hFeq
    have hP2' : φ (s₂ * star s₂) = ω (s₂ * star s₂) := by
      have hφs : φ (s₁ * star s₁) + φ (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hφ1]
      have hωs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
      rw [hP1'] at hφs
      exact add_left_cancel (hφs.trans hωs.symm)
    exact hω_uniq φ ⟨hφ1, hP1'.trans hωP₁, hP2'.trans hωP₂, hφsc⟩
  have hsymm : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → φ (s₁ * star s₁) = φ (s₂ * star s₂) →
      B.projectionFreeEnergy (s₁ * star s₁) H_mod ω <
        B.projectionFreeEnergy (s₁ * star s₁) H_mod φ := fun φ hφ1 hsym ↦ by
    rw [hF_eq]; rw [hP2_eq] at hsym; exact hsymm0 φ hφ1 hsym
  exact ⟨ω, hω1, hωsc, hωsh,
    by rw [hωP₁_re]; exact hw1_pos,
    by rw [hωP₁_re, hωP₂_re]; exact hw1_lt_w2,
    by rw [hωP₂_re]; exact hw2_lt1,
    by rw [hωP₁_re, hw1_eq],
    by rw [hωP₂_re, hw2_eq],
    hβ_eq, hvar, huniq, hsymm⟩

end FreeEnergyVariationalPrinciple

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
    ⟨s₁, s₂, ω, Q₀₀, Q₁₀, Q₁₁, Q₁m₁, Q₂₀, h⟩
  rcases h with ⟨R_D, C_s₁, C_s₂, C_s₁Star, C_s₂Star, h⟩
  rcases h with ⟨h1, h2, hsum, hgen, hω1, hωsc, hωsh, hw1_pos, hw1_lt_w2, hw2_lt1, h⟩
  rcases h with ⟨_, _, hQ10_idem, _, _, _, _, _, hQ20_idem, _, h⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  rcases h with ⟨hRD_sa, hRD_inj, hRD_not_surj, hRD_Ω, hRD_state, hRD_norm, h⟩
  rcases h with ⟨_, hRD_Q10_quad, hRD_Q20_quad, hμ2_pos, hμ2_lt_μ1sq, hμ1sq_eq, _, _, _, _, _, h⟩
  rcases h with ⟨hQ00_spec, hP1_Q01, hQ20_eR, hQ20_eRstar, h⟩
  rcases h with ⟨hCs₁_id, hCs₂_id, hCs₁Star_id, hCs₂Star_id, hCs₁Star_eq, hCs₂Star_eq,
    hCs₁_ne0, hCs₂_ne0, hCs₁Star_ne0, hCs₂Star_ne0, htheta⟩
  rcases B.weighted_pair_kms h1 h2 hsum hωsc with ⟨hωc11, _, _, _, _, _, _, _⟩
  rcases exists_full_gns_inner_fluctuation_perturbation h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hw2_lt1
      hωc11 hQ10_idem hQ20_idem hRD_sa hRD_inj hRD_Ω hRD_norm hRD_Q10_quad hRD_Q20_quad
      hμ2_pos hμ2_lt_μ1sq hμ1sq_eq hQ00_spec hP1_Q01 hQ20_eR hQ20_eRstar
      hCs₁_id hCs₂_id hCs₁Star_id hCs₂Star_id with
    ⟨u, X, Y, R_A, U, C_u, C_X, C_Y, A, M, h⟩
  rcases h with ⟨hu_eq, hu_star, hu_sq, hU_eq, hU1, hU2, hCu_id, hpg1, hpg2, h⟩
  rcases h with ⟨hX_eq, hY_eq, hX_sa, hY_sa, hC_X, hC_Y, hA_sa, hM_L, hM_R, hRA_eq, h⟩
  rcases h with ⟨hRA_sa, hRA_inj, hres_r, hres_l, hA_vac_neg, hRD_lt_RA, hgauge1, hgauge2, h⟩
  rcases h with ⟨hψA1, hψA_p1_gt, hψA_p1_lt_p2, hψA_p2_lt⟩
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

private theorem backreaction_branch_props {s₁ s₂ : B.Alg} {ω φ : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    (hω1 : ω 1 = 1) (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hφ1 : φ 1 = 1) (hφ_gt : (ω (s₁ * star s₁)).re < (φ (s₁ * star s₁)).re)
    (hφ_lt : (φ (s₁ * star s₁)).re < (φ (s₂ * star s₂)).re) :
    B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ φ ∧
    0 < B.modularBeta s₁ s₂ φ ∧
    B.modularBeta s₁ s₂ φ < B.modularBeta s₁ s₂ ω ∧
    B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) φ ≠ φ ∧
    ∃ ω' : B.Alg →ₚ[ℂ] ℂ,
      ω' 1 = 1 ∧ B.selfConsistentRG s₁ s₂ ω' = ω' ∧ B.scaleShiftPullback s₁ s₂ ω' = ω' ∧
      ω' ≠ ω ∧ ω' (s₁ * star s₁) = φ (s₁ * star s₁) ∧ ω' (s₂ * star s₂) = φ (s₂ * star s₂) ∧
      B.spectralDim s₁ s₂ ω' = B.spectralDim s₁ s₂ φ ∧
      B.modularBeta s₁ s₂ ω' = B.modularBeta s₁ s₂ φ := by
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
  have hcoarse_P1 :
      B.weightedCoarseMap s₁ s₂ ω (s₁ * star s₁) = ω (s₁ * star s₁) • (1 : B.Alg) := by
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
  have hφ_p1_pos : 0 < (φ (s₁ * star s₁)).re := lt_trans hw1_pos hφ_gt
  have hφ_p2_pos : 0 < (φ (s₂ * star s₂)).re := lt_trans hφ_p1_pos hφ_lt
  have hnot_fix : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) φ ≠ φ := fun hfix ↦ by
    have hval := congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ (f (s₁ * star s₁)).re) hfix
    rw [rgPullback_apply, hcoarse_P1, map_smul, hφ1, smul_eq_mul, mul_one] at hval
    linarith only [hval, hφ_gt]
  rcases B.exists_unique_selfConsistentRG_ir_fixed_state h1 h2 hsum hgen hφ1
      hφ_p1_pos hφ_p2_pos with ⟨ω', ⟨hω'1, hω'p1, hω'p2, hω'sc⟩, _⟩
  have hω'ne : ω' ≠ ω := fun heq ↦ by
    have h := congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ (f (s₁ * star s₁)).re) heq
    rw [hω'p1] at h; linarith only [h, hφ_gt]
  exact ⟨B.spectralDim_strictMono_of_weight_lt h1 h2 hsum hω1 hφ1 hw1_pos hφ_gt hφ_lt,
    B.modularBeta_pos hφ_p1_pos hφ_lt,
    B.modularBeta_strictAnti_of_weight_lt hsum hω1 hφ1 hw1_pos hφ_gt hφ_lt,
    hnot_fix, ω', hω'1, hω'sc, B.scaleShiftPullback_fixed_of_rgFixed h1 h2 hsum hω'1 hω'sc,
    hω'ne, hω'p1, hω'p2, by simp only [spectralDim, hω'p1, hω'p2],
    by simp only [modularBeta, hω'p1, hω'p2]⟩

/-- For every `BoundedSystem` and every nonzero internal element `h : B.Alg`, there exists a
generating Cuntz pair `(s₁, s₂)` and the unique `selfConsistentRG`-fixed minimizer `ω` of
`projectionFreeEnergy (s₁ * star s₁) (scaledBranchModHam s₁ h)`, carrying on its full-GNS
`θ`-summable `(N, G)` spectral triple (1) a `ℤ₂` charge-parity grading `Γ`, (2) a pure-gauge
unitary fluctuation `U C_u`, (3) an even `k = 0` curved non-Abelian gauge 1-form `A` with depth-2
non-equilibrium defect and back-reacted state `ψ_A` selecting a shifted IR fixed point `ω_A ≠ ω`,
(4) an odd charged `k = ±1` NCG Higgs fluctuation `Φ` exhibiting `ℤ₂`-invariant spontaneous
symmetry breaking for `higgsPotential` (`V(0) > 0`, `V(±Φ) = 0`, `Γ R_{D + Φ} Γ = R_{D - Φ}`,
opposite nonzero VEVs on `s₁ + star s₁`, and the continuous family for `0 < ‖s_v'‖ ≤ ‖s_v‖`),
unified with `A` in `R_tot = connesFluctResolvent ω R_D (A + Φ)`, and (5) operator square bounds
`R_A* R_A = M* R_D^2 M ≤ ‖M‖² R_D²` (and for `R_tot`) yielding direct finite trace functionals
`τ_A_true`, `τ_tot_true` (together with their unitary gauge transforms `τ_Au_true`, `τ_totu_true`,
operator-trace localization, IR trace jump over `τ_t`, explicit upper bounds `< ‖H‖ + 1`, and
non-proportionality to `ω`) for `H_A` and `H_tot` on all of `ω.GNS`. -/
theorem exists_full_gns_higgs_and_heat_action_witness {h : B.Alg} (hh : h ≠ 0) :
    ∃ (s₁ s₂ u X Y s_v : B.Alg)
      (ω ψ_A ω_A ψ_tot ω_tot ψ_higgs_pos ψ_higgs_neg ψ_tot_neg : B.Alg →ₚ[ℂ] ℂ)
      (Q₀₀ Q₁₁ Q₁m₁ R_D Γ U C_s₁ C_s₂ C_s₁Star C_s₂Star C_u C_X C_Y : ω.GNS →L[ℂ] ω.GNS)
      (A M R_A Φ M_tot R_tot : ω.GNS →L[ℂ] ω.GNS)
      (M_higgs_pos M_higgs_neg R_higgs_pos R_higgs_neg R_tot_neg : ω.GNS →L[ℂ] ω.GNS),
      (star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤ ∧
      ω 1 = 1 ∧ B.selfConsistentRG s₁ s₂ ω = ω ∧ B.scaleShiftPullback s₁ s₂ ω = ω ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      (ω (s₂ * star s₂)).re < 1 ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧ ¬ Function.Surjective R_D ∧
      R_D (gnsCyclicVector ω) = gnsCyclicVector ω ∧
      B.resolventState ω R_D = ω ∧ ‖R_D‖ = 1 ∧
      IsSelfAdjoint Γ ∧ Γ.comp Γ = 1 ∧ Γ.comp R_D = R_D.comp Γ ∧
      Γ (gnsCyclicVector ω) = gnsCyclicVector ω ∧
      Γ.comp Q₁₁ = -Q₁₁ ∧ Γ.comp Q₁m₁ = -Q₁m₁ ∧
      (R_D.comp C_s₁).comp R_D = -B.gnsComm ω R_D s₁ ∧
      (R_D.comp C_s₂).comp R_D = -B.gnsComm ω R_D s₂ ∧
      (R_D.comp C_s₁Star).comp R_D = -B.gnsComm ω R_D (star s₁) ∧
      (R_D.comp C_s₂Star).comp R_D = -B.gnsComm ω R_D (star s₂) ∧
      C_s₁Star = -star C_s₁ ∧ C_s₂Star = -star C_s₂ ∧
      u = s₁ * star s₂ + s₂ * star s₁ ∧ star u = u ∧ u * u = 1 ∧
      U = ω.gnsStarAlgHom u ∧ (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      (R_D.comp C_u).comp R_D = -B.gnsComm ω R_D u ∧
      B.connesFluctResolvent ω R_D (U.comp C_u) = (U.comp R_D).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (U.comp C_u)‖ = ‖R_D‖) ∧
      (X = s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁ ∧
      Y = Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁) ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      (R_D.comp C_X).comp R_D = -B.gnsComm ω R_D X ∧
      (R_D.comp C_Y).comp R_D = -B.gnsComm ω R_D Y ∧
      IsSelfAdjoint A ∧ Γ.comp A = A.comp Γ ∧
      M.comp (1 + A.comp R_D) = 1 ∧ (1 + A.comp R_D).comp M = 1 ∧
      R_A = B.connesFluctResolvent ω R_D A ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A).comp R_A) ∧ R_A - R_D = -((R_A.comp A).comp R_D) ∧
      (⟪gnsCyclicVector ω, A (gnsCyclicVector ω)⟫_ℂ).re < 0 ∧ ‖R_D‖ < ‖R_A‖ ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A) =
        (U.comp R_A).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A)‖ = ‖R_A‖ ∧
      Γ.comp R_A = R_A.comp Γ ∧
      Q₁₁ (R_A (gnsCyclicVector ω)) = 0 ∧ Q₁m₁ (R_A (gnsCyclicVector ω)) = 0 ∧
      ω (s₁ + star s₁) = 0 ∧ ψ_A (s₁ + star s₁) = 0 ∧
      ψ_A = B.resolventState ω R_A ∧ ψ_A 1 = 1 ∧
      (ω (s₁ * star s₁)).re < (ψ_A (s₁ * star s₁)).re ∧
      (ψ_A (s₁ * star s₁)).re < (ψ_A (s₂ * star s₂)).re ∧
      (ψ_A (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
      0 < (ψ_A (s₁ * (s₁ * star s₁) * star s₁)).re ∧
      (ψ_A (s₁ * (s₁ * star s₁) * star s₁)).re <
        (ω (s₁ * star s₁)).re * (ψ_A (s₁ * star s₁)).re ∧
      0 < B.spectralDim s₁ s₂ ω ∧ B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ_A ∧
      0 < B.modularBeta s₁ s₂ ψ_A ∧ B.modularBeta s₁ s₂ ψ_A < B.modularBeta s₁ s₂ ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ_A ≠ ψ_A ∧
      ω_A 1 = 1 ∧ B.selfConsistentRG s₁ s₂ ω_A = ω_A ∧ B.scaleShiftPullback s₁ s₂ ω_A = ω_A ∧
      ω_A ≠ ω ∧ ω_A (s₁ * star s₁) = ψ_A (s₁ * star s₁) ∧
      ω_A (s₂ * star s₂) = ψ_A (s₂ * star s₂) ∧
      B.spectralDim s₁ s₂ ω_A = B.spectralDim s₁ s₂ ψ_A ∧
      B.modularBeta s₁ s₂ ω_A = B.modularBeta s₁ s₂ ψ_A) ∧
      (IsSelfAdjoint Φ ∧ Γ.comp Φ = -(Φ.comp Γ) ∧
      Q₀₀ (Φ (gnsCyclicVector ω)) = 0 ∧
      Φ (gnsCyclicVector ω) = Q₁₁ (Φ (gnsCyclicVector ω)) + Q₁m₁ (Φ (gnsCyclicVector ω)) ∧
      Q₁₁ (Φ (gnsCyclicVector ω)) ≠ 0 ∧ Q₁m₁ (Φ (gnsCyclicVector ω)) ≠ 0 ∧
      M_tot.comp (1 + (A + Φ).comp R_D) = 1 ∧ (1 + (A + Φ).comp R_D).comp M_tot = 1 ∧
      R_tot = B.connesFluctResolvent ω R_D (A + Φ) ∧
      IsSelfAdjoint R_tot ∧ Function.Injective R_tot ∧
      R_tot - R_D = -((R_D.comp (A + Φ)).comp R_tot) ∧
      R_tot - R_D = -((R_tot.comp (A + Φ)).comp R_D) ∧
      R_tot - R_A = -((R_A.comp Φ).comp R_tot) ∧
      R_tot - R_A = -((R_tot.comp Φ).comp R_A) ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u (A + Φ)) =
        (U.comp R_tot).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u (A + Φ))‖ = ‖R_tot‖ ∧
      Q₁₁ (R_tot (gnsCyclicVector ω)) ≠ 0 ∧ Q₁m₁ (R_tot (gnsCyclicVector ω)) ≠ 0 ∧
      R_tot ≠ R_A ∧ R_tot ≠ R_D ∧ ‖R_D‖ < ‖R_tot‖ ∧
      ψ_tot = B.resolventState ω R_tot ∧ ψ_tot 1 = 1 ∧
      (ω (s₁ * star s₁)).re < (ψ_tot (s₁ * star s₁)).re ∧
      (ψ_tot (s₁ * star s₁)).re < (ψ_tot (s₂ * star s₂)).re ∧
      (ψ_tot (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
      0 < (ψ_tot (s₁ + star s₁)).re ∧
      B.spectralDim s₁ s₂ ω < B.spectralDim s₁ s₂ ψ_tot ∧
      0 < B.modularBeta s₁ s₂ ψ_tot ∧ B.modularBeta s₁ s₂ ψ_tot < B.modularBeta s₁ s₂ ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ_tot ≠ ψ_tot ∧
      ω_tot 1 = 1 ∧ B.selfConsistentRG s₁ s₂ ω_tot = ω_tot ∧
      B.scaleShiftPullback s₁ s₂ ω_tot = ω_tot ∧
      ω_tot ≠ ω ∧ ω_tot (s₁ * star s₁) = ψ_tot (s₁ * star s₁) ∧
      ω_tot (s₂ * star s₂) = ψ_tot (s₂ * star s₂) ∧
      B.spectralDim s₁ s₂ ω_tot = B.spectralDim s₁ s₂ ψ_tot ∧
      B.modularBeta s₁ s₂ ω_tot = B.modularBeta s₁ s₂ ψ_tot) ∧
      (let H_mod := B.scaledBranchModHam s₁ h
       (ω (s₁ * star s₁)).re = (1 + NormedSpace.exp ‖h‖)⁻¹ ∧
       (ω (s₂ * star s₂)).re = NormedSpace.exp ‖h‖ / (1 + NormedSpace.exp ‖h‖) ∧
       B.modularBeta s₁ s₂ ω = ‖h‖ ∧
       (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
         B.projectionFreeEnergy (s₁ * star s₁) H_mod ω ≤
           B.projectionFreeEnergy (s₁ * star s₁) H_mod φ ∧
         (B.projectionFreeEnergy (s₁ * star s₁) H_mod φ =
             B.projectionFreeEnergy (s₁ * star s₁) H_mod ω ↔
           φ (s₁ * star s₁) = ω (s₁ * star s₁))) ∧
       (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → B.selfConsistentRG s₁ s₂ φ = φ →
         B.projectionFreeEnergy (s₁ * star s₁) H_mod φ =
           B.projectionFreeEnergy (s₁ * star s₁) H_mod ω → φ = ω) ∧
       (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → φ (s₁ * star s₁) = φ (s₂ * star s₂) →
         B.projectionFreeEnergy (s₁ * star s₁) H_mod ω <
           B.projectionFreeEnergy (s₁ * star s₁) H_mod φ)) ∧
      ((star R_A).comp R_A = ((star M).comp (R_D.comp R_D)).comp M ∧
        (∀ v : ω.GNS, (⟪v, ((star R_A).comp R_A) v⟫_ℂ).re ≤
          (‖M‖ * ‖M‖) * (⟪v, (R_D.comp R_D) v⟫_ℂ).re) ∧
        (star R_tot).comp R_tot = ((star M_tot).comp (R_D.comp R_D)).comp M_tot ∧
        (∀ v : ω.GNS, (⟪v, ((star R_tot).comp R_tot) v⟫_ℂ).re ≤
          (‖M_tot‖ * ‖M_tot‖) * (⟪v, (R_D.comp R_D) v⟫_ℂ).re)) ∧
      (s_v ≠ 0 ∧
        B.gnsAnticomm ω Γ (s₁ + star s₁) = 0 ∧
        0 < B.higgsPotential ω R_D s_v 0 ∧
        B.higgsPotential ω R_D s_v 0 = ‖s_v‖ * ‖s_v‖ ∧
        (∀ ψ : B.Alg, 0 ≤ B.higgsPotential ω R_D s_v (ω.gnsStarAlgHom ψ)) ∧
        (∀ c : B.Alg,
          0 ≤ B.higgsPotential ω R_D s_v
            ((ω.gnsStarAlgHom (((‖c‖ : ℝ) : ℂ) • (1 : B.Alg))).comp Φ)) ∧
        (∀ c : B.Alg, ‖c‖ ≤ 1 →
          let Φ_c := (ω.gnsStarAlgHom (((‖c‖ : ℝ) : ℂ) • (1 : B.Alg))).comp Φ
          ∃ M_p M_m : ω.GNS →L[ℂ] ω.GNS,
            Γ.comp Φ_c = -(Φ_c.comp Γ) ∧
            M_p.comp (1 + Φ_c.comp R_D) = 1 ∧ (1 + Φ_c.comp R_D).comp M_p = 1 ∧
            M_m.comp (1 + (-Φ_c).comp R_D) = 1 ∧ (1 + (-Φ_c).comp R_D).comp M_m = 1 ∧
            (Γ.comp (B.connesFluctResolvent ω R_D Φ_c)).comp Γ =
              B.connesFluctResolvent ω R_D (-Φ_c) ∧
            B.higgsPotential ω R_D s_v Φ_c = B.higgsPotential ω R_D s_v (-Φ_c) ∧
            B.resolventState ω (B.connesFluctResolvent ω R_D Φ_c) (s₁ + star s₁) =
              -B.resolventState ω (B.connesFluctResolvent ω R_D (-Φ_c)) (s₁ + star s₁)) ∧
        M_higgs_pos.comp (1 + Φ.comp R_D) = 1 ∧ (1 + Φ.comp R_D).comp M_higgs_pos = 1 ∧
        M_higgs_neg.comp (1 + (-Φ).comp R_D) = 1 ∧ (1 + (-Φ).comp R_D).comp M_higgs_neg = 1 ∧
        R_higgs_pos = B.connesFluctResolvent ω R_D Φ ∧
        R_higgs_neg = B.connesFluctResolvent ω R_D (-Φ) ∧
        IsSelfAdjoint R_higgs_pos ∧ Function.Injective R_higgs_pos ∧
        IsSelfAdjoint R_higgs_neg ∧ Function.Injective R_higgs_neg ∧
        (Γ.comp R_higgs_pos).comp Γ = R_higgs_neg ∧
        B.higgsPotential ω R_D s_v Φ = 0 ∧
        B.higgsPotential ω R_D s_v (-Φ) = 0 ∧
        ψ_higgs_pos = B.resolventState ω R_higgs_pos ∧
        ψ_higgs_neg = B.resolventState ω R_higgs_neg ∧
        ψ_higgs_pos 1 = 1 ∧ ψ_higgs_neg 1 = 1 ∧
        ψ_higgs_pos (s₁ + star s₁) = -ψ_higgs_neg (s₁ + star s₁) ∧
        ψ_higgs_pos (s₁ + star s₁) ≠ 0 ∧
        0 < (ψ_higgs_pos (s₁ + star s₁)).re ∧
        (ψ_higgs_neg (s₁ + star s₁)).re < 0 ∧
        R_tot_neg = B.connesFluctResolvent ω R_D (A - Φ) ∧
        (Γ.comp R_tot).comp Γ = R_tot_neg ∧
        ψ_tot_neg = B.resolventState ω R_tot_neg ∧
        ψ_tot (s₁ + star s₁) = -ψ_tot_neg (s₁ + star s₁) ∧
        (∀ s_v' : B.Alg, s_v' ≠ 0 → ‖s_v'‖ ≤ ‖s_v‖ →
          ∃ Φ_v M_p M_m : ω.GNS →L[ℂ] ω.GNS,
            IsSelfAdjoint Φ_v ∧ Γ.comp Φ_v = -(Φ_v.comp Γ) ∧
            Q₀₀ (Φ_v (gnsCyclicVector ω)) = 0 ∧
            Φ_v (gnsCyclicVector ω) =
              Q₁₁ (Φ_v (gnsCyclicVector ω)) + Q₁m₁ (Φ_v (gnsCyclicVector ω)) ∧
            Q₁₁ (Φ_v (gnsCyclicVector ω)) ≠ 0 ∧ Q₁m₁ (Φ_v (gnsCyclicVector ω)) ≠ 0 ∧
            M_p.comp (1 + Φ_v.comp R_D) = 1 ∧ (1 + Φ_v.comp R_D).comp M_p = 1 ∧
            M_m.comp (1 + (-Φ_v).comp R_D) = 1 ∧ (1 + (-Φ_v).comp R_D).comp M_m = 1 ∧
            0 < B.higgsPotential ω R_D s_v' 0 ∧
            B.higgsPotential ω R_D s_v' Φ_v = 0 ∧
            B.higgsPotential ω R_D s_v' (-Φ_v) = 0 ∧
            (Γ.comp (B.connesFluctResolvent ω R_D Φ_v)).comp Γ =
              B.connesFluctResolvent ω R_D (-Φ_v) ∧
            B.resolventState ω (B.connesFluctResolvent ω R_D Φ_v) (s₁ + star s₁) =
              -B.resolventState ω (B.connesFluctResolvent ω R_D (-Φ_v)) (s₁ + star s₁) ∧
            0 < (B.resolventState ω (B.connesFluctResolvent ω R_D Φ_v) (s₁ + star s₁)).re ∧
            (B.resolventState ω (B.connesFluctResolvent ω R_D (-Φ_v)) (s₁ + star s₁)).re < 0)) ∧
      (∃ s₀ : B.Alg, s₀ ≠ 0 ∧
        ∀ s : B.Alg, s ≠ 0 →
          ∃ (H_t H_pg H_A H_tot H_Au H_totu : ω.GNS →L[ℂ] ω.GNS)
            (τ_t τ_pg τ_A τ_tot τ_A_true τ_Au_true τ_tot_true τ_totu_true : B.Alg →ₚ[ℂ] ℂ),
            IsSelfAdjoint H_t ∧ IsSelfAdjoint H_pg ∧ IsSelfAdjoint H_A ∧ IsSelfAdjoint H_tot ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, H_t v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, H_pg v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, H_A v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, H_tot v⟫_ℂ).re) ∧
            H_pg = (U.comp H_t).comp (star U) ∧
            ‖H_pg‖ = ‖H_t‖ ∧ ‖H_t‖ = 1 ∧
            ‖H_A‖ = NormedSpace.exp (‖s‖ * (1 - (‖R_A‖ * ‖R_A‖)⁻¹)) ∧
            ‖H_t‖ < ‖H_A‖ ∧
            ‖H_tot‖ = NormedSpace.exp (‖s‖ * (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹)) ∧
            ‖H_t‖ < ‖H_tot‖ ∧
            H_Au = (U.comp H_A).comp (star U) ∧
            H_totu = (U.comp H_tot).comp (star U) ∧
            (∀ a : B.Alg, τ_pg a = τ_t (star u * a * u)) ∧
            τ_pg 1 = τ_t 1 ∧
            1 < (τ_t 1).re ∧
            (∀ a : B.Alg, 0 ≤ a → (ω a).re ≤ (τ_t a).re) ∧
            (∀ v : ω.GNS, (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, (⟪v, H_pg v⟫_ℂ).re ≤ (τ_pg 1).re * (⟪v, v⟫_ℂ).re) ∧
            1 < (τ_A 1).re ∧ 1 < (τ_tot 1).re ∧
            (∀ a : B.Alg, 0 ≤ a → (ψ_A a).re ≤ (τ_A a).re) ∧
            (∀ a : B.Alg, 0 ≤ a → (ψ_tot a).re ≤ (τ_tot a).re) ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, ((star M).comp (H_t.comp M)) v⟫_ℂ).re ∧
              (⟪v, ((star M).comp (H_t.comp M)) v⟫_ℂ).re ≤ (τ_A 1).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, 0 ≤ (⟪v, ((star M_tot).comp (H_t.comp M_tot)) v⟫_ℂ).re ∧
              (⟪v, ((star M_tot).comp (H_t.comp M_tot)) v⟫_ℂ).re ≤
                (τ_tot 1).re * (⟪v, v⟫_ℂ).re) ∧
            (1 < (τ_A_true 1).re ∧ 1 < (τ_tot_true 1).re ∧
              ‖H_A‖ ≤ (τ_A_true 1).re ∧ ‖H_tot‖ ≤ (τ_tot_true 1).re ∧
              (∀ a : B.Alg, τ_Au_true a = τ_A_true (star u * a * u)) ∧
              τ_Au_true 1 = τ_A_true 1 ∧
              (∀ a : B.Alg, τ_totu_true a = τ_tot_true (star u * a * u)) ∧
              τ_totu_true 1 = τ_tot_true 1 ∧
              (∀ v : ω.GNS, (⟪v, H_A v⟫_ℂ).re ≤ (τ_A_true 1).re * (⟪v, v⟫_ℂ).re) ∧
              (∀ v : ω.GNS, (⟪v, H_Au v⟫_ℂ).re ≤ (τ_Au_true 1).re * (⟪v, v⟫_ℂ).re) ∧
              (∀ v : ω.GNS, (⟪v, H_tot v⟫_ℂ).re ≤ (τ_tot_true 1).re * (⟪v, v⟫_ℂ).re) ∧
              (∀ v : ω.GNS, (⟪v, H_totu v⟫_ℂ).re ≤ (τ_totu_true 1).re * (⟪v, v⟫_ℂ).re) ∧
              (∀ (a : B.Alg) (v : ω.GNS),
                (⟪ω.gnsStarAlgHom a v, H_A (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
                  (τ_A_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
              (∀ (a : B.Alg) (v : ω.GNS),
                (⟪ω.gnsStarAlgHom a v, H_Au (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
                  (τ_Au_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
              (∀ (a : B.Alg) (v : ω.GNS),
                (⟪ω.gnsStarAlgHom a v, H_tot (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
                  (τ_tot_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
              (∀ (a : B.Alg) (v : ω.GNS),
                (⟪ω.gnsStarAlgHom a v, H_totu (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
                  (τ_totu_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
              (∀ a b : B.Alg, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
                (⟪ω.gnsStarAlgHom a (gnsCyclicVector ω),
                    H_A (ω.gnsStarAlgHom a (gnsCyclicVector ω))⟫_ℂ +
                  ⟪ω.gnsStarAlgHom b (gnsCyclicVector ω),
                    H_A (ω.gnsStarAlgHom b (gnsCyclicVector ω))⟫_ℂ).re ≤ (τ_A_true 1).re) ∧
              (∀ a b : B.Alg, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
                (⟪ω.gnsStarAlgHom a (gnsCyclicVector ω),
                    H_tot (ω.gnsStarAlgHom a (gnsCyclicVector ω))⟫_ℂ +
                  ⟪ω.gnsStarAlgHom b (gnsCyclicVector ω),
                    H_tot (ω.gnsStarAlgHom b (gnsCyclicVector ω))⟫_ℂ).re ≤
                  (τ_tot_true 1).re)) ∧
            (‖s₀‖ ≤ ‖s‖ →
              (τ_t 1).re < (τ_A 1).re ∧
              (τ_t 1).re < (τ_tot 1).re ∧
              (τ_t 1).re < ‖H_A‖ ∧
              (τ_t 1).re < ‖H_tot‖ ∧
              (τ_t 1).re < (τ_A_true 1).re ∧
              (τ_t 1).re < (τ_tot_true 1).re ∧
              (τ_A_true 1).re < ‖H_A‖ + 1 ∧
              (τ_tot_true 1).re < ‖H_tot‖ + 1 ∧
              (ω (s₁ * star s₁)).re * (τ_A_true 1).re < (τ_A_true (s₁ * star s₁)).re ∧
              (ω (s₁ * star s₁)).re * (τ_tot_true 1).re < (τ_tot_true (s₁ * star s₁)).re ∧
              (∀ τ' : B.Alg →ₚ[ℂ] ℂ, (τ' 1).re ≤ (τ_t 1).re →
                ∃ v : ω.GNS, (τ' 1).re * (⟪v, v⟫_ℂ).re < (⟪v, H_A v⟫_ℂ).re) ∧
              (∀ τ' : B.Alg →ₚ[ℂ] ℂ, (τ' 1).re ≤ (τ_t 1).re →
                ∃ v : ω.GNS, (τ' 1).re * (⟪v, v⟫_ℂ).re < (⟪v, H_tot v⟫_ℂ).re))) := by
  refine B.cuntz_gen.elim fun s₁ hs ↦ hs.elim fun s₂ hs ↦ ?_
  have h1 := hs.1
  have h2 := hs.2.1
  have hsum := hs.2.2.1
  have hgen := hs.2.2.2
  refine (B.exists_unique_scaled_freeEnergy_minimizer_powers_state h1 h2 hsum hgen hh).elim
    fun ω hfe ↦ ?_
  have hω1 := hfe.1
  have hωsc := hfe.2.1
  have hωsh := hfe.2.2.1
  have hw1_pos := hfe.2.2.2.1
  have hw1_lt_w2 := hfe.2.2.2.2.1
  have hw2_lt1 := hfe.2.2.2.2.2.1
  have hfe_block := hfe.2.2.2.2.2.2
  have hkms := B.weighted_pair_kms h1 h2 hsum hωsc
  have hωc11 := hkms.1
  have hωc22 := hkms.2.1
  have hωc12 := hkms.2.2.1
  have hωc21 := hkms.2.2.2.1
  have hωL1 := hkms.2.2.2.2.1
  have hωL2 := hkms.2.2.2.2.2.1
  refine (exists_full_gns_higgs_and_heat_response h1 h2 hsum hgen hω1 hw1_pos hw1_lt_w2
      hw2_lt1 hωc11 hωc22 hωc12 hωc21 hωL1 hωL2).elim fun u h ↦
    h.elim fun X h ↦ h.elim fun Y h ↦ h.elim fun s_v h ↦
    h.elim fun Q₀₀ h ↦ h.elim fun Q₁₁ h ↦
    h.elim fun Q₁m₁ h ↦ h.elim fun R_D h ↦ h.elim fun Γ h ↦ h.elim fun U h ↦
    h.elim fun C_s₁ h ↦ h.elim fun C_s₂ h ↦ h.elim fun C_s₁Star h ↦ h.elim fun C_s₂Star h ↦
    h.elim fun C_u h ↦ h.elim fun C_X h ↦ h.elim fun C_Y h ↦ h.elim fun A h ↦
    h.elim fun M h ↦ h.elim fun R_A h ↦ h.elim fun Φ h ↦ h.elim fun M_tot h ↦
    h.elim fun R_tot h ↦ h.elim fun M_higgs_pos h ↦ h.elim fun M_higgs_neg h ↦
    h.elim fun R_higgs_pos h ↦ h.elim fun R_higgs_neg h ↦ h.elim fun R_tot_neg h ↦ ?_
  have hRD_sa := h.1
  have hRD_inj := h.2.1
  have hRD_not_surj := h.2.2.1
  have hRD_Ω := h.2.2.2.1
  have hRD_norm := h.2.2.2.2.1
  have h := h.2.2.2.2.2
  have hΓ_sa := h.1
  have hΓ_sq := h.2.1
  have hΓ_RD := h.2.2.1
  have hΓ_Ω := h.2.2.2.1
  have hΓ_Q11 := h.2.2.2.2.1
  have hΓ_Q1m1 := h.2.2.2.2.2.1
  have hΓ_O := h.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2
  have hCs₁_id := h.1
  have hCs₂_id := h.2.1
  have hCs₁Star_id := h.2.2.1
  have hCs₂Star_id := h.2.2.2.1
  have hCs₁Star_eq := h.2.2.2.2.1
  have hCs₂Star_eq := h.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2
  have hu_eq := h.1
  have hu_star := h.2.1
  have hu_sq := h.2.2.1
  have hU_eq := h.2.2.2.1
  have hU1 := h.2.2.2.2.1
  have hU2 := h.2.2.2.2.2.1
  have hCu_id := h.2.2.2.2.2.2.1
  have hCu_id' : (R_D.comp C_u).comp R_D = -B.gnsComm ω R_D u := by rwa [hU_eq] at hCu_id
  have hpg1 := h.2.2.2.2.2.2.2.1
  have hpg2 := h.2.2.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2.2.2
  have hX_eq := h.1
  have hY_eq := h.2.1
  have hX_sa := h.2.2.1
  have hY_sa := h.2.2.2.1
  have hCX_id := h.2.2.2.2.1
  have hCY_id := h.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2
  have hA_sa := h.1
  have hΓ_A := h.2.1
  have hML := h.2.2.1
  have hMR := h.2.2.2.1
  have hRA_eq := h.2.2.2.2.1
  have hRA_sa := h.2.2.2.2.2.1
  have hRA_inj := h.2.2.2.2.2.2.1
  have hres_r := h.2.2.2.2.2.2.2.1
  have hres_l := h.2.2.2.2.2.2.2.2.1
  have hAvac := h.2.2.2.2.2.2.2.2.2.1
  have hRD_lt_RA := h.2.2.2.2.2.2.2.2.2.2.1
  have hgaugeA1 := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hgaugeA2 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hΓ_RA := h.1
  have hQ11_vA := h.2.1
  have hQ1m1_vA := h.2.2.1
  have hω_odd0 := h.2.2.2.1
  have hψA_odd0 := h.2.2.2.2.1
  have hψA1 := h.2.2.2.2.2.1
  have hψA_p1_gt := h.2.2.2.2.2.2.1
  have hψA_p1_lt_p2 := h.2.2.2.2.2.2.2.1
  have hψA_p2_lt := h.2.2.2.2.2.2.2.2.1
  have hψA_P11_pos := h.2.2.2.2.2.2.2.2.2.1
  have hψA_P11_lt := h.2.2.2.2.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2.2.2.2.2
  have hΦ_sa := h.1
  have hΓ_Φ := h.2.1
  have hQ00_Φ := h.2.2.1
  have hΦ_split := h.2.2.2.1
  have hQ11_Φ_ne := h.2.2.2.2.1
  have hQ1m1_Φ_ne := h.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2
  have hMtot_L := h.1
  have hMtot_R := h.2.1
  have hRtot_eq := h.2.2.1
  have hRtot_sa := h.2.2.2.1
  have hRtot_inj := h.2.2.2.2.1
  have hresD_r := h.2.2.2.2.2.1
  have hresD_l := h.2.2.2.2.2.2.1
  have hresA_r := h.2.2.2.2.2.2.2.1
  have hresA_l := h.2.2.2.2.2.2.2.2.1
  have hgaugeTot1 := h.2.2.2.2.2.2.2.2.2.1
  have hgaugeTot2 := h.2.2.2.2.2.2.2.2.2.2.1
  have h := h.2.2.2.2.2.2.2.2.2.2.2
  have hQ11_tot_ne := h.1
  have hQ1m1_tot_ne := h.2.1
  have hRtot_ne_RA := h.2.2.1
  have hRtot_ne_RD := h.2.2.2.1
  have hRD_lt_Rtot := h.2.2.2.2.1
  have hψtot1 := h.2.2.2.2.2.1
  have hψtot_p1_gt := h.2.2.2.2.2.2.1
  have hψtot_p1_lt_p2 := h.2.2.2.2.2.2.2.1
  have hψtot_p2_lt := h.2.2.2.2.2.2.2.2.1
  have hvev_tot_pos := h.2.2.2.2.2.2.2.2.2.1
  have hsq_ops := h.2.2.2.2.2.2.2.2.2.2.1
  have hssb := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hheat := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hRD_Ω' : R_D (gnsCyclicVector ω) = gnsCyclicVector ω := hRD_Ω
  have hRD_state : B.resolventState ω R_D = ω := by
    ext a
    change (⟪R_D (gnsCyclicVector ω), R_D (gnsCyclicVector ω)⟫_ℂ)⁻¹ *
      ⟪R_D (gnsCyclicVector ω), ω.gnsStarAlgHom a (R_D (gnsCyclicVector ω))⟫_ℂ = ω a
    rw [hRD_Ω', gns_expectation ω a]
    have hnorm : ⟪gnsCyclicVector ω, gnsCyclicVector ω⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, gns_cyclicVector_norm_eq_one ω hω1]; simp
    rw [hnorm, inv_one, one_mul]
  let ψ_A : B.Alg →ₚ[ℂ] ℂ := B.resolventState ω R_A
  let ψ_tot : B.Alg →ₚ[ℂ] ℂ := B.resolventState ω R_tot
  let ψ_higgs_pos : B.Alg →ₚ[ℂ] ℂ := B.resolventState ω R_higgs_pos
  let ψ_higgs_neg : B.Alg →ₚ[ℂ] ℂ := B.resolventState ω R_higgs_neg
  let ψ_tot_neg : B.Alg →ₚ[ℂ] ℂ := B.resolventState ω R_tot_neg
  have hψA1' : ψ_A 1 = 1 := hψA1
  have hψA_p1_gt' : (ω (s₁ * star s₁)).re < (ψ_A (s₁ * star s₁)).re := hψA_p1_gt
  have hψA_p1_lt_p2' : (ψ_A (s₁ * star s₁)).re < (ψ_A (s₂ * star s₂)).re := hψA_p1_lt_p2
  have hψA_p2_lt' : (ψ_A (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re := hψA_p2_lt
  have hψtot1' : ψ_tot 1 = 1 := hψtot1
  have hψtot_p1_gt' : (ω (s₁ * star s₁)).re < (ψ_tot (s₁ * star s₁)).re := hψtot_p1_gt
  have hψtot_p1_lt_p2' : (ψ_tot (s₁ * star s₁)).re < (ψ_tot (s₂ * star s₂)).re := hψtot_p1_lt_p2
  have hψtot_p2_lt' : (ψ_tot (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re := hψtot_p2_lt
  have hbrA := B.backreaction_branch_props h1 h2 hsum hgen hω1 hw1_pos hψA1' hψA_p1_gt'
    hψA_p1_lt_p2'
  have hdimA_lt := hbrA.1
  have hβA_pos := hbrA.2.1
  have hβA_lt := hbrA.2.2.1
  have hnot_frozenA := hbrA.2.2.2.1
  have hbrTot := B.backreaction_branch_props h1 h2 hsum hgen hω1 hw1_pos hψtot1' hψtot_p1_gt'
    hψtot_p1_lt_p2'
  have hdimTot_lt := hbrTot.1
  have hβTot_pos := hbrTot.2.1
  have hβTot_lt := hbrTot.2.2.1
  have hnot_frozenTot := hbrTot.2.2.2.1
  refine hbrA.2.2.2.2.elim fun ω_A hωA ↦ hbrTot.2.2.2.2.elim fun ω_tot hωtot ↦ ?_
  have hdim_ω_pos : 0 < B.spectralDim s₁ s₂ ω := B.spectralDim_pos h1 h2 hsum hw1_pos hw1_lt_w2
  refine ⟨s₁, s₂, u, X, Y, s_v, ω, ψ_A, ω_A, ψ_tot, ω_tot, ψ_higgs_pos, ψ_higgs_neg, ψ_tot_neg,
    Q₀₀, Q₁₁, Q₁m₁, R_D, Γ, U, C_s₁, C_s₂, C_s₁Star, C_s₂Star, C_u, C_X, C_Y,
    A, M, R_A, Φ, M_tot, R_tot, M_higgs_pos, M_higgs_neg, R_higgs_pos, R_higgs_neg, R_tot_neg,
    ⟨h1, h2, hsum, hgen, hω1, hωsc, hωsh,
      hw1_pos, hw1_lt_w2, hw2_lt1,
      hRD_sa, hRD_inj, hRD_not_surj, hRD_Ω, hRD_state, hRD_norm,
      hΓ_sa, hΓ_sq, hΓ_RD, hΓ_Ω, hΓ_Q11, hΓ_Q1m1,
      hCs₁_id, hCs₂_id, hCs₁Star_id, hCs₂Star_id, hCs₁Star_eq, hCs₂Star_eq,
      hu_eq, hu_star, hu_sq, hU_eq, hU1, hU2, hCu_id', hpg1, hpg2⟩,
    ⟨hX_eq, hY_eq, hX_sa, hY_sa, hCX_id, hCY_id,
      hA_sa, hΓ_A, hML, hMR, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hAvac, hRD_lt_RA,
      hgaugeA1, hgaugeA2, hΓ_RA, hQ11_vA, hQ1m1_vA, hω_odd0, hψA_odd0,
      rfl, hψA1', hψA_p1_gt', hψA_p1_lt_p2', hψA_p2_lt', hψA_P11_pos, hψA_P11_lt,
      hdim_ω_pos, hdimA_lt, hβA_pos, hβA_lt, hnot_frozenA,
      hωA.1, hωA.2.1, hωA.2.2.1, hωA.2.2.2.1, hωA.2.2.2.2.1, hωA.2.2.2.2.2.1,
      hωA.2.2.2.2.2.2.1, hωA.2.2.2.2.2.2.2⟩,
    ⟨hΦ_sa, hΓ_Φ, hQ00_Φ, hΦ_split, hQ11_Φ_ne, hQ1m1_Φ_ne,
      hMtot_L, hMtot_R, hRtot_eq, hRtot_sa, hRtot_inj, hresD_r, hresD_l, hresA_r, hresA_l,
      hgaugeTot1, hgaugeTot2, hQ11_tot_ne, hQ1m1_tot_ne, hRtot_ne_RA, hRtot_ne_RD, hRD_lt_Rtot,
      rfl, hψtot1', hψtot_p1_gt', hψtot_p1_lt_p2', hψtot_p2_lt', hvev_tot_pos,
      hdimTot_lt, hβTot_pos, hβTot_lt, hnot_frozenTot,
      hωtot.1, hωtot.2.1, hωtot.2.2.1, hωtot.2.2.2.1, hωtot.2.2.2.2.1, hωtot.2.2.2.2.2.1,
      hωtot.2.2.2.2.2.2.1, hωtot.2.2.2.2.2.2.2⟩,
    hfe_block, hsq_ops, ?_, ?_⟩
  · have hsv_ne := hssb.1
    have hMhp_L := hssb.2.1
    have hMhp_R := hssb.2.2.1
    have hMhn_L := hssb.2.2.2.1
    have hMhn_R := hssb.2.2.2.2.1
    have hRhp_eq := hssb.2.2.2.2.2.1
    have hRhn_eq := hssb.2.2.2.2.2.2.1
    have hssb2 := hssb.2.2.2.2.2.2.2
    have hRhp_sa := hssb2.1
    have hRhp_inj := hssb2.2.1
    have hRhn_sa := hssb2.2.2.1
    have hRhn_inj := hssb2.2.2.2.1
    have hRhp_conj := hssb2.2.2.2.2.1
    have hRhp_sq := hssb2.2.2.2.2.2.1
    have hRhn_sq := hssb2.2.2.2.2.2.2.1
    have hRhp_1 := hssb2.2.2.2.2.2.2.2.1
    have hRhn_1 := hssb2.2.2.2.2.2.2.2.2.1
    have hRhp_vev_symm := hssb2.2.2.2.2.2.2.2.2.2.1
    have hRhp_vev_p := hssb2.2.2.2.2.2.2.2.2.2.2.1
    have hRhn_vev_n := hssb2.2.2.2.2.2.2.2.2.2.2.2.1
    have hssb3 := hssb2.2.2.2.2.2.2.2.2.2.2.2.2
    have hRtot_neg_eq := hssb3.1
    have hRtot_conj := hssb3.2.1
    have hRtot_vev_symm := hssb3.2.2.1
    have hray := hssb3.2.2.2.1
    have hfam := hssb3.2.2.2.2
    have hanti_O : B.gnsAnticomm ω Γ (s₁ + star s₁) = 0 := by
      unfold gnsAnticomm; rw [hΓ_O, neg_add_cancel]
    have hV0_of : ∀ s : B.Alg, B.higgsPotential ω R_D s 0 = ‖s‖ * ‖s‖ := fun s ↦ by
      have h0 : B.connesFluctResolvent ω R_D 0 (gnsCyclicVector ω) = gnsCyclicVector ω := by
        rw [connesFluctResolvent, ContinuousLinearMap.zero_comp, add_zero, Ring.inverse_one]
        change R_D (gnsCyclicVector ω) = gnsCyclicVector ω
        exact hRD_Ω'
      unfold higgsPotential
      rw [h0, gns_cyclicVector_norm_eq_one ω hω1, one_mul, sub_add_eq_sub_sub, sub_self, zero_sub,
        norm_neg, Real.norm_of_nonneg (norm_nonneg s)]
    have hV0_eq : B.higgsPotential ω R_D s_v 0 = ‖s_v‖ * ‖s_v‖ := hV0_of s_v
    have hV0_pos : 0 < B.higgsPotential ω R_D s_v 0 := by
      rw [hV0_eq]; exact mul_pos (norm_pos_iff.mpr hsv_ne) (norm_pos_iff.mpr hsv_ne)
    have hV_pos0 : B.higgsPotential ω R_D s_v Φ = 0 := by
      have hsq : ‖(B.connesFluctResolvent ω R_D Φ) (gnsCyclicVector ω)‖ *
          ‖(B.connesFluctResolvent ω R_D Φ) (gnsCyclicVector ω)‖ = 1 + ‖s_v‖ := by
        have heq : B.connesFluctResolvent ω R_D Φ = R_higgs_pos := hRhp_eq.symm
        rw [heq]; exact hRhp_sq
      unfold higgsPotential; rw [hsq, sub_self, norm_zero, mul_zero]
    have hV_neg0 : B.higgsPotential ω R_D s_v (-Φ) = 0 := by
      have hsq : ‖(B.connesFluctResolvent ω R_D (-Φ)) (gnsCyclicVector ω)‖ *
          ‖(B.connesFluctResolvent ω R_D (-Φ)) (gnsCyclicVector ω)‖ = 1 + ‖s_v‖ := by
        have heq : B.connesFluctResolvent ω R_D (-Φ) = R_higgs_neg := hRhn_eq.symm
        rw [heq]; exact hRhn_sq
      unfold higgsPotential; rw [hsq, sub_self, norm_zero, mul_zero]
    have hvev_ne0 : ψ_higgs_pos (s₁ + star s₁) ≠ 0 := fun h0 ↦ by
      have hre : (ψ_higgs_pos (s₁ + star s₁)).re = 0 := by rw [h0, Complex.zero_re]
      have hpos : 0 < (ψ_higgs_pos (s₁ + star s₁)).re := hRhp_vev_p
      linarith only [hre, hpos]
    refine ⟨hsv_ne, hanti_O, hV0_pos, hV0_eq, fun _ ↦ mul_self_nonneg _, fun _ ↦ mul_self_nonneg _,
      fun c hc ↦ ?_, hMhp_L, hMhp_R, hMhn_L, hMhn_R, hRhp_eq, hRhn_eq,
      hRhp_sa, hRhp_inj, hRhn_sa, hRhn_inj, hRhp_conj, hV_pos0, hV_neg0,
      rfl, rfl, hRhp_1, hRhn_1, hRhp_vev_symm, hvev_ne0, hRhp_vev_p, hRhn_vev_n,
      hRtot_neg_eq, hRtot_conj, rfl, hRtot_vev_symm, fun s_v' hne' hle' ↦ ?_⟩
    · intro Φ_c
      refine (hray c hc).elim fun M_p hr ↦ hr.elim fun M_m hr ↦ ?_
      have hVeq : B.higgsPotential ω R_D s_v Φ_c = B.higgsPotential ω R_D s_v (-Φ_c) := by
        have hneq : ‖(B.connesFluctResolvent ω R_D (-Φ_c)) (gnsCyclicVector ω)‖ =
            ‖(B.connesFluctResolvent ω R_D Φ_c) (gnsCyclicVector ω)‖ := hr.2.2.2.2.2.2.1
        unfold higgsPotential; rw [hneq]
      exact ⟨M_p, M_m, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
        hr.2.2.2.2.2.1, hVeq, hr.2.2.2.2.2.2.2⟩
    · refine (hfam s_v' hne' hle').elim fun Φ_v hf ↦ hf.elim fun M_p hf ↦ hf.elim fun M_m hf ↦ ?_
      have hf2 := hf.2.2.2.2.2.2
      have hf3 := hf2.2.2.2.2
      have hV0' : 0 < B.higgsPotential ω R_D s_v' 0 := by
        rw [hV0_of s_v']
        exact mul_pos (norm_pos_iff.mpr hne') (norm_pos_iff.mpr hne')
      have hVp' : B.higgsPotential ω R_D s_v' Φ_v = 0 := by
        have hsq : ‖(B.connesFluctResolvent ω R_D Φ_v) (gnsCyclicVector ω)‖ *
            ‖(B.connesFluctResolvent ω R_D Φ_v) (gnsCyclicVector ω)‖ = 1 + ‖s_v'‖ := hf3.2.1
        unfold higgsPotential; rw [hsq, sub_self, norm_zero, mul_zero]
      have hVm' : B.higgsPotential ω R_D s_v' (-Φ_v) = 0 := by
        have hsq : ‖(B.connesFluctResolvent ω R_D (-Φ_v)) (gnsCyclicVector ω)‖ *
            ‖(B.connesFluctResolvent ω R_D (-Φ_v)) (gnsCyclicVector ω)‖ = 1 + ‖s_v'‖ := hf3.2.2.1
        unfold higgsPotential; rw [hsq, sub_self, norm_zero, mul_zero]
      exact ⟨Φ_v, M_p, M_m, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
        hf2.1, hf2.2.1, hf2.2.2.1, hf2.2.2.2.1, hV0', hVp', hVm',
        hf3.1, hf3.2.2.2.1, hf3.2.2.2.2.1, hf3.2.2.2.2.2⟩
  · refine hheat.elim fun s₀ hs₀ ↦ ⟨s₀, hs₀.1, fun s hs ↦ ?_⟩
    let hk : (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) :=
      fun R ↦ cfc (fun x : ℝ ↦ (x * x⁻¹) * NormedSpace.exp (‖s‖ * (1 - (x * x)⁻¹))) R
    refine (hs₀.2 s hs).elim fun τ_t hτ ↦
      hτ.elim fun τ_pg hτ ↦ hτ.elim fun τ_A hτ ↦ hτ.elim fun τ_tot hτ ↦
      hτ.elim fun τ_A_true hτ ↦ hτ.elim fun τ_Au_true hτ ↦
      hτ.elim fun τ_tot_true hτ ↦ hτ.elim fun τ_totu_true hτ ↦ ?_
    have h1' := hτ.1
    have h2' := hτ.2.1
    have h3' := hτ.2.2.1
    have h4' := hτ.2.2.2.1
    have h5' := hτ.2.2.2.2.1
    have h6' := hτ.2.2.2.2.2.1
    have h7' := hτ.2.2.2.2.2.2.1
    have h8' := hτ.2.2.2.2.2.2.2.1
    have h9' := hτ.2.2.2.2.2.2.2.2.1
    have h10' := hτ.2.2.2.2.2.2.2.2.2.1
    have h11' := hτ.2.2.2.2.2.2.2.2.2.2.1
    have h12' := hτ.2.2.2.2.2.2.2.2.2.2.2.1
    have h13' := hτ.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h14' := hτ.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h15' := hτ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h16' := hτ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h17' := hτ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hrest := hτ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h18' := hrest.1
    have h19' := hrest.2.1
    have h20' := hrest.2.2.1
    have h21' := hrest.2.2.2.1
    have h22' := hrest.2.2.2.2.1
    have h23' := hrest.2.2.2.2.2.1
    have h24' := hrest.2.2.2.2.2.2.1
    have h25' := hrest.2.2.2.2.2.2.2.1
    have h26' := hrest.2.2.2.2.2.2.2.2.1
    have h27' := hrest.2.2.2.2.2.2.2.2.2.1
    have h28' := hrest.2.2.2.2.2.2.2.2.2.2.1
    have h29' := hrest.2.2.2.2.2.2.2.2.2.2.2.1
    have htrue := hrest.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hir := hrest.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨hk R_D, hk (B.connesFluctResolvent ω R_D (U.comp C_u)), hk R_A, hk R_tot,
      hk (B.connesFluctResolvent ω R_D ((U.comp A).comp (star U) + U.comp C_u)),
      hk (B.connesFluctResolvent ω R_D ((U.comp (A + Φ)).comp (star U) + U.comp C_u)),
      τ_t, τ_pg, τ_A, τ_tot, τ_A_true, τ_Au_true, τ_tot_true, τ_totu_true,
      h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13', h14', h15', h16', h17',
      h18', h19', h20', h21', h22', h23', h24', h25', h26', h27', h28', h29', htrue,
      fun hge ↦ ?_⟩
    have hir' := hir hge
    refine ⟨hir'.1, hir'.2.1, hir'.2.2.1, hir'.2.2.2.1,
      hir'.2.2.2.2.1, hir'.2.2.2.2.2.1, hir'.2.2.2.2.2.2.1, hir'.2.2.2.2.2.2.2.1,
      hir'.2.2.2.2.2.2.2.2.1, hir'.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
    · intro τ' hle
      by_contra hno
      push Not at hno
      linarith only [hle, hir'.2.2.2.2.2.2.2.2.2.2.1 τ' hno]
    · intro τ' hle
      by_contra hno
      push Not at hno
      linarith only [hle, hir'.2.2.2.2.2.2.2.2.2.2.2 τ' hno]

end InnerFluctuationsAndBackReaction

end BoundedSystem
