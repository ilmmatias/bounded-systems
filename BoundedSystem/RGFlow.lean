module

public import BoundedSystem.States

/-!
This module develops multi-step RG coarse-graining and a RG scale-metric for any `BoundedSystem`:

- Composition (`rgComp`), contractivity (`weightedCoarseMap_norm_le`), and orbits (`rgOrbit`) of the
  weighted coarse-graining map `weightedCoarseMap`.
- Norm convergence of `weightedCoarseMap` orbits to the fixed-point scalar expectation
  (`weighted_rg_fixed_point_mem_closure_orbit`) and uniqueness of arbitrary-weight RG-fixed
  states (`weighted_pair_state_unique`).
- A Rieffel-style RG Lipschitz seminorm (`rgLipNorm`), finite Connes–Rieffel scale pseudometric
  (`rgScaleDist`, `rgScaleDist_le_norm_sub`), and an anisotropic separation witness
  (`exists_anisotropic_rg_scale_metric_witness`).
- Powers-type modular KMS skew-commutation, nontrivial `ω`-preserving modular automorphism `σ`
  (`exists_modular_aut_witness`), and non-factorizing inter-scale covariance `scaleCov` decaying
  under RG coarse-graining (`exists_interscale_correlated_rg_witness`).
- Self-consistent nonlinear RG flow (`selfConsistentRG`), weight-free `scaleShift` pullback flow
  (`scaleShiftPullback`), `*-automorphism` covariance, left-inverse duality with
  `weightedCoarseMap`, and multi-step `scaleShift` branch-weight running
  (`exists_scaleShift_branch_flow_witness`).
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

section OneStepRG

/-- One-step RG pullback `ψ ↦ ψ ∘ L` of a state `ψ` along a positive coarse-graining map `L`. -/
noncomputable def rgPullback (L : B.Alg →ₚ[ℂ] B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap := ψ.toLinearMap.comp L.toLinearMap
  monotone' := fun _ _ hxy ↦ ψ.monotone (L.monotone hxy)

@[simp]
theorem rgPullback_apply (L : B.Alg →ₚ[ℂ] B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    B.rgPullback L ψ x = ψ (L x) :=
  rfl

theorem rgPullback_one {L : B.Alg →ₚ[ℂ] B.Alg} {ψ : B.Alg →ₚ[ℂ] ℂ}
    (hL1 : L 1 = 1) (hψ1 : ψ 1 = 1) :
    B.rgPullback L ψ 1 = 1 := by
  rw [rgPullback_apply, hL1, hψ1]

theorem rgPullback_fixed_iff {L : B.Alg →ₚ[ℂ] B.Alg} {ψ : B.Alg →ₚ[ℂ] ℂ} :
    B.rgPullback L ψ = ψ ↔ ∀ x : B.Alg, ψ (L x) = ψ x := by
  constructor
  · intro h x
    have hx := congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ f x) h
    exact hx
  · intro h
    ext x
    exact h x

/-- Existence of an RG-fixed weighted state `ω` matching the branch weights of an arbitrary
normalized reference state `ω₀`. -/
theorem exists_weighted_rg_fixed_state {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    {ω₀ : B.Alg →ₚ[ℂ] ℂ} (hω₀1 : ω₀ 1 = 1) :
    ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧
      ω (s₁ * star s₁) = ω₀ (s₁ * star s₁) ∧
      ω (s₂ * star s₂) = ω₀ (s₂ * star s₂) ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω := by
  rcases exists_weighted_pair_state h1 h2 hsum hω₀1 with ⟨ω, hω1, hωs1, hωs2, hωinv⟩
  refine ⟨ω, hω1, hωs1, hωs2, ?_⟩
  rw [rgPullback_fixed_iff]
  intro x
  rw [weightedCoarseMap_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact hωinv x

/-- Weighted KMS identities for any RG-fixed state `ω` of `weightedCoarseMap s₁ s₂ ω`. -/
theorem weighted_pair_kms {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hfix : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω) :
    (∀ y : B.Alg, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y) ∧
    (∀ y : B.Alg, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y) ∧
    (∀ y : B.Alg, ω (s₁ * y * star s₂) = 0) ∧
    (∀ y : B.Alg, ω (s₂ * y * star s₁) = 0) ∧
    (∀ y : B.Alg, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁)) ∧
    (∀ y : B.Alg, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂)) ∧
    (∀ y : B.Alg, ω (s₁ * star s₁) * ω (star s₁ * y) = ω (y * star s₁)) ∧
    (∀ y : B.Alg, ω (s₂ * star s₂) * ω (star s₂ * y) = ω (y * star s₂)) := by
  have hω : ∀ x : B.Alg,
      ω (s₁ * star s₁) * ω (star s₁ * x * s₁) +
        ω (s₂ * star s₂) * ω (star s₂ * x * s₂) = ω x := fun x ↦ by
    have hx := (B.rgPullback_fixed_iff.mp hfix) x
    rwa [weightedCoarseMap_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hx
  exact pair_kms h1 h2 hsum hω

/-- `B` admits a Cuntz pair `(s₁, s₂)`, an asymmetric RG-fixed state `ω` (`0 < ω(P₁) < ω(P₂) < 1`),
a non-fixed normalized state `ψ`, and a depth-2 projection `R` along which two steps of
`rgPullback (weightedCoarseMap s₁ s₂ ω)` contract `ψ(R) > ψ₁(R) > ψ₂(R) = ω(R) > 0`. -/
theorem exists_asymmetric_rg_depth2_flow_witness :
    ∃ (s₁ s₂ R : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤ ∧
      IsProjection R ∧ R = s₁ * (s₁ * star s₁) * star s₁ ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      (ω (s₂ * star s₂)).re < 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ ≠ ψ ∧
      0 < (ω R).re ∧
      (B.rgPullback (B.weightedCoarseMap s₁ s₂ ω)
        (B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ) R).re = (ω R).re ∧
      (ω R).re < (B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ R).re ∧
      (B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ R).re < (ψ R).re := by
  rcases B.exists_faithful_pair_base with
    ⟨ψ, s₁, s₂, _, _, hψ1, _, h1, h2, h12, h21, hsum, _, _, _, _, _, _, _, _, _, _,
      hψeq, _, _, _, hc11, _, _, _, _, _, _, hgen⟩
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  let R : B.Alg := s₁ * P₁ * star s₁
  let Q : B.Alg := 1 - R
  have hP₁_proj : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁
        rw [star_mul, star_star]⟩
  have hR_proj : IsProjection R :=
    ⟨by dsimp only [R, P₁]
        have hmid : star s₁ * ((star s₁ * s₁) * s₁) = 1 := by rw [h1, one_mul, h1]
        calc (s₁ * (s₁ * star s₁) * star s₁) * (s₁ * (s₁ * star s₁) * star s₁)
            = s₁ * s₁ * (star s₁ * ((star s₁ * s₁) * s₁)) * star s₁ * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * (s₁ * star s₁) * star s₁ := by rw [hmid, mul_one]; simp only [mul_assoc],
     by change star (s₁ * P₁ * star s₁) = s₁ * P₁ * star s₁
        rw [star_mul, star_mul, star_star, hP₁_proj.2.star_eq]
        dsimp only [P₁]; simp only [mul_assoc]⟩
  have hQ_proj : IsProjection Q := hR_proj.complement
  have hψP₁ : ψ P₁ = (2 : ℂ)⁻¹ := by
    have h2eq : (2 : ℂ) * ψ P₁ = 1 := by
      calc (2 : ℂ) * ψ P₁ = ψ P₁ + ψ P₁ := by ring
        _ = ψ P₁ + ψ P₂ := by rw [hψeq]
        _ = ψ (P₁ + P₂) := (map_add ψ P₁ P₂).symm
        _ = 1 := by rw [hsum, hψ1]
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
      (by rw [h2eq, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)])
  have hψP₂ : ψ P₂ = (2 : ℂ)⁻¹ := hψeq.symm.trans hψP₁
  have hψR : ψ R = (4 : ℂ)⁻¹ := by
    dsimp only [R]
    rw [hc11, hψP₁]
    norm_num
  have hψQ : ψ Q = (3 : ℂ) / 4 := by
    dsimp only [Q]
    rw [map_sub, hψ1, hψR]
    norm_num
  let c : ℂ := ((4 / 3 : ℝ) : ℂ)
  let ω₀ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ c * ψ (Q * x * Q)
          map_add' := fun x y ↦ by
            rw [mul_add, add_mul, map_add, mul_add]
          map_smul' := fun k x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := by
        intro x y hxy
        rw [StarOrderedRing.le_iff] at hxy
        rcases hxy with ⟨p, hp, rfl⟩
        change c * ψ (Q * x * Q) ≤ c * ψ (Q * (x + p) * Q)
        rw [mul_add, add_mul, map_add, mul_add]
        refine le_add_of_nonneg_right ?_
        have hQpQ : (0 : B.Alg) ≤ Q * p * Q := by
          induction hp using AddSubmonoid.closure_induction with
          | mem _ ha =>
            rcases ha with ⟨a, rfl⟩
            have heq : Q * (star a * a) * Q = star (a * Q) * (a * Q) := by
              rw [star_mul, hQ_proj.2.star_eq]
              simp only [mul_assoc]
            rw [heq]; exact star_mul_self_nonneg _
          | zero => simp
          | add a b _ _ ha hb =>
            rw [mul_add, add_mul]; exact add_nonneg ha hb
        have hz : (0 : ℂ) ≤ ψ (Q * p * Q) := posMap_nonneg ψ hQpQ
        rw [Complex.le_def] at hz ⊢
        refine ⟨?_, ?_⟩
        · dsimp only [c]
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have : (0 : ℝ) ≤ (4 / 3 : ℝ) := by norm_num
          exact mul_nonneg this hz.1
        · dsimp only [c]
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hz.2,
            Complex.zero_im, mul_zero] }
  have hω₀1 : ω₀ 1 = 1 := by
    change c * ψ (Q * 1 * Q) = 1
    rw [mul_one, hQ_proj.1, hψQ]
    dsimp only [c]
    norm_num
  have hP₁R : P₁ * R = R := by
    dsimp only [P₁, R]
    calc (s₁ * star s₁) * (s₁ * (s₁ * star s₁) * star s₁)
        = s₁ * (star s₁ * s₁) * (s₁ * star s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * (s₁ * star s₁) * star s₁ := by rw [h1, mul_one]
  have hRP₁ : R * P₁ = R := by
    dsimp only [P₁, R]
    calc (s₁ * (s₁ * star s₁) * star s₁) * (s₁ * star s₁)
        = s₁ * (s₁ * star s₁) * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * (s₁ * star s₁) * star s₁ := by rw [h1, mul_one]
  have hP₂R : P₂ * R = 0 := by
    dsimp only [P₂, R]
    calc (s₂ * star s₂) * (s₁ * (s₁ * star s₁) * star s₁)
        = s₂ * (star s₂ * s₁) * (s₁ * star s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
  have hRP₂ : R * P₂ = 0 := by
    dsimp only [P₂, R]
    calc (s₁ * (s₁ * star s₁) * star s₁) * (s₂ * star s₂)
        = s₁ * (s₁ * star s₁) * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hQP₁Q : Q * P₁ * Q = P₁ - R := by
    dsimp only [Q]
    calc (1 - R) * P₁ * (1 - R) = (P₁ - R * P₁) * (1 - R) := by rw [sub_mul, one_mul]
      _ = (P₁ - R) * (1 - R) := by rw [hRP₁]
      _ = P₁ - P₁ * R - R + R * R := by noncomm_ring
      _ = P₁ - R := by rw [hP₁R, hR_proj.1]; abel
  have hQP₂Q : Q * P₂ * Q = P₂ := by
    dsimp only [Q]
    calc (1 - R) * P₂ * (1 - R) = (P₂ - R * P₂) * (1 - R) := by rw [sub_mul, one_mul]
      _ = P₂ * (1 - R) := by rw [hRP₂, sub_zero]
      _ = P₂ - P₂ * R := by rw [mul_sub, mul_one]
      _ = P₂ := by rw [hP₂R, sub_zero]
  have hω₀P₁ : ω₀ P₁ = (3 : ℂ)⁻¹ := by
    change c * ψ (Q * P₁ * Q) = (3 : ℂ)⁻¹
    rw [hQP₁Q, map_sub, hψP₁, hψR]
    dsimp only [c]
    norm_num
  have hω₀P₂ : ω₀ P₂ = (2 : ℂ) / 3 := by
    change c * ψ (Q * P₂ * Q) = (2 : ℂ) / 3
    rw [hQP₂Q, hψP₂]
    dsimp only [c]
    norm_num
  rcases B.exists_weighted_rg_fixed_state h1 h2 hsum hω₀1 with ⟨ω, hω1, hωP₁', hωP₂', hωfix⟩
  have hωP₁ : ω P₁ = (3 : ℂ)⁻¹ := hωP₁'.trans hω₀P₁
  have hωP₂ : ω P₂ = (2 : ℂ) / 3 := hωP₂'.trans hω₀P₂
  rcases B.weighted_pair_kms h1 h2 hsum hωfix with ⟨hωc11, _, _, _, _, _, _, _⟩
  have hωR : ω R = (9 : ℂ)⁻¹ := by
    dsimp only [R]
    rw [hωc11, hωP₁]
    norm_num
  let L := B.weightedCoarseMap s₁ s₂ ω
  have hLR : L R = ω P₁ • P₁ := by
    dsimp only [L]
    rw [weightedCoarseMap_apply]
    have ha : star s₁ * R * s₁ = P₁ := by
      dsimp only [R, P₁]
      calc star s₁ * (s₁ * (s₁ * star s₁) * star s₁) * s₁
          = (star s₁ * s₁) * (s₁ * star s₁) * (star s₁ * s₁) := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, one_mul, mul_one]
    have hb : star s₂ * R * s₂ = 0 := by
      dsimp only [R, P₁]
      calc star s₂ * (s₁ * (s₁ * star s₁) * star s₁) * s₂
          = (star s₂ * s₁) * (s₁ * star s₁) * (star s₁ * s₂) := by simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul, zero_mul]
    rw [ha, hb, smul_zero, add_zero]
  have hLP₁ : L P₁ = ω P₁ • 1 := by
    dsimp only [L]
    rw [weightedCoarseMap_apply]
    have ha : star s₁ * P₁ * s₁ = 1 := by
      dsimp only [P₁]
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    have hb : star s₂ * P₁ * s₂ = 0 := by
      dsimp only [P₁]
      calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [ha, hb, smul_zero, add_zero]
  have hψ₁R : B.rgPullback L ψ R = (6 : ℂ)⁻¹ := by
    rw [rgPullback_apply, hLR, map_smul, smul_eq_mul, hωP₁, hψP₁]
    norm_num
  have hψ₂R : B.rgPullback L (B.rgPullback L ψ) R = (9 : ℂ)⁻¹ := by
    rw [rgPullback_apply, rgPullback_apply, hLR, map_smul, map_smul, hLP₁, map_smul, smul_eq_mul,
      smul_eq_mul, hωP₁, hψ1]
    norm_num
  have hψ_ne : B.rgPullback L ψ ≠ ψ := by
    intro heq
    have hR := congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ f R) heq
    rw [hψ₁R, hψR] at hR
    norm_num at hR
  refine ⟨s₁, s₂, R, ω, ψ, h1, h2, hsum, hgen, hR_proj, rfl, hω1, hψ1, ?_, ?_, ?_, hωfix, hψ_ne,
    ?_, ?_, ?_, ?_⟩
  · change 0 < (ω P₁).re; rw [hωP₁]; norm_num
  · change (ω P₁).re < (ω P₂).re; rw [hωP₁, hωP₂]; norm_num
  · change (ω P₂).re < 1; rw [hωP₂]; norm_num
  · rw [hωR]; norm_num
  · rw [hψ₂R, hωR]
  · rw [hωR, hψ₁R]; norm_num
  · rw [hψ₁R, hψR]; norm_num


/-- `B` admits a Cuntz pair `(s₁, s₂)`, an asymmetric RG-fixed state `ω` (`0 < ω(P₁) < ω(P₂) < 1`),
a non-fixed normalized state `ψ`, and a depth-2 projection `R` along which two steps of
`rgPullback (weightedCoarseMap s₁ s₂ ω)` contract `ψ(R) > ψ₁(R) > ψ₂(R) = ω(R) > 0`. -/
theorem exists_asymmetric_rg_flow_witness :
    ∃ (s₁ s₂ R : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤ ∧
      IsProjection R ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      (ω (s₂ * star s₂)).re < 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ ≠ ψ ∧
      0 < (ω R).re ∧
      (B.rgPullback (B.weightedCoarseMap s₁ s₂ ω)
        (B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ) R).re = (ω R).re ∧
      (ω R).re < (B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ R).re ∧
      (B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ R).re < (ψ R).re := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, R, ω, ψ, h1, h2, hsum, hgen, hR, _, hω1, hψ1, hw1, hw12, hw2, hfix, hne,
      hωR, hψ2, hlt1, hlt2⟩
  exact ⟨s₁, s₂, R, ω, ψ, h1, h2, hsum, hgen, hR, hω1, hψ1, hw1, hw12, hw2, hfix, hne,
    hωR, hψ2, hlt1, hlt2⟩

end OneStepRG

section MultiStepRG

/-- Composition of two positive coarse-graining maps `L₁ ∘ L₂`. -/
noncomputable def rgComp (L₁ L₂ : B.Alg →ₚ[ℂ] B.Alg) : B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap := L₁.toLinearMap.comp L₂.toLinearMap
  monotone' := fun _ _ hxy ↦ L₁.monotone (L₂.monotone hxy)

@[simp]
theorem rgComp_apply (L₁ L₂ : B.Alg →ₚ[ℂ] B.Alg) (x : B.Alg) :
    B.rgComp L₁ L₂ x = L₁ (L₂ x) :=
  rfl

theorem rgPullback_comp (L₁ L₂ : B.Alg →ₚ[ℂ] B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) :
    B.rgPullback (B.rgComp L₁ L₂) ψ = B.rgPullback L₂ (B.rgPullback L₁ ψ) := by
  ext x
  rfl

/-- `weightedCoarseMap` is contractive for any Cuntz pair `(s₁, s₂)` and normalized state `ω`. -/
theorem weightedCoarseMap_norm_le {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1) (x : B.Alg) :
    ‖B.weightedCoarseMap s₁ s₂ ω x‖ ≤ ‖x‖ := by
  let w₁ : ℂ := ω (s₁ * star s₁)
  let w₂ : ℂ := ω (s₂ * star s₂)
  have hnn_p : ∀ t : B.Alg, (0 : ℂ) ≤ ω (t * star t) := fun t ↦ by
    have h0 : (0 : B.Alg) ≤ star (star t) * (star t) := star_mul_self_nonneg (star t)
    rw [star_star] at h0
    have hle : ω 0 ≤ ω (t * star t) := ω.monotone h0
    rwa [map_zero] at hle
  have hw₁_ge : (0 : ℂ) ≤ w₁ := hnn_p s₁
  have hw₂_ge : (0 : ℂ) ≤ w₂ := hnn_p s₂
  have hw₁_re : 0 ≤ w₁.re := (Complex.le_def.mp hw₁_ge).1
  have hw₂_re : 0 ≤ w₂.re := (Complex.le_def.mp hw₂_ge).1
  have hw₁_eq : w₁ = (w₁.re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp hw₁_ge).2.symm])
  have hw₂_eq : w₂ = (w₂.re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp hw₂_ge).2.symm])
  have hw_re_sum : w₁.re + w₂.re = 1 := by
    have hsum_w : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; rw [← map_add, hsum, hω1]
    have h := congrArg Complex.re hsum_w
    simpa only [Complex.add_re, Complex.one_re] using h
  have hnorm : ∀ t : B.Alg, star t * t = 1 → ‖star t * x * t‖ ≤ ‖x‖ := fun t ht ↦ by
    have hn : ‖t‖ ≤ 1 := by
      have hsq : ‖t‖ * ‖t‖ ≤ 1 := by rw [← CStarRing.norm_star_mul_self, ht, norm_one]
      nlinarith [norm_nonneg t]
    calc ‖star t * x * t‖ ≤ ‖star t * x‖ * ‖t‖ := norm_mul_le _ _
      _ ≤ (‖star t‖ * ‖x‖) * ‖t‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖x‖) * 1 := by
          rw [norm_star]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hn (norm_nonneg x)) hn
            (norm_nonneg _) (by positivity)
      _ = ‖x‖ := by ring
  have hnw1 : ‖w₁‖ = w₁.re := by
    conv_lhs => rw [hw₁_eq]
    rw [Complex.norm_real, Real.norm_of_nonneg hw₁_re]
  have hnw2 : ‖w₂‖ = w₂.re := by
    conv_lhs => rw [hw₂_eq]
    rw [Complex.norm_real, Real.norm_of_nonneg hw₂_re]
  rw [weightedCoarseMap_apply]
  change ‖w₁ • (star s₁ * x * s₁) + w₂ • (star s₂ * x * s₂)‖ ≤ ‖x‖
  calc ‖w₁ • (star s₁ * x * s₁) + w₂ • (star s₂ * x * s₂)‖
      ≤ ‖w₁ • (star s₁ * x * s₁)‖ + ‖w₂ • (star s₂ * x * s₂)‖ := norm_add_le _ _
    _ = w₁.re * ‖star s₁ * x * s₁‖ + w₂.re * ‖star s₂ * x * s₂‖ := by
          rw [norm_smul, norm_smul, hnw1, hnw2]
    _ ≤ w₁.re * ‖x‖ + w₂.re * ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (hnorm s₁ h1) hw₁_re)
            (mul_le_mul_of_nonneg_left (hnorm s₂ h2) hw₂_re)
    _ = ‖x‖ := by rw [← add_mul, hw_re_sum, one_mul]

/-- The least subset of `B.Alg` containing `x` and closed under `L`. -/
def rgOrbit (L : B.Alg →ₚ[ℂ] B.Alg) (x : B.Alg) : Set B.Alg :=
  { y : B.Alg | ∀ S : Set B.Alg, x ∈ S → (∀ z : B.Alg, z ∈ S → L z ∈ S) → y ∈ S }

theorem self_mem_rgOrbit (L : B.Alg →ₚ[ℂ] B.Alg) (x : B.Alg) :
    x ∈ B.rgOrbit L x :=
  fun _ hx _ ↦ hx

theorem map_mem_rgOrbit {L : B.Alg →ₚ[ℂ] B.Alg} {x y : B.Alg} (hy : y ∈ B.rgOrbit L x) :
    L y ∈ B.rgOrbit L x :=
  fun S hx hL ↦ hL y (hy S hx hL)

/-- For any Cuntz generating pair `(s₁, s₂)` and any RG-fixed normalized state `ω` with positive
branch weights, `ω x • 1` lies in every closed set containing
`B.rgOrbit (B.weightedCoarseMap s₁ s₂ ω) x`. -/
theorem weighted_rg_fixed_point_mem_closure_orbit {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hfix : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω) (x : B.Alg) :
    ∀ S : Set B.Alg, IsClosed S →
      B.rgOrbit (B.weightedCoarseMap s₁ s₂ ω) x ⊆ S → ω x • (1 : B.Alg) ∈ S := by
  let L := B.weightedCoarseMap s₁ s₂ ω
  have hL1 : L 1 = 1 := B.weightedCoarseMap_one h1 h2 hsum hω1
  have hL_norm : ∀ y : B.Alg, ‖L y‖ ≤ ‖y‖ := B.weightedCoarseMap_norm_le h1 h2 hsum hω1
  have hω_norm : ∀ y : B.Alg, ‖ω y‖ ≤ ‖y‖ := norm_posMap_le_of_state hω1
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : s₁ * star s₁ * (s₁ * star s₁) = s₁ * star s₁ := by
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    have hprod : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
      have h := congrArg (fun u ↦ (s₁ * star s₁) * u) hsum
      rw [mul_add, mul_one, hP1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * ((s₁ * star s₁) * (s₂ * star s₂)) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12
    simpa [star_mul, star_star] using h
  have hω_inv : ∀ y : B.Alg, ω (L y) = ω y := B.rgPullback_fixed_iff.mp hfix
  let w : Bool → ℂ := fun c ↦ if c then ω (s₂ * star s₂) else ω (s₁ * star s₁)
  have hnn_p : ∀ t : B.Alg, (0 : ℂ) ≤ ω (t * star t) := fun t ↦ by
    have h0 : (0 : B.Alg) ≤ star (star t) * (star t) := star_mul_self_nonneg (star t)
    rw [star_star] at h0
    have hle : ω 0 ≤ ω (t * star t) := ω.monotone h0
    rwa [map_zero] at hle
  have hw_eq : ∀ c : Bool, w c = ((w c).re : ℂ) := fun c ↦ by
    cases c
    · exact Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₁)).2.symm, w])
    · exact Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₂)).2.symm, w])
  have hw_re_nonneg : ∀ c : Bool, 0 ≤ (w c).re := fun c ↦ by
    cases c
    · exact hw1_pos.le
    · exact hw2_pos.le
  have hw_norm : ∀ c : Bool, ‖w c‖ = (w c).re := fun c ↦ by
    conv_lhs => rw [hw_eq c]
    rw [Complex.norm_real, Real.norm_of_nonneg (hw_re_nonneg c)]
  have hw_sum_re : (ω (s₁ * star s₁)).re + (ω (s₂ * star s₂)).re = 1 := by
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    have h := congrArg Complex.re hs
    simpa only [Complex.add_re, Complex.one_re] using h
  let r : ℝ := max (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re
  have hr_nonneg : 0 ≤ r := le_trans hw1_pos.le (le_max_left _ _)
  have hr_lt1 : r < 1 := max_lt (by linarith) (by linarith)
  have hw_le_r : ∀ c : Bool, ‖w c‖ ≤ r := fun c ↦ by
    rw [hw_norm c]
    cases c
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hiter_mem : ∀ (y : B.Alg) (n : ℕ), L^[n] y ∈ B.rgOrbit L y := fun y n ↦ by
    induction n with
    | zero => exact B.self_mem_rgOrbit L y
    | succ n ih => rw [Function.iterate_succ_apply']; exact B.map_mem_rgOrbit ih
  have hiter_add : ∀ (n : ℕ) (a b : B.Alg), L^[n] (a + b) = L^[n] a + L^[n] b := fun n a b ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  have hiter_smul : ∀ (n : ℕ) (c : ℂ) (a : B.Alg), L^[n] (c • a) = c • L^[n] a := fun n c a ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
  have hiter_one : ∀ n : ℕ, L^[n] 1 = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hL1]
  have hiter_zero : ∀ n : ℕ, L^[n] 0 = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hiter_norm : ∀ (n : ℕ) (y : B.Alg), ‖L^[n] y‖ ≤ ‖y‖ := fun n y ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hL_norm _).trans ih
  have hiter_ω : ∀ (n : ℕ) (y : B.Alg), ω (L^[n] y) = ω y := fun n y ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hω_inv, ih]
  let sgen : Bool → B.Alg := fun c ↦ if c then s₂ else s₁
  let pairWord : List Bool → B.Alg :=
    List.foldr (fun c acc ↦ sgen c * acc) 1
  have hsgen_iso : ∀ c : Bool, star (sgen c) * sgen c = 1 := fun c ↦ by cases c <;> assumption
  have hsgen_orth : ∀ a b : Bool, a ≠ b → star (sgen a) * sgen b = 0 := fun a b hab ↦ by
    cases a <;> cases b <;> first | exact absurd rfl hab | assumption
  have hpairWord_append : ∀ l₁ l₂ : List Bool,
      pairWord (l₁ ++ l₂) = pairWord l₁ * pairWord l₂ := fun l₁ l₂ ↦ by
    induction l₁ with
    | nil => simp [pairWord]
    | cons c tl ih => simp [pairWord, ih, mul_assoc]
  have hpairWord_iso : ∀ l : List Bool, star (pairWord l) * pairWord l = 1 := fun l ↦ by
    induction l with
    | nil => simp [pairWord]
    | cons c tl ih =>
      change star (sgen c * pairWord tl) * (sgen c * pairWord tl) = 1
      calc star (sgen c * pairWord tl) * (sgen c * pairWord tl)
          = star (pairWord tl) * (star (sgen c) * sgen c) * pairWord tl := by
            rw [star_mul]; simp only [mul_assoc]
        _ = 1 := by rw [hsgen_iso c, mul_one, ih]
  have hpairWord_norm_le : ∀ l : List Bool, ‖pairWord l‖ ≤ 1 := fun l ↦ by
    have hsq : ‖pairWord l‖ * ‖pairWord l‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hpairWord_iso l, norm_one]
    nlinarith [norm_nonneg (pairWord l)]
  have hL_star : ∀ y : B.Alg, L (star y) = star (L y) := fun y ↦ by
    rw [weightedCoarseMap_apply, weightedCoarseMap_apply, star_add, star_smul, star_smul]
    have hs1 : star (ω (s₁ * star s₁)) = ω (s₁ * star s₁) := by
      rw [← posMap_star ω, star_mul, star_star]
    have hs2 : star (ω (s₂ * star s₂)) = ω (s₂ * star s₂) := by
      rw [← posMap_star ω, star_mul, star_star]
    rw [hs1, hs2]
    simp only [star_mul, star_star, mul_assoc]
  have hiter_star : ∀ (n : ℕ) (y : B.Alg), L^[n] (star y) = star (L^[n] y) := fun n y ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hL_star, Function.iterate_succ_apply']
  have hL_cons_cons : ∀ (a b : Bool) (l₁ l₂ : List Bool),
      L (pairWord (a :: l₁) * star (pairWord (b :: l₂))) =
        if a = b then w a • (pairWord l₁ * star (pairWord l₂)) else 0 := fun a b l₁ l₂ ↦ by
    have hlhs : pairWord (a :: l₁) * star (pairWord (b :: l₂)) =
        sgen a * (pairWord l₁ * star (pairWord l₂)) * star (sgen b) := by
      change (sgen a * pairWord l₁) * star (sgen b * pairWord l₂) = _
      rw [star_mul]; simp only [mul_assoc]
    rw [hlhs, weightedCoarseMap_apply]
    cases a <;> cases b <;> simp only [sgen, w, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    · have ha : star s₁ * (s₁ * (pairWord l₁ * star (pairWord l₂)) * star s₁) * s₁ =
          pairWord l₁ * star (pairWord l₂) := by
        calc star s₁ * (s₁ * (pairWord l₁ * star (pairWord l₂)) * star s₁) * s₁
            = (star s₁ * s₁) * (pairWord l₁ * star (pairWord l₂)) * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = pairWord l₁ * star (pairWord l₂) := by rw [h1, one_mul, mul_one]
      have hb : star s₂ * (s₁ * (pairWord l₁ * star (pairWord l₂)) * star s₁) * s₂ = 0 := by
        calc star s₂ * (s₁ * (pairWord l₁ * star (pairWord l₂)) * star s₁) * s₂
            = (star s₂ * s₁) * (pairWord l₁ * star (pairWord l₂)) * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      rw [ha, hb, smul_zero, add_zero]
    · have ha : star s₁ * (s₁ * (pairWord l₁ * star (pairWord l₂)) * star s₂) * s₁ = 0 := by
        calc star s₁ * (s₁ * (pairWord l₁ * star (pairWord l₂)) * star s₂) * s₁
            = (star s₁ * s₁) * (pairWord l₁ * star (pairWord l₂)) * (star s₂ * s₁) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero]
      have hb : star s₂ * (s₁ * (pairWord l₁ * star (pairWord l₂)) * star s₂) * s₂ = 0 := by
        calc star s₂ * (s₁ * (pairWord l₁ * star (pairWord l₂)) * star s₂) * s₂
            = (star s₂ * s₁) * (pairWord l₁ * star (pairWord l₂)) * (star s₂ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      rw [ha, hb, smul_zero, smul_zero, add_zero]
    · have ha : star s₁ * (s₂ * (pairWord l₁ * star (pairWord l₂)) * star s₁) * s₁ = 0 := by
        calc star s₁ * (s₂ * (pairWord l₁ * star (pairWord l₂)) * star s₁) * s₁
            = (star s₁ * s₂) * (pairWord l₁ * star (pairWord l₂)) * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul, zero_mul]
      have hb : star s₂ * (s₂ * (pairWord l₁ * star (pairWord l₂)) * star s₁) * s₂ = 0 := by
        calc star s₂ * (s₂ * (pairWord l₁ * star (pairWord l₂)) * star s₁) * s₂
            = (star s₂ * s₂) * (pairWord l₁ * star (pairWord l₂)) * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero]
      rw [ha, hb, smul_zero, smul_zero, add_zero]
    · have ha : star s₁ * (s₂ * (pairWord l₁ * star (pairWord l₂)) * star s₂) * s₁ = 0 := by
        calc star s₁ * (s₂ * (pairWord l₁ * star (pairWord l₂)) * star s₂) * s₁
            = (star s₁ * s₂) * (pairWord l₁ * star (pairWord l₂)) * (star s₂ * s₁) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul, zero_mul]
      have hb : star s₂ * (s₂ * (pairWord l₁ * star (pairWord l₂)) * star s₂) * s₂ =
          pairWord l₁ * star (pairWord l₂) := by
        calc star s₂ * (s₂ * (pairWord l₁ * star (pairWord l₂)) * star s₂) * s₂
            = (star s₂ * s₂) * (pairWord l₁ * star (pairWord l₂)) * (star s₂ * s₂) := by
              simp only [mul_assoc]
          _ = pairWord l₁ * star (pairWord l₂) := by rw [h2, one_mul, mul_one]
      rw [ha, hb, smul_zero, zero_add]
  have hL_cons_nil : ∀ (a : Bool) (l : List Bool),
      L (pairWord (a :: l)) = w a • pairWord (l ++ [a]) := fun a l ↦ by
    have hrec : pairWord (l ++ [a]) = pairWord l * sgen a := by
      rw [hpairWord_append]; simp [pairWord]
    rw [hrec, weightedCoarseMap_apply]
    change ω (s₁ * star s₁) • (star s₁ * (sgen a * pairWord l) * s₁) +
        ω (s₂ * star s₂) • (star s₂ * (sgen a * pairWord l) * s₂) = _
    cases a <;> simp only [sgen, w, ↓reduceIte, Bool.false_eq_true]
    · have ha : star s₁ * (s₁ * pairWord l) * s₁ = pairWord l * s₁ := by
        calc star s₁ * (s₁ * pairWord l) * s₁ = (star s₁ * s₁) * pairWord l * s₁ := by
              simp only [mul_assoc]
          _ = pairWord l * s₁ := by rw [h1, one_mul]
      have hb : star s₂ * (s₁ * pairWord l) * s₂ = 0 := by
        calc star s₂ * (s₁ * pairWord l) * s₂ = (star s₂ * s₁) * pairWord l * s₂ := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      rw [ha, hb, smul_zero, add_zero]
    · have ha : star s₁ * (s₂ * pairWord l) * s₁ = 0 := by
        calc star s₁ * (s₂ * pairWord l) * s₁ = (star s₁ * s₂) * pairWord l * s₁ := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul, zero_mul]
      have hb : star s₂ * (s₂ * pairWord l) * s₂ = pairWord l * s₂ := by
        calc star s₂ * (s₂ * pairWord l) * s₂ = (star s₂ * s₂) * pairWord l * s₂ := by
              simp only [mul_assoc]
          _ = pairWord l * s₂ := by rw [h2, one_mul]
      rw [ha, hb, smul_zero, zero_add]
  have hiter_nonempty_norm : ∀ (n : ℕ) (l : List Bool), l ≠ [] →
      ‖L^[n] (pairWord l)‖ ≤ r ^ n := fun n ↦ by
    induction n with
    | zero =>
      intro l _
      simpa using hpairWord_norm_le l
    | succ n ih =>
      intro l hl
      cases l with
      | nil => exact absurd rfl hl
      | cons a tl =>
        rw [Function.iterate_succ_apply, hL_cons_nil, hiter_smul, norm_smul, pow_succ']
        exact mul_le_mul (hw_le_r a) (ih (tl ++ [a]) (by simp)) (norm_nonneg _) hr_nonneg
  have htend_zero_of_word : ∀ l : List Bool, l ≠ [] →
      Filter.Tendsto (fun n ↦ L^[n] (pairWord l)) Filter.atTop (nhds 0) := fun l hl ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hiter_nonempty_norm n l hl)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1)
  have htend_word : ∀ l₁ l₂ : List Bool,
      Filter.Tendsto (fun n ↦ L^[n] (pairWord l₁ * star (pairWord l₂))) Filter.atTop
        (nhds (ω (pairWord l₁ * star (pairWord l₂)) • (1 : B.Alg))) := fun l₁ ↦ by
    induction l₁ with
    | nil =>
      intro l₂
      cases l₂ with
      | nil =>
        have h1' : pairWord [] * star (pairWord []) = 1 := by simp [pairWord]
        rw [h1', hω1, one_smul]
        simp only [hiter_one]
        exact tendsto_const_nhds
      | cons b tl =>
        have h1' : pairWord [] * star (pairWord (b :: tl)) = star (pairWord (b :: tl)) := by
          simp [pairWord]
        rw [h1']
        have ht0 : Filter.Tendsto (fun n ↦ L^[n] (star (pairWord (b :: tl)))) Filter.atTop
            (nhds 0) := by
          have h := (continuous_star.tendsto 0).comp (htend_zero_of_word (b :: tl) (by simp))
          simpa only [Function.comp_def, ← hiter_star, star_zero] using h
        have hω0 : ω (star (pairWord (b :: tl))) = 0 := by
          have h1'' := ((posMap_continuous ω).tendsto 0).comp ht0
          simp only [Function.comp_def, hiter_ω, map_zero] at h1''
          exact tendsto_nhds_unique tendsto_const_nhds h1''
        rw [hω0, zero_smul]
        exact ht0
    | cons a tl₁ ih =>
      intro l₂
      cases l₂ with
      | nil =>
        have h1' : pairWord (a :: tl₁) * star (pairWord []) = pairWord (a :: tl₁) := by
          simp [pairWord]
        rw [h1']
        have ht0 := htend_zero_of_word (a :: tl₁) (by simp)
        have hω0 : ω (pairWord (a :: tl₁)) = 0 := by
          have h1'' := ((posMap_continuous ω).tendsto 0).comp ht0
          simp only [Function.comp_def, hiter_ω, map_zero] at h1''
          exact tendsto_nhds_unique tendsto_const_nhds h1''
        rw [hω0, zero_smul]
        exact ht0
      | cons b tl₂ =>
        rw [← Filter.tendsto_add_atTop_iff_nat 1]
        have hstep : ∀ n : ℕ,
            L^[n + 1] (pairWord (a :: tl₁) * star (pairWord (b :: tl₂))) =
              if a = b then w a • L^[n] (pairWord tl₁ * star (pairWord tl₂)) else 0 := fun n ↦ by
          rw [Function.iterate_succ_apply, hL_cons_cons]
          split_ifs
          · exact hiter_smul n (w a) _
          · exact hiter_zero n
        simp_rw [hstep]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          have hω_step : ω (pairWord (a :: tl₁) * star (pairWord (a :: tl₂))) =
              w a * ω (pairWord tl₁ * star (pairWord tl₂)) := by
            rw [← hω_inv, hL_cons_cons]; simp
          rw [hω_step, mul_smul]
          exact (ih tl₂).const_smul (w a)
        · simp only [hab, ↓reduceIte]
          have hω0 : ω (pairWord (a :: tl₁) * star (pairWord (b :: tl₂))) = 0 := by
            rw [← hω_inv, hL_cons_cons]; simp [hab]
          rw [hω0, zero_smul]
          exact tendsto_const_nhds
  let W : Submodule ℂ B.Alg :=
    Submodule.span ℂ { u : B.Alg | ∃ l₁ l₂ : List Bool, u = pairWord l₁ * star (pairWord l₂) }
  have htend_W : ∀ y ∈ W,
      Filter.Tendsto (fun n ↦ L^[n] y) Filter.atTop (nhds (ω y • (1 : B.Alg))) := fun y hy ↦ by
    refine Submodule.span_induction (p := fun u _ ↦
      Filter.Tendsto (fun n ↦ L^[n] u) Filter.atTop (nhds (ω u • (1 : B.Alg))))
      ?_ ?_ ?_ ?_ hy
    · rintro u ⟨l₁, l₂, rfl⟩
      exact htend_word l₁ l₂
    · simp only [hiter_zero, map_zero, zero_smul]
      exact tendsto_const_nhds
    · intro u v _ _ hu hv
      simp_rw [hiter_add, map_add, add_smul]
      exact hu.add hv
    · intro c u _ hu
      simp_rw [hiter_smul, map_smul, smul_eq_mul, mul_smul]
      exact hu.const_smul c
  have hW_mul_word : ∀ (l₁ l₂ m₁ m₂ : List Bool),
      (pairWord l₁ * star (pairWord l₂)) * (pairWord m₁ * star (pairWord m₂)) ∈ W := by
    have hstar_mul_word : ∀ (l₂ m₁ : List Bool),
        star (pairWord l₂) * pairWord m₁ = 0 ∨
        (∃ r₁ : List Bool, star (pairWord l₂) * pairWord m₁ = pairWord r₁) ∨
        (∃ r₂ : List Bool, star (pairWord l₂) * pairWord m₁ = star (pairWord r₂)) := by
      intro l₂
      induction l₂ with
      | nil =>
        intro m₁
        right; left; exact ⟨m₁, by simp [pairWord]⟩
      | cons a tl₂ ih =>
        intro m₁
        cases m₁ with
        | nil =>
          right; right; exact ⟨a :: tl₂, by simp [pairWord]⟩
        | cons b tm₁ =>
          have hstep : star (pairWord (a :: tl₂)) * pairWord (b :: tm₁) =
              star (pairWord tl₂) * (star (sgen a) * sgen b) * pairWord tm₁ := by
            change star (sgen a * pairWord tl₂) * (sgen b * pairWord tm₁) = _
            rw [star_mul]; simp only [mul_assoc]
          by_cases hab : a = b
          · subst hab
            rw [hstep, hsgen_iso a, mul_one]
            exact ih tm₁
          · left
            rw [hstep, hsgen_orth a b hab, mul_zero, zero_mul]
    intro l₁ l₂ m₁ m₂
    have hassoc : (pairWord l₁ * star (pairWord l₂)) * (pairWord m₁ * star (pairWord m₂)) =
        pairWord l₁ * (star (pairWord l₂) * pairWord m₁) * star (pairWord m₂) := by
      simp only [mul_assoc]
    rw [hassoc]
    rcases hstar_mul_word l₂ m₁ with h0 | ⟨r₁, hr₁⟩ | ⟨r₂, hr₂⟩
    · rw [h0, mul_zero, zero_mul]; exact W.zero_mem
    · rw [hr₁, ← hpairWord_append]
      exact Submodule.subset_span ⟨l₁ ++ r₁, m₂, rfl⟩
    · rw [hr₂, mul_assoc, ← star_mul, ← hpairWord_append]
      exact Submodule.subset_span ⟨l₁, m₂ ++ r₂, rfl⟩
  have hW_mul : ∀ u ∈ W, ∀ v ∈ W, u * v ∈ W := fun u hu v hv ↦ by
    refine Submodule.span_induction (p := fun a _ ↦ ∀ b ∈ W, a * b ∈ W)
      ?_ (fun _ _ ↦ by simp [W.zero_mem])
      (fun a b _ _ ha hb c hc ↦ by rw [add_mul]; exact W.add_mem (ha c hc) (hb c hc))
      (fun c a _ ha b hb ↦ by rw [smul_mul_assoc]; exact W.smul_mem c (ha b hb)) hu v hv
    rintro a ⟨l₁, l₂, rfl⟩ b hb
    refine Submodule.span_induction (p := fun d _ ↦ (pairWord l₁ * star (pairWord l₂)) * d ∈ W)
      ?_ (by simp [W.zero_mem])
      (fun d e _ _ hd he ↦ by rw [mul_add]; exact W.add_mem hd he)
      (fun c d _ hd ↦ by rw [mul_smul_comm]; exact W.smul_mem c hd) hb
    rintro d ⟨m₁, m₂, rfl⟩
    exact hW_mul_word l₁ l₂ m₁ m₂
  have hW_star : ∀ u ∈ W, star u ∈ W := fun u hu ↦ by
    refine Submodule.span_induction (p := fun a _ ↦ star a ∈ W)
      ?_ (by simp [W.zero_mem])
      (fun a b _ _ ha hb ↦ by rw [star_add]; exact W.add_mem ha hb)
      (fun c a _ ha ↦ by rw [star_smul]; exact W.smul_mem (star c) ha) hu
    rintro a ⟨l₁, l₂, rfl⟩
    rw [star_mul, star_star]
    exact Submodule.subset_span ⟨l₂, l₁, rfl⟩
  let Wsa : StarSubalgebra ℂ B.Alg :=
    { carrier := W
      mul_mem' := fun ha hb ↦ hW_mul _ ha _ hb
      one_mem' := Submodule.subset_span ⟨[], [], by simp [pairWord]⟩
      add_mem' := fun ha hb ↦ W.add_mem ha hb
      zero_mem' := W.zero_mem
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact W.smul_mem c (Submodule.subset_span ⟨[], [], by simp [pairWord]⟩)
      star_mem' := fun hx ↦ hW_star _ hx }
  have hW_dense : Dense (W : Set B.Alg) := by
    have hgen_le : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ Wsa := by
      rw [StarAlgebra.adjoin_le_iff]
      rintro y (rfl | rfl)
      · exact Submodule.subset_span ⟨[false], [], by simp [pairWord, sgen]⟩
      · exact Submodule.subset_span ⟨[true], [], by simp [pairWord, sgen]⟩
    intro y
    have hy : y ∈ (StarSubalgebra.topologicalClosure
        (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) : Set B.Alg) := by
      rw [hgen]; trivial
    exact closure_mono (fun z hz ↦ hgen_le hz) hy
  have htend_x : Filter.Tendsto (fun n ↦ L^[n] x) Filter.atTop (nhds (ω x • (1 : B.Alg))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.mem_closure_iff.mp (hW_dense x) (ε / 3) (by linarith) with ⟨y, hyW, hxy⟩
    have hxy' : ‖x - y‖ < ε / 3 := by simpa [dist_eq_norm] using hxy
    rcases Metric.tendsto_atTop.mp (htend_W y hyW) (ε / 3) (by linarith) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsplit : L^[n] x - ω x • (1 : B.Alg) =
        L^[n] (x - y) + (L^[n] y - ω y • (1 : B.Alg)) + (ω (y - x) • (1 : B.Alg)) := by
      have hsub : L^[n] x = L^[n] (x - y) + L^[n] y := by
        rw [← hiter_add, sub_add_cancel]
      rw [hsub, map_sub, sub_smul]
      abel
    rw [hsplit]
    have h1n : ‖L^[n] (x - y)‖ < ε / 3 := (hiter_norm n (x - y)).trans_lt hxy'
    have h2n : ‖L^[n] y - ω y • (1 : B.Alg)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN n hn
    have h3n : ‖ω (y - x) • (1 : B.Alg)‖ < ε / 3 := by
      rw [norm_smul, norm_one, mul_one]
      have hsym : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
      exact (hω_norm (y - x)).trans_lt (hsym.symm ▸ hxy')
    calc ‖L^[n] (x - y) + (L^[n] y - ω y • (1 : B.Alg)) + ω (y - x) • (1 : B.Alg)‖
        ≤ ‖L^[n] (x - y) + (L^[n] y - ω y • (1 : B.Alg))‖ + ‖ω (y - x) • (1 : B.Alg)‖ :=
          norm_add_le _ _
      _ ≤ (‖L^[n] (x - y)‖ + ‖L^[n] y - ω y • (1 : B.Alg)‖) + ‖ω (y - x) • (1 : B.Alg)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  intro S hS hsub
  exact hS.mem_of_tendsto htend_x (Filter.Eventually.of_forall fun n ↦ hsub (hiter_mem x n))

/-- Any normalized state `φ` fixed by `weightedCoarseMap s₁ s₂ ω` coincides with `ω`. -/
theorem weighted_pair_state_unique {s₁ s₂ : B.Alg} {ω φ : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    (hω1 : ω 1 = 1) (hφ1 : φ 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hωfix : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω)
    (hφfix : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) φ = φ) :
    φ = ω := by
  ext x
  let L := B.weightedCoarseMap s₁ s₂ ω
  let S : Set B.Alg := { y : B.Alg | φ y = φ x }
  have hS_closed : IsClosed S := isClosed_eq (posMap_continuous φ) continuous_const
  have hS_sub : B.rgOrbit L x ⊆ S := fun y hy ↦ by
    exact hy S rfl fun z hz ↦ by
      change φ (L z) = φ x
      rw [(B.rgPullback_fixed_iff.mp hφfix) z]
      exact hz
  have hmem := B.weighted_rg_fixed_point_mem_closure_orbit h1 h2 hsum hgen hω1
    hw1_pos hw2_pos hωfix x S hS_closed hS_sub
  change φ (ω x • (1 : B.Alg)) = φ x at hmem
  rw [map_smul, hφ1, smul_eq_mul, mul_one] at hmem
  exact hmem.symm

end MultiStepRG

section ScaleMetric

/-- Amplified RG orbit of the centered element `x - ω x • 1` under the rescaled transfer step
`z ↦ (ω (s₁ * star s₁))⁻¹ • L_ω z`. -/
noncomputable def rgAmpOrbit (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : Set B.Alg :=
  { y : B.Alg | ∀ S : Set B.Alg, x - ω x • (1 : B.Alg) ∈ S →
      (∀ z : B.Alg, z ∈ S →
        (ω (s₁ * star s₁))⁻¹ • B.weightedCoarseMap s₁ s₂ ω z ∈ S) → y ∈ S }

/-- Rieffel-style RG Lipschitz seminorm measuring the maximal amplified fluctuation of `x` along
`rgAmpOrbit`. -/
noncomputable def rgLipNorm (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : ENNReal :=
  ⨆ (z : B.Alg) (_ : z ∈ B.rgAmpOrbit s₁ s₂ ω x), ENNReal.ofReal ‖z‖

/-- Connes–Rieffel RG scale pseudometric between densities `ρ₁, ρ₂`. -/
noncomputable def rgScaleDist (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : B.Alg) : ENNReal :=
  ⨆ (a : B.Alg) (_ : B.rgLipNorm s₁ s₂ ω a ≤ 1), ENNReal.ofReal ‖ω ((ρ₁ - ρ₂) * a)‖

theorem centered_mem_rgAmpOrbit (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    x - ω x • (1 : B.Alg) ∈ B.rgAmpOrbit s₁ s₂ ω x :=
  fun _ hx _ ↦ hx

theorem map_mem_rgAmpOrbit {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ} {x y : B.Alg}
    (hy : y ∈ B.rgAmpOrbit s₁ s₂ ω x) :
    (ω (s₁ * star s₁))⁻¹ • B.weightedCoarseMap s₁ s₂ ω y ∈ B.rgAmpOrbit s₁ s₂ ω x :=
  fun S hx hstep ↦ hstep y (hy S hx hstep)

theorem norm_centered_le_rgLipNorm (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    ENNReal.ofReal ‖x - ω x • (1 : B.Alg)‖ ≤ B.rgLipNorm s₁ s₂ ω x :=
  le_iSup₂_of_le (x - ω x • (1 : B.Alg)) (B.centered_mem_rgAmpOrbit s₁ s₂ ω x) le_rfl

theorem rgLipNorm_one {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ} (hω1 : ω 1 = 1) :
    B.rgLipNorm s₁ s₂ ω 1 = 0 := by
  refine le_antisymm ?_ zero_le
  refine iSup₂_le fun z hz ↦ ?_
  have hz0 : z = 0 := by
    have hmem : z ∈ ({0} : Set B.Alg) := by
      refine hz {0} ?_ ?_
      · simp [hω1]
      · intro u hu
        rw [Set.mem_singleton_iff] at hu ⊢
        rw [hu, map_zero, smul_zero]
    exact Set.mem_singleton_iff.mp hmem
  simp [hz0]

theorem rgScaleDist_self (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (ρ : B.Alg) :
    B.rgScaleDist s₁ s₂ ω ρ ρ = 0 := by
  simp [rgScaleDist]

theorem rgScaleDist_symm (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (ρ₁ ρ₂ : B.Alg) :
    B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ = B.rgScaleDist s₁ s₂ ω ρ₂ ρ₁ := by
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
  · refine le_iSup₂_of_le a ha ?_
    have heq : (ρ₁ - ρ₂) * a = -((ρ₂ - ρ₁) * a) := by noncomm_ring
    rw [heq, map_neg, norm_neg]
  · refine le_iSup₂_of_le a ha ?_
    have heq : (ρ₂ - ρ₁) * a = -((ρ₁ - ρ₂) * a) := by noncomm_ring
    rw [heq, map_neg, norm_neg]

theorem rgScaleDist_triangle (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (ρ₁ ρ₂ ρ₃ : B.Alg) :
    B.rgScaleDist s₁ s₂ ω ρ₁ ρ₃ ≤
      B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ + B.rgScaleDist s₁ s₂ ω ρ₂ ρ₃ := by
  refine iSup₂_le fun a ha ↦ ?_
  have hsplit : (ρ₁ - ρ₃) * a = (ρ₁ - ρ₂) * a + (ρ₂ - ρ₃) * a := by noncomm_ring
  rw [hsplit, map_add]
  calc ENNReal.ofReal ‖ω ((ρ₁ - ρ₂) * a) + ω ((ρ₂ - ρ₃) * a)‖
      ≤ ENNReal.ofReal (‖ω ((ρ₁ - ρ₂) * a)‖ + ‖ω ((ρ₂ - ρ₃) * a)‖) :=
        ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    _ = ENNReal.ofReal ‖ω ((ρ₁ - ρ₂) * a)‖ + ENNReal.ofReal ‖ω ((ρ₂ - ρ₃) * a)‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ + B.rgScaleDist s₁ s₂ ω ρ₂ ρ₃ :=
        add_le_add (le_iSup₂_of_le a ha le_rfl) (le_iSup₂_of_le a ha le_rfl)

/-- Every pair of equal-weight densities (`ω ρ₁ = ω ρ₂`) has finite `rgScaleDist` bounded by
`‖ρ₁ - ρ₂‖`. -/
theorem rgScaleDist_le_norm_sub {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ} {ρ₁ ρ₂ : B.Alg}
    (hω1 : ω 1 = 1) (heq : ω ρ₁ = ω ρ₂) :
    B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ ≤ ENNReal.ofReal ‖ρ₁ - ρ₂‖ := by
  have hω_norm : ∀ y : B.Alg, ‖ω y‖ ≤ ‖y‖ := norm_posMap_le_of_state hω1
  refine iSup₂_le fun a ha ↦ ?_
  have hcent_le : ‖a - ω a • (1 : B.Alg)‖ ≤ 1 := by
    have h1' : ENNReal.ofReal ‖a - ω a • (1 : B.Alg)‖ ≤ ENNReal.ofReal 1 := by
      simpa only [ENNReal.ofReal_one] using (B.norm_centered_le_rgLipNorm s₁ s₂ ω a).trans ha
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1'
  have hshift : ω ((ρ₁ - ρ₂) * a) = ω ((ρ₁ - ρ₂) * (a - ω a • (1 : B.Alg))) := by
    rw [mul_sub, map_sub, mul_smul_comm, mul_one, map_smul, map_sub, heq, sub_self, smul_zero,
      sub_zero]
  rw [hshift]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖ω ((ρ₁ - ρ₂) * (a - ω a • (1 : B.Alg)))‖
      ≤ ‖(ρ₁ - ρ₂) * (a - ω a • (1 : B.Alg))‖ := hω_norm _
    _ ≤ ‖ρ₁ - ρ₂‖ * ‖a - ω a • (1 : B.Alg)‖ := norm_mul_le _ _
    _ ≤ ‖ρ₁ - ρ₂‖ * 1 := mul_le_mul_of_nonneg_left hcent_le (norm_nonneg _)
    _ = ‖ρ₁ - ρ₂‖ := mul_one _

/-- `B` admits an asymmetric RG-fixed state `ω` whose `rgLipNorm` separates branch projections
(`rgLipNorm R₁ ≤ 1 < rgLipNorm R₂`) and whose `rgScaleDist` gives a positive finite distance
(`1 ≤ rgScaleDist ρ₁ ρ₂ < ⊤`) between normalized branch densities. -/
theorem exists_anisotropic_rg_scale_metric_witness :
    ∃ (s₁ s₂ R₁ R₂ ρ₁ ρ₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection R₁ ∧ IsProjection R₂ ∧
      ω 1 = 1 ∧ ω ρ₁ = 1 ∧ ω ρ₂ = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      B.rgLipNorm s₁ s₂ ω R₁ ≤ 1 ∧
      1 < B.rgLipNorm s₁ s₂ ω R₂ ∧
      1 ≤ B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ ∧
      B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ < ⊤ := by
  rcases B.exists_asymmetric_rg_flow_witness with
    ⟨s₁, s₂, _, ω, _, h1, h2, hsum, _, _, hω1, _, hw1_pos, hw1_lt_w2, hw2_lt1, hωfix, _⟩
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  let R₁ : B.Alg := s₁ * P₁ * star s₁
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : P₁ * P₁ = P₁ := by
      dsimp only [P₁]
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    have hprod : P₁ * P₂ = 0 := by
      have h := congrArg (fun u ↦ P₁ * u) hsum
      rw [mul_add, mul_one, hP1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * P₂) * s₂ := by dsimp only [P₁, P₂]; simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  have hP₁_proj : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁)
            = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hP₂_proj : IsProjection P₂ :=
    ⟨by dsimp only [P₂]
        calc s₂ * star s₂ * (s₂ * star s₂)
            = s₂ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
          _ = s₂ * star s₂ := by rw [h2, mul_one],
     by change star (s₂ * star s₂) = s₂ * star s₂; rw [star_mul, star_star]⟩
  have hR₁_proj : IsProjection R₁ :=
    ⟨by dsimp only [R₁, P₁]
        have hmid : star s₁ * ((star s₁ * s₁) * s₁) = 1 := by rw [h1, one_mul, h1]
        calc (s₁ * (s₁ * star s₁) * star s₁) * (s₁ * (s₁ * star s₁) * star s₁)
            = s₁ * s₁ * (star s₁ * ((star s₁ * s₁) * s₁)) * star s₁ * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * (s₁ * star s₁) * star s₁ := by rw [hmid, mul_one]; simp only [mul_assoc],
     by change star (s₁ * P₁ * star s₁) = s₁ * P₁ * star s₁
        rw [star_mul, star_mul, star_star, hP₁_proj.2.star_eq]
        dsimp only [P₁]; simp only [mul_assoc]⟩
  have hproj_norm_le : ∀ P : B.Alg, IsProjection P → ‖P‖ ≤ 1 := fun P hP ↦ by
    have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
      rw [← CStarRing.norm_star_mul_self, hP.2.star_eq, hP.1]
    nlinarith [norm_nonneg P]
  have hP₁_ne0 : P₁ ≠ 0 := fun h0 ↦ by
    have h := hw1_pos; change 0 < (ω P₁).re at h
    rw [h0, map_zero, Complex.zero_re] at h; exact lt_irrefl 0 h
  have hP₁_norm : ‖P₁‖ = 1 := by
    have hsq : ‖P₁‖ * ‖P₁‖ = ‖P₁‖ := by
      rw [← CStarRing.norm_star_mul_self, hP₁_proj.2.star_eq, hP₁_proj.1]
    have hpos : 0 < ‖P₁‖ := norm_pos_iff.mpr hP₁_ne0
    nlinarith
  have hP₁P₂ : P₁ * P₂ = 0 := by
    dsimp only [P₁, P₂]
    calc s₁ * star s₁ * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hP₂P₁ : P₂ * P₁ = 0 := by
    dsimp only [P₁, P₂]
    calc s₂ * star s₂ * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  rcases B.weighted_pair_kms h1 h2 hsum hωfix with ⟨hωc11, hωc22, _, _, _, _, _, _⟩
  let w₁ : ℂ := ω P₁
  let w₂ : ℂ := ω P₂
  have hw2_pos : 0 < w₂.re := lt_trans hw1_pos hw1_lt_w2
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by
    have h : w₁.re = 0 := by rw [h0, Complex.zero_re]
    exact hw1_pos.ne' h
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ by
    have h : w₂.re = 0 := by rw [h0, Complex.zero_re]
    exact hw2_pos.ne' h
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂, P₁, P₂]; rw [← map_add, hsum, hω1]
  have hnn_p : ∀ t : B.Alg, (0 : ℂ) ≤ ω (t * star t) := fun t ↦ by
    have h0 : (0 : B.Alg) ≤ star (star t) * (star t) := star_mul_self_nonneg (star t)
    rw [star_star] at h0
    have hle : ω 0 ≤ ω (t * star t) := ω.monotone h0
    rwa [map_zero] at hle
  have hw₁_eq : w₁ = (w₁.re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₁)).2.symm, w₁, P₁])
  have hw₂_eq : w₂ = (w₂.re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₂)).2.symm, w₂, P₂])
  have hw_sum_re : w₁.re + w₂.re = 1 := by
    have h := congrArg Complex.re hw_sum; simpa only [Complex.add_re, Complex.one_re] using h
  have hnorm_centered_proj : ∀ P : B.Alg, IsProjection P →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖P - (t : ℂ) • (1 : B.Alg)‖ ≤ 1 := fun P hP t ht0 ht1 ↦ by
    have hsplit : P - (t : ℂ) • (1 : B.Alg) =
        ((1 - t : ℝ) : ℂ) • P + ((-t : ℝ) : ℂ) • (1 - P) := by
      push_cast; rw [sub_smul, one_smul, neg_smul, smul_sub]; abel
    rw [hsplit]
    calc ‖((1 - t : ℝ) : ℂ) • P + ((-t : ℝ) : ℂ) • (1 - P)‖
        ≤ ‖((1 - t : ℝ) : ℂ) • P‖ + ‖((-t : ℝ) : ℂ) • (1 - P)‖ := norm_add_le _ _
      _ = |1 - t| * ‖P‖ + |-t| * ‖1 - P‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (1 - t) * ‖P‖ + t * ‖1 - P‖ := by
          rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hproj_norm_le P hP) (by linarith))
            (mul_le_mul_of_nonneg_left (hproj_norm_le (1 - P) hP.complement) ht0)
      _ = 1 := by ring
  let L := B.weightedCoarseMap s₁ s₂ ω
  have hL1 : L 1 = 1 := B.weightedCoarseMap_one h1 h2 hsum hω1
  have hLP₁ : L P₁ = w₁ • (1 : B.Alg) := by
    dsimp only [L, w₁]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * P₁ * s₁ = 1 := by
      dsimp only [P₁]
      calc star s₁ * (s₁ * star s₁) * s₁
          = (star s₁ * s₁) * (star s₁ * s₁) := by simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    have hb : star s₂ * P₁ * s₂ = 0 := by
      dsimp only [P₁]
      calc star s₂ * (s₁ * star s₁) * s₂
          = (star s₂ * s₁) * (star s₁ * s₂) := by simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [ha, hb, smul_zero, add_zero]
  have hLR₁ : L R₁ = w₁ • P₁ := by
    dsimp only [L, w₁]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * R₁ * s₁ = P₁ := by
      dsimp only [R₁, P₁]
      calc star s₁ * (s₁ * (s₁ * star s₁) * star s₁) * s₁
          = (star s₁ * s₁) * (s₁ * star s₁) * (star s₁ * s₁) := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, one_mul, mul_one]
    have hb : star s₂ * R₁ * s₂ = 0 := by
      dsimp only [R₁, P₁]
      calc star s₂ * (s₁ * (s₁ * star s₁) * star s₁) * s₂
          = (star s₂ * s₁) * (s₁ * star s₁) * (star s₁ * s₂) := by simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul, zero_mul]
    rw [ha, hb, smul_zero, add_zero]
  have hlip_P₁ : B.rgLipNorm s₁ s₂ ω P₁ ≤ 1 := by
    refine iSup₂_le fun z hz ↦ ?_
    have hmem : z ∈ ({P₁ - w₁ • (1 : B.Alg), 0} : Set B.Alg) := by
      refine hz _ (by simp [w₁]) ?_
      intro u hu
      rcases hu with rfl | rfl
      · right
        change w₁⁻¹ • L (P₁ - w₁ • (1 : B.Alg)) = 0
        rw [map_sub, map_smul, hLP₁, hL1, sub_self, smul_zero]
      · right
        change w₁⁻¹ • L 0 = 0
        rw [map_zero, smul_zero]
    rcases hmem with rfl | rfl
    · rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hw₁_eq]
      exact hnorm_centered_proj P₁ hP₁_proj w₁.re hw1_pos.le (by linarith)
    · simp
  have hωR₁ : ω R₁ = w₁ * w₁ := by dsimp only [R₁, w₁]; exact hωc11 P₁
  have hlip_R₁ : B.rgLipNorm s₁ s₂ ω R₁ ≤ 1 := by
    refine iSup₂_le fun z hz ↦ ?_
    have hmem : z ∈ ({R₁ - (w₁ * w₁) • (1 : B.Alg), P₁ - w₁ • (1 : B.Alg), 0} : Set B.Alg) := by
      refine hz _ (by simp [hωR₁]) ?_
      intro u hu
      rcases hu with rfl | rfl | rfl
      · right; left
        change w₁⁻¹ • L (R₁ - (w₁ * w₁) • (1 : B.Alg)) = P₁ - w₁ • (1 : B.Alg)
        rw [map_sub, map_smul, hLR₁, hL1, smul_sub, smul_smul, smul_smul,
          inv_mul_cancel₀ hw₁_ne, one_smul, ← mul_assoc, inv_mul_cancel₀ hw₁_ne, one_mul]
      · right; right
        change w₁⁻¹ • L (P₁ - w₁ • (1 : B.Alg)) = 0
        rw [map_sub, map_smul, hLP₁, hL1, sub_self, smul_zero]
      · right; right
        change w₁⁻¹ • L 0 = 0
        rw [map_zero, smul_zero]
    rcases hmem with rfl | rfl | rfl
    · rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : w₁ * w₁ = ((w₁.re * w₁.re : ℝ) : ℂ) := by
        conv_lhs => rw [hw₁_eq]
        push_cast; rfl
      rw [hsq]
      exact hnorm_centered_proj R₁ hR₁_proj (w₁.re * w₁.re) (mul_nonneg hw1_pos.le hw1_pos.le)
        (by nlinarith)
    · rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hw₁_eq]
      exact hnorm_centered_proj P₁ hP₁_proj w₁.re hw1_pos.le (by linarith)
    · simp
  let Qpow : ℕ → B.Alg := Nat.rec P₂ (fun _ acc ↦ s₂ * acc * star s₂)
  have hQpow_proj : ∀ n : ℕ, IsProjection (Qpow n) := fun n ↦ by
    induction n with
    | zero => exact hP₂_proj
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · change (s₂ * Qpow n * star s₂) * (s₂ * Qpow n * star s₂) = s₂ * Qpow n * star s₂
        calc (s₂ * Qpow n * star s₂) * (s₂ * Qpow n * star s₂)
            = s₂ * Qpow n * (star s₂ * s₂) * Qpow n * star s₂ := by simp only [mul_assoc]
          _ = s₂ * (Qpow n * Qpow n) * star s₂ := by rw [h2, mul_one]; simp only [mul_assoc]
          _ = s₂ * Qpow n * star s₂ := by rw [ih.1]
      · change star (s₂ * Qpow n * star s₂) = s₂ * Qpow n * star s₂
        rw [star_mul, star_mul, star_star, ih.2.star_eq, mul_assoc]
  have hωQpow : ∀ n : ℕ, ω (Qpow n) = w₂ ^ (n + 1) := fun n ↦ by
    induction n with
    | zero => simp [Qpow, w₂]
    | succ n ih =>
      change ω (s₂ * Qpow n * star s₂) = w₂ ^ (n + 2)
      rw [hωc22 (Qpow n), ih]
      change w₂ * w₂ ^ (n + 1) = w₂ ^ (n + 2)
      rw [← pow_succ']
  have hLQpow : ∀ n : ℕ, L (Qpow (n + 1)) = w₂ • Qpow n := fun n ↦ by
    change L (s₂ * Qpow n * star s₂) = w₂ • Qpow n
    dsimp only [L, w₂]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * (s₂ * Qpow n * star s₂) * s₁ = 0 := by
      calc star s₁ * (s₂ * Qpow n * star s₂) * s₁
          = (star s₁ * s₂) * Qpow n * (star s₂ * s₁) := by simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul, zero_mul]
    have hb : star s₂ * (s₂ * Qpow n * star s₂) * s₂ = Qpow n := by
      calc star s₂ * (s₂ * Qpow n * star s₂) * s₂
          = (star s₂ * s₂) * Qpow n * (star s₂ * s₂) := by simp only [mul_assoc]
        _ = Qpow n := by rw [h2, one_mul, mul_one]
    rw [ha, hb, smul_zero, zero_add]
  let T : B.Alg → B.Alg := fun z ↦ w₁⁻¹ • L z
  have hT_smul : ∀ (c : ℂ) (z : B.Alg), T (c • z) = c • T z := fun c z ↦ by
    dsimp only [T]; rw [map_smul, smul_comm]
  have hTiter_smul : ∀ (n : ℕ) (c : ℂ) (z : B.Alg), T^[n] (c • z) = c • T^[n] z := fun n c z ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hT_smul, Function.iterate_succ_apply']
  have hTiter_mem : ∀ (x : B.Alg) (n : ℕ),
      T^[n] (x - ω x • (1 : B.Alg)) ∈ B.rgAmpOrbit s₁ s₂ ω x := fun x n ↦ by
    induction n with
    | zero => exact B.centered_mem_rgAmpOrbit s₁ s₂ ω x
    | succ n ih => rw [Function.iterate_succ_apply']; exact B.map_mem_rgAmpOrbit ih
  have hTiter_Qpow : ∀ n : ℕ,
      T^[n] (Qpow n - ω (Qpow n) • (1 : B.Alg)) =
        (w₁⁻¹ * w₂) ^ n • (P₂ - w₂ • (1 : B.Alg)) := fun n ↦ by
    induction n with
    | zero => simp [Qpow, w₂]
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      have hstep : T (Qpow (n + 1) - ω (Qpow (n + 1)) • (1 : B.Alg)) =
          (w₁⁻¹ * w₂) • (Qpow n - ω (Qpow n) • (1 : B.Alg)) := by
        dsimp only [T]
        rw [hωQpow (n + 1), hωQpow n, map_sub, map_smul, hLQpow n, hL1, pow_succ',
          smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
        congr 1
        rw [mul_assoc]
      rw [hstep, hTiter_smul, ih, smul_smul, pow_succ']
  have hratio_gt1 : 1 < w₂.re / w₁.re := (one_lt_div hw1_pos).mpr hw1_lt_w2
  have hpow_gt : ∃ k : ℕ, 1 / w₂.re < (w₂.re / w₁.re) ^ k := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt hratio_gt1
    rcases Filter.tendsto_atTop_atTop.mp ht (1 / w₂.re + 1) with ⟨k, hk⟩
    exact ⟨k, by linarith [hk k le_rfl]⟩
  rcases hpow_gt with ⟨k, hk⟩
  let R₂ : B.Alg := Qpow k
  have hlip_R₂ : 1 < B.rgLipNorm s₁ s₂ ω R₂ := by
    let z : B.Alg := T^[k] (R₂ - ω R₂ • (1 : B.Alg))
    have hz_mem : z ∈ B.rgAmpOrbit s₁ s₂ ω R₂ := hTiter_mem R₂ k
    have hz_eq : z = (w₁⁻¹ * w₂) ^ k • (P₂ - w₂ • (1 : B.Alg)) := hTiter_Qpow k
    have hP₁z : P₁ * z = (-((w₁⁻¹ * w₂) ^ k * w₂)) • P₁ := by
      rw [hz_eq, mul_smul_comm, mul_sub, hP₁P₂, zero_sub, mul_smul_comm, mul_one,
        smul_neg, smul_smul, neg_smul]
    have hnw1 : ‖w₁‖ = w₁.re := by
      conv_lhs => rw [hw₁_eq]; rw [Complex.norm_real, Real.norm_of_nonneg hw1_pos.le]
    have hnw2 : ‖w₂‖ = w₂.re := by
      conv_lhs => rw [hw₂_eq]; rw [Complex.norm_real, Real.norm_of_nonneg hw2_pos.le]
    have hnorm_ge : (w₂.re / w₁.re) ^ k * w₂.re ≤ ‖z‖ := by
      have h1' : ‖P₁ * z‖ ≤ ‖P₁‖ * ‖z‖ := norm_mul_le P₁ z
      rw [hP₁_norm, one_mul, hP₁z, norm_smul, hP₁_norm, mul_one, norm_neg,
        norm_mul, norm_pow, norm_mul, norm_inv, hnw1, hnw2] at h1'
      simpa [div_eq_inv_mul] using h1'
    have hgt1 : 1 < (w₂.re / w₁.re) ^ k * w₂.re := by
      have hmul := mul_lt_mul_of_pos_right hk hw2_pos
      rwa [div_mul_cancel₀ _ hw2_pos.ne'] at hmul
    calc (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ < ENNReal.ofReal ‖z‖ :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (hgt1.trans_le hnorm_ge)
      _ ≤ B.rgLipNorm s₁ s₂ ω R₂ := le_iSup₂_of_le z hz_mem le_rfl
  let ρ₁ : B.Alg := w₁⁻¹ • P₁
  let ρ₂ : B.Alg := w₂⁻¹ • P₂
  have hωρ₁ : ω ρ₁ = 1 := by
    dsimp only [ρ₁]; rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hw₁_ne
  have hωρ₂ : ω ρ₂ = 1 := by
    dsimp only [ρ₂]; rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hw₂_ne
  have hdist_ge : 1 ≤ B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ := by
    have heval : ω ((ρ₁ - ρ₂) * P₁) = 1 := by
      dsimp only [ρ₁, ρ₂]
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, hP₁_proj.1, hP₂P₁, smul_zero, sub_zero,
        map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hw₁_ne
    calc (1 : ENNReal) = ENNReal.ofReal ‖ω ((ρ₁ - ρ₂) * P₁)‖ := by
          rw [heval, norm_one, ENNReal.ofReal_one]
      _ ≤ B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ := le_iSup₂_of_le P₁ hlip_P₁ le_rfl
  have hdist_lt_top : B.rgScaleDist s₁ s₂ ω ρ₁ ρ₂ < ⊤ :=
    (B.rgScaleDist_le_norm_sub hω1 (hωρ₁.trans hωρ₂.symm)).trans_lt ENNReal.ofReal_lt_top
  exact ⟨s₁, s₂, R₁, R₂, ρ₁, ρ₂, ω, h1, h2, hsum, hR₁_proj, hQpow_proj k, hω1, hωρ₁, hωρ₂, hωfix,
    hlip_R₁, hlip_R₂, hdist_ge, hdist_lt_top⟩

end ScaleMetric

section ModularAndCorrelatedRG

/-- Inter-scale covariance `φ (x * α y) - φ x * φ (α y)` between `x` and a scale-shifted element
`α y` in a state `φ`. -/
noncomputable def scaleCov (φ : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x y : B.Alg) : ℂ :=
  φ (x * α y) - φ x * φ (α y)

/-- For any RG-fixed state `ω`, `ω(P₂) * ω((s₁ * star s₂) * y) = ω(P₁) * ω(y * (s₁ * star s₂))`. -/
theorem weighted_kms_offdiag_skew {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hfix : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω) (y : B.Alg) :
    ω (s₂ * star s₂) * ω ((s₁ * star s₂) * y) =
      ω (s₁ * star s₁) * ω (y * (s₁ * star s₂)) := by
  rcases B.weighted_pair_kms h1 h2 hsum hfix with ⟨_, _, _, _, hL1, _, _, hR2⟩
  calc ω (s₂ * star s₂) * ω ((s₁ * star s₂) * y)
      = ω (s₂ * star s₂) * ω (s₁ * (star s₂ * y)) := by rw [mul_assoc]
    _ = ω (s₂ * star s₂) * (ω (s₁ * star s₁) * ω (star s₂ * y * s₁)) := by rw [hL1]
    _ = ω (s₁ * star s₁) * (ω (s₂ * star s₂) * ω (star s₂ * (y * s₁))) := by
        rw [mul_assoc (star s₂) y s₁]; ring
    _ = ω (s₁ * star s₁) * ω ((y * s₁) * star s₂) := by rw [hR2]
    _ = ω (s₁ * star s₁) * ω (y * (s₁ * star s₂)) := by rw [mul_assoc]

/-- `B` admits an asymmetric RG-fixed state `ω` and a nontrivial `ω`-preserving modular
`*-automorphism` `σ` (`∀ x, ω (σ x) = ω x`) that fixes the diagonal projections `P₁, P₂` while
acting nontrivially on the non-centralizer off-diagonal mode `e = s₁ * star s₂`. -/
theorem exists_modular_aut_witness :
    ∃ (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (σ : B.Alg ≃⋆ₐ[ℂ] B.Alg),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      ω 1 = 1 ∧ B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      (∀ y : B.Alg,
        ω (s₂ * star s₂) * ω ((s₁ * star s₂) * y) =
          ω (s₁ * star s₁) * ω (y * (s₁ * star s₂))) ∧
      s₁ * star s₂ ∉ stateCentralizer ω ∧
      (∀ x : B.Alg, ω (σ x) = ω x) ∧
      σ (s₁ * star s₁) = s₁ * star s₁ ∧
      σ (s₂ * star s₂) = s₂ * star s₂ ∧
      σ (s₁ * star s₂) ≠ s₁ * star s₂ := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, _, ω, _, h1, h2, hsum, hgen, _, _, hω1, _, hw1_pos, hw1_lt_w2, hw2_lt1, hωfix, _⟩
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  let u : ℂ := Complex.exp Complex.I
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [Complex.norm_exp]; simp
  have hu_mul : star u * u = 1 := by
    have hsq : star u * u = ((‖u‖ * ‖u‖ : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_mul, sq]
    rw [hsq, hu_norm]; norm_num
  have hu_mul' : u * star u = 1 := by rw [mul_comm, hu_mul]
  have hu_ne1 : u ≠ 1 := by
    intro h
    rcases Complex.exp_eq_one_iff.mp h with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.I_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, mul_zero, mul_one, sub_zero] at him
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      nlinarith
    · simp at him
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      nlinarith
  let t₁ : B.Alg := s₁
  let t₂ : B.Alg := u • s₂
  have ht1 : star t₁ * t₁ = 1 := h1
  have ht2 : star t₂ * t₂ = 1 := by
    dsimp only [t₂]; rw [star_smul, smul_mul_smul_comm, hu_mul, one_smul, h2]
  have htsum : t₁ * star t₁ + t₂ * star t₂ = 1 := by
    dsimp only [t₁, t₂]; rw [star_smul, smul_mul_smul_comm, hu_mul', one_smul, hsum]
  have hgen' : ∀ S : StarSubalgebra ℂ B.Alg, IsClosed (S : Set B.Alg) →
      s₁ ∈ S → s₂ ∈ S → ∀ x : B.Alg, x ∈ S := fun S hS hs1 hs2 x ↦ by
    have hle : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ S := by
      rw [StarAlgebra.adjoin_le_iff]; rintro y (rfl | rfl) <;> assumption
    have hcl : (StarSubalgebra.topologicalClosure
        (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) : Set B.Alg) ⊆ S :=
      closure_minimal (fun z hz ↦ hle hz) hS
    exact hcl (by rw [hgen]; trivial)
  have htgen' : ∀ S : StarSubalgebra ℂ B.Alg, IsClosed (S : Set B.Alg) →
      t₁ ∈ S → t₂ ∈ S → ∀ x : B.Alg, x ∈ S := fun S hS ht1' ht2' x ↦ by
    have hs2' : s₂ ∈ S := by
      have heq : s₂ = star u • t₂ := by dsimp only [t₂]; rw [smul_smul, hu_mul, one_smul]
      rw [heq]; exact SMulMemClass.smul_mem (star u) ht2'
    exact hgen' S hS ht1' hs2' x
  rcases existsUnique_cuntz_starAlgEquiv h1 h2 hsum hgen' ht1 ht2 htsum htgen' with
    ⟨σ, hσ1, hσ2, _⟩
  have hσP1 : σ (s₁ * star s₁) = s₁ * star s₁ := by
    rw [map_mul, map_star, hσ1]
  have hσP2 : σ (s₂ * star s₂) = s₂ * star s₂ := by
    rw [map_mul, map_star, hσ2]; dsimp only [t₂]
    rw [star_smul, smul_mul_smul_comm, hu_mul', one_smul]
  have hσe_eq : σ (s₁ * star s₂) = star u • (s₁ * star s₂) := by
    rw [map_mul, map_star, hσ1, hσ2]; dsimp only [t₁, t₂]
    rw [star_smul, mul_smul_comm]
  have hσe_ne : σ (s₁ * star s₂) ≠ s₁ * star s₂ := by
    rw [hσe_eq]
    intro heq
    have hmul := congrArg (fun a : B.Alg ↦ star s₁ * a * s₂) heq
    simp only [mul_smul_comm, smul_mul_assoc] at hmul
    have hid : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    rw [hid] at hmul
    have hsu1 : star u = 1 := by
      have hωu := congrArg ω hmul
      rwa [map_smul, hω1, smul_eq_mul, mul_one] at hωu
    have hu1 : u = 1 := by
      have h := congrArg star hsu1; simpa using h
    exact hu_ne1 hu1
  have hσ_comm_L : ∀ x : B.Alg,
      σ (B.weightedCoarseMap s₁ s₂ ω x) = B.weightedCoarseMap s₁ s₂ ω (σ x) := fun x ↦ by
    rw [weightedCoarseMap_apply, weightedCoarseMap_apply, map_add σ, map_smul σ, map_smul σ,
      map_mul σ, map_mul σ, map_star σ, map_mul σ, map_mul σ, map_star σ, hσ1, hσ2]
    dsimp only [t₁, t₂]
    simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, hu_mul', mul_one]
  let φ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap := ω.toLinearMap.comp σ.toStarAlgHom.toLinearMap
      monotone' := fun x y hxy ↦ by
        rw [StarOrderedRing.le_iff] at hxy
        rcases hxy with ⟨p, hp, rfl⟩
        change ω (σ x) ≤ ω (σ (x + p))
        rw [map_add, map_add]
        refine le_add_of_nonneg_right (posMap_nonneg ω ?_)
        induction hp using AddSubmonoid.closure_induction with
        | mem _ ha =>
          rcases ha with ⟨a, rfl⟩
          rw [map_mul, map_star]; exact star_mul_self_nonneg (σ a)
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact add_nonneg ha hb }
  have hφ1 : φ 1 = 1 := by change ω (σ 1) = 1; rw [map_one, hω1]
  have hφfix : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) φ = φ := by
    rw [B.rgPullback_fixed_iff]
    intro x
    change ω (σ (B.weightedCoarseMap s₁ s₂ ω x)) = ω (σ x)
    rw [hσ_comm_L x]
    exact (B.rgPullback_fixed_iff.mp hωfix) (σ x)
  have hφ_eq_ω : φ = ω :=
    B.weighted_pair_state_unique h1 h2 hsum hgen hω1 hφ1 hw1_pos hw2_pos hωfix hφfix
  have hω_inv_σ : ∀ x : B.Alg, ω (σ x) = ω x := fun x ↦
    congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ f x) hφ_eq_ω
  have hnot_cent : s₁ * star s₂ ∉ stateCentralizer ω := by
    intro hmem
    have heq := hmem (s₂ * star s₁)
    have hl : (s₁ * star s₂) * (s₂ * star s₁) = s₁ * star s₁ := by
      calc (s₁ * star s₂) * (s₂ * star s₁) = s₁ * (star s₂ * s₂) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h2, mul_one]
    have hr : (s₂ * star s₁) * (s₁ * star s₂) = s₂ * star s₂ := by
      calc (s₂ * star s₁) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by
            simp only [mul_assoc]
        _ = s₂ * star s₂ := by rw [h1, mul_one]
    rw [hl, hr] at heq
    have hre := congrArg Complex.re heq
    exact hw1_lt_w2.ne hre
  exact ⟨s₁, s₂, ω, σ, h1, h2, hsum, hω1, hωfix, B.weighted_kms_offdiag_skew h1 h2 hsum hωfix,
    hnot_cent, hω_inv_σ, hσP1, hσP2, hσe_ne⟩

/-- `B` admits an asymmetric RG-fixed state `ω`, its scale shift `α`, and a non-factorizing
correlated two-scale state `ψ_corr` whose inter-scale covariance `scaleCov ψ_corr α P₁ P₁` is
positive (`0 < (scaleCov ψ_corr α P₁ P₁).re`) while decaying to `0` under one step of
RG coarse-graining `rgPullback (weightedCoarseMap s₁ s₂ ω)`. -/
theorem exists_interscale_correlated_rg_witness :
    ∃ (s₁ s₂ P₁ : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (ω ψ_corr : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧
      (∀ x : B.Alg, α x = s₁ * x * star s₁ + s₂ * x * star s₂) ∧
      ω 1 = 1 ∧ ψ_corr 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      B.scaleCov ω α P₁ P₁ = 0 ∧
      0 < (B.scaleCov ψ_corr α P₁ P₁).re ∧
      B.scaleCov (B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ_corr) α P₁ P₁ = 0 := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, R₁, ω, _, h1, h2, hsum, _, hR₁, hR₁_eq, hω1, _, hw1_pos, hw1_lt_w2, hw2_lt1, hωfix, _⟩
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : P₁ * P₁ = P₁ := by
      dsimp only [P₁]
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    have hprod : P₁ * P₂ = 0 := by
      have h := congrArg (fun u ↦ P₁ * u) hsum
      rw [mul_add, mul_one, hP1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * P₂) * s₂ := by dsimp only [P₁, P₂]; simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  have hP₁_proj : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hP₂_proj : IsProjection P₂ :=
    ⟨by dsimp only [P₂]
        calc s₂ * star s₂ * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by
              simp only [mul_assoc]
          _ = s₂ * star s₂ := by rw [h2, mul_one],
     by change star (s₂ * star s₂) = s₂ * star s₂; rw [star_mul, star_star]⟩
  let α : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := fun x ↦ s₁ * x * star s₁ + s₂ * x * star s₂
      map_one' := by simp only [mul_one]; exact hsum
      map_mul' := fun x y ↦ by
        rw [add_mul, mul_add, mul_add]
        have ha : (s₁ * x * star s₁) * (s₁ * y * star s₁) = s₁ * (x * y) * star s₁ := by
          calc (s₁ * x * star s₁) * (s₁ * y * star s₁)
              = s₁ * x * (star s₁ * s₁) * y * star s₁ := by simp only [mul_assoc]
            _ = s₁ * (x * y) * star s₁ := by rw [h1, mul_one]; simp only [mul_assoc]
        have hb : (s₁ * x * star s₁) * (s₂ * y * star s₂) = 0 := by
          calc (s₁ * x * star s₁) * (s₂ * y * star s₂)
              = s₁ * x * (star s₁ * s₂) * y * star s₂ := by simp only [mul_assoc]
            _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
        have hc : (s₂ * x * star s₂) * (s₁ * y * star s₁) = 0 := by
          calc (s₂ * x * star s₂) * (s₁ * y * star s₁)
              = s₂ * x * (star s₂ * s₁) * y * star s₁ := by simp only [mul_assoc]
            _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
        have hd : (s₂ * x * star s₂) * (s₂ * y * star s₂) = s₂ * (x * y) * star s₂ := by
          calc (s₂ * x * star s₂) * (s₂ * y * star s₂)
              = s₂ * x * (star s₂ * s₂) * y * star s₂ := by simp only [mul_assoc]
            _ = s₂ * (x * y) * star s₂ := by rw [h2, mul_one]; simp only [mul_assoc]
        rw [ha, hb, hc, hd, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [mul_add, add_mul]; abel
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
          smul_mul_assoc, mul_one, mul_one, ← smul_add, hsum]
      map_star' := fun x ↦ by
        rw [star_add, star_mul, star_mul, star_star, star_mul, star_mul, star_star, mul_assoc,
          mul_assoc] }
  let R₂ : B.Alg := s₂ * P₂ * star s₂
  let E : B.Alg := R₁ + R₂
  have hR₂_proj : IsProjection R₂ :=
    ⟨by dsimp only [R₂, P₂]
        have hmid : star s₂ * ((star s₂ * s₂) * s₂) = 1 := by rw [h2, one_mul, h2]
        calc (s₂ * (s₂ * star s₂) * star s₂) * (s₂ * (s₂ * star s₂) * star s₂)
            = s₂ * s₂ * (star s₂ * ((star s₂ * s₂) * s₂)) * star s₂ * star s₂ := by
              simp only [mul_assoc]
          _ = s₂ * (s₂ * star s₂) * star s₂ := by rw [hmid, mul_one]; simp only [mul_assoc],
     by change star (s₂ * P₂ * star s₂) = s₂ * P₂ * star s₂
        rw [star_mul, star_mul, star_star, hP₂_proj.2.star_eq]
        dsimp only [P₂]; simp only [mul_assoc]⟩
  have hR12 : R₁ * R₂ = 0 := by
    rw [hR₁_eq]; dsimp only [R₂, P₂]
    calc s₁ * (s₁ * star s₁) * star s₁ * (s₂ * (s₂ * star s₂) * star s₂)
        = s₁ * (s₁ * star s₁) * (star s₁ * s₂) * (s₂ * star s₂) * star s₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
  have hR21 : R₂ * R₁ = 0 := by
    have h := congrArg star hR12; simpa [star_mul, hR₁.2.star_eq, hR₂_proj.2.star_eq] using h
  have hE_proj : IsProjection E :=
    ⟨by dsimp only [E]; rw [add_mul, mul_add, mul_add, hR₁.1, hR12, hR21, hR₂_proj.1, add_zero,
          zero_add],
     by change star (R₁ + R₂) = R₁ + R₂; rw [star_add, hR₁.2.star_eq, hR₂_proj.2.star_eq]⟩
  rcases B.weighted_pair_kms h1 h2 hsum hωfix with ⟨hωc11, hωc22, _, _, _, _, _, _⟩
  let w₁ : ℂ := ω P₁
  let w₂ : ℂ := ω P₂
  have hw2_pos : 0 < w₂.re := lt_trans hw1_pos hw1_lt_w2
  have hnn_p : ∀ t : B.Alg, (0 : ℂ) ≤ ω (t * star t) := fun t ↦ by
    have h0 : (0 : B.Alg) ≤ star (star t) * (star t) := star_mul_self_nonneg (star t)
    rw [star_star] at h0
    have hle : ω 0 ≤ ω (t * star t) := ω.monotone h0
    rwa [map_zero] at hle
  have hw₁_eq : w₁ = (w₁.re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₁)).2.symm, w₁, P₁])
  have hw₂_eq : w₂ = (w₂.re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₂)).2.symm, w₂, P₂])
  have hωR₁ : ω R₁ = w₁ * w₁ := by rw [hR₁_eq]; exact hωc11 P₁
  have hωR₂ : ω R₂ = w₂ * w₂ := by dsimp only [R₂]; exact hωc22 P₂
  have hωE : ω E = w₁ * w₁ + w₂ * w₂ := by dsimp only [E]; rw [map_add, hωR₁, hωR₂]
  have hden_pos : 0 < w₁.re * w₁.re + w₂.re * w₂.re :=
    add_pos (mul_pos hw1_pos hw1_pos) (mul_pos hw2_pos hw2_pos)
  have hωE_eq : ω E = ((w₁.re * w₁.re + w₂.re * w₂.re : ℝ) : ℂ) := by
    rw [hωE, hw₁_eq, hw₂_eq]; push_cast; rfl
  let cE : ℂ := (((w₁.re * w₁.re + w₂.re * w₂.re)⁻¹ : ℝ) : ℂ)
  let ψ_corr : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ cE * ω (E * x * E)
          map_add' := fun x y ↦ by rw [mul_add E, add_mul _ _ E, map_add, mul_add]
          map_smul' := fun k x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := by
        intro x y hxy
        rw [StarOrderedRing.le_iff] at hxy
        rcases hxy with ⟨p, hp, rfl⟩
        change cE * ω (E * x * E) ≤ cE * ω (E * (x + p) * E)
        rw [mul_add E x p, add_mul (E * x) (E * p) E, map_add, mul_add cE]
        have hEpE : (0 : B.Alg) ≤ E * p * E := by
          induction hp using AddSubmonoid.closure_induction with
          | mem _ ha =>
            rcases ha with ⟨a, rfl⟩
            have heq : E * (star a * a) * E = star (a * E) * (a * E) := by
              rw [star_mul, hE_proj.2.star_eq]; simp only [mul_assoc]
            rw [heq]; exact star_mul_self_nonneg _
          | zero => simp
          | add a b _ _ ha hb =>
            rw [mul_add E a b, add_mul (E * a) (E * b) E]; exact add_nonneg ha hb
        have hpos : (0 : ℂ) ≤ cE * ω (E * p * E) := by
          have hz := posMap_nonneg ω hEpE
          rw [Complex.le_def] at hz ⊢
          refine ⟨?_, ?_⟩
          · dsimp only [cE]
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact mul_nonneg (inv_nonneg.mpr hden_pos.le) hz.1
          · dsimp only [cE]
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hz.2,
              Complex.zero_im, mul_zero]
        exact le_add_of_nonneg_right hpos }
  have hψ1 : ψ_corr 1 = 1 := by
    change cE * ω (E * 1 * E) = 1
    rw [mul_one, hE_proj.1, hωE_eq]; dsimp only [cE]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hden_pos.ne', Complex.ofReal_one]
  have hP₁αP₁ : P₁ * α P₁ = R₁ := by
    change (s₁ * star s₁) * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) = R₁
    rw [mul_add, hR₁_eq]
    have ha : (s₁ * star s₁) * (s₁ * P₁ * star s₁) = s₁ * P₁ * star s₁ := by
      calc (s₁ * star s₁) * (s₁ * P₁ * star s₁) = s₁ * (star s₁ * s₁) * P₁ * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * P₁ * star s₁ := by rw [h1, mul_one]
    have hb : (s₁ * star s₁) * (s₂ * P₁ * star s₂) = 0 := by
      calc (s₁ * star s₁) * (s₂ * P₁ * star s₂) = s₁ * (star s₁ * s₂) * P₁ * star s₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
    rw [ha, hb, add_zero]
  have hω_αP₁ : ω (α P₁) = w₁ := by
    change ω (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) = w₁
    rw [map_add, hωc11, hωc22, ← add_mul]
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    rw [hs, one_mul]
  have hcov_ω : B.scaleCov ω α P₁ P₁ = 0 := by
    unfold scaleCov
    rw [hP₁αP₁, hωR₁, hω_αP₁, sub_self]
  have hEP₁E : E * P₁ * E = R₁ := by
    have hR1P1 : R₁ * P₁ = R₁ := by
      rw [hR₁_eq]; dsimp only [P₁]
      calc s₁ * (s₁ * star s₁) * star s₁ * (s₁ * star s₁)
          = s₁ * (s₁ * star s₁) * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * (s₁ * star s₁) * star s₁ := by rw [h1, mul_one]
    have hR2P1 : R₂ * P₁ = 0 := by
      dsimp only [R₂, P₁, P₂]
      calc s₂ * (s₂ * star s₂) * star s₂ * (s₁ * star s₁)
          = s₂ * (s₂ * star s₂) * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    dsimp only [E]
    rw [add_mul, hR1P1, hR2P1, add_zero, mul_add, hR₁.1, hR12, add_zero]
  have hEαP₁E : E * α P₁ * E = R₁ := by
    have hR1α : R₁ * α P₁ = R₁ := by
      change R₁ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) = R₁
      rw [mul_add, ← hR₁_eq, hR₁.1]
      have hb : R₁ * (s₂ * P₁ * star s₂) = 0 := by
        rw [hR₁_eq]
        calc s₁ * (s₁ * star s₁) * star s₁ * (s₂ * P₁ * star s₂)
            = s₁ * (s₁ * star s₁) * (star s₁ * s₂) * P₁ * star s₂ := by simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
      rw [hb, add_zero]
    have hR2α : R₂ * α P₁ = 0 := by
      change R₂ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) = 0
      rw [mul_add]
      have ha : R₂ * (s₁ * P₁ * star s₁) = 0 := by
        dsimp only [R₂, P₂]
        calc s₂ * (s₂ * star s₂) * star s₂ * (s₁ * P₁ * star s₁)
            = s₂ * (s₂ * star s₂) * (star s₂ * s₁) * P₁ * star s₁ := by simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
      have hb : R₂ * (s₂ * P₁ * star s₂) = 0 := by
        dsimp only [R₂, P₁, P₂]
        calc s₂ * (s₂ * star s₂) * star s₂ * (s₂ * (s₁ * star s₁) * star s₂)
            = s₂ * s₂ * (star s₂ * (star s₂ * s₂) * s₁) * star s₁ * star s₂ := by
              simp only [mul_assoc]
          _ = s₂ * s₂ * (star s₂ * s₁) * star s₁ * star s₂ := by rw [h2, mul_one]
          _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
      rw [ha, hb, add_zero]
    dsimp only [E]
    rw [add_mul, hR1α, hR2α, add_zero, mul_add, hR₁.1, hR12, add_zero]
  have hER₁E : E * R₁ * E = R₁ := by
    dsimp only [E]; rw [add_mul, hR₁.1, hR21, add_zero, mul_add, hR₁.1, hR12, add_zero]
  let pc : ℝ := w₁.re * w₁.re / (w₁.re * w₁.re + w₂.re * w₂.re)
  have hψR₁ : ψ_corr R₁ = (pc : ℂ) := by
    change cE * ω (E * R₁ * E) = (pc : ℂ)
    rw [hER₁E, hωR₁, hw₁_eq]; dsimp only [cE, pc]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, div_eq_inv_mul]
  have hψP₁ : ψ_corr P₁ = (pc : ℂ) := by
    change cE * ω (E * P₁ * E) = (pc : ℂ); rw [hEP₁E, ← hER₁E]; exact hψR₁
  have hψαP₁ : ψ_corr (α P₁) = (pc : ℂ) := by
    change cE * ω (E * α P₁ * E) = (pc : ℂ); rw [hEαP₁E, ← hER₁E]; exact hψR₁
  have hcov_pos : 0 < (B.scaleCov ψ_corr α P₁ P₁).re := by
    unfold scaleCov
    rw [hP₁αP₁, hψR₁, hψP₁, hψαP₁, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    have hpc_pos : 0 < pc := div_pos (mul_pos hw1_pos hw1_pos) hden_pos
    have hpc_lt1 : pc < 1 := by
      dsimp only [pc]; rw [div_lt_one hden_pos]
      linarith [mul_pos hw2_pos hw2_pos]
    nlinarith
  let L := B.weightedCoarseMap s₁ s₂ ω
  have hLP₁ : L P₁ = w₁ • (1 : B.Alg) := by
    dsimp only [L, w₁]; rw [weightedCoarseMap_apply]
    have ha : star s₁ * P₁ * s₁ = 1 := by
      dsimp only [P₁]
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    have hb : star s₂ * P₁ * s₂ = 0 := by
      dsimp only [P₁]
      calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [ha, hb, smul_zero, add_zero]
  have hLR₁ : L R₁ = w₁ • P₁ := by
    dsimp only [L, w₁]; rw [weightedCoarseMap_apply, hR₁_eq]
    have ha : star s₁ * (s₁ * (s₁ * star s₁) * star s₁) * s₁ = P₁ := by
      dsimp only [P₁]
      calc star s₁ * (s₁ * (s₁ * star s₁) * star s₁) * s₁
          = (star s₁ * s₁) * (s₁ * star s₁) * (star s₁ * s₁) := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, one_mul, mul_one]
    have hb : star s₂ * (s₁ * (s₁ * star s₁) * star s₁) * s₂ = 0 := by
      calc star s₂ * (s₁ * (s₁ * star s₁) * star s₁) * s₂
          = (star s₂ * s₁) * (s₁ * star s₁) * (star s₁ * s₂) := by simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul, zero_mul]
    rw [ha, hb, smul_zero, add_zero]
  have hLαP₁ : L (α P₁) = P₁ := B.weightedCoarseMap_left_inv_scaleShift h1 h2 hsum hω1 P₁
  have hcov_rg : B.scaleCov (B.rgPullback L ψ_corr) α P₁ P₁ = 0 := by
    unfold scaleCov
    rw [hP₁αP₁, rgPullback_apply, rgPullback_apply, rgPullback_apply, hLR₁, hLP₁, hLαP₁,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, hψ1, mul_one, sub_self]
  exact ⟨s₁, s₂, P₁, α, ω, ψ_corr, h1, h2, hsum, hP₁_proj, fun _ ↦ rfl, hω1, hψ1, hωfix,
    hcov_ω, hcov_pos, hcov_rg⟩

end ModularAndCorrelatedRG

section SelfConsistentAndScaleShiftRG

/-- Self-consistent nonlinear RG coarse-graining map `ψ ↦ ψ ∘ L_ψ`, where each state supplies its
own branch weights `ψ(s₁ s₁*)`, `ψ(s₂ s₂*)` rather than using a frozen background state. -/
noncomputable def selfConsistentRG (s₁ s₂ : B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) : B.Alg →ₚ[ℂ] ℂ :=
  B.rgPullback (B.weightedCoarseMap s₁ s₂ ψ) ψ

@[simp]
theorem selfConsistentRG_apply (s₁ s₂ : B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    B.selfConsistentRG s₁ s₂ ψ x =
      ψ (s₁ * star s₁) * ψ (star s₁ * x * s₁) + ψ (s₂ * star s₂) * ψ (star s₂ * x * s₂) := by
  simp only [selfConsistentRG, rgPullback_apply, weightedCoarseMap_apply, map_add, map_smul,
    smul_eq_mul]

theorem selfConsistentRG_one {s₁ s₂ : B.Alg} {ψ : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hψ1 : ψ 1 = 1) :
    B.selfConsistentRG s₁ s₂ ψ 1 = 1 :=
  B.rgPullback_one (B.weightedCoarseMap_one h1 h2 hsum hψ1) hψ1

/-- `selfConsistentRG` is covariant under every `*-algebra` automorphism `Φ`. -/
theorem selfConsistentRG_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (s₁ s₂ : B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) :
    B.selfConsistentRG s₁ s₂ (pullbackPosMap Φ.toStarAlgHom ψ) =
      pullbackPosMap Φ.toStarAlgHom (B.selfConsistentRG (Φ s₁) (Φ s₂) ψ) := by
  ext x
  simp only [selfConsistentRG_apply, pullbackPosMap_apply, StarAlgEquiv.toStarAlgHom_apply,
    map_mul, map_star]

private theorem cuntz_pair_orth {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    star s₁ * s₂ = 0 ∧ star s₂ * s₁ = 0 := by
  have hP1 : (s₁ * star s₁) * (s₁ * star s₁) = s₁ * star s₁ := by
    calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  have hprod : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
    have h := congrArg (fun u ↦ (s₁ * star s₁) * u) hsum
    rw [mul_add, mul_one, hP1] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have h12 : star s₁ * s₂ = 0 := by
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * ((s₁ * star s₁) * (s₂ * star s₂)) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  exact ⟨h12, by have h := congrArg star h12; simpa [star_mul, star_star] using h⟩

/-- Self-consistent RG coarse-graining conserves the depth-1 branch weight `ψ (s₁ * star s₁)`. -/
theorem selfConsistentRG_branch_left {s₁ s₂ : B.Alg} {ψ : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hψ1 : ψ 1 = 1) :
    B.selfConsistentRG s₁ s₂ ψ (s₁ * star s₁) = ψ (s₁ * star s₁) := by
  rcases B.cuntz_pair_orth h1 h2 hsum with ⟨_, h21⟩
  rw [selfConsistentRG_apply]
  have ha : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
    calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
          simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one]
  have hb : star s₂ * (s₁ * star s₁) * s₂ = 0 := by
    calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, zero_mul]
  rw [ha, hb, hψ1, map_zero, mul_one, mul_zero, add_zero]

/-- Self-consistent RG coarse-graining conserves the depth-1 branch weight `ψ (s₂ * star s₂)`. -/
theorem selfConsistentRG_branch_right {s₁ s₂ : B.Alg} {ψ : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hψ1 : ψ 1 = 1) :
    B.selfConsistentRG s₁ s₂ ψ (s₂ * star s₂) = ψ (s₂ * star s₂) := by
  rcases B.cuntz_pair_orth h1 h2 hsum with ⟨h12, _⟩
  rw [selfConsistentRG_apply]
  have ha : star s₁ * (s₂ * star s₂) * s₁ = 0 := by
    calc star s₁ * (s₂ * star s₂) * s₁ = (star s₁ * s₂) * (star s₂ * s₁) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h12, zero_mul]
  have hb : star s₂ * (s₂ * star s₂) * s₂ = 1 := by
    calc star s₂ * (s₂ * star s₂) * s₂ = (star s₂ * s₂) * (star s₂ * s₂) := by
          simp only [mul_assoc]
      _ = 1 := by rw [h2, mul_one]
  rw [ha, hb, hψ1, map_zero, mul_zero, mul_one, zero_add]

theorem selfConsistentRG_fixed_iff {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ} :
    B.selfConsistentRG s₁ s₂ ω = ω ↔ B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω :=
  Iff.rfl

/-- Every normalized state `ψ` with positive branch weights selects a unique Powers IR fixed-point
state `ω_ψ` of `selfConsistentRG` matching `ψ`'s own branch weights. -/
theorem exists_unique_selfConsistentRG_ir_fixed_state {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    {ψ : B.Alg →ₚ[ℂ] ℂ} (hψ1 : ψ 1 = 1)
    (hψ1_pos : 0 < (ψ (s₁ * star s₁)).re) (hψ2_pos : 0 < (ψ (s₂ * star s₂)).re) :
    ∃! ω : B.Alg →ₚ[ℂ] ℂ,
      ω 1 = 1 ∧
      ω (s₁ * star s₁) = ψ (s₁ * star s₁) ∧
      ω (s₂ * star s₂) = ψ (s₂ * star s₂) ∧
      B.selfConsistentRG s₁ s₂ ω = ω := by
  rcases B.exists_weighted_rg_fixed_state h1 h2 hsum hψ1 with ⟨ω, hω1, hω1p, hω2p, hωfix⟩
  refine ⟨ω, ⟨hω1, hω1p, hω2p, hωfix⟩, ?_⟩
  rintro φ ⟨hφ1, hφ1p, hφ2p, hφfix⟩
  have hL_eq : B.weightedCoarseMap s₁ s₂ φ = B.weightedCoarseMap s₁ s₂ ω := by
    ext x
    rw [weightedCoarseMap_apply, weightedCoarseMap_apply, hφ1p, hω1p, hφ2p, hω2p]
  have hφfix' : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) φ = φ := by
    rw [← hL_eq]; exact hφfix
  exact B.weighted_pair_state_unique h1 h2 hsum hgen hω1 hφ1
    (by rw [hω1p]; exact hψ1_pos) (by rw [hω2p]; exact hψ2_pos) hωfix hφfix'

/-- Weight-free `scaleShift` pullback `ψ ↦ (x ↦ ψ (s₁ * x * star s₁ + s₂ * x * star s₂))`,
dual to `weightedCoarseMap` and defining the IR-to-UV scale flow on states. -/
noncomputable def scaleShiftPullback (s₁ s₂ : B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun x ↦ ψ (s₁ * x * star s₁ + s₂ * x * star s₂)
      map_add' := fun x y ↦ by
        have h : s₁ * (x + y) * star s₁ + s₂ * (x + y) * star s₂ =
            (s₁ * x * star s₁ + s₂ * x * star s₂) + (s₁ * y * star s₁ + s₂ * y * star s₂) := by
          simp only [mul_add, add_mul]; abel
        rw [h, map_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_add, map_smul,
          smul_eq_mul] }
  monotone' := by
    intro x y hxy
    have hconj : ∀ (t : B.Alg) (q : B.Alg),
        q ∈ AddSubmonoid.closure (Set.range fun a : B.Alg ↦ star a * a) →
        (0 : B.Alg) ≤ t * q * star t := by
      intro t q hq
      induction hq using AddSubmonoid.closure_induction with
      | mem _ ha =>
        rcases ha with ⟨a, rfl⟩
        have heq : t * (star a * a) * star t = star (a * star t) * (a * star t) := by
          rw [star_mul, star_star]; simp only [mul_assoc]
        rw [heq]; exact star_mul_self_nonneg _
      | zero => simp
      | add a b _ _ ha hb =>
        rw [mul_add, add_mul]; exact add_nonneg ha hb
    rw [StarOrderedRing.le_iff] at hxy
    rcases hxy with ⟨p, hp, rfl⟩
    change ψ (s₁ * x * star s₁ + s₂ * x * star s₂) ≤
      ψ (s₁ * (x + p) * star s₁ + s₂ * (x + p) * star s₂)
    have hsplit :
        s₁ * (x + p) * star s₁ + s₂ * (x + p) * star s₂ =
          (s₁ * x * star s₁ + s₂ * x * star s₂) + (s₁ * p * star s₁ + s₂ * p * star s₂) := by
      simp only [mul_add, add_mul]; abel
    rw [hsplit]
    exact ψ.monotone (le_add_of_nonneg_right (add_nonneg (hconj s₁ p hp) (hconj s₂ p hp)))

@[simp]
theorem scaleShiftPullback_apply (s₁ s₂ : B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    B.scaleShiftPullback s₁ s₂ ψ x = ψ (s₁ * x * star s₁ + s₂ * x * star s₂) :=
  rfl

theorem scaleShiftPullback_one {s₁ s₂ : B.Alg} {ψ : B.Alg →ₚ[ℂ] ℂ}
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (hψ1 : ψ 1 = 1) :
    B.scaleShiftPullback s₁ s₂ ψ 1 = 1 := by
  rw [scaleShiftPullback_apply, mul_one, mul_one, hsum, hψ1]

/-- `scaleShiftPullback` is covariant under every `*-algebra` automorphism `Φ`. -/
theorem scaleShiftPullback_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (s₁ s₂ : B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) :
    B.scaleShiftPullback s₁ s₂ (pullbackPosMap Φ.toStarAlgHom ψ) =
      pullbackPosMap Φ.toStarAlgHom (B.scaleShiftPullback (Φ s₁) (Φ s₂) ψ) := by
  ext x
  simp only [scaleShiftPullback_apply, pullbackPosMap_apply, StarAlgEquiv.toStarAlgHom_apply,
    map_add, map_mul, map_star]

/-- Every Powers RG-fixed state (`rgPullback (weightedCoarseMap s₁ s₂ ω) ω = ω`) is a fixed point of
the weight-free `scaleShiftPullback` flow. -/
theorem scaleShiftPullback_fixed_of_rgFixed {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1) (hfix : B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω) :
    B.scaleShiftPullback s₁ s₂ ω = ω := by
  rcases B.weighted_pair_kms h1 h2 hsum hfix with ⟨hc11, hc22, _, _, _, _, _, _⟩
  ext x
  rw [scaleShiftPullback_apply, map_add, hc11, hc22, ← add_mul, ← map_add, hsum, hω1, one_mul]

/-- Exact left-inverse duality: `scaleShiftPullback` inverts `rgPullback (weightedCoarseMap ...)`
on states. -/
theorem scaleShiftPullback_rgPullback {s₁ s₂ : B.Alg} {ω ψ : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1) :
    B.scaleShiftPullback s₁ s₂ (B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ) = ψ := by
  ext x
  rw [scaleShiftPullback_apply, rgPullback_apply,
    B.weightedCoarseMap_left_inv_scaleShift h1 h2 hsum hω1 x]

/-- Exact left-inverse duality for `selfConsistentRG`. -/
theorem scaleShiftPullback_selfConsistentRG {s₁ s₂ : B.Alg} {ψ : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hψ1 : ψ 1 = 1) :
    B.scaleShiftPullback s₁ s₂ (B.selfConsistentRG s₁ s₂ ψ) = ψ :=
  B.scaleShiftPullback_rgPullback h1 h2 hsum hψ1

/-- Every `BoundedSystem` admits a generating Cuntz pair `(s₁, s₂)`, an asymmetric Powers fixed
point `ω`, and a normalized excited state `ψ` whose branch weights `(ψ_k (s₁ * star s₁)).re` run
monotonically across three steps of `scaleShiftPullback s₁ s₂` to the asymptotic fixed point
`ψ₃ = ω`. -/
theorem exists_scaleShift_branch_flow_witness :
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
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ψ₂ (s₁ * star s₁)).re ∧
      (ψ₂ (s₁ * star s₁)).re < (ψ₁ (s₁ * star s₁)).re ∧
      (ψ₁ (s₁ * star s₁)).re < (ψ (s₁ * star s₁)).re ∧
      (ψ (s₁ * star s₁)).re < (ψ (s₂ * star s₂)).re ∧
      (ψ (s₂ * star s₂)).re < (ψ₁ (s₂ * star s₂)).re ∧
      (ψ₁ (s₂ * star s₂)).re < (ψ₂ (s₂ * star s₂)).re ∧
      (ψ₂ (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, _, ω, _, h1, h2, hsum, hgen, _, _, hω1, _, hw1_pos, hw1_lt_w2, hw2_lt1, hωfix, _⟩
  rcases B.cuntz_pair_orth h1 h2 hsum with ⟨h12, h21⟩
  rcases B.weighted_pair_kms h1 h2 hsum hωfix with ⟨hc11, hc22, _, _, _, _, _, _⟩
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  have hw2_pos : 0 < (ω P₂).re := lt_trans hw1_pos hw1_lt_w2
  have hnn_p : ∀ t : B.Alg, (0 : ℂ) ≤ ω (t * star t) := fun t ↦ by
    have h0 : (0 : B.Alg) ≤ star (star t) * (star t) := star_mul_self_nonneg (star t)
    rw [star_star] at h0
    have hle : ω 0 ≤ ω (t * star t) := ω.monotone h0
    rwa [map_zero] at hle
  let w₁ : ℝ := (ω P₁).re
  let w₂ : ℝ := (ω P₂).re
  have hw₁_eq : ω P₁ = (w₁ : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₁)).2.symm, w₁, P₁])
  have hw₂_eq : ω P₂ = (w₂ : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₂)).2.symm, w₂, P₂])
  have hw_sum : w₁ + w₂ = 1 := by
    have h : ω P₁ + ω P₂ = 1 := by rw [← map_add, hsum, hω1]
    have hre := congrArg Complex.re h
    simpa only [Complex.add_re, Complex.one_re] using hre
  let sgen : Bool → B.Alg := fun b ↦ if b then s₂ else s₁
  let wt1 : Bool → ℝ := fun b ↦ if b then w₂ else w₁
  let s3 : Bool × Bool × Bool → B.Alg := fun ⟨b₁, b₂, b₃⟩ ↦ sgen b₁ * sgen b₂ * sgen b₃
  let p3 : Bool × Bool × Bool → B.Alg := fun t ↦ s3 t * star (s3 t)
  let wt3 : Bool × Bool × Bool → ℝ := fun ⟨b₁, b₂, b₃⟩ ↦ wt1 b₁ * wt1 b₂ * wt1 b₃
  let z1 : Bool → ℝ := fun b ↦ if b then -w₁ else w₂
  let d0 : ℝ := (w₂ - w₁) / 2
  let c0 : ℝ := d0 / 2
  let c1 : ℝ := d0 / 4
  let c2 : ℝ := d0 / 8
  let coef : Bool × Bool × Bool → ℝ := fun ⟨b₁, b₂, b₃⟩ ↦
    1 + c0 * z1 b₁ + c1 * z1 b₂ + c2 * z1 b₃
  have hd0_pos : 0 < d0 := by dsimp only [d0]; linarith
  have hd0_lt : d0 < 1 / 2 := by dsimp only [d0]; linarith
  have hcoef_pos : ∀ t : Bool × Bool × Bool, 0 < coef t := fun ⟨b₁, b₂, b₃⟩ ↦ by
    have hz : ∀ b : Bool, -1 ≤ z1 b := fun b ↦ by
      cases b <;> dsimp only [z1] <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
    dsimp only [coef, c0, c1, c2]
    nlinarith [hz b₁, hz b₂, hz b₃]
  have hsgen_iso : ∀ b : Bool, star (sgen b) * sgen b = 1 := fun b ↦ by cases b <;> assumption
  have hsgen_orth : ∀ a b : Bool, a ≠ b → star (sgen a) * sgen b = 0 := fun a b hab ↦ by
    cases a <;> cases b <;> first | exact absurd rfl hab | assumption
  have hs3_iso : ∀ t : Bool × Bool × Bool, star (s3 t) * s3 t = 1 := fun ⟨b₁, b₂, b₃⟩ ↦ by
    dsimp only [s3]
    rw [star_mul, star_mul]
    calc star (sgen b₃) * (star (sgen b₂) * star (sgen b₁)) * (sgen b₁ * sgen b₂ * sgen b₃)
        = star (sgen b₃) * (star (sgen b₂) * (star (sgen b₁) * sgen b₁) * sgen b₂) * sgen b₃ := by
          simp only [mul_assoc]
      _ = 1 := by rw [hsgen_iso b₁, mul_one, hsgen_iso b₂, mul_one, hsgen_iso b₃]
  have hp3_sa : ∀ t : Bool × Bool × Bool, star (p3 t) = p3 t := fun t ↦ by
    dsimp only [p3]; rw [star_mul, star_star]
  have hω_sgen : ∀ (b : Bool) (x : B.Alg), ω (sgen b * x * star (sgen b)) = (wt1 b : ℂ) * ω x := by
    intro b x
    cases b
    · dsimp only [sgen, wt1]
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hc11, hw₁_eq]
    · dsimp only [sgen, wt1]; rw [ite_eq_left rfl, ite_eq_left rfl, hc22, hw₂_eq]
  have hω_s3 : ∀ (t : Bool × Bool × Bool) (x : B.Alg),
      ω (s3 t * x * star (s3 t)) = (wt3 t : ℂ) * ω x := fun ⟨b₁, b₂, b₃⟩ x ↦ by
    dsimp only [s3, wt3]
    rw [star_mul, star_mul]
    have hassoc : sgen b₁ * sgen b₂ * sgen b₃ * x *
          (star (sgen b₃) * (star (sgen b₂) * star (sgen b₁))) =
        sgen b₁ * (sgen b₂ * (sgen b₃ * x * star (sgen b₃)) * star (sgen b₂)) * star (sgen b₁) := by
      simp only [mul_assoc]
    rw [hassoc, hω_sgen b₁, hω_sgen b₂, hω_sgen b₃]
    push_cast; ring
  have hα3_p3 : ∀ (t : Bool × Bool × Bool) (x : B.Alg),
      p3 t *
        (s₁ * (s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₁ +
          s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₂) * star s₁ +
        s₂ * (s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₁ +
          s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₂) * star s₂) * p3 t =
      s3 t * x * star (s3 t) := by
    intro ⟨b₁, b₂, b₃⟩ x
    have hstep : ∀ (b : Bool) (u v : B.Alg),
        star (sgen b) * (s₁ * u * star s₁ + s₂ * v * star s₂) * sgen b = if b then v else u := by
      intro b u v
      cases b
      · dsimp only [sgen]
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, mul_add, add_mul]
        have ha : star s₁ * (s₁ * u * star s₁) * s₁ = u := by
          calc star s₁ * (s₁ * u * star s₁) * s₁ = (star s₁ * s₁) * u * (star s₁ * s₁) := by
                simp only [mul_assoc]
            _ = u := by rw [h1, one_mul, mul_one]
        have hb : star s₁ * (s₂ * v * star s₂) * s₁ = 0 := by
          calc star s₁ * (s₂ * v * star s₂) * s₁ = (star s₁ * s₂) * v * (star s₂ * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h12, zero_mul, zero_mul]
        rw [ha, hb, add_zero]
      · dsimp only [sgen]
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_add, add_mul]
        have ha : star s₂ * (s₁ * u * star s₁) * s₂ = 0 := by
          calc star s₂ * (s₁ * u * star s₁) * s₂ = (star s₂ * s₁) * u * (star s₁ * s₂) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul, zero_mul]
        have hb : star s₂ * (s₂ * v * star s₂) * s₂ = v := by
          calc star s₂ * (s₂ * v * star s₂) * s₂ = (star s₂ * s₂) * v * (star s₂ * s₂) := by
                simp only [mul_assoc]
            _ = v := by rw [h2, one_mul, mul_one]
        rw [ha, hb, zero_add]
    have hconj : ∀ (y : B.Alg), p3 (b₁, b₂, b₃) * y * p3 (b₁, b₂, b₃) =
        s3 (b₁, b₂, b₃) * (star (s3 (b₁, b₂, b₃)) * y * s3 (b₁, b₂, b₃)) *
          star (s3 (b₁, b₂, b₃)) := by
      intro y; dsimp only [p3]; simp only [mul_assoc]
    rw [hconj]
    have hmid : star (s3 (b₁, b₂, b₃)) *
        (s₁ * (s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₁ +
          s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₂) * star s₁ +
        s₂ * (s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₁ +
          s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₂) * star s₂) *
        s3 (b₁, b₂, b₃) = x := by
      dsimp only [s3]
      rw [star_mul, star_mul]
      have h1' : star (sgen b₃) * (star (sgen b₂) * star (sgen b₁)) *
          (s₁ * (s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₁ +
            s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₂) * star s₁ +
          s₂ * (s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₁ +
            s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₂) * star s₂) *
          (sgen b₁ * sgen b₂ * sgen b₃) =
        star (sgen b₃) * (star (sgen b₂) *
          (star (sgen b₁) *
            (s₁ * (s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₁ +
              s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₂) * star s₁ +
            s₂ * (s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₁ +
              s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₂) * star s₂) * sgen b₁) *
          sgen b₂) * sgen b₃ := by simp only [mul_assoc]
      rw [h1', hstep b₁, ite_self, hstep b₂, ite_self, hstep b₃, ite_self]
    rw [hmid]
  have hbit0 : ∀ (t : Bool × Bool × Bool),
      p3 t * P₁ * p3 t = if t.1 then 0 else p3 t := by
    intro ⟨b₁, b₂, b₃⟩
    have hconj : p3 (b₁, b₂, b₃) * P₁ * p3 (b₁, b₂, b₃) =
        s3 (b₁, b₂, b₃) * (star (s3 (b₁, b₂, b₃)) * P₁ * s3 (b₁, b₂, b₃)) *
          star (s3 (b₁, b₂, b₃)) := by dsimp only [p3]; simp only [mul_assoc]
    rw [hconj]
    have h1' : star (sgen b₁) * P₁ * sgen b₁ = if b₁ then 0 else 1 := by
      cases b₁
      · dsimp only [sgen, P₁]; rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = 1 := by rw [h1, mul_one]
      · dsimp only [sgen, P₁]; rw [ite_eq_left rfl, ite_eq_left rfl]
        calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul]
    have hmid : star (s3 (b₁, b₂, b₃)) * P₁ * s3 (b₁, b₂, b₃) = if b₁ then 0 else 1 := by
      dsimp only [s3]; rw [star_mul, star_mul]
      calc star (sgen b₃) * (star (sgen b₂) * star (sgen b₁)) * P₁ *
            (sgen b₁ * sgen b₂ * sgen b₃)
          = star (sgen b₃) * (star (sgen b₂) * (star (sgen b₁) * P₁ * sgen b₁) * sgen b₂) *
              sgen b₃ := by simp only [mul_assoc]
        _ = star (sgen b₃) * (star (sgen b₂) * (if b₁ then 0 else 1) * sgen b₂) * sgen b₃ := by
            rw [h1']
        _ = if b₁ then 0 else 1 := by
            cases b₁ <;> simp [hsgen_iso]
    rw [hmid]
    cases b₁ <;> simp [p3]
  have hbit1 : ∀ (t : Bool × Bool × Bool),
      p3 t * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * p3 t = if t.2.1 then 0 else p3 t := by
    intro ⟨b₁, b₂, b₃⟩
    have hconj : p3 (b₁, b₂, b₃) * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * p3 (b₁, b₂, b₃) =
        s3 (b₁, b₂, b₃) *
          (star (s3 (b₁, b₂, b₃)) * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * s3 (b₁, b₂, b₃)) *
          star (s3 (b₁, b₂, b₃)) := by dsimp only [p3]; simp only [mul_assoc]
    rw [hconj]
    have hstep1 : star (sgen b₁) * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * sgen b₁ = P₁ := by
      cases b₁
      · dsimp only [sgen]; rw [ite_eq_right Bool.false_ne_true, mul_add, add_mul]
        have ha : star s₁ * (s₁ * P₁ * star s₁) * s₁ = P₁ := by
          calc star s₁ * (s₁ * P₁ * star s₁) * s₁ = (star s₁ * s₁) * P₁ * (star s₁ * s₁) := by
                simp only [mul_assoc]
            _ = P₁ := by rw [h1, one_mul, mul_one]
        have hb : star s₁ * (s₂ * P₁ * star s₂) * s₁ = 0 := by
          calc star s₁ * (s₂ * P₁ * star s₂) * s₁ = (star s₁ * s₂) * P₁ * (star s₂ * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h12, zero_mul, zero_mul]
        rw [ha, hb, add_zero]
      · dsimp only [sgen]; rw [ite_eq_left rfl, mul_add, add_mul]
        have ha : star s₂ * (s₁ * P₁ * star s₁) * s₂ = 0 := by
          calc star s₂ * (s₁ * P₁ * star s₁) * s₂ = (star s₂ * s₁) * P₁ * (star s₁ * s₂) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul, zero_mul]
        have hb : star s₂ * (s₂ * P₁ * star s₂) * s₂ = P₁ := by
          calc star s₂ * (s₂ * P₁ * star s₂) * s₂ = (star s₂ * s₂) * P₁ * (star s₂ * s₂) := by
                simp only [mul_assoc]
            _ = P₁ := by rw [h2, one_mul, mul_one]
        rw [ha, hb, zero_add]
    have hstep2 : star (sgen b₂) * P₁ * sgen b₂ = if b₂ then 0 else 1 := by
      cases b₂
      · dsimp only [sgen, P₁]; rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = 1 := by rw [h1, mul_one]
      · dsimp only [sgen, P₁]; rw [ite_eq_left rfl, ite_eq_left rfl]
        calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul]
    have hmid : star (s3 (b₁, b₂, b₃)) * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) *
        s3 (b₁, b₂, b₃) = if b₂ then 0 else 1 := by
      dsimp only [s3]; rw [star_mul, star_mul]
      calc star (sgen b₃) * (star (sgen b₂) * star (sgen b₁)) *
            (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * (sgen b₁ * sgen b₂ * sgen b₃)
          = star (sgen b₃) * (star (sgen b₂) *
              (star (sgen b₁) * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * sgen b₁) *
              sgen b₂) * sgen b₃ := by simp only [mul_assoc]
        _ = star (sgen b₃) * (star (sgen b₂) * P₁ * sgen b₂) * sgen b₃ := by rw [hstep1]
        _ = star (sgen b₃) * (if b₂ then 0 else 1) * sgen b₃ := by rw [hstep2]
        _ = if b₂ then 0 else 1 := by cases b₂ <;> simp [hsgen_iso]
    rw [hmid]
    cases b₂ <;> simp [p3]
  have hbit2 : ∀ (t : Bool × Bool × Bool),
      p3 t *
        (s₁ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₁ +
          s₂ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₂) * p3 t =
      if t.2.2 then 0 else p3 t := by
    intro ⟨b₁, b₂, b₃⟩
    have hconj : p3 (b₁, b₂, b₃) *
          (s₁ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₁ +
            s₂ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₂) * p3 (b₁, b₂, b₃) =
        s3 (b₁, b₂, b₃) *
          (star (s3 (b₁, b₂, b₃)) *
            (s₁ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₁ +
              s₂ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₂) * s3 (b₁, b₂, b₃)) *
          star (s3 (b₁, b₂, b₃)) := by dsimp only [p3]; simp only [mul_assoc]
    rw [hconj]
    have hstep : ∀ (b : Bool) (u : B.Alg),
        star (sgen b) * (s₁ * u * star s₁ + s₂ * u * star s₂) * sgen b = u := by
      intro b u
      cases b
      · dsimp only [sgen]; rw [ite_eq_right Bool.false_ne_true, mul_add, add_mul]
        have ha : star s₁ * (s₁ * u * star s₁) * s₁ = u := by
          calc star s₁ * (s₁ * u * star s₁) * s₁ = (star s₁ * s₁) * u * (star s₁ * s₁) := by
                simp only [mul_assoc]
            _ = u := by rw [h1, one_mul, mul_one]
        have hb : star s₁ * (s₂ * u * star s₂) * s₁ = 0 := by
          calc star s₁ * (s₂ * u * star s₂) * s₁ = (star s₁ * s₂) * u * (star s₂ * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h12, zero_mul, zero_mul]
        rw [ha, hb, add_zero]
      · dsimp only [sgen]; rw [ite_eq_left rfl, mul_add, add_mul]
        have ha : star s₂ * (s₁ * u * star s₁) * s₂ = 0 := by
          calc star s₂ * (s₁ * u * star s₁) * s₂ = (star s₂ * s₁) * u * (star s₁ * s₂) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul, zero_mul]
        have hb : star s₂ * (s₂ * u * star s₂) * s₂ = u := by
          calc star s₂ * (s₂ * u * star s₂) * s₂ = (star s₂ * s₂) * u * (star s₂ * s₂) := by
                simp only [mul_assoc]
            _ = u := by rw [h2, one_mul, mul_one]
        rw [ha, hb, zero_add]
    have hstep3 : star (sgen b₃) * P₁ * sgen b₃ = if b₃ then 0 else 1 := by
      cases b₃
      · dsimp only [sgen, P₁]; rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = 1 := by rw [h1, mul_one]
      · dsimp only [sgen, P₁]; rw [ite_eq_left rfl, ite_eq_left rfl]
        calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul]
    have hmid : star (s3 (b₁, b₂, b₃)) *
          (s₁ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₁ +
            s₂ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₂) * s3 (b₁, b₂, b₃) =
        if b₃ then 0 else 1 := by
      dsimp only [s3]; rw [star_mul, star_mul]
      calc star (sgen b₃) * (star (sgen b₂) * star (sgen b₁)) *
            (s₁ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₁ +
              s₂ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₂) *
            (sgen b₁ * sgen b₂ * sgen b₃)
          = star (sgen b₃) * (star (sgen b₂) *
              (star (sgen b₁) *
                (s₁ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₁ +
                  s₂ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₂) * sgen b₁) *
              sgen b₂) * sgen b₃ := by simp only [mul_assoc]
        _ = star (sgen b₃) *
              (star (sgen b₂) * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * sgen b₂) * sgen b₃ := by
            rw [hstep b₁]
        _ = star (sgen b₃) * P₁ * sgen b₃ := by rw [hstep b₂]
        _ = if b₃ then 0 else 1 := hstep3
    rw [hmid]
    cases b₃ <;> simp [p3]
  let ψ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ ∑ t : Bool × Bool × Bool, ((coef t : ℝ) : ℂ) * ω (p3 t * x * p3 t)
          map_add' := fun x y ↦ by
            simp only [mul_add, add_mul, map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun k x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by ring }
      monotone' := by
        intro x y hxy
        rw [StarOrderedRing.le_iff] at hxy
        rcases hxy with ⟨q, hq, rfl⟩
        change ∑ t : Bool × Bool × Bool, ((coef t : ℝ) : ℂ) * ω (p3 t * x * p3 t) ≤
          ∑ t : Bool × Bool × Bool, ((coef t : ℝ) : ℂ) * ω (p3 t * (x + q) * p3 t)
        simp only [mul_add, add_mul, map_add, mul_add, Finset.sum_add_distrib]
        refine le_add_of_nonneg_right (Finset.sum_nonneg fun t _ ↦ ?_)
        have hqp : (0 : B.Alg) ≤ p3 t * q * p3 t := by
          induction hq using AddSubmonoid.closure_induction with
          | mem _ ha =>
            rcases ha with ⟨a, rfl⟩
            have heq : p3 t * (star a * a) * p3 t = star (a * p3 t) * (a * p3 t) := by
              rw [star_mul, hp3_sa t]; simp only [mul_assoc]
            rw [heq]; exact star_mul_self_nonneg _
          | zero => simp
          | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_nonneg ha hb
        have hz : (0 : ℂ) ≤ ω (p3 t * q * p3 t) := posMap_nonneg ω hqp
        rw [Complex.le_def] at hz ⊢
        refine ⟨?_, ?_⟩
        · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_nonneg (hcoef_pos t).le hz.1
        · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hz.2,
            Complex.zero_im, mul_zero] }
  have hw2_sub : w₂ = 1 - w₁ := by linarith
  have hsum_norm : ∑ t : Bool × Bool × Bool, coef t * wt3 t = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, coef, wt3, wt1, z1, ↓reduceIte,
      Bool.false_eq_true]
    rw [hw2_sub]; ring
  have hsum_b0 : ∑ t : Bool × Bool × Bool, (if t.1 then 0 else coef t * wt3 t) =
      w₁ + c0 * w₁ * w₂ := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, coef, wt3, wt1, z1, ↓reduceIte,
      Bool.false_eq_true]
    rw [hw2_sub]; ring
  have hsum_b1 : ∑ t : Bool × Bool × Bool, (if t.2.1 then 0 else coef t * wt3 t) =
      w₁ + c1 * w₁ * w₂ := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, coef, wt3, wt1, z1, ↓reduceIte,
      Bool.false_eq_true]
    rw [hw2_sub]; ring
  have hsum_b2 : ∑ t : Bool × Bool × Bool, (if t.2.2 then 0 else coef t * wt3 t) =
      w₁ + c2 * w₁ * w₂ := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, coef, wt3, wt1, z1, ↓reduceIte,
      Bool.false_eq_true]
    rw [hw2_sub]; ring
  have hω_p3 : ∀ t : Bool × Bool × Bool, ω (p3 t) = (wt3 t : ℂ) := fun t ↦ by
    have h : p3 t = s3 t * 1 * star (s3 t) := by dsimp only [p3]; rw [mul_one]
    rw [h, hω_s3 t 1, hω1, mul_one]
  have hψ1 : ψ 1 = 1 := by
    change ∑ t : Bool × Bool × Bool, ((coef t : ℝ) : ℂ) * ω (p3 t * 1 * p3 t) = 1
    have hp3_sq : ∀ t, p3 t * 1 * p3 t = p3 t := fun t ↦ by
      dsimp only [p3]; rw [mul_one]
      calc s3 t * star (s3 t) * (s3 t * star (s3 t))
          = s3 t * (star (s3 t) * s3 t) * star (s3 t) := by simp only [mul_assoc]
        _ = s3 t * star (s3 t) := by rw [hs3_iso t, mul_one]
    simp_rw [hp3_sq, hω_p3, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hsum_norm,
      Complex.ofReal_one]
  let ψ₁ := B.scaleShiftPullback s₁ s₂ ψ
  let ψ₂ := B.scaleShiftPullback s₁ s₂ ψ₁
  let ψ₃ := B.scaleShiftPullback s₁ s₂ ψ₂
  have hψ₃_eq : ψ₃ = ω := by
    ext x
    change ∑ t : Bool × Bool × Bool,
      ((coef t : ℝ) : ℂ) *
        ω (p3 t *
          (s₁ * (s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₁ +
            s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₂) * star s₁ +
          s₂ * (s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₁ +
            s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * star s₂) * star s₂) * p3 t) = ω x
    simp_rw [hα3_p3, hω_s3, ← mul_assoc, ← Finset.sum_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, hsum_norm, Complex.ofReal_one, one_mul]
  have hψP₁ : (ψ P₁).re = w₁ + c0 * w₁ * w₂ := by
    have h : ψ P₁ = ((w₁ + c0 * w₁ * w₂ : ℝ) : ℂ) := by
      change ∑ t : Bool × Bool × Bool, ((coef t : ℝ) : ℂ) * ω (p3 t * P₁ * p3 t) = _
      simp_rw [hbit0]
      have hterm : ∀ t : Bool × Bool × Bool,
          ((coef t : ℝ) : ℂ) * ω (if t.1 then 0 else p3 t) =
            ((if t.1 then 0 else coef t * wt3 t : ℝ) : ℂ) := fun t ↦ by
        cases t.1 <;> simp [hω_p3]
      simp_rw [hterm, ← Complex.ofReal_sum, hsum_b0]
    rw [h, Complex.ofReal_re]
  have hψ₁P₁ : (ψ₁ P₁).re = w₁ + c1 * w₁ * w₂ := by
    have h : ψ₁ P₁ = ((w₁ + c1 * w₁ * w₂ : ℝ) : ℂ) := by
      change ∑ t : Bool × Bool × Bool,
        ((coef t : ℝ) : ℂ) * ω (p3 t * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * p3 t) = _
      simp_rw [hbit1]
      have hterm : ∀ t : Bool × Bool × Bool,
          ((coef t : ℝ) : ℂ) * ω (if t.2.1 then 0 else p3 t) =
            ((if t.2.1 then 0 else coef t * wt3 t : ℝ) : ℂ) := fun t ↦ by
        cases t.2.1 <;> simp [hω_p3]
      simp_rw [hterm, ← Complex.ofReal_sum, hsum_b1]
    rw [h, Complex.ofReal_re]
  have hψ₂P₁ : (ψ₂ P₁).re = w₁ + c2 * w₁ * w₂ := by
    have h : ψ₂ P₁ = ((w₁ + c2 * w₁ * w₂ : ℝ) : ℂ) := by
      change ∑ t : Bool × Bool × Bool,
        ((coef t : ℝ) : ℂ) *
          ω (p3 t *
            (s₁ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₁ +
              s₂ * (s₁ * P₁ * star s₁ + s₂ * P₁ * star s₂) * star s₂) * p3 t) = _
      simp_rw [hbit2]
      have hterm : ∀ t : Bool × Bool × Bool,
          ((coef t : ℝ) : ℂ) * ω (if t.2.2 then 0 else p3 t) =
            ((if t.2.2 then 0 else coef t * wt3 t : ℝ) : ℂ) := fun t ↦ by
        cases t.2.2 <;> simp [hω_p3]
      simp_rw [hterm, ← Complex.ofReal_sum, hsum_b2]
    rw [h, Complex.ofReal_re]
  have hP₂_re : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), φ 1 = 1 → (φ P₂).re = 1 - (φ P₁).re := fun φ hφ1 ↦ by
    have h : φ P₁ + φ P₂ = 1 := by rw [← map_add, hsum, hφ1]
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith
  have hψ₁1 : ψ₁ 1 = 1 := B.scaleShiftPullback_one hsum hψ1
  have hψ₂1 : ψ₂ 1 = 1 := B.scaleShiftPullback_one hsum hψ₁1
  have hψP₂ : (ψ P₂).re = w₂ - c0 * w₁ * w₂ := by rw [hP₂_re ψ hψ1, hψP₁]; linarith
  have hψ₁P₂ : (ψ₁ P₂).re = w₂ - c1 * w₁ * w₂ := by rw [hP₂_re ψ₁ hψ₁1, hψ₁P₁]; linarith
  have hψ₂P₂ : (ψ₂ P₂).re = w₂ - c2 * w₁ * w₂ := by rw [hP₂_re ψ₂ hψ₂1, hψ₂P₁]; linarith
  have hprod_pos : 0 < w₁ * w₂ := mul_pos hw1_pos hw2_pos
  have hc2_pos : 0 < c2 * w₁ * w₂ := by
    rw [mul_assoc]; exact mul_pos (by dsimp only [c2]; linarith) hprod_pos
  have hc21 : c2 * w₁ * w₂ < c1 * w₁ * w₂ := by
    rw [mul_assoc c2, mul_assoc c1]
    exact mul_lt_mul_of_pos_right (by dsimp only [c1, c2]; linarith) hprod_pos
  have hc10 : c1 * w₁ * w₂ < c0 * w₁ * w₂ := by
    rw [mul_assoc c1, mul_assoc c0]
    exact mul_lt_mul_of_pos_right (by dsimp only [c0, c1]; linarith) hprod_pos
  have hgap : 2 * (c0 * w₁ * w₂) < w₂ - w₁ := by
    have hw_prod_lt : w₁ * w₂ < 1 := by
      have h1' : w₁ < 1 := by linarith
      have h2' : w₂ < 1 := hw2_lt1
      have := mul_lt_mul_of_pos_right h1' hw2_pos
      linarith
    have hmul : 2 * c0 * (w₁ * w₂) < 2 * c0 * 1 :=
      mul_lt_mul_of_pos_left hw_prod_lt (by dsimp only [c0]; linarith)
    have hc0_eq : 2 * c0 = (w₂ - w₁) / 2 := by dsimp only [c0, d0]; ring
    linarith
  refine ⟨s₁, s₂, ω, ψ, h1, h2, hsum, hgen, hω1, hψ1, hωfix,
    B.scaleShiftPullback_fixed_of_rgFixed h1 h2 hsum hω1 hωfix,
    hψ₃_eq, hw1_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w₁ < (ψ₂ P₁).re; rw [hψ₂P₁]; linarith
  · change (ψ₂ P₁).re < (ψ₁ P₁).re; rw [hψ₂P₁, hψ₁P₁]; linarith
  · change (ψ₁ P₁).re < (ψ P₁).re; rw [hψ₁P₁, hψP₁]; linarith
  · change (ψ P₁).re < (ψ P₂).re; rw [hψP₁, hψP₂]; linarith
  · change (ψ P₂).re < (ψ₁ P₂).re; rw [hψP₂, hψ₁P₂]; linarith
  · change (ψ₁ P₂).re < (ψ₂ P₂).re; rw [hψ₁P₂, hψ₂P₂]; linarith
  · change (ψ₂ P₂).re < w₂; rw [hψ₂P₂]; linarith

end SelfConsistentAndScaleShiftRG

end BoundedSystem
