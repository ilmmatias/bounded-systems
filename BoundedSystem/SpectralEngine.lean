module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
This module proves general GNS, Hilbert-space, operator-algebraic, and binary word-filtration
theorems used to build spectral triples and Connes inner fluctuations on unital C⋆-algebras:

- Algebraic and operator-level resolvent fluctuation formulas, Neumann series inverses, unitary
  gauge covariance `R_{D + A^u} = U R_{D + A} U*` (`gnsStarAlgHom_fluctResolvent_gaugeTransform`),
  `2 × 2` projection-block Schur-complement inversion (`schur_block_inv`, `schur_matrix2_inv`,
  `schur_matrix2_nonneg`), and positive-invertibility C⋆-algebra bounds.
- Diagonal Haar-wavelet Christensen–Ivan spectral triple construction on the Cantor subspace
  (`exists_haar_spectral_triple`).
- Full-GNS `θ`-summable `(N, G)` filtration, injective non-surjective compact resolvent
  `R_D = (1 + N² + G²)^{-1/2}`, bounded directional commutators, and trace-class heat kernels
  (`exists_full_gns_theta_spectral_triple`).
- Depth-1 pure-gauge fluctuations, depth-2 curved non-Abelian Connes 1-forms, resolvent-dressed
  branch-weight shifts (`exists_full_gns_inner_fluctuation_perturbation`), `ℤ₂`-invariant Higgs
  spontaneous symmetry breaking, and direct trace-class bounds for fluctuated heat kernels
  (`exists_full_gns_higgs_and_heat_response`).
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open UniformSpace

section GeneralGNSAndOperators

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private noncomputable def cycVec (ω : A →ₚ[ℂ] ℂ) : ω.GNS :=
  (ω.toPreGNS (1 : A) : ω.GNS)

private theorem cycVec_expect (ω : A →ₚ[ℂ] ℂ) (a : A) :
    ⟪cycVec ω, ω.gnsStarAlgHom a (cycVec ω)⟫_ℂ = ω a := by
  unfold cycVec
  change ⟪(ω.toPreGNS 1 : ω.GNS), (ω.gnsNonUnitalStarAlgHom a) (ω.toPreGNS 1 : ω.GNS)⟫_ℂ = ω a
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, Completion.inner_coe,
    PositiveLinearMap.preGNS_inner_def]
  simp [PositiveLinearMap.leftMulMapPreGNS]

private theorem cycVec_norm_sq (ω : A →ₚ[ℂ] ℂ) :
    ‖cycVec ω‖ * ‖cycVec ω‖ = (ω 1).re := by
  have h := congrArg Complex.re (PositiveLinearMap.preGNS_norm_sq ω (ω.toPreGNS (1 : A)))
  unfold cycVec
  rw [Completion.norm_coe]
  rw [← Complex.ofReal_pow, Complex.ofReal_re, sq] at h
  simpa using h

private theorem cycVec_norm_one (ω : A →ₚ[ℂ] ℂ) (hω1 : ω 1 = 1) :
    ‖cycVec ω‖ = 1 := by
  have hsq : ‖cycVec ω‖ * ‖cycVec ω‖ = 1 := by
    rw [cycVec_norm_sq, hω1, Complex.one_re]
  nlinarith only [hsq, norm_nonneg (cycVec ω)]

private theorem cycVec_inner_self (ω : A →ₚ[ℂ] ℂ) (hω1 : ω 1 = 1) :
    ⟪cycVec ω, cycVec ω⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, cycVec_norm_one ω hω1]; simp

private theorem cycVec_denseRange (ω : A →ₚ[ℂ] ℂ) :
    DenseRange (fun a : A ↦ ω.gnsStarAlgHom a (cycVec ω)) := by
  have hfun : (fun a : A ↦ ω.gnsStarAlgHom a (cycVec ω)) =
      (fun a : A ↦ (ω.toPreGNS a : ω.GNS)) := by
    funext a
    unfold cycVec
    change (ω.gnsNonUnitalStarAlgHom a) (ω.toPreGNS 1 : ω.GNS) = (ω.toPreGNS a : ω.GNS)
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
    congr 1
    simp [PositiveLinearMap.leftMulMapPreGNS]
  rw [hfun]
  exact Completion.denseRange_coe.comp (ω.toPreGNS.surjective.denseRange)
    (Completion.continuous_coe _)

private theorem gns_mul_apply (ω : A →ₚ[ℂ] ℂ) (a b : A) (v : ω.GNS) :
    ω.gnsStarAlgHom a (ω.gnsStarAlgHom b v) = ω.gnsStarAlgHom (a * b) v := by
  rw [map_mul]; rfl

private theorem gns_inner_sa_eq (ω : A →ₚ[ℂ] ℂ) {a b : A} (ha : IsSelfAdjoint a) :
    ⟪ω.gnsStarAlgHom a (cycVec ω), ω.gnsStarAlgHom b (cycVec ω)⟫_ℂ = ω (a * b) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, ha.star_eq, gns_mul_apply]
  exact cycVec_expect ω (a * b)

private theorem posMap_nn {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ω : A →ₚ[ℂ] ℂ) {x : A} (hx : (0 : A) ≤ x) : (0 : ℂ) ≤ ω x := by
  simpa using ω.monotone' hx

private theorem posMap_star_eq (ω : A →ₚ[ℂ] ℂ) (x : A) : ω (star x) = star (ω x) := by
  have h1 := cycVec_expect ω (star x)
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, cycVec_expect] at h1
  exact h1.symm

private theorem posMap_norm_le (ω : A →ₚ[ℂ] ℂ) (x : A) : ‖ω x‖ ≤ (ω 1).re * ‖x‖ := by
  rw [← cycVec_expect ω x]
  calc
    ‖⟪cycVec ω, ω.gnsStarAlgHom x (cycVec ω)⟫_ℂ‖
      ≤ ‖cycVec ω‖ * ‖ω.gnsStarAlgHom x (cycVec ω)‖ := norm_inner_le_norm _ _
    _ ≤ ‖cycVec ω‖ * (‖ω.gnsStarAlgHom x‖ * ‖cycVec ω‖) :=
        mul_le_mul_of_nonneg_left ((ω.gnsStarAlgHom x).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖cycVec ω‖ * (‖x‖ * ‖cycVec ω‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom x)
            (norm_nonneg _))
          (norm_nonneg _)
    _ = (‖cycVec ω‖ * ‖cycVec ω‖) * ‖x‖ := by ring
    _ = (ω 1).re * ‖x‖ := by rw [cycVec_norm_sq]

private theorem gns_inner_nn (ω : A →ₚ[ℂ] ℂ) (v : ω.GNS) {p : A} (hp : (0 : A) ≤ p) :
    (0 : ℂ) ≤ ⟪v, ω.gnsStarAlgHom p v⟫_ℂ := by
  rw [StarOrderedRing.le_iff] at hp
  rcases hp with ⟨q, hq, hqp⟩
  rw [zero_add] at hqp
  subst hqp
  induction hq using AddSubmonoid.closure_induction with
  | mem _ ha =>
    rcases ha with ⟨a, rfl⟩
    rw [map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, Complex.le_def]
    exact ⟨by simpa [sq] using mul_nonneg (norm_nonneg _) (norm_nonneg _), by simp [sq]⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, add_apply, inner_add_right]
    exact add_nonneg ha hb

private theorem posMap_mul_star_self_real (ω : A →ₚ[ℂ] ℂ) (t : A) :
    ω (t * star t) = ((ω (t * star t)).re : ℂ) := by
  have h0 : (0 : A) ≤ star (star t) * star t := star_mul_self_nonneg (star t)
  rw [star_star] at h0
  exact Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nn ω h0)).2.symm])

private noncomputable def rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : H →L[ℂ] H :=
  (innerSL ℂ v).smulRight v

private theorem rankOneOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v ξ : H) : rankOneOp v ξ = ⟪v, ξ⟫_ℂ • v :=
  rfl

private theorem rankOneOp_sa {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : H) : IsSelfAdjoint (rankOneOp v) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext ξ
  refine ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, rankOneOp_apply, rankOneOp_apply,
    inner_smul_left, inner_smul_right, ← inner_conj_symm v η, mul_comm, Complex.conj_conj]

private theorem rankOneOp_idem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : H} (hv : ⟪v, v⟫_ℂ = 1) : (rankOneOp v).comp (rankOneOp v) = rankOneOp v := by
  ext ξ
  rw [ContinuousLinearMap.comp_apply, rankOneOp_apply, rankOneOp_apply, inner_smul_right, hv,
    mul_one]

private theorem sa_inner_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (u v : H) :
    ⟪u, T v⟫_ℂ = ⟪T u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]

private theorem proj_opNorm_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P : H →L[ℂ] H} (hPi : P.comp P = P) (hPs : IsSelfAdjoint P)
    (hPne : P ≠ 0) : ‖P‖ = 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    have h1' : star P * P = P := by rw [hPs.star_eq]; exact hPi
    rw [← CStarRing.norm_star_mul_self, h1']
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hPne
  nlinarith only [hsq, hpos]

private theorem not_surjective_of_approx_eig {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ (v : H) (c : ℝ),
      ‖v‖ = 1 ∧ 0 ≤ c ∧ c < δ ∧ T v = (c : ℂ) • v) :
    ¬ Function.Surjective T := by
  intro hsurj
  have hopen : IsOpen (T '' Metric.ball (0 : H) 1) := (T.isOpenMap hsurj) _ Metric.isOpen_ball
  have h0mem : (0 : H) ∈ T '' Metric.ball (0 : H) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, map_zero T⟩
  rcases Metric.isOpen_iff.mp hopen 0 h0mem with ⟨δ, hδ_pos, hball⟩
  rcases happrox (δ / 2) (by positivity) with ⟨v, c, hv_norm, hc_nn, hc_lt, hTv⟩
  have hv_ball : ((δ / 2 : ℝ) : ℂ) • v ∈ Metric.ball (0 : H) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
    linarith only [hδ_pos]
  rcases hball hv_ball with ⟨u, hu_ball, hu_eq⟩
  have hu_lt1 : ‖u‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hu_ball
  have hv_self : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; simp
  have hδ_le : δ / 2 ≤ c := by
    have h1' : δ / 2 = ‖⟪v, ((δ / 2 : ℝ) : ℂ) • v⟫_ℂ‖ := by
      rw [inner_smul_right, hv_self, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [h1', ← hu_eq, sa_inner_right hT, hTv, inner_smul_left]
    simp only [Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn]
    calc c * ‖⟪v, u⟫_ℂ‖
        ≤ c * (‖v‖ * ‖u‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm v u) hc_nn
      _ ≤ c * (1 * 1) := by
          rw [hv_norm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu_lt1.le zero_le_one) hc_nn
      _ = c := by ring
  linarith only [hc_lt, hδ_le]

private theorem comp_sum_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type} (s : Finset ι) (T : H →L[ℂ] H) (f : ι → H →L[ℂ] H) :
    T.comp (∑ i ∈ s, f i) = ∑ i ∈ s, T.comp (f i) := by
  ext ξ; simp [ContinuousLinearMap.comp_apply, map_sum]

private theorem sum_comp_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type} (s : Finset ι) (f : ι → H →L[ℂ] H) (T : H →L[ℂ] H) :
    (∑ i ∈ s, f i).comp T = ∑ i ∈ s, (f i).comp T := by
  ext ξ; simp [ContinuousLinearMap.comp_apply]

private theorem inner_add_real_l {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : ℝ) (u v z : H) :
    ⟪(a : ℂ) • u + (b : ℂ) • v, z⟫_ℂ = (a : ℂ) * ⟪u, z⟫_ℂ + (b : ℂ) * ⟪v, z⟫_ℂ := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]

private theorem inner_sub_real_l {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : ℝ) (u v z : H) :
    ⟪(a : ℂ) • u - (b : ℂ) • v, z⟫_ℂ = (a : ℂ) * ⟪u, z⟫_ℂ - (b : ℂ) * ⟪v, z⟫_ℂ := by
  rw [inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]

private theorem inner_sub_real_r {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : ℝ) (z u v : H) :
    ⟪z, (a : ℂ) • u - (b : ℂ) • v⟫_ℂ = (a : ℂ) * ⟪z, u⟫_ℂ - (b : ℂ) * ⟪z, v⟫_ℂ := by
  rw [inner_sub_right, inner_smul_right, inner_smul_right]

private theorem clm_unitary_iso {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : H →L[ℂ] H} (hU1 : (star U).comp U = 1) (v : H) :
    ‖U v‖ = ‖v‖ := by
  have hsq : ‖U v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h := congrArg Complex.re
      (show ⟪U v, U v⟫_ℂ = ⟪v, v⟫_ℂ by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
        have h1v := congrArg (fun T : H →L[ℂ] H ↦ T v) hU1
        simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
          congrArg (fun z ↦ ⟪v, z⟫_ℂ) h1v)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    simpa [sq] using h
  nlinarith only [hsq, norm_nonneg (U v), norm_nonneg v]

private theorem clm_unitary_conj_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : H →L[ℂ] H} (hU1 : (star U).comp U = 1) (hU2 : U.comp (star U) = 1)
    (T : H →L[ℂ] H) :
    ‖(U.comp T).comp (star U)‖ = ‖T‖ := by
  have hU_iso := clm_unitary_iso hU1
  have hUs_iso : ∀ v : H, ‖(star U) v‖ = ‖v‖ :=
    clm_unitary_iso (by change star (star U) * star U = 1; rw [star_star]; exact hU2)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hU_iso, ← hUs_iso v]
    exact T.le_opNorm ((star U) v)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hUv : (star U) (U v) = v := by
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        congrArg (fun S : H →L[ℂ] H ↦ S v) hU1
    calc ‖T v‖ = ‖U (T ((star U) (U v)))‖ := by rw [hUv, hU_iso]
      _ = ‖((U.comp T).comp (star U)) (U v)‖ := rfl
      _ ≤ ‖(U.comp T).comp (star U)‖ * ‖U v‖ := ((U.comp T).comp (star U)).le_opNorm (U v)
      _ = ‖(U.comp T).comp (star U)‖ * ‖v‖ := by rw [hU_iso]

private theorem clm_comp_proj_eq_smul_of_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (R Q : H →L[ℂ] H) (hQi : Q.comp Q = Q)
    (hquad : ∀ ξ : H, ⟪ξ, R (Q ξ)⟫_ℂ = ((‖R.comp Q‖ : ℝ) : ℂ) * ⟪ξ, Q ξ⟫_ℂ) :
    R.comp Q = ((‖R.comp Q‖ : ℝ) : ℂ) • Q := by
  ext ξ
  let v : H := Q ξ
  let μ : ℝ := ‖R.comp Q‖
  have hQv : Q v = v := by
    simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun T : H →L[ℂ] H ↦ T ξ) hQi
  have hnorm_le : ‖R v‖ ≤ μ * ‖v‖ := by
    calc ‖R v‖ = ‖(R.comp Q) v‖ := by rw [ContinuousLinearMap.comp_apply, hQv]
      _ ≤ μ * ‖v‖ := (R.comp Q).le_opNorm v
  have hvv : ⟪v, R v⟫_ℂ = ((μ : ℝ) : ℂ) * ⟪v, v⟫_ℂ := by simpa only [hQv] using hquad v
  have hdiff_sq : ‖R v - ((μ : ℝ) : ℂ) • v‖ ^ 2 ≤ 0 := by
    have hre : (⟪R v - ((μ : ℝ) : ℂ) • v, R v - ((μ : ℝ) : ℂ) • v⟫_ℂ).re =
        ‖R v‖ ^ 2 - 2 * μ * (⟪v, R v⟫_ℂ).re + μ ^ 2 * ‖v‖ ^ 2 := by
      have hsym : (⟪R v, v⟫_ℂ).re = (⟪v, R v⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      simp only [Complex.sub_re, Complex.mul_re, Complex.coe_algebraMap, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, sq, hsym]
      ring
    have hre_lhs : (⟪R v - ((μ : ℝ) : ℂ) • v, R v - ((μ : ℝ) : ℂ) • v⟫_ℂ).re =
        ‖R v - ((μ : ℝ) : ℂ) • v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    have hvr : (⟪v, R v⟫_ℂ).re = μ * ‖v‖ ^ 2 := by
      rw [hvv, inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; simp [sq]
    have hsq_le : ‖R v‖ ^ 2 ≤ (μ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [← hre_lhs, hre, hvr]
    have hmul : (μ * ‖v‖) ^ 2 = μ ^ 2 * ‖v‖ ^ 2 := by ring
    linarith only [hsq_le, hmul]
  have h0 : ‖R v - ((μ : ℝ) : ℂ) • v‖ = 0 := by
    nlinarith only [hdiff_sq, norm_nonneg (R v - ((μ : ℝ) : ℂ) • v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private theorem clm_rankOne_eq_of_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : H →L[ℂ] H} {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hspec : ∀ ξ : H, ⟪Ω, Q ξ⟫_ℂ = ⟪Ω, ξ⟫_ℂ ∧ ⟪Q ξ, Q ξ⟫_ℂ = star ⟪Ω, ξ⟫_ℂ * ⟪Ω, ξ⟫_ℂ)
    (ξ : H) : Q ξ = ⟪Ω, ξ⟫_ℂ • Ω := by
  rcases hspec ξ with ⟨h1', h2'⟩
  have hΩ1 : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hsym : ⟪Q ξ, Ω⟫_ℂ = star ⟪Ω, ξ⟫_ℂ := by rw [← inner_conj_symm, h1', Complex.star_def]
  have hdiff : ⟪Q ξ - ⟪Ω, ξ⟫_ℂ • Ω, Q ξ - ⟪Ω, ξ⟫_ℂ • Ω⟫_ℂ = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      h2', h1', hsym, hΩ1, mul_one, Complex.star_def]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

private theorem clm_cancel_sandwich {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR_sa : IsSelfAdjoint R) (hR_inj : Function.Injective R)
    {S T : H →L[ℂ] H} (h : (R.comp S).comp R = (R.comp T).comp R) : S = T := by
  have h0 : (R.comp (S - T)).comp R = 0 := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, h, sub_self]
  have h1' : (S - T).comp R = 0 := by
    ext ξ
    refine hR_inj ?_
    simpa only [ContinuousLinearMap.comp_apply, zero_apply, map_zero] using
      congrArg (fun K : H →L[ℂ] H ↦ K ξ) h0
  have h2' : R.comp (star (S - T)) = 0 := by
    have hs := congrArg star h1'
    change star ((S - T) * R) = star (0 : H →L[ℂ] H) at hs
    rwa [star_mul, star_zero, hR_sa.star_eq] at hs
  have h3' : star (S - T) = 0 := by
    ext ξ
    refine hR_inj ?_
    simpa only [ContinuousLinearMap.comp_apply, zero_apply, map_zero] using
      congrArg (fun K : H →L[ℂ] H ↦ K ξ) h2'
  have h4' : S - T = 0 := by
    have hs := congrArg star h3'; rwa [star_star, star_zero] at hs
  exact sub_eq_zero.mp h4'

private theorem clm_neumann_inv_of_norm_le_half {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : H →L[ℂ] H} (hX : ‖X‖ ≤ 1 / 2) :
    ∃ M : H →L[ℂ] H, ‖M‖ ≤ 2 ∧ M.comp (1 + X) = 1 ∧ (1 + X).comp M = 1 := by
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hpow : ∀ n : ℕ, ‖(-X) ^ n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc ‖(-X) ^ k * (-X)‖ ≤ ‖(-X) ^ k‖ * ‖-X‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖(-X) ^ k‖ * ‖X‖ := by rw [norm_neg]
        _ ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := mul_le_mul ih hX (norm_nonneg _) (by positivity)
  have hns : Summable (fun n : ℕ ↦ ‖(-X) ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow hgeom
  have hs : Summable (fun n : ℕ ↦ (-X) ^ n) := Summable.of_norm_bounded hgeom hpow
  let M : H →L[ℂ] H := ∑' n : ℕ, (-X) ^ n
  have hM_norm : ‖M‖ ≤ 2 := by
    calc ‖∑' n : ℕ, (-X) ^ n‖ ≤ ∑' n : ℕ, ‖(-X) ^ n‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n := hns.tsum_le_tsum hpow hgeom
      _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have hM_R : (1 + X).comp M = 1 := by
    have hs1 : HasSum (fun n : ℕ ↦ X * (-X) ^ n) (X * M) :=
      (ContinuousLinearMap.compL ℂ H H H X).hasSum hs.hasSum
    have hshift : ∀ n : ℕ, X * (-X) ^ n = -((-X) ^ (n + 1)) := fun n ↦ by
      rw [pow_succ']; noncomm_ring
    have hsplit : M = (-X) ^ 0 + ∑' n : ℕ, (-X) ^ (n + 1) := hs.tsum_eq_zero_add
    have hneg : ∑' n : ℕ, X * (-X) ^ n = -(∑' n : ℕ, (-X) ^ (n + 1)) := by
      simp_rw [hshift]; exact tsum_neg
    rw [hs1.tsum_eq] at hneg
    rw [pow_zero] at hsplit
    have hneg' : ∑' n : ℕ, (-X) ^ (n + 1) = -(X * M) := neg_eq_iff_eq_neg.mp hneg.symm
    rw [hneg', ← sub_eq_add_neg] at hsplit
    change (1 + X) * M = 1
    rw [add_mul, one_mul]
    calc M + X * M = (1 - X * M) + X * M := by rw [← hsplit]
      _ = 1 := sub_add_cancel _ _
  have hM_L : M.comp (1 + X) = 1 := by
    have hs1 : HasSum (fun n : ℕ ↦ (-X) ^ n * X) (M * X) :=
      ((ContinuousLinearMap.compL ℂ H H H).flip X).hasSum hs.hasSum
    have hshift : ∀ n : ℕ, (-X) ^ n * X = -((-X) ^ (n + 1)) := fun n ↦ by
      rw [pow_succ]; noncomm_ring
    have hsplit : M = (-X) ^ 0 + ∑' n : ℕ, (-X) ^ (n + 1) := hs.tsum_eq_zero_add
    have hneg : ∑' n : ℕ, (-X) ^ n * X = -(∑' n : ℕ, (-X) ^ (n + 1)) := by
      simp_rw [hshift]; exact tsum_neg
    rw [hs1.tsum_eq] at hneg
    rw [pow_zero] at hsplit
    have hneg' : ∑' n : ℕ, (-X) ^ (n + 1) = -(M * X) := neg_eq_iff_eq_neg.mp hneg.symm
    rw [hneg', ← sub_eq_add_neg] at hsplit
    change M * (1 + X) = 1
    rw [mul_add, mul_one]
    calc M + M * X = (1 - M * X) + M * X := by rw [← hsplit]
      _ = 1 := sub_add_cancel _ _
  exact ⟨M, hM_norm, hM_L, hM_R⟩

private theorem ring_gauge_ucuS_u {R : Type*} [Ring R] [StarRing R]
    {u c_u c_uStar : R} (hu1 : star u * u = 1) (hleib : c_u * star u + u * c_uStar = 0) :
    u * c_uStar * u = -c_u := by
  have hcu_eq : c_u * star u = -(u * c_uStar) := eq_neg_of_add_eq_zero_left hleib
  calc u * c_uStar * u = -(-(u * c_uStar)) * u := by noncomm_ring
    _ = -(c_u * star u) * u := by rw [← hcu_eq]
    _ = -(c_u * (star u * u)) := by noncomm_ring
    _ = -c_u := by rw [hu1, mul_one]

private theorem ring_gauge_rp {R : Type*} [Ring R] [StarRing R]
    {r u c_u : R} (hu2 : u * star u = 1) (hCu : r * c_u * r = u * r - r * u) :
    r * (1 + c_u * r * star u) = u * r * star u := by
  calc r * (1 + c_u * r * star u) = r + (r * c_u * r) * star u := by noncomm_ring
    _ = r + (u * r - r * u) * star u := by rw [hCu]
    _ = r + u * r * star u - r * (u * star u) := by noncomm_ring
    _ = u * r * star u := by rw [hu2, mul_one]; abel

private theorem ring_gauge_qp {R : Type*} [Ring R] [StarRing R]
    {r u c_u c_uStar : R} (hu1 : star u * u = 1) (hu2 : u * star u = 1)
    (hleib : c_u * star u + u * c_uStar = 0) (hCu : r * c_u * r = u * r - r * u) :
    (1 + u * c_uStar * r) * (1 + c_u * r * star u) = 1 := by
  have hucuS_u := ring_gauge_ucuS_u hu1 hleib
  calc (1 + u * c_uStar * r) * (1 + c_u * r * star u)
      = 1 + u * c_uStar * r + c_u * r * star u +
          u * c_uStar * (r * c_u * r) * star u := by noncomm_ring
    _ = 1 + u * c_uStar * r + c_u * r * star u +
          u * c_uStar * (u * r - r * u) * star u := by rw [hCu]
    _ = 1 + u * c_uStar * r + c_u * r * star u +
          (u * c_uStar * u) * r * star u - u * c_uStar * r * (u * star u) := by noncomm_ring
    _ = 1 + u * c_uStar * r + c_u * r * star u +
          (-c_u) * r * star u - u * c_uStar * r * 1 := by rw [hucuS_u, hu2]
    _ = 1 := by noncomm_ring

private theorem ring_gauge_pq {R : Type*} [Ring R] [StarRing R]
    {r u c_u c_uStar : R} (hu1 : star u * u = 1)
    (hleib : c_u * star u + u * c_uStar = 0)
    (hCuStar : r * c_uStar * r = star u * r - r * star u) :
    (1 + c_u * r * star u) * (1 + u * c_uStar * r) = 1 := by
  have hcu_eq : c_u * star u = -(u * c_uStar) := eq_neg_of_add_eq_zero_left hleib
  calc (1 + c_u * r * star u) * (1 + u * c_uStar * r)
      = 1 + c_u * r * star u + u * c_uStar * r +
          c_u * r * (star u * u) * c_uStar * r := by noncomm_ring
    _ = 1 + c_u * r * star u + u * c_uStar * r +
          c_u * (r * c_uStar * r) := by rw [hu1, mul_one]; simp only [mul_assoc]
    _ = 1 + c_u * r * star u + u * c_uStar * r +
          c_u * (star u * r - r * star u) := by rw [hCuStar]
    _ = 1 + u * c_uStar * r + (c_u * star u) * r := by noncomm_ring
    _ = 1 + u * c_uStar * r + (-(u * c_uStar)) * r := by rw [hcu_eq]
    _ = 1 := by noncomm_ring

private theorem ring_gauge_fac {R : Type*} [Ring R] [StarRing R]
    {r a u c_u c_uStar : R} (hu1 : star u * u = 1) (hu2 : u * star u = 1)
    (hleib : c_u * star u + u * c_uStar = 0) (hCu : r * c_u * r = u * r - r * u) :
    (1 + (u * a * star u + u * c_uStar) * r) * (1 + c_u * r * star u) =
      u * (1 + a * r) * star u := by
  have hqp := ring_gauge_qp hu1 hu2 hleib hCu
  have hrp := ring_gauge_rp hu2 hCu
  have hsplit : 1 + (u * a * star u + u * c_uStar) * r =
      (1 + u * c_uStar * r) + u * a * star u * r := by noncomm_ring
  calc (1 + (u * a * star u + u * c_uStar) * r) * (1 + c_u * r * star u)
      = (1 + u * c_uStar * r) * (1 + c_u * r * star u) +
          u * a * star u * (r * (1 + c_u * r * star u)) := by rw [hsplit]; noncomm_ring
    _ = 1 + u * a * (star u * u) * r * star u := by rw [hqp, hrp]; simp only [mul_assoc]
    _ = u * star u + u * a * r * star u := by rw [hu1, mul_one, hu2]
    _ = u * (1 + a * r) * star u := by noncomm_ring

private theorem ring_gauge_inv_and_conj {R : Type*} [Ring R] [StarRing R]
    {r a m u c_u c_uStar : R}
    (hL : m * (1 + a * r) = 1) (hR : (1 + a * r) * m = 1)
    (hu1 : star u * u = 1) (hu2 : u * star u = 1)
    (hleib : c_u * star u + u * c_uStar = 0)
    (hCu : r * c_u * r = u * r - r * u)
    (hCuStar : r * c_uStar * r = star u * r - r * star u) :
    let au := u * a * star u + u * c_uStar
    let m' := (1 + c_u * r * star u) * (u * m * star u)
    m' * (1 + au * r) = 1 ∧ (1 + au * r) * m' = 1 ∧ r * m' = u * (r * m) * star u := by
  let p : R := 1 + c_u * r * star u
  let q : R := 1 + u * c_uStar * r
  let au : R := u * a * star u + u * c_uStar
  let m' : R := p * (u * m * star u)
  have hrp : r * p = u * r * star u := ring_gauge_rp hu2 hCu
  have hpq : p * q = 1 := ring_gauge_pq hu1 hleib hCuStar
  have hfac : (1 + au * r) * p = u * (1 + a * r) * star u := ring_gauge_fac hu1 hu2 hleib hCu
  have hR' : (1 + au * r) * m' = 1 := by
    calc (1 + au * r) * (p * (u * m * star u))
        = ((1 + au * r) * p) * (u * m * star u) := by simp only [mul_assoc]
      _ = u * (1 + a * r) * (star u * u) * m * star u := by rw [hfac]; simp only [mul_assoc]
      _ = u * ((1 + a * r) * m) * star u := by rw [hu1, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hR, mul_one, hu2]
  have hL' : m' * (1 + au * r) = 1 := by
    have h1' : 1 + au * r = u * (1 + a * r) * star u * q := by
      calc 1 + au * r = (1 + au * r) * (p * q) := by rw [hpq, mul_one]
        _ = ((1 + au * r) * p) * q := by simp only [mul_assoc]
        _ = u * (1 + a * r) * star u * q := by rw [hfac]
    calc p * (u * m * star u) * (1 + au * r)
        = p * u * m * (star u * u) * (1 + a * r) * star u * q := by rw [h1']; simp only [mul_assoc]
      _ = p * u * (m * (1 + a * r)) * star u * q := by rw [hu1, mul_one]; simp only [mul_assoc]
      _ = p * (u * star u) * q := by rw [hL, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hu2, mul_one, hpq]
  have hrm : r * m' = u * (r * m) * star u := by
    calc r * (p * (u * m * star u)) = (r * p) * (u * m * star u) := by simp only [mul_assoc]
      _ = u * r * (star u * u) * m * star u := by rw [hrp]; simp only [mul_assoc]
      _ = u * (r * m) * star u := by rw [hu1, mul_one]; simp only [mul_assoc]
  exact ⟨hL', hR', hrm⟩

private theorem clm_fluct_eq_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R_D A' M' : H →L[ℂ] H}
    (hL : M'.comp (1 + A'.comp R_D) = 1) (hR : (1 + A'.comp R_D).comp M' = 1) :
    R_D.comp (Ring.inverse (1 + A'.comp R_D)) = R_D.comp M' := by
  have hu : Ring.inverse (1 + A'.comp R_D) = M' := by
    let ux : (H →L[ℂ] H)ˣ := ⟨1 + A'.comp R_D, M', hR, hL⟩
    change Ring.inverse (ux : H →L[ℂ] H) = (↑ux⁻¹ : H →L[ℂ] H)
    exact Ring.inverse_unit ux
  rw [hu]

private theorem clm_fluct_gauge_cov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R_D A' M' U' C_u' C_uS' : H →L[ℂ] H}
    (hL : M'.comp (1 + A'.comp R_D) = 1) (hR : (1 + A'.comp R_D).comp M' = 1)
    (hU1 : (star U').comp U' = 1) (hU2 : U'.comp (star U') = 1)
    (hleib : C_u'.comp (star U') + U'.comp C_uS' = 0)
    (hCu : (R_D.comp C_u').comp R_D = U'.comp R_D - R_D.comp U')
    (hCuS : (R_D.comp C_uS').comp R_D = (star U').comp R_D - R_D.comp (star U')) :
    let Au := (U'.comp A').comp (star U') + U'.comp C_uS'
    R_D.comp (Ring.inverse (1 + Au.comp R_D)) =
      (U'.comp (R_D.comp (Ring.inverse (1 + A'.comp R_D)))).comp (star U') ∧
    ‖R_D.comp (Ring.inverse (1 + Au.comp R_D))‖ =
      ‖R_D.comp (Ring.inverse (1 + A'.comp R_D))‖ := by
  rcases ring_gauge_inv_and_conj (R := H →L[ℂ] H) hL hR hU1 hU2 hleib hCu hCuS with
    ⟨hL', hR', hrm⟩
  have hL'' :
      ((1 + (C_u'.comp R_D).comp (star U')).comp ((U'.comp M').comp (star U'))).comp
        (1 + ((U'.comp A').comp (star U') + U'.comp C_uS').comp R_D) = 1 := hL'
  have hR'' :
      (1 + ((U'.comp A').comp (star U') + U'.comp C_uS').comp R_D).comp
        ((1 + (C_u'.comp R_D).comp (star U')).comp ((U'.comp M').comp (star U'))) = 1 := hR'
  have hconj :
      R_D.comp (Ring.inverse (1 + ((U'.comp A').comp (star U') + U'.comp C_uS').comp R_D)) =
        (U'.comp (R_D.comp (Ring.inverse (1 + A'.comp R_D)))).comp (star U') := by
    rw [clm_fluct_eq_comp hL'' hR'', clm_fluct_eq_comp hL hR]
    exact hrm
  exact ⟨hconj, (congrArg norm hconj).trans (clm_unitary_conj_norm hU1 hU2 _)⟩

private theorem clm_fluct_sa {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R_D A' M' : H →L[ℂ] H}
    (hRD_sa : IsSelfAdjoint R_D) (hA_sa : IsSelfAdjoint A')
    (hL : M'.comp (1 + A'.comp R_D) = 1) (hR : (1 + A'.comp R_D).comp M' = 1) :
    IsSelfAdjoint (R_D.comp (Ring.inverse (1 + A'.comp R_D))) := by
  rw [clm_fluct_eq_comp hL hR]
  have hR' : (1 + A' * R_D) * M' = 1 := hR
  have hMstar : star M' * (1 + R_D * A') = 1 := by
    have h := congrArg star hR'
    rwa [star_mul, star_add, star_one, star_mul, hRD_sa.star_eq, hA_sa.star_eq] at h
  have hsym : (1 + R_D * A') * (R_D * M') = R_D := by
    calc (1 + R_D * A') * (R_D * M') = R_D * ((1 + A' * R_D) * M') := by noncomm_ring
      _ = R_D := by rw [hR', mul_one]
  have heq : star M' * R_D = R_D * M' := by
    calc star M' * R_D = star M' * ((1 + R_D * A') * (R_D * M')) := by rw [hsym]
      _ = (star M' * (1 + R_D * A')) * (R_D * M') := by simp only [mul_assoc]
      _ = R_D * M' := by rw [hMstar, one_mul]
  change star (R_D * M') = R_D * M'
  rw [star_mul, hRD_sa.star_eq]
  exact heq

private theorem clm_fluct_inj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R_D A' M' : H →L[ℂ] H} (hRD_inj : Function.Injective R_D)
    (hL : M'.comp (1 + A'.comp R_D) = 1) (hR : (1 + A'.comp R_D).comp M' = 1) :
    Function.Injective (R_D.comp (Ring.inverse (1 + A'.comp R_D))) := by
  rw [clm_fluct_eq_comp hL hR]
  refine hRD_inj.comp fun x y hxy ↦ ?_
  have h1' : ∀ z : H, (1 + A'.comp R_D) (M' z) = z := fun z ↦ by
    have hz := congrArg (fun T : H →L[ℂ] H ↦ T z) hR
    simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using hz
  calc x = (1 + A'.comp R_D) (M' x) := (h1' x).symm
    _ = (1 + A'.comp R_D) (M' y) := congrArg (fun z : H ↦ (1 + A'.comp R_D) z) hxy
    _ = y := h1' y

private theorem clm_fluct_second_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R_D A' M' : H →L[ℂ] H}
    (hRD_sa : IsSelfAdjoint R_D) (hA_sa : IsSelfAdjoint A')
    (hL : M'.comp (1 + A'.comp R_D) = 1) (hR : (1 + A'.comp R_D).comp M' = 1) :
    let R_A := R_D.comp (Ring.inverse (1 + A'.comp R_D))
    R_A - R_D = -((R_D.comp A').comp R_A) ∧ R_A - R_D = -((R_A.comp A').comp R_D) := by
  let R_A := R_D.comp (Ring.inverse (1 + A'.comp R_D))
  have hRA_sa : IsSelfAdjoint R_A := clm_fluct_sa hRD_sa hA_sa hL hR
  have hres_r : R_A - R_D = -((R_D.comp A').comp R_A) := by
    dsimp only [R_A]
    rw [clm_fluct_eq_comp hL hR]
    have hR' : (1 + A' * R_D) * M' = 1 := hR
    change R_D * M' - R_D = -(R_D * A' * (R_D * M'))
    calc R_D * M' - R_D = R_D * M' - R_D * ((1 + A' * R_D) * M') := by rw [hR', mul_one]
      _ = -(R_D * A' * (R_D * M')) := by noncomm_ring
  have hres_l : R_A - R_D = -((R_A.comp A').comp R_D) := by
    have h := congrArg star hres_r
    change star (R_A - R_D) = star (-(R_D * A' * R_A)) at h
    rwa [star_sub, star_neg, star_mul, star_mul, hRA_sa.star_eq, hRD_sa.star_eq, hA_sa.star_eq] at h
  exact ⟨hres_r, hres_l⟩

private theorem clm_fluct_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R_D A' R_A : H →L[ℂ] H}
    (hres_r : R_A - R_D = -((R_D.comp A').comp R_A))
    (hres_l : R_A - R_D = -((R_A.comp A').comp R_D)) :
    R_A = R_D - (R_D.comp A').comp R_D + ((R_D.comp A').comp R_A).comp (A'.comp R_D) := by
  have hr : R_A = R_D - (R_D.comp A').comp R_A := by
    calc R_A = (R_A - R_D) + R_D := (sub_add_cancel R_A R_D).symm
      _ = -((R_D.comp A').comp R_A) + R_D := by rw [hres_r]
      _ = R_D - (R_D.comp A').comp R_A := by abel
  have hl : R_A = R_D - (R_A.comp A').comp R_D := by
    calc R_A = (R_A - R_D) + R_D := (sub_add_cancel R_A R_D).symm
      _ = -((R_A.comp A').comp R_D) + R_D := by rw [hres_l]
      _ = R_D - (R_A.comp A').comp R_D := by abel
  change R_A = R_D - R_D * A' * R_D + R_D * A' * R_A * (A' * R_D)
  have hr' : R_A = R_D - R_D * A' * R_A := hr
  have hl' : R_A = R_D - R_A * A' * R_D := hl
  calc R_A = R_D - R_D * A' * R_A := hr'
    _ = R_D - R_D * A' * (R_D - R_A * A' * R_D) := by conv_lhs => rw [hl']
    _ = R_D - R_D * A' * R_D + R_D * A' * R_A * (A' * R_D) := by noncomm_ring

private theorem gns_rcomm_add (ω : A →ₚ[ℂ] ℂ) {R_D C_a C_b : ω.GNS →L[ℂ] ω.GNS} {a b : A}
    (ha : (R_D.comp C_a).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp R_D))
    (hb : (R_D.comp C_b).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom b) - (ω.gnsStarAlgHom b).comp R_D)) :
    (R_D.comp (C_a + C_b)).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (a + b)) - (ω.gnsStarAlgHom (a + b)).comp R_D) := by
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ha, hb]
  simp only [map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  abel

private theorem gns_rcomm_sub (ω : A →ₚ[ℂ] ℂ) {R_D C_a C_b : ω.GNS →L[ℂ] ω.GNS} {a b : A}
    (ha : (R_D.comp C_a).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp R_D))
    (hb : (R_D.comp C_b).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom b) - (ω.gnsStarAlgHom b).comp R_D)) :
    (R_D.comp (C_a - C_b)).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (a - b)) - (ω.gnsStarAlgHom (a - b)).comp R_D) := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ha, hb]
  simp only [map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  abel

private theorem gns_rcomm_smul (ω : A →ₚ[ℂ] ℂ) {R_D C_a : ω.GNS →L[ℂ] ω.GNS} (c : ℂ) {a : A}
    (ha : (R_D.comp C_a).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp R_D)) :
    (R_D.comp (c • C_a)).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (c • a)) - (ω.gnsStarAlgHom (c • a)).comp R_D) := by
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ha, map_smul,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ← smul_sub, smul_neg]

private theorem gns_rcomm_mul (ω : A →ₚ[ℂ] ℂ) {R_D C_a C_b : ω.GNS →L[ℂ] ω.GNS} {a b : A}
    (ha : (R_D.comp C_a).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp R_D))
    (hb : (R_D.comp C_b).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom b) - (ω.gnsStarAlgHom b).comp R_D)) :
    (R_D.comp (C_a.comp (ω.gnsStarAlgHom b) + (ω.gnsStarAlgHom a).comp C_b)).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (a * b)) - (ω.gnsStarAlgHom (a * b)).comp R_D) := by
  have ha' : R_D * C_a * R_D = ω.gnsStarAlgHom a * R_D - R_D * ω.gnsStarAlgHom a := by
    change (R_D.comp C_a).comp R_D = _; rw [ha]
    change -(R_D * ω.gnsStarAlgHom a - ω.gnsStarAlgHom a * R_D) = _; abel
  have hb' : R_D * C_b * R_D = ω.gnsStarAlgHom b * R_D - R_D * ω.gnsStarAlgHom b := by
    change (R_D.comp C_b).comp R_D = _; rw [hb]
    change -(R_D * ω.gnsStarAlgHom b - ω.gnsStarAlgHom b * R_D) = _; abel
  have hbR : ω.gnsStarAlgHom b * R_D = R_D * ω.gnsStarAlgHom b + R_D * C_b * R_D := by
    rw [hb']; abel
  change R_D * (C_a * ω.gnsStarAlgHom b + ω.gnsStarAlgHom a * C_b) * R_D =
    -(R_D * ω.gnsStarAlgHom (a * b) - ω.gnsStarAlgHom (a * b) * R_D)
  rw [map_mul]
  calc R_D * (C_a * ω.gnsStarAlgHom b + ω.gnsStarAlgHom a * C_b) * R_D
      = R_D * C_a * (ω.gnsStarAlgHom b * R_D) + R_D * ω.gnsStarAlgHom a * C_b * R_D := by
          noncomm_ring
    _ = R_D * C_a * (R_D * ω.gnsStarAlgHom b + R_D * C_b * R_D) +
          R_D * ω.gnsStarAlgHom a * C_b * R_D := by rw [hbR]
    _ = (R_D * C_a * R_D) * ω.gnsStarAlgHom b + (R_D * C_a * R_D) * C_b * R_D +
          R_D * ω.gnsStarAlgHom a * C_b * R_D := by noncomm_ring
    _ = (ω.gnsStarAlgHom a * R_D - R_D * ω.gnsStarAlgHom a) * ω.gnsStarAlgHom b +
          (ω.gnsStarAlgHom a * R_D - R_D * ω.gnsStarAlgHom a) * C_b * R_D +
          R_D * ω.gnsStarAlgHom a * C_b * R_D := by rw [ha']
    _ = ω.gnsStarAlgHom a * R_D * ω.gnsStarAlgHom b -
          R_D * ω.gnsStarAlgHom a * ω.gnsStarAlgHom b +
          ω.gnsStarAlgHom a * (R_D * C_b * R_D) := by noncomm_ring
    _ = ω.gnsStarAlgHom a * R_D * ω.gnsStarAlgHom b -
          R_D * ω.gnsStarAlgHom a * ω.gnsStarAlgHom b +
          ω.gnsStarAlgHom a * (ω.gnsStarAlgHom b * R_D - R_D * ω.gnsStarAlgHom b) := by rw [hb']
    _ = -(R_D * (ω.gnsStarAlgHom a * ω.gnsStarAlgHom b) -
          (ω.gnsStarAlgHom a * ω.gnsStarAlgHom b) * R_D) := by noncomm_ring

private theorem gns_rcomm_star (ω : A →ₚ[ℂ] ℂ) {R_D C_a : ω.GNS →L[ℂ] ω.GNS} {a : A}
    (hRD_sa : IsSelfAdjoint R_D)
    (ha : (R_D.comp C_a).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp R_D)) :
    (R_D.comp (-star C_a)).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star a)) - (ω.gnsStarAlgHom (star a)).comp R_D) := by
  have h := congrArg star ha
  change star (R_D * C_a * R_D) =
    star (-(R_D * ω.gnsStarAlgHom a - ω.gnsStarAlgHom a * R_D)) at h
  rw [star_mul, star_mul, star_neg, star_sub, star_mul, star_mul, hRD_sa.star_eq, ← map_star] at h
  change R_D * (-star C_a) * R_D =
    -(R_D * ω.gnsStarAlgHom (star a) - ω.gnsStarAlgHom (star a) * R_D)
  calc R_D * (-star C_a) * R_D = -(R_D * (star C_a * R_D)) := by noncomm_ring
    _ = -(-(ω.gnsStarAlgHom (star a) * R_D - R_D * ω.gnsStarAlgHom (star a))) := by rw [h]
    _ = -(R_D * ω.gnsStarAlgHom (star a) - ω.gnsStarAlgHom (star a) * R_D) := by abel

/-- Unitary gauge covariance `R_{D + A^u} = U R_{D + A} U*` and operator-norm invariance of
resolvent-form Connes inner fluctuations for algebraically represented operators on a GNS Hilbert
space. -/
theorem gnsStarAlgHom_fluctResolvent_gaugeTransform {ω : A →ₚ[ℂ] ℂ}
    {r a m u c_u c_uStar : A}
    (hL : m * (1 + a * r) = 1) (hR : (1 + a * r) * m = 1)
    (hu1 : star u * u = 1) (hu2 : u * star u = 1)
    (hleib : c_u * star u + u * c_uStar = 0)
    (hCu : r * c_u * r = u * r - r * u)
    (hCuStar : r * c_uStar * r = star u * r - r * star u) :
    let R_D := ω.gnsStarAlgHom r
    let A' := ω.gnsStarAlgHom a
    let U := ω.gnsStarAlgHom u
    let C_uStar := ω.gnsStarAlgHom c_uStar
    let Au := (U.comp A').comp (star U) + U.comp C_uStar
    R_D.comp (Ring.inverse (1 + Au.comp R_D)) =
      (U.comp (R_D.comp (Ring.inverse (1 + A'.comp R_D)))).comp (star U) ∧
    ‖R_D.comp (Ring.inverse (1 + Au.comp R_D))‖ =
      ‖R_D.comp (Ring.inverse (1 + A'.comp R_D))‖ := by
  let R_D := ω.gnsStarAlgHom r
  let A' := ω.gnsStarAlgHom a
  let U := ω.gnsStarAlgHom u
  let C_u := ω.gnsStarAlgHom c_u
  let C_uStar := ω.gnsStarAlgHom c_uStar
  let M := ω.gnsStarAlgHom m
  have hML : M.comp (1 + A'.comp R_D) = 1 := by
    change ω.gnsStarAlgHom m * (1 + ω.gnsStarAlgHom a * ω.gnsStarAlgHom r) = 1
    rw [← map_mul, ← map_one ω.gnsStarAlgHom, ← map_add, ← map_mul, hL, map_one]
  have hMR : (1 + A'.comp R_D).comp M = 1 := by
    change (1 + ω.gnsStarAlgHom a * ω.gnsStarAlgHom r) * ω.gnsStarAlgHom m = 1
    rw [← map_mul, ← map_one ω.gnsStarAlgHom, ← map_add, ← map_mul, hR, map_one]
  have hU1 : (star U).comp U = 1 := by
    change star (ω.gnsStarAlgHom u) * ω.gnsStarAlgHom u = 1
    rw [← map_star, ← map_mul, hu1, map_one]
  have hU2 : U.comp (star U) = 1 := by
    change ω.gnsStarAlgHom u * star (ω.gnsStarAlgHom u) = 1
    rw [← map_star, ← map_mul, hu2, map_one]
  have hleib' : C_u.comp (star U) + U.comp C_uStar = 0 := by
    change ω.gnsStarAlgHom c_u * star (ω.gnsStarAlgHom u) +
      ω.gnsStarAlgHom u * ω.gnsStarAlgHom c_uStar = 0
    rw [← map_star, ← map_mul, ← map_mul, ← map_add, hleib, map_zero]
  have hCu' : (R_D.comp C_u).comp R_D = U.comp R_D - R_D.comp U := by
    change ω.gnsStarAlgHom r * ω.gnsStarAlgHom c_u * ω.gnsStarAlgHom r =
      ω.gnsStarAlgHom u * ω.gnsStarAlgHom r - ω.gnsStarAlgHom r * ω.gnsStarAlgHom u
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, hCu]
  have hCuS' : (R_D.comp C_uStar).comp R_D = (star U).comp R_D - R_D.comp (star U) := by
    change ω.gnsStarAlgHom r * ω.gnsStarAlgHom c_uStar * ω.gnsStarAlgHom r =
      star (ω.gnsStarAlgHom u) * ω.gnsStarAlgHom r - ω.gnsStarAlgHom r * star (ω.gnsStarAlgHom u)
    rw [← map_star, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, hCuStar]
  exact clm_fluct_gauge_cov hML hMR hU1 hU2 hleib' hCu' hCuS'

/-- Two-sided Banachiewicz / Schur-complement inverse of a `2 × 2` block element `a + b + c + d`
relative to complementary idempotents `P + Q = 1` (`P * Q = 0`, `Q * P = 0`), given a `P`-corner
inverse `a_inv` of `a` and a `Q`-corner inverse `s_inv` of the Schur complement
`d - c * a_inv * b`. -/
theorem schur_block_inv {R : Type*} [Ring R]
    {P Q a b c d a_inv s_inv : R}
    (hsum : P + Q = 1) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (haL : P * a = a) (haR : a * P = a)
    (hbL : P * b = b) (hbR : b * Q = b)
    (hcL : Q * c = c) (hcR : c * P = c)
    (hdL : Q * d = d) (hdR : d * Q = d)
    (haiL : P * a_inv = a_inv) (haiR : a_inv * P = a_inv)
    (ha_invR : a * a_inv = P) (ha_invL : a_inv * a = P)
    (hsiL : Q * s_inv = s_inv) (hsiR : s_inv * Q = s_inv)
    (hs_invR : (d - c * a_inv * b) * s_inv = Q)
    (hs_invL : s_inv * (d - c * a_inv * b) = Q) :
    let x : R := a + b + c + d
    let y : R :=
      (a_inv + a_inv * b * s_inv * c * a_inv) - a_inv * b * s_inv - s_inv * c * a_inv + s_inv
    x * y = 1 ∧ y * x = 1 ∧ Ring.inverse x = y := by
  intro x y
  have hPQ_zero : ∀ u v : R, u * P = u → Q * v = v → u * v = 0 := fun u v hu hv ↦ by
    calc u * v = (u * P) * (Q * v) := by rw [hu, hv]
      _ = u * (P * Q) * v := by simp only [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero, zero_mul]
  have hQP_zero : ∀ u v : R, u * Q = u → P * v = v → u * v = 0 := fun u v hu hv ↦ by
    calc u * v = (u * Q) * (P * v) := by rw [hu, hv]
      _ = u * (Q * P) * v := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero, zero_mul]
  let y11 : R := a_inv + a_inv * b * s_inv * c * a_inv
  let y12 : R := -(a_inv * b * s_inv)
  let y21 : R := -(s_inv * c * a_inv)
  let y22 : R := s_inv
  have hy_eq : y = y11 + y12 + y21 + y22 := by
    dsimp only [y, y11, y12, y21, y22]; abel
  have hy11L : P * y11 = y11 := by
    dsimp only [y11]; rw [mul_add, haiL, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, haiL]
  have hy11R : y11 * P = y11 := by
    dsimp only [y11]; rw [add_mul, haiR, mul_assoc (a_inv * b * s_inv * c), haiR]
  have hy12L : P * y12 = y12 := by
    dsimp only [y12]; rw [mul_neg, ← mul_assoc, ← mul_assoc, haiL]
  have hy12R : y12 * Q = y12 := by
    dsimp only [y12]; rw [neg_mul, mul_assoc (a_inv * b), hsiR]
  have hy21L : Q * y21 = y21 := by
    dsimp only [y21]; rw [mul_neg, ← mul_assoc, ← mul_assoc, hsiL]
  have hy21R : y21 * P = y21 := by
    dsimp only [y21]; rw [neg_mul, mul_assoc (s_inv * c), haiR]
  have hr11 : a * y11 + b * y21 = P := by
    dsimp only [y11, y21]
    rw [mul_add, ha_invR, mul_neg]
    have h1 : a * (a_inv * b * s_inv * c * a_inv) = b * s_inv * c * a_inv := by
      calc a * (a_inv * b * s_inv * c * a_inv)
          = (a * a_inv) * b * s_inv * c * a_inv := by simp only [mul_assoc]
        _ = (P * b) * s_inv * c * a_inv := by rw [ha_invR]
        _ = b * s_inv * c * a_inv := by rw [hbL]
    rw [h1]; simp only [mul_assoc]; abel
  have hr12 : a * y12 + b * y22 = 0 := by
    dsimp only [y12, y22]
    rw [mul_neg]
    have h1 : a * (a_inv * b * s_inv) = b * s_inv := by
      calc a * (a_inv * b * s_inv) = (a * a_inv) * b * s_inv := by simp only [mul_assoc]
        _ = (P * b) * s_inv := by rw [ha_invR]
        _ = b * s_inv := by rw [hbL]
    rw [h1, neg_add_cancel]
  have hr21 : c * y11 + d * y21 = 0 := by
    dsimp only [y11, y21]
    rw [mul_add, mul_neg]
    have h1 : c * (a_inv * b * s_inv * c * a_inv) + -(d * (s_inv * c * a_inv)) =
        -((d - c * a_inv * b) * s_inv) * (c * a_inv) := by
      rw [sub_mul, neg_sub, sub_mul]; simp only [mul_assoc]; abel
    rw [add_assoc, h1, hs_invR, neg_mul, ← mul_assoc Q c a_inv, hcL, add_neg_cancel]
  have hr22 : c * y12 + d * y22 = Q := by
    dsimp only [y12, y22]
    rw [mul_neg]
    have h1 : -(c * (a_inv * b * s_inv)) + d * s_inv = (d - c * a_inv * b) * s_inv := by
      rw [sub_mul]; simp only [mul_assoc]; abel
    rw [h1, hs_invR]
  have hxy : x * y = 1 := by
    rw [hy_eq]
    dsimp only [x]
    have haz1 : a * y21 = 0 := hPQ_zero a y21 haR hy21L
    have haz2 : a * y22 = 0 := hPQ_zero a y22 haR hsiL
    have hbz1 : b * y11 = 0 := hQP_zero b y11 hbR hy11L
    have hbz2 : b * y12 = 0 := hQP_zero b y12 hbR hy12L
    have hcz1 : c * y21 = 0 := hPQ_zero c y21 hcR hy21L
    have hcz2 : c * y22 = 0 := hPQ_zero c y22 hcR hsiL
    have hdz1 : d * y11 = 0 := hQP_zero d y11 hdR hy11L
    have hdz2 : d * y12 = 0 := hQP_zero d y12 hdR hy12L
    have hexp : (a + b + c + d) * (y11 + y12 + y21 + y22) =
        (a * y11 + b * y21) + (a * y12 + b * y22) + (c * y11 + d * y21) + (c * y12 + d * y22) := by
      simp only [add_mul, mul_add, haz1, haz2, hbz1, hbz2, hcz1, hcz2, hdz1, hdz2]
      abel
    rw [hexp, hr11, hr12, hr21, hr22, add_zero, add_zero, hsum]
  have hl11 : y11 * a + y12 * c = P := by
    dsimp only [y11, y12]
    rw [add_mul, ha_invL, neg_mul]
    have h1 : a_inv * b * s_inv * c * a_inv * a = a_inv * b * s_inv * c := by
      calc a_inv * b * s_inv * c * a_inv * a
          = a_inv * b * s_inv * c * (a_inv * a) := by simp only [mul_assoc]
        _ = a_inv * b * s_inv * (c * P) := by rw [ha_invL]; simp only [mul_assoc]
        _ = a_inv * b * s_inv * c := by rw [hcR]
    rw [h1]
    abel
  have hl12 : y11 * b + y12 * d = 0 := by
    dsimp only [y11, y12]
    rw [add_mul, neg_mul]
    have h1 : a_inv * b * s_inv * c * a_inv * b + -(a_inv * b * s_inv * d) =
        -(a_inv * b) * (s_inv * (d - c * a_inv * b)) := by
      rw [mul_sub, neg_mul, mul_sub]; simp only [mul_assoc]; abel
    rw [add_assoc, h1, hs_invL, neg_mul, mul_assoc a_inv b Q, hbR, add_neg_cancel]
  have hl21 : y21 * a + y22 * c = 0 := by
    dsimp only [y21, y22]
    rw [neg_mul]
    have h1 : s_inv * c * a_inv * a = s_inv * c := by
      calc s_inv * c * a_inv * a = s_inv * c * (a_inv * a) := by simp only [mul_assoc]
        _ = s_inv * (c * P) := by rw [ha_invL]; simp only [mul_assoc]
        _ = s_inv * c := by rw [hcR]
    rw [h1, neg_add_cancel]
  have hl22 : y21 * b + y22 * d = Q := by
    dsimp only [y21, y22]
    rw [neg_mul]
    have h1 : -(s_inv * c * a_inv * b) + s_inv * d = s_inv * (d - c * a_inv * b) := by
      rw [mul_sub]; simp only [mul_assoc]; abel
    rw [h1, hs_invL]
  have hyx : y * x = 1 := by
    rw [hy_eq]
    dsimp only [x]
    have h11c : y11 * c = 0 := hPQ_zero y11 c hy11R hcL
    have h11d : y11 * d = 0 := hPQ_zero y11 d hy11R hdL
    have h12a : y12 * a = 0 := hQP_zero y12 a hy12R haL
    have h12b : y12 * b = 0 := hQP_zero y12 b hy12R hbL
    have h21c : y21 * c = 0 := hPQ_zero y21 c hy21R hcL
    have h21d : y21 * d = 0 := hPQ_zero y21 d hy21R hdL
    have h22a : y22 * a = 0 := hQP_zero y22 a hsiR haL
    have h22b : y22 * b = 0 := hQP_zero y22 b hsiR hbL
    have hexp : (y11 + y12 + y21 + y22) * (a + b + c + d) =
        (y11 * a + y12 * c) + (y11 * b + y12 * d) + (y21 * a + y22 * c) + (y21 * b + y22 * d) := by
      simp only [add_mul, mul_add, h11c, h11d, h12a, h12b, h21c, h21d, h22a, h22b]
      abel
    rw [hexp, hl11, hl12, hl21, hl22, add_zero, add_zero, hsum]
  refine ⟨hxy, hyx, ?_⟩
  let u : Rˣ := ⟨x, y, hxy, hyx⟩
  change Ring.inverse (u : R) = (↑u⁻¹ : R)
  exact Ring.inverse_unit u

/-- Scalar `2 × 2` matrix-unit block inversion derived from `schur_block_inv`, inverting
`α • P + β • e + γ • f + δ • Q` whenever `α ≠ 0` and `α * δ - β * γ ≠ 0`. -/
theorem schur_matrix2_inv {R : Type*} [Ring R] [Algebra ℂ R]
    {P Q e f : R} {α β γ δ : ℂ}
    (hsum : P + Q = 1) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (heL : P * e = e) (heR : e * Q = e)
    (hfL : Q * f = f) (hfR : f * P = f)
    (hef : e * f = P) (hfe : f * e = Q)
    (hα : α ≠ 0) (hdet : α * δ - β * γ ≠ 0) :
    let x : R := α • P + β • e + γ • f + δ • Q
    let y : R := (α * δ - β * γ)⁻¹ • (δ • P - β • e - γ • f + α • Q)
    x * y = 1 ∧ y * x = 1 ∧ Ring.inverse x = y := by
  intro x y
  have hPP : P * P = P := by
    calc P * P = P * P + P * Q := by rw [hPQ, add_zero]
      _ = P * (P + Q) := (mul_add P P Q).symm
      _ = P := by rw [hsum, mul_one]
  have hQQ : Q * Q = Q := by
    calc Q * Q = Q * P + Q * Q := by rw [hQP, zero_add]
      _ = Q * (P + Q) := (mul_add Q P Q).symm
      _ = Q := by rw [hsum, mul_one]
  let s : ℂ := δ - γ * α⁻¹ * β
  have hαs : α * s = α * δ - β * γ := by
    dsimp only [s]; field_simp [hα]
  have hs_ne : s ≠ 0 := fun h0 ↦ hdet (by rw [← hαs, h0, mul_zero])
  have hs_inv : s⁻¹ = α * (α * δ - β * γ)⁻¹ := by
    rw [← hαs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
  have hschur_eq : δ • Q - (γ • f) * (α⁻¹ • P) * (β • e) = s • Q := by
    have h1 : (γ • f) * (α⁻¹ • P) * (β • e) = (γ * α⁻¹ * β) • Q := by
      simp only [smul_mul_smul_comm, hfR, hfe]
    rw [h1, ← sub_smul]
  have hblk := schur_block_inv (R := R)
    (P := P) (Q := Q) (a := α • P) (b := β • e) (c := γ • f) (d := δ • Q)
    (a_inv := α⁻¹ • P) (s_inv := s⁻¹ • Q)
    hsum hPQ hQP
    (by rw [mul_smul_comm, hPP]) (by rw [smul_mul_assoc, hPP])
    (by rw [mul_smul_comm, heL]) (by rw [smul_mul_assoc, heR])
    (by rw [mul_smul_comm, hfL]) (by rw [smul_mul_assoc, hfR])
    (by rw [mul_smul_comm, hQQ]) (by rw [smul_mul_assoc, hQQ])
    (by rw [mul_smul_comm, hPP]) (by rw [smul_mul_assoc, hPP])
    (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hα, one_smul, hPP])
    (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hα, one_smul, hPP])
    (by rw [mul_smul_comm, hQQ]) (by rw [smul_mul_assoc, hQQ])
    (by rw [hschur_eq, smul_mul_smul_comm, mul_inv_cancel₀ hs_ne, one_smul, hQQ])
    (by rw [hschur_eq, smul_mul_smul_comm, inv_mul_cancel₀ hs_ne, one_smul, hQQ])
  have hy_match :
      ((α⁻¹ • P + (α⁻¹ • P) * (β • e) * (s⁻¹ • Q) * (γ • f) * (α⁻¹ • P)) -
        (α⁻¹ • P) * (β • e) * (s⁻¹ • Q) - (s⁻¹ • Q) * (γ • f) * (α⁻¹ • P) + s⁻¹ • Q) = y := by
    have h11 : (α⁻¹ • P) * (β • e) * (s⁻¹ • Q) * (γ • f) * (α⁻¹ • P) =
        (α⁻¹ * β * s⁻¹ * γ * α⁻¹) • P := by
      simp only [smul_mul_smul_comm, heL, heR, hef, hPP]
    have h12 : (α⁻¹ • P) * (β • e) * (s⁻¹ • Q) = (α⁻¹ * β * s⁻¹) • e := by
      simp only [smul_mul_smul_comm, heL, heR]
    have h21 : (s⁻¹ • Q) * (γ • f) * (α⁻¹ • P) = (s⁻¹ * γ * α⁻¹) • f := by
      simp only [smul_mul_smul_comm, hfL, hfR]
    rw [h11, h12, h21, ← add_smul]
    have hc11 : α⁻¹ + α⁻¹ * β * s⁻¹ * γ * α⁻¹ = (α * δ - β * γ)⁻¹ * δ := by
      rw [hs_inv]; field_simp [hα, hdet]; ring
    have hc12 : α⁻¹ * β * s⁻¹ = (α * δ - β * γ)⁻¹ * β := by
      rw [hs_inv]; field_simp [hα, hdet]
    have hc21 : s⁻¹ * γ * α⁻¹ = (α * δ - β * γ)⁻¹ * γ := by
      rw [hs_inv]; field_simp [hα, hdet]
    have hc22 : s⁻¹ = (α * δ - β * γ)⁻¹ * α := by
      rw [hs_inv]; ring
    rw [hc11, hc12, hc21, hc22]
    dsimp only [y]
    simp only [smul_add, smul_sub, smul_smul]
  simpa only [hy_match] using hblk

/-- Schur-complement positivity for a `2 × 2` Hermitian matrix-unit block in a C⋆-algebra:
whenever `0 < α` and `‖β‖ * ‖β‖ ≤ α * δ`, `((α : ℂ) • P + β • e + star β • star e + (δ : ℂ) • Q)`
is positive via Cholesky completion of squares. -/
theorem schur_matrix2_nonneg
    {P Q e : A} {α δ : ℝ} {β : ℂ}
    (hP_sa : IsSelfAdjoint P) (hQ_sa : IsSelfAdjoint Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q)
    (heL : P * e = e) (hef : star e * e = Q)
    (hα : 0 < α) (hschur : ‖β‖ * ‖β‖ ≤ α * δ) :
    (0 : A) ≤ (α : ℂ) • P + β • e + star β • star e + (δ : ℂ) • Q := by
  let ra : ℝ := Real.sqrt α
  have hra_pos : 0 < ra := Real.sqrt_pos.mpr hα
  have hra_sq : ra * ra = α := Real.mul_self_sqrt hα.le
  have hra_ne : (ra : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hra_pos.ne'
  have hs_nn : 0 ≤ δ - ‖β‖ * ‖β‖ / α := by
    rw [sub_nonneg, div_le_iff₀ hα]
    linarith
  let rs : ℝ := Real.sqrt (δ - ‖β‖ * ‖β‖ / α)
  have hrs_sq : rs * rs = δ - ‖β‖ * ‖β‖ / α := Real.mul_self_sqrt hs_nn
  let u : A := (ra : ℂ) • P + ((ra : ℂ)⁻¹ * β) • e
  let v : A := (rs : ℂ) • Q
  have hstar_e_P : star e * P = star e := by
    have h := congrArg star heL
    rwa [star_mul, hP_sa.star_eq] at h
  have hβ_norm : star β * β = ((‖β‖ * ‖β‖ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', sq, Complex.ofReal_mul]
  have hu_sq : star u * u = (α : ℂ) • P + β • e + star β • star e +
      ((‖β‖ * ‖β‖ / α : ℝ) : ℂ) • Q := by
    dsimp only [u]
    rw [star_add, star_smul, star_smul, hP_sa.star_eq, Complex.star_def, Complex.conj_ofReal,
      map_mul, map_inv₀, Complex.conj_ofReal,
      add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, hPP, heL, hstar_e_P, hef]
    have h1 : (ra : ℂ) * (ra : ℂ) = (α : ℂ) := by rw [← Complex.ofReal_mul, hra_sq]
    have h2 : (ra : ℂ) * ((ra : ℂ)⁻¹ * β) = β := by
      rw [← mul_assoc, mul_inv_cancel₀ hra_ne, one_mul]
    have h3 : ((ra : ℂ)⁻¹ * starRingEnd ℂ β) * (ra : ℂ) = star β := by
      rw [mul_comm (ra : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hra_ne, mul_one, Complex.star_def]
    have h4 : ((ra : ℂ)⁻¹ * starRingEnd ℂ β) * ((ra : ℂ)⁻¹ * β) =
        ((‖β‖ * ‖β‖ / α : ℝ) : ℂ) := by
      have hc : ((ra : ℂ)⁻¹ * starRingEnd ℂ β) * ((ra : ℂ)⁻¹ * β) =
          (star β * β) * ((ra : ℂ) * (ra : ℂ))⁻¹ := by
        rw [Complex.star_def, mul_inv]; ring
      rw [hc, hβ_norm, h1, Complex.ofReal_div, div_eq_mul_inv]
    rw [h1, h2, h3, h4, Complex.star_def]
    abel
  have hv_sq : star v * v = ((δ - ‖β‖ * ‖β‖ / α : ℝ) : ℂ) • Q := by
    dsimp only [v]
    rw [star_smul, hQ_sa.star_eq, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
      hQQ, ← Complex.ofReal_mul, hrs_sq]
  have hdecomp : (α : ℂ) • P + β • e + star β • star e + (δ : ℂ) • Q =
      star u * u + star v * v := by
    rw [hu_sq, hv_sq, add_assoc ((α : ℂ) • P + β • e + star β • star e), ← add_smul,
      ← Complex.ofReal_add, add_sub_cancel]
  rw [hdecomp]
  exact add_nonneg (star_mul_self_nonneg u) (star_mul_self_nonneg v)

/-- Any positive invertible element `h` with two-sided inverse `u` in a C⋆-algebra satisfies
`1 ≤ ((‖u‖ : ℝ) : ℂ) • h`. -/
theorem cstar_one_le_norm_inv_smul [Nontrivial A] {h u : A} (hh : (0 : A) ≤ h)
    (hL : h * u = 1) (hR : u * h = 1) :
    (1 : A) ≤ ((‖u‖ : ℝ) : ℂ) • h := by
  have hh_sa : IsSelfAdjoint h := IsSelfAdjoint.of_nonneg hh
  have hu_sa : IsSelfAdjoint u := by
    change star u = u
    have h1 : star u * h = 1 := by
      have := congrArg star hL
      rwa [star_mul, hh_sa.star_eq, star_one] at this
    calc star u = star u * (h * u) := by rw [hL, mul_one]
      _ = (star u * h) * u := by rw [← mul_assoc]
      _ = u := by rw [h1, one_mul]
  let r : A := cfc Real.sqrt h
  have hr_sa : IsSelfAdjoint r := cfc_predicate Real.sqrt h
  have hr_sq : r * r = h := by
    dsimp only [r]
    rw [← cfc_mul Real.sqrt Real.sqrt h Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) h = cfc (id : ℝ → ℝ) h :=
      cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hh hx)
    rw [hcongr, cfc_id ℝ h]
  have hu_nn : (0 : A) ≤ u := by
    have heq : star (r * u) * (r * u) = u := by
      rw [star_mul, hr_sa.star_eq, hu_sa.star_eq]
      calc u * r * (r * u) = u * (r * r) * u := by simp only [mul_assoc]
        _ = u * h * u := by rw [hr_sq]
        _ = u := by rw [hR, one_mul]
    rw [← heq]; exact star_mul_self_nonneg (r * u)
  have hu_le : u ≤ ((‖u‖ : ℝ) : ℂ) • (1 : A) := by
    rw [← sub_nonneg]
    have hcfc : ((‖u‖ : ℝ) : ℂ) • (1 : A) - u = cfc (fun x : ℝ ↦ ‖u‖ - x) u := by
      rw [cfc_sub (fun _ : ℝ ↦ ‖u‖) (fun x : ℝ ↦ x) u continuousOn_const continuousOn_id,
        cfc_const (‖u‖ : ℝ) u, cfc_id' ℝ u, Algebra.algebraMap_eq_smul_one,
        Complex.coe_smul]
    rw [hcfc]
    refine cfc_nonneg fun x hx ↦ ?_
    have hnorm : ‖x‖ ≤ ‖u‖ := spectrum.norm_le_norm_of_mem hx
    have hle : x ≤ ‖x‖ := Real.le_norm_self x
    linarith
  have hru_comm : r * u = u * r := by
    calc r * u = (u * h) * (r * u) := by rw [hR, one_mul]
      _ = u * (r * r) * (r * u) := by rw [hr_sq]
      _ = u * r * ((r * r) * u) := by simp only [mul_assoc]
      _ = u * r * (h * u) := by rw [hr_sq]
      _ = u * r := by rw [hL, mul_one]
  have hconj : ∀ {p : A}, (0 : A) ≤ p → (0 : A) ≤ r * p * r := fun {p} hp ↦ by
    rw [StarOrderedRing.nonneg_iff] at hp
    induction hp using AddSubmonoid.closure_induction with
    | mem _ ha =>
      rcases ha with ⟨a, rfl⟩
      have heq : r * (star a * a) * r = star (a * r) * (a * r) := by
        rw [star_mul, hr_sa.star_eq]; simp only [mul_assoc]
      rw [heq]; exact star_mul_self_nonneg (a * r)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_nonneg ha hb
  have hdiff := hconj (sub_nonneg.mpr hu_le)
  have heq : r * (((‖u‖ : ℝ) : ℂ) • (1 : A) - u) * r = ((‖u‖ : ℝ) : ℂ) • h - 1 := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hr_sq, hru_comm,
      mul_assoc u r r, hr_sq, hR]
  rw [heq, sub_nonneg] at hdiff
  exact hdiff

/-- Any element `y` in a C⋆-algebra satisfying `((c : ℝ) : ℂ) • 1 ≤ y` for `0 < c` has a two-sided
inverse. -/
theorem cstar_inv_of_pos_smul_le {y : A} {c : ℝ} (hc : 0 < c)
    (hy : ((c : ℝ) : ℂ) • (1 : A) ≤ y) :
    y * Ring.inverse y = 1 ∧ Ring.inverse y * y = 1 := by
  have hc1_nn : (0 : A) ≤ ((c : ℝ) : ℂ) • (1 : A) := by
    have heq : star (((Real.sqrt c : ℝ) : ℂ) • (1 : A)) * (((Real.sqrt c : ℝ) : ℂ) • (1 : A)) =
        ((c : ℝ) : ℂ) • (1 : A) := by
      rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, mul_one,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
    rw [← heq]; exact star_mul_self_nonneg _
  have hy_nn : (0 : A) ≤ y := le_trans hc1_nn hy
  have hy_sa : IsSelfAdjoint y := IsSelfAdjoint.of_nonneg hy_nn
  have hsub_nn : (0 : A) ≤ y - ((c : ℝ) : ℂ) • (1 : A) := sub_nonneg.mpr hy
  have hspec : ∀ x ∈ spectrum ℝ y, c ≤ x := fun x hx ↦ by
    have hx' : x - c ∈ spectrum ℝ (y - ((c : ℝ) : ℂ) • (1 : A)) := by
      rw [spectrum.mem_iff] at hx ⊢
      have halg : algebraMap ℝ A (x - c) - (y - ((c : ℝ) : ℂ) • (1 : A)) =
          algebraMap ℝ A x - y := by
        simp only [map_sub, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
        abel
      rwa [halg]
    have hnn := spectrum_nonneg_of_nonneg hsub_nn hx'
    linarith
  let f : ℝ → ℝ := fun x ↦ (max x c)⁻¹
  have hf_cont : Continuous f :=
    Continuous.inv₀ (continuous_id.max continuous_const) fun x ↦
      (lt_of_lt_of_le hc (le_max_right x c)).ne'
  have hmulR : y * cfc f y = 1 := by
    have h1 : cfc (id : ℝ → ℝ) y * cfc f y = cfc (fun x : ℝ ↦ x * f x) y :=
      (cfc_mul (id : ℝ → ℝ) f y continuousOn_id hf_cont.continuousOn).symm
    rw [cfc_id ℝ y] at h1
    rw [h1]
    have hcongr : cfc (fun x : ℝ ↦ x * f x) y = cfc (fun _ : ℝ ↦ (1 : ℝ)) y :=
      cfc_congr fun x hx ↦ by
        have hcx := hspec x hx
        dsimp only [f]
        rw [max_eq_left hcx, mul_inv_cancel₀ (lt_of_lt_of_le hc hcx).ne']
    rw [hcongr, cfc_const (1 : ℝ) y, map_one]
  have hmulL : cfc f y * y = 1 := by
    have h1 : cfc f y * cfc (id : ℝ → ℝ) y = cfc (fun x : ℝ ↦ f x * x) y :=
      (cfc_mul f (id : ℝ → ℝ) y hf_cont.continuousOn continuousOn_id).symm
    rw [cfc_id ℝ y] at h1
    rw [h1]
    have hcongr : cfc (fun x : ℝ ↦ f x * x) y = cfc (fun _ : ℝ ↦ (1 : ℝ)) y :=
      cfc_congr fun x hx ↦ by
        have hcx := hspec x hx
        dsimp only [f]
        rw [max_eq_left hcx, inv_mul_cancel₀ (lt_of_lt_of_le hc hcx).ne']
    rw [hcongr, cfc_const (1 : ℝ) y, map_one]
  let uy : Aˣ := ⟨y, cfc f y, hmulR, hmulL⟩
  have hinv : Ring.inverse y = cfc f y := by
    change Ring.inverse (uy : A) = (↑uy⁻¹ : A)
    exact Ring.inverse_unit uy
  rw [hinv]
  exact ⟨hmulR, hmulL⟩

/-- If `1 ≤ ((‖u‖ : ℝ) : ℂ) • y` in a C⋆-algebra, then `y` has a two-sided inverse. -/
theorem cstar_inv_of_one_le_pos_smul {y u : A}
    (hy : (1 : A) ≤ ((‖u‖ : ℝ) : ℂ) • y) :
    y * Ring.inverse y = 1 ∧ Ring.inverse y * y = 1 := by
  by_cases hu : ‖u‖ = 0
  · rw [hu, Complex.ofReal_zero, zero_smul] at hy
    have h01 : (0 : A) ≤ 1 := by simp
    have h10 : (1 : A) = 0 := le_antisymm hy h01
    have hzero : ∀ a : A, a = 0 := fun a ↦ by rw [← mul_one a, h10, mul_zero]
    rw [hzero (y * Ring.inverse y), hzero (Ring.inverse y * y), h10]
    exact ⟨rfl, rfl⟩
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have hsc : ((‖u‖⁻¹ : ℝ) : ℂ) • (1 : A) ≤ y := by
      have hsub := sub_nonneg.mpr hy
      have hr_nn : (0 : A) ≤ ((‖u‖⁻¹ : ℝ) : ℂ) • (((‖u‖ : ℝ) : ℂ) • y - 1) := by
        let s : A := ((Real.sqrt ‖u‖⁻¹ : ℝ) : ℂ) • (1 : A)
        have hs_sa : IsSelfAdjoint s := by
          change star s = s
          dsimp only [s]; rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
        have heq : s * (((‖u‖ : ℝ) : ℂ) • y - 1) * s =
            ((‖u‖⁻¹ : ℝ) : ℂ) • (((‖u‖ : ℝ) : ℂ) • y - 1) := by
          dsimp only [s]
          rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
            ← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hu_pos.le)]
        have hconj_s : ∀ {p : A}, (0 : A) ≤ p → (0 : A) ≤ s * p * s := fun {p} hp ↦ by
          rw [StarOrderedRing.nonneg_iff] at hp
          induction hp using AddSubmonoid.closure_induction with
          | mem _ ha =>
            rcases ha with ⟨a, rfl⟩
            have hsq : s * (star a * a) * s = star (a * s) * (a * s) := by
              rw [star_mul, hs_sa.star_eq]; simp only [mul_assoc]
            rw [hsq]; exact star_mul_self_nonneg (a * s)
          | zero => simp
          | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_nonneg ha hb
        rw [← heq]
        exact hconj_s hsub
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hu_pos.ne',
        Complex.ofReal_one, one_smul, sub_nonneg] at hr_nn
      exact hr_nn
    exact cstar_inv_of_pos_smul_le (inv_pos.mpr hu_pos) hsc

end GeneralGNSAndOperators

section CuntzWordFiltration

section AlgebraicWords

variable {A : Type*} [CStarAlgebra A]

private theorem cuntz_orth_12 {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) : star s₁ * s₂ = 0 := by
  have hP1 : (s₁ * star s₁) * (s₁ * star s₁) = s₁ * star s₁ := by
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

private theorem cuntz_orth_21 {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) : star s₂ * s₁ = 0 := by
  have h := congrArg star (cuntz_orth_12 h1 h2 hsum)
  simpa [star_mul, star_star] using h

private theorem cuntz_norm_sum_sq [Nontrivial A] {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1)
    (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    ‖s₁ + s₂‖ * ‖s₁ + s₂‖ = 2 := by
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  have hstar : star (s₁ + s₂) * (s₁ + s₂) = (2 : ℂ) • (1 : A) := by
    rw [star_add, add_mul, mul_add, mul_add, h1, h12, h21, h2, add_zero, zero_add, two_smul]
  rw [← CStarRing.norm_star_mul_self, hstar, norm_smul, norm_one, mul_one]; norm_num

private def sgen (s₁ s₂ : A) (b : Bool) : A :=
  if b then s₂ else s₁

private def sWord (s₁ s₂ : A) : List Bool → A :=
  List.foldr (fun b acc ↦ sgen s₁ s₂ b * acc) 1

private def diagProj (s₁ s₂ : A) (l : List Bool) : A :=
  sWord s₁ s₂ l * star (sWord s₁ s₂ l)

private def mUnit (s₁ s₂ : A) (u v : List Bool) : A :=
  sWord s₁ s₂ u * star (sWord s₁ s₂ v)

private def wordWt (w₁ w₂ : ℝ) : List Bool → ℝ :=
  List.foldr (fun b acc ↦ (if b then w₂ else w₁) * acc) 1

private theorem sgen_iso {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (b : Bool) :
    star (sgen s₁ s₂ b) * sgen s₁ s₂ b = 1 := by
  cases b <;> simpa [sgen]

private theorem sgen_orth {s₁ s₂ : A} (h12 : star s₁ * s₂ = 0) (h21 : star s₂ * s₁ = 0)
    {a b : Bool} (hab : a ≠ b) : star (sgen s₁ s₂ a) * sgen s₁ s₂ b = 0 := by
  cases a <;> cases b <;> first | exact absurd rfl hab | simpa [sgen]

private theorem sWord_iso {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (l : List Bool) : star (sWord s₁ s₂ l) * sWord s₁ s₂ l = 1 := by
  induction l with
  | nil => simp [sWord]
  | cons b tl ih =>
    change star (sgen s₁ s₂ b * sWord s₁ s₂ tl) * (sgen s₁ s₂ b * sWord s₁ s₂ tl) = 1
    calc star (sgen s₁ s₂ b * sWord s₁ s₂ tl) * (sgen s₁ s₂ b * sWord s₁ s₂ tl)
        = star (sWord s₁ s₂ tl) * (star (sgen s₁ s₂ b) * sgen s₁ s₂ b) * sWord s₁ s₂ tl := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [sgen_iso h1 h2 b, mul_one, ih]

private theorem sWord_append (s₁ s₂ : A) (l₁ l₂ : List Bool) :
    sWord s₁ s₂ (l₁ ++ l₂) = sWord s₁ s₂ l₁ * sWord s₁ s₂ l₂ := by
  induction l₁ with
  | nil => simp [sWord]
  | cons b tl ih =>
    change sgen s₁ s₂ b * sWord s₁ s₂ (tl ++ l₂) = (sgen s₁ s₂ b * sWord s₁ s₂ tl) * sWord s₁ s₂ l₂
    rw [ih, mul_assoc]

private theorem sWord_star_mul_eq_len {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1)
    (h2 : star s₂ * s₂ = 1) (h12 : star s₁ * s₂ = 0) (h21 : star s₂ * s₁ = 0)
    {u a : List Bool} (hua : u.length = a.length) :
    star (sWord s₁ s₂ u) * sWord s₁ s₂ a = if u = a then 1 else 0 := by
  induction u generalizing a with
  | nil =>
    cases a with
    | nil => simp [sWord]
    | cons _ _ => simp at hua
  | cons c tu ih =>
    cases a with
    | nil => simp at hua
    | cons d ta =>
      have hlen : tu.length = ta.length := by simpa using hua
      change star (sgen s₁ s₂ c * sWord s₁ s₂ tu) * (sgen s₁ s₂ d * sWord s₁ s₂ ta) = _
      rw [star_mul]
      by_cases hcd : c = d
      · subst hcd
        calc star (sWord s₁ s₂ tu) * star (sgen s₁ s₂ c) * (sgen s₁ s₂ c * sWord s₁ s₂ ta)
            = star (sWord s₁ s₂ tu) * (star (sgen s₁ s₂ c) * sgen s₁ s₂ c) * sWord s₁ s₂ ta := by
              simp only [mul_assoc]
          _ = star (sWord s₁ s₂ tu) * sWord s₁ s₂ ta := by rw [sgen_iso h1 h2 c, mul_one]
          _ = if tu = ta then 1 else 0 := ih hlen
          _ = if c :: tu = c :: ta then 1 else 0 := by simp
      · have hne : c :: tu ≠ d :: ta := fun h ↦ hcd (List.cons.inj h).1
        calc star (sWord s₁ s₂ tu) * star (sgen s₁ s₂ c) * (sgen s₁ s₂ d * sWord s₁ s₂ ta)
            = star (sWord s₁ s₂ tu) * (star (sgen s₁ s₂ c) * sgen s₁ s₂ d) * sWord s₁ s₂ ta := by
              simp only [mul_assoc]
          _ = 0 := by rw [sgen_orth h12 h21 hcd, mul_zero, zero_mul]
          _ = if c :: tu = d :: ta then 1 else 0 := by rw [ite_eq_right hne]

private theorem sWord_star_mul_prefix {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    {u a r : List Bool} (h : a = u ++ r) :
    star (sWord s₁ s₂ u) * sWord s₁ s₂ a = sWord s₁ s₂ r := by
  subst h
  rw [sWord_append, ← mul_assoc, sWord_iso h1 h2 u, one_mul]

private theorem sWord_star_mul_prefix_symm {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1)
    (h2 : star s₂ * s₂ = 1) {u a r : List Bool} (h : u = a ++ r) :
    star (sWord s₁ s₂ u) * sWord s₁ s₂ a = star (sWord s₁ s₂ r) := by
  subst h
  have h' := congrArg star (sWord_star_mul_prefix h1 h2 (u := a) (a := a ++ r) (r := r) rfl)
  simpa [star_mul, star_star] using h'

private theorem sWord_star_mul_incomp {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (h12 : star s₁ * s₂ = 0) (h21 : star s₂ * s₁ = 0) {u a : List Bool}
    (h1' : ¬ u <+: a) (h2' : ¬ a <+: u) :
    star (sWord s₁ s₂ u) * sWord s₁ s₂ a = 0 := by
  induction u generalizing a with
  | nil => exact absurd List.nil_prefix h1'
  | cons c tu ih =>
    cases a with
    | nil => exact absurd List.nil_prefix h2'
    | cons d ta =>
      change star (sgen s₁ s₂ c * sWord s₁ s₂ tu) * (sgen s₁ s₂ d * sWord s₁ s₂ ta) = 0
      rw [star_mul]
      by_cases hcd : c = d
      · subst hcd
        have h1'' : ¬ tu <+: ta := fun h ↦ h1' (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        have h2'' : ¬ ta <+: tu := fun h ↦ h2' (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        calc star (sWord s₁ s₂ tu) * star (sgen s₁ s₂ c) * (sgen s₁ s₂ c * sWord s₁ s₂ ta)
            = star (sWord s₁ s₂ tu) * (star (sgen s₁ s₂ c) * sgen s₁ s₂ c) * sWord s₁ s₂ ta := by
              simp only [mul_assoc]
          _ = star (sWord s₁ s₂ tu) * sWord s₁ s₂ ta := by rw [sgen_iso h1 h2 c, mul_one]
          _ = 0 := ih h1'' h2''
      · calc star (sWord s₁ s₂ tu) * star (sgen s₁ s₂ c) * (sgen s₁ s₂ d * sWord s₁ s₂ ta)
            = star (sWord s₁ s₂ tu) * (star (sgen s₁ s₂ c) * sgen s₁ s₂ d) * sWord s₁ s₂ ta := by
              simp only [mul_assoc]
          _ = 0 := by rw [sgen_orth h12 h21 hcd, mul_zero, zero_mul]

private theorem diagProj_sa (s₁ s₂ : A) (l : List Bool) : IsSelfAdjoint (diagProj s₁ s₂ l) := by
  change star (sWord s₁ s₂ l * star (sWord s₁ s₂ l)) = sWord s₁ s₂ l * star (sWord s₁ s₂ l)
  rw [star_mul, star_star]

private theorem diagProj_idem {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (l : List Bool) : diagProj s₁ s₂ l * diagProj s₁ s₂ l = diagProj s₁ s₂ l := by
  dsimp only [diagProj]
  calc sWord s₁ s₂ l * star (sWord s₁ s₂ l) * (sWord s₁ s₂ l * star (sWord s₁ s₂ l))
      = sWord s₁ s₂ l * (star (sWord s₁ s₂ l) * sWord s₁ s₂ l) * star (sWord s₁ s₂ l) := by
        simp only [mul_assoc]
    _ = sWord s₁ s₂ l * star (sWord s₁ s₂ l) := by rw [sWord_iso h1 h2 l, mul_one]

private theorem diagProj_prefix_zero {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (h12 : star s₁ * s₂ = 0) (h21 : star s₂ * s₁ = 0) {l m : List Bool}
    (hlen : l.length ≤ m.length) (hnp : ¬ l <+: m) :
    diagProj s₁ s₂ l * diagProj s₁ s₂ m = 0 := by
  induction l generalizing m with
  | nil => exact absurd List.nil_prefix hnp
  | cons a tl ih =>
    cases m with
    | nil => simp at hlen
    | cons b tm =>
      dsimp only [diagProj]
      change (sgen s₁ s₂ a * sWord s₁ s₂ tl) * star (sgen s₁ s₂ a * sWord s₁ s₂ tl) *
          ((sgen s₁ s₂ b * sWord s₁ s₂ tm) * star (sgen s₁ s₂ b * sWord s₁ s₂ tm)) = 0
      rw [star_mul, star_mul]
      by_cases hab : a = b
      · subst hab
        have hnp' : ¬ tl <+: tm := fun hp ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
        have hih := ih (by simpa using hlen) hnp'
        dsimp only [diagProj] at hih
        calc sgen s₁ s₂ a * sWord s₁ s₂ tl * (star (sWord s₁ s₂ tl) * star (sgen s₁ s₂ a)) *
              (sgen s₁ s₂ a * sWord s₁ s₂ tm * (star (sWord s₁ s₂ tm) * star (sgen s₁ s₂ a)))
            = sgen s₁ s₂ a * sWord s₁ s₂ tl * star (sWord s₁ s₂ tl) *
                (star (sgen s₁ s₂ a) * sgen s₁ s₂ a) *
                sWord s₁ s₂ tm * star (sWord s₁ s₂ tm) * star (sgen s₁ s₂ a) := by
              simp only [mul_assoc]
          _ = sgen s₁ s₂ a *
                (sWord s₁ s₂ tl * star (sWord s₁ s₂ tl) *
                  (sWord s₁ s₂ tm * star (sWord s₁ s₂ tm))) *
                star (sgen s₁ s₂ a) := by rw [sgen_iso h1 h2 a, mul_one]; simp only [mul_assoc]
          _ = 0 := by rw [hih, mul_zero, zero_mul]
      · calc sgen s₁ s₂ a * sWord s₁ s₂ tl * (star (sWord s₁ s₂ tl) * star (sgen s₁ s₂ a)) *
              (sgen s₁ s₂ b * sWord s₁ s₂ tm * (star (sWord s₁ s₂ tm) * star (sgen s₁ s₂ b)))
            = sgen s₁ s₂ a * sWord s₁ s₂ tl * star (sWord s₁ s₂ tl) *
                (star (sgen s₁ s₂ a) * sgen s₁ s₂ b) *
                sWord s₁ s₂ tm * star (sWord s₁ s₂ tm) * star (sgen s₁ s₂ b) := by
              simp only [mul_assoc]
          _ = 0 := by rw [sgen_orth h12 h21 hab, mul_zero, zero_mul, zero_mul, zero_mul]

private theorem diagProj_orth_len {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (h12 : star s₁ * s₂ = 0) (h21 : star s₂ * s₁ = 0) {l₁ l₂ : List Bool}
    (hlen : l₁.length = l₂.length) (hne : l₁ ≠ l₂) :
    diagProj s₁ s₂ l₁ * diagProj s₁ s₂ l₂ = 0 :=
  diagProj_prefix_zero h1 h2 h12 h21 hlen.le fun hp ↦ hne (List.IsPrefix.eq_of_length hp hlen)

private theorem diagProj_prefix_mul {s₁ s₂ : A} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    {l m : List Bool} (hp : l <+: m) :
    diagProj s₁ s₂ l * diagProj s₁ s₂ m = diagProj s₁ s₂ m := by
  rcases hp with ⟨r, rfl⟩
  dsimp only [diagProj]
  rw [sWord_append, star_mul]
  calc sWord s₁ s₂ l * star (sWord s₁ s₂ l) *
        (sWord s₁ s₂ l * sWord s₁ s₂ r * (star (sWord s₁ s₂ r) * star (sWord s₁ s₂ l)))
      = sWord s₁ s₂ l * (star (sWord s₁ s₂ l) * sWord s₁ s₂ l) *
          sWord s₁ s₂ r * star (sWord s₁ s₂ r) * star (sWord s₁ s₂ l) := by simp only [mul_assoc]
    _ = sWord s₁ s₂ l * sWord s₁ s₂ r * (star (sWord s₁ s₂ r) * star (sWord s₁ s₂ l)) := by
        rw [sWord_iso h1 h2 l, mul_one]; simp only [mul_assoc]

private theorem wordWt_pos {w₁ w₂ : ℝ} (hw1 : 0 < w₁) (hw2 : 0 < w₂) (l : List Bool) :
    0 < wordWt w₁ w₂ l := by
  induction l with
  | nil => simp [wordWt]
  | cons b tl ih =>
    change 0 < (if b then w₂ else w₁) * wordWt w₁ w₂ tl
    cases b <;> [exact mul_pos hw1 ih; exact mul_pos hw2 ih]

private theorem wordWt_le_one {w₁ w₂ : ℝ} (hw1 : 0 < w₁) (hw2 : 0 < w₂)
    (hw1_le : w₁ ≤ 1) (hw2_le : w₂ ≤ 1) (l : List Bool) :
    wordWt w₁ w₂ l ≤ 1 := by
  induction l with
  | nil => simp [wordWt]
  | cons b tl ih =>
    change (if b then w₂ else w₁) * wordWt w₁ w₂ tl ≤ 1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      nlinarith only [hw1, hw1_le, ih, wordWt_pos hw1 hw2 tl]
    · simp only [↓reduceIte]
      nlinarith only [hw2, hw2_le, ih, wordWt_pos hw1 hw2 tl]

private theorem wordWt_lt_one_of_ne_nil {w₁ w₂ : ℝ} (hw1 : 0 < w₁) (hw2 : 0 < w₂)
    (hw1_lt : w₁ < 1) (hw2_lt : w₂ < 1) {l : List Bool} (hl : l ≠ []) :
    wordWt w₁ w₂ l < 1 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b tl =>
    change (if b then w₂ else w₁) * wordWt w₁ w₂ tl < 1
    have hle := wordWt_le_one hw1 hw2 hw1_lt.le hw2_lt.le tl
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := mul_le_mul_of_nonneg_left hle hw1.le
      linarith only [this, hw1_lt]
    · simp only [↓reduceIte]
      have := mul_le_mul_of_nonneg_left hle hw2.le
      linarith only [this, hw2_lt]

private theorem wordWt_append (w₁ w₂ : ℝ) (l₁ l₂ : List Bool) :
    wordWt w₁ w₂ (l₁ ++ l₂) = wordWt w₁ w₂ l₁ * wordWt w₁ w₂ l₂ := by
  induction l₁ with
  | nil => simp [wordWt]
  | cons b tl ih =>
    change (if b then w₂ else w₁) * wordWt w₁ w₂ (tl ++ l₂) =
      ((if b then w₂ else w₁) * wordWt w₁ w₂ tl) * wordWt w₁ w₂ l₂
    rw [ih, mul_assoc]

end AlgebraicWords

section OrderedWords

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem ω_diagProj {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hω1 : ω 1 = 1)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (l : List Bool) :
    ω (diagProj s₁ s₂ l) = (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l : ℂ) := by
  have hw₁_eq := posMap_mul_star_self_real ω s₁
  have hw₂_eq := posMap_mul_star_self_real ω s₂
  induction l with
  | nil => simp [diagProj, sWord, wordWt, hω1]
  | cons b tl ih =>
    dsimp only [diagProj]
    change ω ((sgen s₁ s₂ b * sWord s₁ s₂ tl) * star (sgen s₁ s₂ b * sWord s₁ s₂ tl)) =
      (((if b then (ω (s₂ * star s₂)).re else (ω (s₁ * star s₁)).re) *
        wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re tl : ℝ) : ℂ)
    rw [star_mul]
    have hassoc : (sgen s₁ s₂ b * sWord s₁ s₂ tl) * (star (sWord s₁ s₂ tl) * star (sgen s₁ s₂ b)) =
        sgen s₁ s₂ b * diagProj s₁ s₂ tl * star (sgen s₁ s₂ b) := by
      dsimp only [diagProj]; simp only [mul_assoc]
    rw [hassoc]
    cases b <;> simp only [sgen, ↓reduceIte, Bool.false_eq_true]
    · rw [hωc11, ih, hw₁_eq]; push_cast; rfl
    · rw [hωc22, ih, hw₂_eq]; push_cast; rfl

private theorem ω_sgen_left {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hωL1 : ∀ y : A, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁))
    (hωL2 : ∀ y : A, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂))
    (b : Bool) (y : A) :
    ω (sgen s₁ s₂ b * y) =
      ((if b then (ω (s₂ * star s₂)).re else (ω (s₁ * star s₁)).re : ℝ) : ℂ) *
        ω (y * sgen s₁ s₂ b) := by
  have hw₁_eq := posMap_mul_star_self_real ω s₁
  have hw₂_eq := posMap_mul_star_self_real ω s₂
  cases b
  · dsimp only [sgen]
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hωL1, ← hw₁_eq]
  · dsimp only [sgen]
    rw [ite_eq_left rfl, ite_eq_left rfl, hωL2, ← hw₂_eq]

private theorem ω_sWord_rot {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hωL1 : ∀ y : A, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁))
    (hωL2 : ∀ y : A, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂))
    (x y : List Bool) :
    ω (sWord s₁ s₂ x * sWord s₁ s₂ y) =
      (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re x : ℂ) *
        ω (sWord s₁ s₂ y * sWord s₁ s₂ x) := by
  induction x generalizing y with
  | nil => simp [sWord, wordWt]
  | cons b tx ih =>
    change ω ((sgen s₁ s₂ b * sWord s₁ s₂ tx) * sWord s₁ s₂ y) =
      (((if b then (ω (s₂ * star s₂)).re else (ω (s₁ * star s₁)).re) *
        wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re tx : ℝ) : ℂ) *
        ω (sWord s₁ s₂ y * (sgen s₁ s₂ b * sWord s₁ s₂ tx))
    have htx : sWord s₁ s₂ (y ++ [b]) = sWord s₁ s₂ y * sgen s₁ s₂ b := by
      rw [sWord_append]; simp [sWord]
    rw [mul_assoc, ω_sgen_left hωL1 hωL2 b, mul_assoc (sWord s₁ s₂ tx) (sWord s₁ s₂ y) _,
      ← htx, ih (y ++ [b]), htx, mul_assoc]
    push_cast; ring

private theorem ω_sWord_ne_nil {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hw2_lt1 : (ω (s₂ * star s₂)).re < 1)
    (hωL1 : ∀ y : A, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁))
    (hωL2 : ∀ y : A, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂))
    {z : List Bool} (hz : z ≠ []) : ω (sWord s₁ s₂ z) = 0 := by
  have hrot := ω_sWord_rot hωL1 hωL2 z []
  simp only [sWord, List.foldr_nil, mul_one, one_mul] at hrot
  have hsub :
      (1 - (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re z : ℂ)) * ω (sWord s₁ s₂ z) = 0 := by
    calc (1 - (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re z : ℂ)) * ω (sWord s₁ s₂ z)
        = ω (sWord s₁ s₂ z) -
            (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re z : ℂ) * ω (sWord s₁ s₂ z) := by
          ring
      _ = 0 := sub_eq_zero.mpr hrot
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  have hw1_lt1 : (ω (s₁ * star s₁)).re < 1 := lt_trans hw1_lt_w2 hw2_lt1
  have hne : (1 : ℂ) - (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re z : ℂ) ≠ 0 := by
    intro h0
    have h1' : (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re z : ℂ) = 1 :=
      (sub_eq_zero.mp h0).symm
    exact (wordWt_lt_one_of_ne_nil hw1_pos hw2_pos hw1_lt1 hw2_lt1 hz).ne
      (Complex.ofReal_injective (by rw [h1', Complex.ofReal_one]))
  exact (mul_eq_zero.mp hsub).resolve_left hne

private theorem ω_mUnit {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hw2_lt1 : (ω (s₂ * star s₂)).re < 1)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (hωc12 : ∀ y : A, ω (s₁ * y * star s₂) = 0)
    (hωc21 : ∀ y : A, ω (s₂ * y * star s₁) = 0)
    (hωL1 : ∀ y : A, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁))
    (hωL2 : ∀ y : A, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂))
    (u v : List Bool) :
    ω (mUnit s₁ s₂ u v) =
      if u = v then (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re u : ℂ) else 0 := by
  have hw₁_eq := posMap_mul_star_self_real ω s₁
  have hw₂_eq := posMap_mul_star_self_real ω s₂
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [mUnit, sWord, wordWt, hω1]
    | cons b tv =>
      dsimp only [mUnit]
      rw [ite_eq_right (List.cons_ne_nil _ _).symm]
      change ω (1 * star (sWord s₁ s₂ (b :: tv))) = 0
      rw [one_mul, posMap_star_eq,
        ω_sWord_ne_nil hw1_pos hw1_lt_w2 hw2_lt1 hωL1 hωL2 (List.cons_ne_nil _ _), star_zero]
  | cons a tu ih =>
    cases v with
    | nil =>
      dsimp only [mUnit]
      rw [ite_eq_right (List.cons_ne_nil _ _)]
      change ω (sWord s₁ s₂ (a :: tu) * star 1) = 0
      rw [star_one, mul_one]
      exact ω_sWord_ne_nil hw1_pos hw1_lt_w2 hw2_lt1 hωL1 hωL2 (List.cons_ne_nil _ _)
    | cons b tv =>
      dsimp only [mUnit]
      change ω ((sgen s₁ s₂ a * sWord s₁ s₂ tu) * star (sgen s₁ s₂ b * sWord s₁ s₂ tv)) = _
      rw [star_mul]
      have hassoc : (sgen s₁ s₂ a * sWord s₁ s₂ tu) *
            (star (sWord s₁ s₂ tv) * star (sgen s₁ s₂ b)) =
          sgen s₁ s₂ a * mUnit s₁ s₂ tu tv * star (sgen s₁ s₂ b) := by
        dsimp only [mUnit]; simp only [mul_assoc]
      rw [hassoc]
      by_cases hab : a = b
      · subst hab
        have hstep : ω (sgen s₁ s₂ a * mUnit s₁ s₂ tu tv * star (sgen s₁ s₂ a)) =
            ((if a then (ω (s₂ * star s₂)).re else (ω (s₁ * star s₁)).re : ℝ) : ℂ) *
              ω (mUnit s₁ s₂ tu tv) := by
          cases a
          · dsimp only [sgen]
            rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hωc11, ← hw₁_eq]
          · dsimp only [sgen]
            rw [ite_eq_left rfl, ite_eq_left rfl, hωc22, ← hw₂_eq]
        rw [hstep, ih tv]
        by_cases ht : tu = tv
        · subst ht
          rw [ite_eq_left rfl, ite_eq_left rfl]
          change ((if a then (ω (s₂ * star s₂)).re else (ω (s₁ * star s₁)).re : ℝ) : ℂ) *
              (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re tu : ℂ) =
            (((if a then (ω (s₂ * star s₂)).re else (ω (s₁ * star s₁)).re) *
              wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re tu : ℝ) : ℂ)
          push_cast; rfl
        · have hne : a :: tu ≠ a :: tv := fun h ↦ ht (List.cons.inj h).2
          rw [ite_eq_right ht, ite_eq_right hne, mul_zero]
      · have hne : a :: tu ≠ b :: tv := fun h ↦ hab (List.cons.inj h).1
        rw [ite_eq_right hne]
        cases a <;> cases b
        · exact absurd rfl hab
        · exact hωc12 _
        · exact hωc21 _
        · exact absurd rfl hab

end OrderedWords

private def pLen (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then n else n - k.natAbs

private def qLen (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then n - k.natAbs else n

private theorem pqLen_diff {n : ℕ} {k : ℤ} (hk : k.natAbs ≤ n) :
    (pLen n k : ℤ) - (qLen n k : ℤ) = k := by
  dsimp only [pLen, qLen]; split_ifs <;> omega

private theorem pqLen_succ {m : ℕ} {k : ℤ} (hk : k.natAbs ≤ m) :
    pLen (m + 1) k = pLen m k + 1 ∧ qLen (m + 1) k = qLen m k + 1 := by
  dsimp only [pLen, qLen]; split_ifs <;> omega

private def wordsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (wordsOfLen m).map (false :: ·) ++ (wordsOfLen m).map (true :: ·)

private theorem wordsOfLen_mem (m : ℕ) (u : List Bool) :
    u ∈ wordsOfLen m ↔ u.length = m := by
  induction m generalizing u with
  | zero => cases u <;> simp [wordsOfLen]
  | succ m ih =>
    cases u with
    | nil => simp [wordsOfLen]
    | cons b tu => cases b <;> simp [wordsOfLen, ih]

private theorem wordsOfLen_nodup (m : ℕ) : (wordsOfLen m).Nodup := by
  induction m with
  | zero => simp [wordsOfLen]
  | succ m ih =>
    rw [wordsOfLen, List.nodup_append]
    refine ⟨ih.map fun _ _ h ↦ (List.cons.inj h).2, ih.map fun _ _ h ↦ (List.cons.inj h).2, ?_⟩
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    exact Bool.false_ne_true (List.cons.inj hxy).1

private theorem wordsOfLen_length (m : ℕ) : (wordsOfLen m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [wordsOfLen, ih, pow_succ]; ring

private def pairList (p q : ℕ) : List (List Bool × List Bool) :=
  (wordsOfLen p).flatMap fun u ↦ (wordsOfLen q).map fun v ↦ (u, v)

private theorem pairList_mem (p q : ℕ) (x : List Bool × List Bool) :
    x ∈ pairList p q ↔ x.1.length = p ∧ x.2.length = q := by
  rcases x with ⟨u, v⟩
  simp [pairList, wordsOfLen_mem]

private theorem pairList_nodup (p q : ℕ) : (pairList p q).Nodup := by
  dsimp only [pairList]
  rw [List.nodup_flatMap]
  refine ⟨fun u _ ↦ (wordsOfLen_nodup q).map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
  exact (wordsOfLen_nodup p).imp fun {u₁ u₂} hne x hx₁ hx₂ ↦ by
    rcases List.mem_map.mp hx₁ with ⟨v₁, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨v₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private theorem pairList_length (p q : ℕ) : (pairList p q).length = 2 ^ p * 2 ^ q := by
  simp [pairList, List.length_flatMap, wordsOfLen_length]

end CuntzWordFiltration

section HaarSpectralTripleEngine

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private noncomputable def haarEVec (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (l : List Bool) : ω.GNS :=
  (((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l))⁻¹ : ℝ) : ℂ) •
    ω.gnsStarAlgHom (diagProj s₁ s₂ l) (cycVec ω)

private noncomputable def haarPsiVec (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (l : List Bool) : ω.GNS :=
  ((Real.sqrt (ω (s₂ * star s₂)).re : ℝ) : ℂ) • haarEVec s₁ s₂ ω (l ++ [false]) -
    ((Real.sqrt (ω (s₁ * star s₁)).re : ℝ) : ℂ) • haarEVec s₁ s₂ ω (l ++ [true])

private noncomputable def haarQ (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) : ℕ → (ω.GNS →L[ℂ] ω.GNS)
  | 0 => rankOneOp (haarEVec s₁ s₂ ω [])
  | n + 1 => ∑ f : Fin n → Bool, rankOneOp (haarPsiVec s₁ s₂ ω (List.ofFn f))

private noncomputable def haarTerm (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (n : ℕ) : ω.GNS →L[ℂ] ω.GNS :=
  ((((ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re) ^ n : ℝ) : ℂ) • haarQ s₁ s₂ ω n

private noncomputable def haarResolvent (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) : ω.GNS →L[ℂ] ω.GNS :=
  ∑' n : ℕ, haarTerm s₁ s₂ ω n

private theorem haarEVec_self {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (l : List Bool) :
    ⟪haarEVec s₁ s₂ ω l, haarEVec s₁ s₂ ω l⟫_ℂ = 1 := by
  dsimp only [haarEVec]
  rw [inner_smul_left, inner_smul_right, gns_inner_sa_eq ω (diagProj_sa s₁ s₂ l),
    diagProj_idem h1 h2, ω_diagProj hω1 hωc11 hωc22]
  simp only [Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hwt := wordWt_pos hw1_pos hw2_pos l
  have hpos : 0 < Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l) :=
    Real.sqrt_pos.mpr hwt
  have hmul :
      Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l) *
        Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l) =
      wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l :=
    Real.mul_self_sqrt hwt.le
  have hsq :
      (Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l))⁻¹ *
        ((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l))⁻¹ *
          wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l) = 1 := by
    field_simp [hpos.ne']; linarith only [hmul]
  rw [hsq, Complex.ofReal_one]

private theorem haarEVec_orth {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1)
    (h12 : star s₁ * s₂ = 0) (h21 : star s₂ * s₁ = 0)
    {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length) (hne : l₁ ≠ l₂) :
    ⟪haarEVec s₁ s₂ ω l₁, haarEVec s₁ s₂ ω l₂⟫_ℂ = 0 := by
  dsimp only [haarEVec]
  rw [inner_smul_left, inner_smul_right, gns_inner_sa_eq ω (diagProj_sa s₁ s₂ _),
    diagProj_orth_len h1 h2 h12 h21 hlen hne, map_zero, mul_zero, mul_zero]

private theorem haarEVec_prefix_inner {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    {l k : List Bool} (hp : l <+: k) :
    ⟪haarEVec s₁ s₂ ω l, haarEVec s₁ s₂ ω k⟫_ℂ =
      ((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re k) /
        Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l) : ℝ) : ℂ) := by
  dsimp only [haarEVec]
  rw [inner_smul_left, inner_smul_right, gns_inner_sa_eq ω (diagProj_sa s₁ s₂ l),
    diagProj_prefix_mul h1 h2 hp, ω_diagProj hω1 hωc11 hωc22, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hk_wt := wordWt_pos hw1_pos hw2_pos k
  have hl_wt := wordWt_pos hw1_pos hw2_pos l
  have hk : 0 < Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re k) :=
    Real.sqrt_pos.mpr hk_wt
  have hl : 0 < Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l) :=
    Real.sqrt_pos.mpr hl_wt
  have hsq :
      Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re k) *
        Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re k) =
      wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re k :=
    Real.mul_self_sqrt hk_wt.le
  field_simp [hk.ne', hl.ne']
  nlinarith only [hsq]

private theorem haarPsiVec_self {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (l : List Bool) :
    ⟪haarPsiVec s₁ s₂ ω l, haarPsiVec s₁ s₂ ω l⟫_ℂ = 1 := by
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  have hw_sum : (ω (s₁ * star s₁)).re + (ω (s₂ * star s₂)).re = 1 := by
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  dsimp only [haarPsiVec]
  have hne : l ++ [false] ≠ l ++ [true] := by simp
  have hlen : (l ++ [false]).length = (l ++ [true]).length := by simp
  rw [inner_sub_real_l, inner_sub_real_r, inner_sub_real_r,
    haarEVec_self h1 h2 hω1 hw1_pos hw2_pos hωc11 hωc22,
    haarEVec_self h1 h2 hω1 hw1_pos hw2_pos hωc11 hωc22,
    haarEVec_orth h1 h2 h12 h21 hlen hne, haarEVec_orth h1 h2 h12 h21 hlen.symm hne.symm]
  simp only [mul_zero, mul_one, sub_zero, zero_sub, mul_neg, sub_neg_eq_add]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Real.mul_self_sqrt hw2_pos.le, Real.mul_self_sqrt hw1_pos.le, add_comm, hw_sum,
    Complex.ofReal_one]

private theorem haarEVec_orth_psiVec {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    {l m : List Bool} (hlen : l.length ≤ m.length) :
    ⟪haarEVec s₁ s₂ ω l, haarPsiVec s₁ s₂ ω m⟫_ℂ = 0 := by
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  dsimp only [haarPsiVec]
  rw [inner_sub_real_r]
  by_cases hp : l <+: m
  · have hp1 : l <+: m ++ [false] := hp.trans (List.prefix_append m [false])
    have hp2 : l <+: m ++ [true] := hp.trans (List.prefix_append m [true])
    rw [haarEVec_prefix_inner h1 h2 hω1 hw1_pos hw2_pos hωc11 hωc22 hp1,
      haarEVec_prefix_inner h1 h2 hω1 hw1_pos hw2_pos hωc11 hωc22 hp2,
      wordWt_append, wordWt_append]
    have hwf : wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [false] =
        (ω (s₁ * star s₁)).re := by simp [wordWt]
    have hwt' : wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [true] =
        (ω (s₂ * star s₂)).re := by simp [wordWt]
    have hm_nn := (wordWt_pos hw1_pos hw2_pos m).le
    rw [hwf, hwt', Real.sqrt_mul hm_nn, Real.sqrt_mul hm_nn,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    have h0 :
        Real.sqrt (ω (s₂ * star s₂)).re *
          (Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re m) *
            Real.sqrt (ω (s₁ * star s₁)).re /
            Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l)) -
        Real.sqrt (ω (s₁ * star s₁)).re *
          (Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re m) *
            Real.sqrt (ω (s₂ * star s₂)).re /
            Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re l)) = 0 := by ring
    rw [h0, Complex.ofReal_zero]
  · have hnp_ext : ∀ b : Bool, ¬ l <+: m ++ [b] := fun b h ↦ by
      rcases h with ⟨r, hr⟩
      have hl : l = m.take l.length := by
        have := congrArg (List.take l.length) hr
        rw [List.take_left, List.take_append_of_le_length hlen] at this
        exact this
      exact hp ⟨m.drop l.length, by have h := List.take_append_drop l.length m; rwa [← hl] at h⟩
    have hzero : ∀ b : Bool, ⟪haarEVec s₁ s₂ ω l, haarEVec s₁ s₂ ω (m ++ [b])⟫_ℂ = 0 := fun b ↦ by
      dsimp only [haarEVec]
      rw [inner_smul_left, inner_smul_right, gns_inner_sa_eq ω (diagProj_sa s₁ s₂ l),
        diagProj_prefix_zero h1 h2 h12 h21 (by simp; omega) (hnp_ext b),
        map_zero, mul_zero, mul_zero]
    rw [hzero false, hzero true, mul_zero, mul_zero, sub_zero]

private theorem haarPsiVec_orth {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    {l m : List Bool} (hne : l ≠ m) :
    ⟪haarPsiVec s₁ s₂ ω l, haarPsiVec s₁ s₂ ω m⟫_ℂ = 0 := by
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  rcases lt_trichotomy l.length m.length with hlt | heq | hgt
  · change ⟪((Real.sqrt (ω (s₂ * star s₂)).re : ℝ) : ℂ) • haarEVec s₁ s₂ ω (l ++ [false]) -
        ((Real.sqrt (ω (s₁ * star s₁)).re : ℝ) : ℂ) • haarEVec s₁ s₂ ω (l ++ [true]),
        haarPsiVec s₁ s₂ ω m⟫_ℂ = 0
    rw [inner_sub_real_l,
      haarEVec_orth_psiVec h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 (by simp; omega),
      haarEVec_orth_psiVec h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 (by simp; omega)]
    simp
  · dsimp only [haarPsiVec]
    have hlen1 : (l ++ [false]).length = (m ++ [false]).length := by simp [heq]
    have hlen2 : (l ++ [false]).length = (m ++ [true]).length := by simp [heq]
    have hlen3 : (l ++ [true]).length = (m ++ [false]).length := by simp [heq]
    have hlen4 : (l ++ [true]).length = (m ++ [true]).length := by simp [heq]
    have h1' : l ++ [false] ≠ m ++ [false] := fun h ↦ hne (List.append_inj_left' h rfl)
    have h2' : l ++ [false] ≠ m ++ [true] := by simp
    have h3' : l ++ [true] ≠ m ++ [false] := by simp
    have h4' : l ++ [true] ≠ m ++ [true] := fun h ↦ hne (List.append_inj_left' h rfl)
    rw [inner_sub_real_l, inner_sub_real_r, inner_sub_real_r,
      haarEVec_orth h1 h2 h12 h21 hlen1 h1', haarEVec_orth h1 h2 h12 h21 hlen2 h2',
      haarEVec_orth h1 h2 h12 h21 hlen3 h3', haarEVec_orth h1 h2 h12 h21 hlen4 h4']
    simp
  · rw [← inner_conj_symm]
    have h0 : ⟪haarPsiVec s₁ s₂ ω m, haarPsiVec s₁ s₂ ω l⟫_ℂ = 0 := by
      change ⟪((Real.sqrt (ω (s₂ * star s₂)).re : ℝ) : ℂ) • haarEVec s₁ s₂ ω (m ++ [false]) -
          ((Real.sqrt (ω (s₁ * star s₁)).re : ℝ) : ℂ) • haarEVec s₁ s₂ ω (m ++ [true]),
          haarPsiVec s₁ s₂ ω l⟫_ℂ = 0
      rw [inner_sub_real_l,
        haarEVec_orth_psiVec h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 (by simp; omega),
        haarEVec_orth_psiVec h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 (by simp; omega)]
      simp
    rw [h0, map_zero]

private theorem haarQ_sa (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (n : ℕ) :
    IsSelfAdjoint (haarQ s₁ s₂ ω n) := by
  cases n with
  | zero => exact rankOneOp_sa (haarEVec s₁ s₂ ω [])
  | succ n =>
    change star (∑ f : Fin n → Bool, rankOneOp (haarPsiVec s₁ s₂ ω (List.ofFn f))) = _
    rw [star_sum]
    exact Finset.sum_congr rfl fun f _ ↦ (rankOneOp_sa _).star_eq

private theorem haarQ_idem {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (n : ℕ) :
    (haarQ s₁ s₂ ω n).comp (haarQ s₁ s₂ ω n) = haarQ s₁ s₂ ω n := by
  cases n with
  | zero => exact rankOneOp_idem (haarEVec_self h1 h2 hω1 hw1_pos hw2_pos hωc11 hωc22 [])
  | succ n =>
    dsimp only [haarQ]
    ext ξ
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_eq_single f]
    · rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right,
        haarPsiVec_self h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22, mul_one]
    · intro g _ hgf
      have hne : List.ofFn g ≠ List.ofFn f := fun h ↦ hgf (List.ofFn_injective h)
      rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right,
        haarPsiVec_orth h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 hne, mul_zero, zero_smul]
    · intro hf; exact absurd (Finset.mem_univ f) hf

private theorem haarQ_orth {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    {m n : ℕ} (hmn : m ≠ n) :
    (haarQ s₁ s₂ ω m).comp (haarQ s₁ s₂ ω n) = 0 := by
  cases m with
  | zero =>
    cases n with
    | zero => exact absurd rfl hmn
    | succ n =>
      dsimp only [haarQ]
      ext ξ
      simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum, zero_apply]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right,
        haarEVec_orth_psiVec h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 (by simp),
        mul_zero, zero_smul]
  | succ m =>
    cases n with
    | zero =>
      dsimp only [haarQ]
      ext ξ
      simp only [ContinuousLinearMap.comp_apply, sum_apply, zero_apply]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      have h0 : ⟪haarPsiVec s₁ s₂ ω (List.ofFn f), haarEVec s₁ s₂ ω []⟫_ℂ = 0 := by
        rw [← inner_conj_symm,
          haarEVec_orth_psiVec h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 (by simp), map_zero]
      rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right, h0, mul_zero, zero_smul]
    | succ n =>
      dsimp only [haarQ]
      ext ξ
      simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum, zero_apply]
      refine Finset.sum_eq_zero fun f _ ↦ Finset.sum_eq_zero fun g _ ↦ ?_
      have hne : List.ofFn g ≠ List.ofFn f := fun h ↦ by
        have hlen := congrArg List.length h
        simp only [List.length_ofFn] at hlen
        exact hmn (by omega)
      rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right,
        haarPsiVec_orth h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 hne, mul_zero, zero_smul]

private theorem haarQ_norm {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re) (hw2_pos : 0 < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (n : ℕ) :
    ‖haarQ s₁ s₂ ω n‖ = 1 := by
  refine proj_opNorm_eq_one
    (haarQ_idem h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 n) (haarQ_sa s₁ s₂ ω n) fun h0 ↦ ?_
  cases n with
  | zero =>
    have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦
      ⟪haarEVec s₁ s₂ ω [], T (haarEVec s₁ s₂ ω [])⟫_ℂ) h0
    simp only [haarQ, rankOneOp_apply, haarEVec_self h1 h2 hω1 hw1_pos hw2_pos hωc11 hωc22,
      one_smul, zero_apply, inner_zero_right] at h
    exact one_ne_zero h
  | succ n =>
    let f₀ : Fin n → Bool := fun _ ↦ false
    have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦
      ⟪haarPsiVec s₁ s₂ ω (List.ofFn f₀), T (haarPsiVec s₁ s₂ ω (List.ofFn f₀))⟫_ℂ) h0
    simp only [haarQ, sum_apply, zero_apply, inner_zero_right, inner_sum] at h
    rw [Finset.sum_eq_single f₀] at h
    · simp only [rankOneOp_apply, haarPsiVec_self h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22,
        one_smul] at h
      exact one_ne_zero h
    · intro g _ hgf
      have hne : List.ofFn g ≠ List.ofFn f₀ := fun heq ↦ hgf (List.ofFn_injective heq)
      simp only [rankOneOp_apply, haarPsiVec_orth h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 hne,
        zero_smul, inner_zero_right]
    · intro hf; exact absurd (Finset.mem_univ f₀) hf

private theorem haarTerm_summable {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y) :
    Summable (haarTerm s₁ s₂ ω) := by
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  have hr_pos : 0 < (ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re := div_pos hw1_pos hw2_pos
  have hr_lt1 : (ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re < 1 :=
    (div_lt_one hw2_pos).mpr hw1_lt_w2
  have hnorm : ∀ n : ℕ, ‖haarTerm s₁ s₂ ω n‖ =
      ((ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re) ^ n := fun n ↦ by
    dsimp only [haarTerm]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le n),
      haarQ_norm h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 n, mul_one]
  exact Summable.of_norm (by simp_rw [hnorm]; exact summable_geometric_of_lt_one hr_pos.le hr_lt1)

private theorem haarResolvent_sa {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y) :
    IsSelfAdjoint (haarResolvent s₁ s₂ ω) := by
  have hsumm := haarTerm_summable h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22
  have hterm_sa : ∀ n : ℕ, star (haarTerm s₁ s₂ ω n) = haarTerm s₁ s₂ ω n := fun n ↦ by
    dsimp only [haarTerm]
    rw [star_smul, (haarQ_sa s₁ s₂ ω n).star_eq, Complex.star_def, Complex.conj_ofReal]
  have hs1 : HasSum (haarTerm s₁ s₂ ω) (haarResolvent s₁ s₂ ω) := hsumm.hasSum
  have hs2 : HasSum (fun n ↦ star (haarTerm s₁ s₂ ω n)) (star (haarResolvent s₁ s₂ ω)) := by
    rw [HasSum]
    simpa only [Function.comp_def, star_sum] using
      (continuous_star.tendsto (haarResolvent s₁ s₂ ω)).comp hs1
  simp_rw [hterm_sa] at hs2
  exact hs2.unique hs1

private theorem haarResolvent_comp_Q {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (n : ℕ) :
    (haarResolvent s₁ s₂ ω).comp (haarQ s₁ s₂ ω n) =
      ((((ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re) ^ n : ℝ) : ℂ) • haarQ s₁ s₂ ω n := by
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  have hsumm := haarTerm_summable h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22
  have hs1 : HasSum (fun k ↦ (haarTerm s₁ s₂ ω k).comp (haarQ s₁ s₂ ω n))
      ((haarResolvent s₁ s₂ ω).comp (haarQ s₁ s₂ ω n)) :=
    ((ContinuousLinearMap.compL ℂ ω.GNS ω.GNS ω.GNS).flip (haarQ s₁ s₂ ω n)).hasSum hsumm.hasSum
  have hterm_eq : ∀ k : ℕ, (haarTerm s₁ s₂ ω k).comp (haarQ s₁ s₂ ω n) =
      if k = n then
        ((((ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re) ^ n : ℝ) : ℂ) • haarQ s₁ s₂ ω n
      else 0 := fun k ↦ by
    dsimp only [haarTerm]
    rw [ContinuousLinearMap.smul_comp]
    by_cases hkn : k = n
    · subst hkn
      rw [haarQ_idem h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 k, ite_eq_left rfl]
    · rw [haarQ_orth h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 hkn, smul_zero, ite_eq_right hkn]
  simp_rw [hterm_eq] at hs1
  exact hs1.unique (hasSum_ite_eq n _)

private theorem haarResolvent_Q_norm {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (n : ℕ) :
    ‖(haarResolvent s₁ s₂ ω).comp (haarQ s₁ s₂ ω n)‖ =
      ((ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re) ^ n := by
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  have hr_pos : 0 < (ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re := div_pos hw1_pos hw2_pos
  rw [haarResolvent_comp_Q h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22 n,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le n),
    haarQ_norm h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 n, mul_one]

private theorem haarResolvent_not_surj {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y) :
    ¬ Function.Surjective (haarResolvent s₁ s₂ ω) := by
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  let r : ℝ := (ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re
  have hr_pos : 0 < r := div_pos hw1_pos hw2_pos
  have hr_lt1 : r < 1 := (div_lt_one hw2_pos).mpr hw1_lt_w2
  refine not_surjective_of_approx_eig
    (haarResolvent_sa h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22) fun δ hδ ↦ ?_
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
  rcases Metric.tendsto_atTop.mp ht δ hδ with ⟨N, hN⟩
  let f₀ : Fin N → Bool := fun _ ↦ false
  let v : ω.GNS := haarPsiVec s₁ s₂ ω (List.ofFn f₀)
  have hv_self := haarPsiVec_self h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 (List.ofFn f₀)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ * ‖v‖ = 1 := by
      have h := congrArg Complex.re hv_self
      rw [inner_self_eq_norm_sq_to_K] at h; simpa [sq] using h
    nlinarith only [hsq, norm_nonneg v]
  have hQv : haarQ s₁ s₂ ω (N + 1) v = v := by
    dsimp only [haarQ, v]
    rw [sum_apply, Finset.sum_eq_single f₀]
    · rw [rankOneOp_apply, hv_self, one_smul]
    · intro g _ hgf
      have hne : List.ofFn g ≠ List.ofFn f₀ := fun h ↦ hgf (List.ofFn_injective h)
      rw [rankOneOp_apply, haarPsiVec_orth h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 hne,
        zero_smul]
    · intro hf; exact absurd (Finset.mem_univ f₀) hf
  have hRDv : haarResolvent s₁ s₂ ω v = ((r ^ (N + 1) : ℝ) : ℂ) • v := by
    have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T v)
      (haarResolvent_comp_Q h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22 (N + 1))
    rwa [ContinuousLinearMap.comp_apply, smul_apply, hQv] at h
  have hr_small : r ^ (N + 1) < δ := by
    have h := hN (N + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_pos.le _)] at h
  exact ⟨v, r ^ (N + 1), hv_norm, pow_nonneg hr_pos.le _, hr_small, hRDv⟩

private theorem haar_P1_psiVec {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (b : Bool) (tl : List Bool) :
    ω.gnsStarAlgHom (s₁ * star s₁) (haarPsiVec s₁ s₂ ω (b :: tl)) =
      if b then 0 else haarPsiVec s₁ s₂ ω (b :: tl) := by
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  have hP1_eq : s₁ * star s₁ = diagProj s₁ s₂ [false] := by
    simp only [diagProj, sWord, sgen, List.foldr_cons, List.foldr_nil,
      Bool.false_eq_true, ↓reduceIte, mul_one]
  have hP1_eVec : ∀ (c : Bool) (l : List Bool),
      ω.gnsStarAlgHom (s₁ * star s₁) (haarEVec s₁ s₂ ω (c :: l)) =
        if c then 0 else haarEVec s₁ s₂ ω (c :: l) := fun c l ↦ by
    dsimp only [haarEVec]
    rw [map_smul, gns_mul_apply]
    cases c
    · have hmul : (s₁ * star s₁) * diagProj s₁ s₂ (false :: l) = diagProj s₁ s₂ (false :: l) := by
        rw [hP1_eq]
        exact diagProj_prefix_mul h1 h2 (l := [false]) (m := false :: l) ⟨l, rfl⟩
      rw [hmul, ite_eq_right Bool.false_ne_true]
    · have hnp : ¬ [false] <+: true :: l := by
        rintro ⟨r, hr⟩; exact Bool.false_ne_true (List.cons.inj hr).1
      have hmul : (s₁ * star s₁) * diagProj s₁ s₂ (true :: l) = 0 := by
        rw [hP1_eq]
        exact diagProj_prefix_zero h1 h2 h12 h21
          (by simp only [List.length_cons, List.length_nil]; omega) hnp
      rw [hmul, map_zero, zero_apply, smul_zero, ite_eq_left rfl]
  dsimp only [haarPsiVec]
  rw [map_sub, map_smul, map_smul, List.cons_append, List.cons_append, hP1_eVec, hP1_eVec]
  cases b <;> simp

private theorem haar_comm_Q2 {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    (haarQ s₁ s₂ ω 2).comp (ω.gnsStarAlgHom (s₁ * star s₁)) -
      (ω.gnsStarAlgHom (s₁ * star s₁)).comp (haarQ s₁ s₂ ω 2) = 0 := by
  ext ξ
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, zero_apply,
    sub_eq_zero]
  dsimp only [haarQ]
  simp only [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hof : List.ofFn f = f 0 :: List.ofFn (fun i : Fin 0 ↦ f i.succ) := List.ofFn_succ
  rw [rankOneOp_apply, rankOneOp_apply, map_smul, hof, haar_P1_psiVec h1 h2 hsum]
  have hTP1_sa : IsSelfAdjoint (ω.gnsStarAlgHom (s₁ * star s₁)) := by
    change star (ω.gnsStarAlgHom (s₁ * star s₁)) = ω.gnsStarAlgHom (s₁ * star s₁)
    rw [← map_star, star_mul, star_star]
  rw [sa_inner_right hTP1_sa, haar_P1_psiVec h1 h2 hsum]
  cases f 0
  · rw [ite_eq_right Bool.false_ne_true]
  · rw [ite_eq_left rfl, inner_zero_left, zero_smul, smul_zero]

private theorem haar_comm_RD_ne {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y) :
    (haarResolvent s₁ s₂ ω).comp (ω.gnsStarAlgHom (s₁ * star s₁)) -
      (ω.gnsStarAlgHom (s₁ * star s₁)).comp (haarResolvent s₁ s₂ ω) ≠ 0 := by
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  let r : ℝ := (ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re
  have hr_lt1 : r < 1 := (div_lt_one hw2_pos).mpr hw1_lt_w2
  have hRD_sa := haarResolvent_sa h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22
  have hQ0e : haarQ s₁ s₂ ω 0 (haarEVec s₁ s₂ ω []) = haarEVec s₁ s₂ ω [] := by
    dsimp only [haarQ]
    rw [rankOneOp_apply, haarEVec_self h1 h2 hω1 hw1_pos hw2_pos hωc11 hωc22, one_smul]
  have hRDe : haarResolvent s₁ s₂ ω (haarEVec s₁ s₂ ω []) = haarEVec s₁ s₂ ω [] := by
    have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T (haarEVec s₁ s₂ ω []))
      (haarResolvent_comp_Q h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22 0)
    rwa [ContinuousLinearMap.comp_apply, smul_apply, hQ0e, pow_zero, Complex.ofReal_one,
      one_smul] at h
  have hQ1ψ : haarQ s₁ s₂ ω 1 (haarPsiVec s₁ s₂ ω []) = haarPsiVec s₁ s₂ ω [] := by
    dsimp only [haarQ]
    have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [sum_apply, hu, Finset.sum_singleton]
    have hnil : List.ofFn (Fin.elim0 : Fin 0 → Bool) = [] := rfl
    rw [hnil, rankOneOp_apply, haarPsiVec_self h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22, one_smul]
  have hRDψ : haarResolvent s₁ s₂ ω (haarPsiVec s₁ s₂ ω []) = (r : ℂ) • haarPsiVec s₁ s₂ ω [] := by
    have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T (haarPsiVec s₁ s₂ ω []))
      (haarResolvent_comp_Q h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22 1)
    rwa [ContinuousLinearMap.comp_apply, smul_apply, hQ1ψ, pow_one] at h
  have hP1e : ω.gnsStarAlgHom (s₁ * star s₁) (haarEVec s₁ s₂ ω []) =
      ((Real.sqrt (ω (s₁ * star s₁)).re : ℝ) : ℂ) • haarEVec s₁ s₂ ω [false] := by
    have h1' : wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [] = 1 := rfl
    have hf : wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [false] =
        (ω (s₁ * star s₁)).re := by
      simp only [wordWt, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ↓reduceIte, mul_one]
    have hP1_eq : s₁ * star s₁ = diagProj s₁ s₂ [false] := by
      simp only [diagProj, sWord, sgen, List.foldr_cons, List.foldr_nil,
        Bool.false_eq_true, ↓reduceIte, mul_one]
    have hmul_nil : (s₁ * star s₁) * diagProj s₁ s₂ [] = diagProj s₁ s₂ [false] := by
      have hnil : diagProj s₁ s₂ [] = 1 := by
        simp only [diagProj, sWord, List.foldr_nil, star_one, mul_one]
      rw [hnil, mul_one, hP1_eq]
    dsimp only [haarEVec]
    rw [h1', hf, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul,
      gns_mul_apply, hmul_nil, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hw1_pos).ne', Complex.ofReal_one, one_smul]
  have hcross :
      ⟪haarPsiVec s₁ s₂ ω [], ω.gnsStarAlgHom (s₁ * star s₁) (haarEVec s₁ s₂ ω [])⟫_ℂ ≠ 0 := by
    rw [hP1e, inner_smul_right]
    dsimp only [haarPsiVec]
    have hne : ([true] : List Bool) ≠ [false] := fun h ↦
      Bool.false_ne_true (List.cons.inj h).1.symm
    have hlen : ([true] : List Bool).length = ([false] : List Bool).length := rfl
    rw [inner_sub_real_l, List.nil_append, List.nil_append,
      haarEVec_self h1 h2 hω1 hw1_pos hw2_pos hωc11 hωc22,
      haarEVec_orth h1 h2 h12 h21 hlen hne]
    simp only [mul_one, mul_zero, sub_zero]
    rw [← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr
      (mul_pos (Real.sqrt_pos.mpr hw1_pos) (Real.sqrt_pos.mpr hw2_pos)).ne'
  intro h0
  have hvec := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦
    ⟪haarPsiVec s₁ s₂ ω [], S (haarEVec s₁ s₂ ω [])⟫_ℂ) h0
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, zero_apply,
    inner_zero_right, inner_sub_right, sub_eq_zero, sa_inner_right hRD_sa, hRDψ, hRDe,
    inner_smul_left, Complex.conj_ofReal] at hvec
  have hr1 : (r : ℂ) = 1 := mul_right_cancel₀ hcross (by rw [one_mul]; exact hvec)
  exact hr_lt1.ne (Complex.ofReal_injective (by rw [hr1, Complex.ofReal_one]))

/-- Diagonal Haar-wavelet Christensen–Ivan spectral triple construction on the commutative Cantor
subspace of `ω.GNS` for any Cuntz pair `(s₁, s₂)` and asymmetric KMS-like state `ω`. -/
theorem exists_haar_spectral_triple {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y) :
    ∃ Q₀ Q₁ Q₂ R_D : ω.GNS →L[ℂ] ω.GNS,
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
      Q₂.comp (ω.gnsStarAlgHom (s₁ * star s₁)) - (ω.gnsStarAlgHom (s₁ * star s₁)).comp Q₂ = 0 ∧
      (R_D.comp Q₂).comp (ω.gnsStarAlgHom (s₁ * star s₁)) -
        (ω.gnsStarAlgHom (s₁ * star s₁)).comp (R_D.comp Q₂) = 0 ∧
      R_D.comp (ω.gnsStarAlgHom (s₁ * star s₁)) -
        (ω.gnsStarAlgHom (s₁ * star s₁)).comp R_D ≠ 0 := by
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  let r : ℝ := (ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re
  have hr_pos : 0 < r := div_pos hw1_pos hw2_pos
  have hr_lt1 : r < 1 := (div_lt_one hw2_pos).mpr hw1_lt_w2
  have hQ_norm := haarResolvent_Q_norm h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22
  have hcomm_Q2 := haar_comm_Q2 (ω := ω) h1 h2 hsum
  have hcomm_RDQ2 :
      ((haarResolvent s₁ s₂ ω).comp (haarQ s₁ s₂ ω 2)).comp (ω.gnsStarAlgHom (s₁ * star s₁)) -
        (ω.gnsStarAlgHom (s₁ * star s₁)).comp
          ((haarResolvent s₁ s₂ ω).comp (haarQ s₁ s₂ ω 2)) = 0 := by
    rw [haarResolvent_comp_Q h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22 2]
    ext ξ
    have h0 := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T ξ) hcomm_Q2
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, map_smul, zero_apply,
      sub_eq_zero] at h0 ⊢
    rw [h0]
  refine ⟨haarQ s₁ s₂ ω 0, haarQ s₁ s₂ ω 1, haarQ s₁ s₂ ω 2, haarResolvent s₁ s₂ ω,
    haarQ_idem h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 0, haarQ_sa s₁ s₂ ω 0,
    haarQ_idem h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 1, haarQ_sa s₁ s₂ ω 1,
    haarQ_idem h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 2, haarQ_sa s₁ s₂ ω 2,
    haarQ_orth h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 (by decide),
    haarQ_orth h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 (by decide),
    haarQ_orth h1 h2 hsum hω1 hw1_pos hw2_pos hωc11 hωc22 (by decide),
    haarResolvent_sa h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22,
    haarResolvent_not_surj h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22,
    ?_, ?_, ?_, ?_, ?_, ?_, hcomm_Q2, hcomm_RDQ2,
    haar_comm_RD_ne h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hωc22⟩
  · rw [hQ_norm 2]; exact pow_pos hr_pos 2
  · rw [hQ_norm 2, hQ_norm 1]; nlinarith only [hr_pos, hr_lt1]
  · rw [hQ_norm 1, hQ_norm 0, pow_one, pow_zero]; exact hr_lt1
  · rw [hQ_norm 0, pow_zero]
  · rw [hQ_norm 1, pow_one]
  · rw [hQ_norm 2, hQ_norm 1, pow_two, pow_one]

end HaarSpectralTripleEngine

section FullGNSThetaSpectralTripleEngine

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def ThetaKMS (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) : Prop :=
  star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
  ω 1 = 1 ∧
  0 < (ω (s₁ * star s₁)).re ∧
  (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
  (ω (s₂ * star s₂)).re < 1 ∧
  (∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y) ∧
  (∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y) ∧
  (∀ y : A, ω (s₁ * y * star s₂) = 0) ∧
  (∀ y : A, ω (s₂ * y * star s₁) = 0) ∧
  (∀ y : A, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁)) ∧
  (∀ y : A, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂))

private noncomputable def thetaEHat (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (u v : List Bool) : ω.GNS :=
  (((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v))⁻¹ : ℝ) : ℂ) •
    ω.gnsStarAlgHom (mUnit s₁ s₂ u v) (cycVec ω)

private noncomputable def thetaPsiDiag (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (u v : List Bool) : ω.GNS :=
  ((Real.sqrt (ω (s₂ * star s₂)).re : ℝ) : ℂ) •
      thetaEHat s₁ s₂ ω (u ++ [false]) (v ++ [false]) -
    ((Real.sqrt (ω (s₁ * star s₁)).re : ℝ) : ℂ) •
      thetaEHat s₁ s₂ ω (u ++ [true]) (v ++ [true])

private noncomputable def thetaBlock (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ)
    (p : List Bool × List Bool) : List ω.GNS :=
  [thetaPsiDiag s₁ s₂ ω p.1 p.2,
    thetaEHat s₁ s₂ ω (p.1 ++ [false]) (p.2 ++ [true]),
    thetaEHat s₁ s₂ ω (p.1 ++ [true]) (p.2 ++ [false])]

private noncomputable def thetaSliceBasis (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (n : ℕ) (k : ℤ) :
    List ω.GNS :=
  if k.natAbs < n then
    (pairList (pLen (n - 1) k) (qLen (n - 1) k)).flatMap (thetaBlock s₁ s₂ ω)
  else if k.natAbs = n then
    (pairList (pLen n k) (qLen n k)).map fun p ↦ thetaEHat s₁ s₂ ω p.1 p.2
  else
    []

private noncomputable def thetaQ (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (n : ℕ) (k : ℤ) :
    ω.GNS →L[ℂ] ω.GNS :=
  (thetaSliceBasis s₁ s₂ ω n k).foldr (fun v acc ↦ rankOneOp v + acc) 0

private noncomputable def thetaPlevel (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (n : ℕ) (k : ℤ) :
    ω.GNS →L[ℂ] ω.GNS :=
  ∑ m ∈ Finset.Icc k.natAbs n, thetaQ s₁ s₂ ω m k

private noncomputable def thetaQn (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (n : ℕ) : ω.GNS →L[ℂ] ω.GNS :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaQ s₁ s₂ ω n k

private noncomputable def thetaPn (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (N : ℕ) : ω.GNS →L[ℂ] ω.GNS :=
  ∑ n ∈ Finset.range (N + 1), thetaQn s₁ s₂ ω n

private noncomputable def thetaLam (n : ℕ) (k : ℤ) : ℝ :=
  Real.sqrt (1 + (n : ℝ) ^ 2 + (k : ℝ) ^ 2)

private noncomputable def thetaMu (n : ℕ) (k : ℤ) : ℝ :=
  (thetaLam n k)⁻¹

private noncomputable def thetaPartialR (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (M : ℕ) :
    ω.GNS →L[ℂ] ω.GNS :=
  ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k

private theorem thetaMUnit_inner_eq (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (u v a b : List Bool) :
    ⟪ω.gnsStarAlgHom (mUnit s₁ s₂ u v) (cycVec ω),
        ω.gnsStarAlgHom (mUnit s₁ s₂ a b) (cycVec ω)⟫_ℂ =
      ω (sWord s₁ s₂ v * (star (sWord s₁ s₂ u) * sWord s₁ s₂ a) * star (sWord s₁ s₂ b)) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, gns_mul_apply, cycVec_expect]
  dsimp only [mUnit]
  rw [star_mul, star_star]
  congr 1; simp only [mul_assoc]

private theorem thetaMUnit_inner_charge {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {u v a b : List Bool}
    (hne : (u.length : ℤ) - v.length ≠ (a.length : ℤ) - b.length) :
    ⟪ω.gnsStarAlgHom (mUnit s₁ s₂ u v) (cycVec ω),
        ω.gnsStarAlgHom (mUnit s₁ s₂ a b) (cycVec ω)⟫_ℂ = 0 := by
  rcases hK with ⟨h1, h2, hsum, hω1, hw1_pos, hw1_lt_w2, hw2_lt1,
    hωc11, hωc22, hωc12, hωc21, hωL1, hωL2⟩
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  rw [thetaMUnit_inner_eq]
  by_cases h1' : u <+: a
  · rcases h1' with ⟨r, hr⟩
    rw [sWord_star_mul_prefix h1 h2 hr.symm, ← sWord_append]
    change ω (mUnit s₁ s₂ (v ++ r) b) = 0
    rw [ω_mUnit hω1 hw1_pos hw1_lt_w2 hw2_lt1 hωc11 hωc22 hωc12 hωc21 hωL1 hωL2, ite_eq_right]
    intro heq
    have hlen1 := congrArg List.length hr
    have hlen2 := congrArg List.length heq
    simp only [List.length_append] at hlen1 hlen2
    omega
  · by_cases h2' : a <+: u
    · rcases h2' with ⟨r, hr⟩
      rw [sWord_star_mul_prefix_symm h1 h2 hr.symm, mul_assoc, ← star_mul, ← sWord_append]
      change ω (mUnit s₁ s₂ v (b ++ r)) = 0
      rw [ω_mUnit hω1 hw1_pos hw1_lt_w2 hw2_lt1 hωc11 hωc22 hωc12 hωc21 hωL1 hωL2, ite_eq_right]
      intro heq
      have hlen1 := congrArg List.length hr
      have hlen2 := congrArg List.length heq
      simp only [List.length_append] at hlen1 hlen2
      omega
    · rw [sWord_star_mul_incomp h1 h2 h12 h21 h1' h2', mul_zero, zero_mul, map_zero]

private theorem thetaEHat_inner_eq_len {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {u v a b : List Bool}
    (hua : u.length = a.length) (hvb : v.length = b.length) :
    ⟪thetaEHat s₁ s₂ ω u v, thetaEHat s₁ s₂ ω a b⟫_ℂ = if u = a ∧ v = b then 1 else 0 := by
  rcases hK with ⟨h1, h2, hsum, hω1, hw1_pos, hw1_lt_w2, hw2_lt1,
    hωc11, hωc22, hωc12, hωc21, hωL1, hωL2⟩
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  dsimp only [thetaEHat]
  rw [inner_smul_left, inner_smul_right, thetaMUnit_inner_eq,
    sWord_star_mul_eq_len h1 h2 h12 h21 hua, Complex.conj_ofReal]
  by_cases hu : u = a
  · subst hu
    rw [ite_eq_left rfl, mul_one]
    change (((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v))⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re b))⁻¹ : ℝ) : ℂ) *
        ω (mUnit s₁ s₂ v b)) = _
    rw [ω_mUnit hω1 hw1_pos hw1_lt_w2 hw2_lt1 hωc11 hωc22 hωc12 hωc21 hωL1 hωL2]
    by_cases hv : v = b
    · subst hv
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hwt := wordWt_pos hw1_pos hw2_pos v
      have hpos : 0 < Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v) :=
        Real.sqrt_pos.mpr hwt
      have hsq :
          Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v) *
            Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v) =
          wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v :=
        Real.mul_self_sqrt hwt.le
      have h1' :
          (Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v))⁻¹ *
            ((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v))⁻¹ *
              wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v) = 1 := by
        field_simp [hpos.ne']; linarith only [hsq]
      rw [h1', Complex.ofReal_one]
    · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hv h.2), mul_zero, mul_zero]
  · rw [ite_eq_right hu, ite_eq_right (fun h ↦ hu h.1), mul_zero, zero_mul, map_zero, mul_zero,
      mul_zero]

private theorem thetaEHat_refine {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (u v : List Bool) :
    thetaEHat s₁ s₂ ω u v =
      ((Real.sqrt (ω (s₁ * star s₁)).re : ℝ) : ℂ) •
          thetaEHat s₁ s₂ ω (u ++ [false]) (v ++ [false]) +
        ((Real.sqrt (ω (s₂ * star s₂)).re : ℝ) : ℂ) •
          thetaEHat s₁ s₂ ω (u ++ [true]) (v ++ [true]) := by
  rcases hK with ⟨_, _, hsum, _, hw1_pos, hw1_lt_w2, _, _, _, _, _, _, _⟩
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  have hm : mUnit s₁ s₂ u v =
      mUnit s₁ s₂ (u ++ [false]) (v ++ [false]) + mUnit s₁ s₂ (u ++ [true]) (v ++ [true]) := by
    dsimp only [mUnit]
    rw [sWord_append, sWord_append, sWord_append, sWord_append, star_mul, star_mul]
    have hf : sWord s₁ s₂ [false] = s₁ := by simp [sWord, sgen]
    have ht : sWord s₁ s₂ [true] = s₂ := by simp [sWord, sgen]
    rw [hf, ht]
    calc sWord s₁ s₂ u * star (sWord s₁ s₂ v)
        = sWord s₁ s₂ u * (s₁ * star s₁ + s₂ * star s₂) * star (sWord s₁ s₂ v) := by
          rw [hsum, mul_one]
      _ = sWord s₁ s₂ u * s₁ * (star s₁ * star (sWord s₁ s₂ v)) +
            sWord s₁ s₂ u * s₂ * (star s₂ * star (sWord s₁ s₂ v)) := by noncomm_ring
  have hcoeff : ∀ b : Bool,
      (((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v))⁻¹ : ℝ) : ℂ) =
        ((Real.sqrt (if b then (ω (s₂ * star s₂)).re else (ω (s₁ * star s₁)).re) : ℝ) : ℂ) *
          (((Real.sqrt
            (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re (v ++ [b])))⁻¹ : ℝ) : ℂ) := by
    intro b
    rw [← Complex.ofReal_mul]
    congr 1
    have hwb : wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [b] =
        if b then (ω (s₂ * star s₂)).re else (ω (s₁ * star s₁)).re := by simp [wordWt]
    have hv_wt := wordWt_pos hw1_pos hw2_pos v
    rw [wordWt_append, hwb, Real.sqrt_mul hv_wt.le]
    have hv_pos : 0 < Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v) :=
      Real.sqrt_pos.mpr hv_wt
    have hb_pos :
        0 < Real.sqrt (if b then (ω (s₂ * star s₂)).re else (ω (s₁ * star s₁)).re) := by
      cases b <;> [exact Real.sqrt_pos.mpr hw1_pos; exact Real.sqrt_pos.mpr hw2_pos]
    field_simp [hv_pos.ne', hb_pos.ne']
  dsimp only [thetaEHat]
  have hcf := hcoeff false
  have hct := hcoeff true
  simp only [Bool.false_eq_true, ↓reduceIte] at hcf hct
  rw [hm, map_add, add_apply, smul_add]
  congr 1
  · rw [smul_smul, ← hcf]
  · rw [smul_smul, ← hct]

private theorem thetaFlat3_len (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (xs : List (List Bool × List Bool)) :
    (xs.flatMap (thetaBlock s₁ s₂ ω)).length = xs.length * 3 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => simp [List.flatMap_cons, thetaBlock, ih]; omega

private theorem thetaSliceBasis_len_le (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (n : ℕ) (k : ℤ) :
    (thetaSliceBasis s₁ s₂ ω n k).length ≤ 3 * 4 ^ n := by
  dsimp only [thetaSliceBasis]
  split_ifs with hlt heq
  · rw [thetaFlat3_len, pairList_length]
    have hpow : 2 ^ pLen (n - 1) k * 2 ^ qLen (n - 1) k ≤ 4 ^ n := by
      rw [← pow_add]
      have hsum_le : pLen (n - 1) k + qLen (n - 1) k ≤ 2 * n := by
        dsimp only [pLen, qLen]; split_ifs <;> omega
      calc 2 ^ (pLen (n - 1) k + qLen (n - 1) k) ≤ 2 ^ (2 * n) :=
            Nat.pow_le_pow_right (by decide) hsum_le
        _ = 4 ^ n := by rw [pow_mul]; norm_num
    nlinarith only [hpow]
  · rw [List.length_map, pairList_length, ← pow_add]
    have hsum_le : pLen n k + qLen n k ≤ 2 * n := by
      dsimp only [pLen, qLen]; split_ifs <;> omega
    have hpow : 2 ^ (pLen n k + qLen n k) ≤ 4 ^ n := by
      calc 2 ^ (pLen n k + qLen n k) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) hsum_le
        _ = 4 ^ n := by rw [pow_mul]; norm_num
    omega
  · simp

private theorem thetaPsiDiag_inner_psiDiag {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {u₁ v₁ u₂ v₂ : List Bool}
    (hu : u₁.length = u₂.length) (hv : v₁.length = v₂.length) :
    ⟪thetaPsiDiag s₁ s₂ ω u₁ v₁, thetaPsiDiag s₁ s₂ ω u₂ v₂⟫_ℂ =
      if u₁ = u₂ ∧ v₁ = v₂ then 1 else 0 := by
  have hsum := hK.2.2.1
  have hω1 := hK.2.2.2.1
  have hw1_pos := hK.2.2.2.2.1
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hK.2.2.2.2.2.1
  have hw_sum : (ω (s₁ * star s₁)).re + (ω (s₂ * star s₂)).re = 1 := by
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  dsimp only [thetaPsiDiag]
  rw [inner_sub_real_l, inner_sub_real_r, inner_sub_real_r,
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv]),
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv]),
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv]),
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv])]
  have hft : ¬ (u₁ ++ [false] = u₂ ++ [true] ∧ v₁ ++ [false] = v₂ ++ [true]) := fun h ↦ by
    have := congrArg List.getLast? h.1; simp at this
  have htf : ¬ (u₁ ++ [true] = u₂ ++ [false] ∧ v₁ ++ [true] = v₂ ++ [false]) := fun h ↦ by
    have := congrArg List.getLast? h.1; simp at this
  rw [ite_eq_right hft, ite_eq_right htf]
  by_cases h : u₁ = u₂ ∧ v₁ = v₂
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
    simp only [mul_zero, mul_one, sub_zero, zero_sub, mul_neg, sub_neg_eq_add]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Real.mul_self_sqrt hw2_pos.le, Real.mul_self_sqrt hw1_pos.le, add_comm, hw_sum,
      Complex.ofReal_one]
  · have h00 : ¬ (u₁ ++ [false] = u₂ ++ [false] ∧ v₁ ++ [false] = v₂ ++ [false]) := fun h' ↦
      h ⟨List.append_inj_left' h'.1 rfl, List.append_inj_left' h'.2 rfl⟩
    have h11 : ¬ (u₁ ++ [true] = u₂ ++ [true] ∧ v₁ ++ [true] = v₂ ++ [true]) := fun h' ↦
      h ⟨List.append_inj_left' h'.1 rfl, List.append_inj_left' h'.2 rfl⟩
    rw [ite_eq_right h00, ite_eq_right h11, ite_eq_right h]; simp

private theorem thetaPsiDiag_inner_off {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {u₁ v₁ u₂ v₂ : List Bool} {b₁ b₂ : Bool}
    (hu : u₁.length = u₂.length) (hv : v₁.length = v₂.length) (hne : b₁ ≠ b₂) :
    ⟪thetaPsiDiag s₁ s₂ ω u₁ v₁, thetaEHat s₁ s₂ ω (u₂ ++ [b₁]) (v₂ ++ [b₂])⟫_ℂ = 0 := by
  dsimp only [thetaPsiDiag]
  rw [inner_sub_real_l, thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv]),
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv])]
  have h0 : ¬ (u₁ ++ [false] = u₂ ++ [b₁] ∧ v₁ ++ [false] = v₂ ++ [b₂]) := fun h ↦ by
    have ha := congrArg List.getLast? h.1
    have hb := congrArg List.getLast? h.2
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq] at ha hb
    exact hne (ha.symm.trans hb)
  have h1' : ¬ (u₁ ++ [true] = u₂ ++ [b₁] ∧ v₁ ++ [true] = v₂ ++ [b₂]) := fun h ↦ by
    have ha := congrArg List.getLast? h.1
    have hb := congrArg List.getLast? h.2
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq] at ha hb
    exact hne (ha.symm.trans hb)
  rw [ite_eq_right h0, ite_eq_right h1']; simp

private theorem thetaEHat_inner_psiDiag {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {u₁ v₁ u₂ v₂ : List Bool}
    (hu : u₁.length = u₂.length) (hv : v₁.length = v₂.length) :
    ⟪thetaEHat s₁ s₂ ω u₁ v₁, thetaPsiDiag s₁ s₂ ω u₂ v₂⟫_ℂ = 0 := by
  rw [thetaEHat_refine hK u₁ v₁, inner_add_real_l]
  dsimp only [thetaPsiDiag]
  rw [inner_sub_real_r, inner_sub_real_r,
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv]),
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv]),
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv]),
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv])]
  have hft : ¬ (u₁ ++ [false] = u₂ ++ [true] ∧ v₁ ++ [false] = v₂ ++ [true]) := fun h ↦ by
    have := congrArg List.getLast? h.1; simp at this
  have htf : ¬ (u₁ ++ [true] = u₂ ++ [false] ∧ v₁ ++ [true] = v₂ ++ [false]) := fun h ↦ by
    have := congrArg List.getLast? h.1; simp at this
  rw [ite_eq_right hft, ite_eq_right htf]
  by_cases h : u₁ = u₂ ∧ v₁ = v₂
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]; ring
  · have h00 : ¬ (u₁ ++ [false] = u₂ ++ [false] ∧ v₁ ++ [false] = v₂ ++ [false]) := fun h' ↦
      h ⟨List.append_inj_left' h'.1 rfl, List.append_inj_left' h'.2 rfl⟩
    have h11 : ¬ (u₁ ++ [true] = u₂ ++ [true] ∧ v₁ ++ [true] = v₂ ++ [true]) := fun h' ↦
      h ⟨List.append_inj_left' h'.1 rfl, List.append_inj_left' h'.2 rfl⟩
    rw [ite_eq_right h00, ite_eq_right h11]; ring

private theorem thetaEHat_inner_off {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {u₁ v₁ u₂ v₂ : List Bool} {b₁ b₂ : Bool}
    (hu : u₁.length = u₂.length) (hv : v₁.length = v₂.length) (hne : b₁ ≠ b₂) :
    ⟪thetaEHat s₁ s₂ ω u₁ v₁, thetaEHat s₁ s₂ ω (u₂ ++ [b₁]) (v₂ ++ [b₂])⟫_ℂ = 0 := by
  rw [thetaEHat_refine hK u₁ v₁, inner_add_real_l,
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv]),
    thetaEHat_inner_eq_len hK (by simp [hu]) (by simp [hv])]
  have h0 : ¬ (u₁ ++ [false] = u₂ ++ [b₁] ∧ v₁ ++ [false] = v₂ ++ [b₂]) := fun h ↦ by
    have ha := congrArg List.getLast? h.1
    have hb := congrArg List.getLast? h.2
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq] at ha hb
    exact hne (ha.symm.trans hb)
  have h1' : ¬ (u₁ ++ [true] = u₂ ++ [b₁] ∧ v₁ ++ [true] = v₂ ++ [b₂]) := fun h ↦ by
    have ha := congrArg List.getLast? h.1
    have hb := congrArg List.getLast? h.2
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq] at ha hb
    exact hne (ha.symm.trans hb)
  rw [ite_eq_right h0, ite_eq_right h1']; simp

private theorem thetaEHat_orth_sliceBasis_gt {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (d m : ℕ) (k : ℤ) (u v : List Bool)
    (hk : k.natAbs ≤ m) (hu : u.length = pLen m k) (hv : v.length = qLen m k)
    {w : ω.GNS} (hw : w ∈ thetaSliceBasis s₁ s₂ ω (m + 1 + d) k) :
    ⟪thetaEHat s₁ s₂ ω u v, w⟫_ℂ = 0 := by
  induction d generalizing m u v with
  | zero =>
    have hlt : k.natAbs < m + 1 := by omega
    dsimp only [thetaSliceBasis] at hw
    rw [ite_eq_left hlt] at hw
    have hm_eq : m + 1 - 1 = m := by omega
    rw [hm_eq] at hw
    rcases List.mem_flatMap.mp hw with ⟨⟨a, b⟩, hab, hw'⟩
    rcases (pairList_mem (pLen m k) (qLen m k) (a, b)).mp hab with ⟨ha, hb⟩
    simp only [thetaBlock, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact thetaEHat_inner_psiDiag hK (hu.trans ha.symm) (hv.trans hb.symm)
    · exact thetaEHat_inner_off hK (hu.trans ha.symm) (hv.trans hb.symm) Bool.false_ne_true
    · exact thetaEHat_inner_off hK (hu.trans ha.symm) (hv.trans hb.symm) Bool.false_ne_true.symm
  | succ d ih =>
    have hsucc := pqLen_succ hk
    have hrew : m + 1 + (d + 1) = (m + 1) + 1 + d := by omega
    rw [hrew] at hw
    rw [thetaEHat_refine hK u v, inner_add_real_l,
      ih (m + 1) (u ++ [false]) (v ++ [false]) (by omega)
        (by simp [hu, hsucc.1]) (by simp [hv, hsucc.2]) hw,
      ih (m + 1) (u ++ [true]) (v ++ [true]) (by omega)
        (by simp [hu, hsucc.1]) (by simp [hv, hsucc.2]) hw]
    simp

private theorem thetaSliceBasis_charge_orth {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {n n' : ℕ} {k k' : ℤ} (hkk : k ≠ k')
    {v w : ω.GNS} (hv : v ∈ thetaSliceBasis s₁ s₂ ω n k) (hw : w ∈ thetaSliceBasis s₁ s₂ ω n' k') :
    ⟪v, w⟫_ℂ = 0 := by
  have heHat_charge : ∀ {u₁ v₁ u₂ v₂ : List Bool},
      (u₁.length : ℤ) - v₁.length ≠ (u₂.length : ℤ) - v₂.length →
      ⟪thetaEHat s₁ s₂ ω u₁ v₁, thetaEHat s₁ s₂ ω u₂ v₂⟫_ℂ = 0 := fun hne ↦ by
    dsimp only [thetaEHat]
    rw [inner_smul_left, inner_smul_right, thetaMUnit_inner_charge hK hne, mul_zero, mul_zero]
  have hmem_span : ∀ (m : ℕ) (j : ℤ) (z : ω.GNS), z ∈ thetaSliceBasis s₁ s₂ ω m j →
      (∃ u v' : List Bool, (u.length : ℤ) - v'.length = j ∧ z = thetaEHat s₁ s₂ ω u v') ∨
      (∃ u v' : List Bool, (u.length : ℤ) - v'.length = j ∧ z = thetaPsiDiag s₁ s₂ ω u v') := by
    intro m j z hz
    dsimp only [thetaSliceBasis] at hz
    split_ifs at hz with hlt heq
    · rcases List.mem_flatMap.mp hz with ⟨⟨a, b⟩, hab, hz'⟩
      rcases (pairList_mem _ _ _).mp hab with ⟨ha, hb⟩
      have hdiff : (a.length : ℤ) - b.length = j := by rw [ha, hb]; exact pqLen_diff (by omega)
      simp only [thetaBlock, List.mem_cons, List.not_mem_nil, or_false] at hz'
      rcases hz' with rfl | rfl | rfl
      · exact Or.inr ⟨a, b, hdiff, rfl⟩
      · exact Or.inl ⟨a ++ [false], b ++ [true], by simp; omega, rfl⟩
      · exact Or.inl ⟨a ++ [true], b ++ [false], by simp; omega, rfl⟩
    · rcases List.mem_map.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
      rcases (pairList_mem _ _ _).mp hab with ⟨ha, hb⟩
      exact Or.inl ⟨a, b, by rw [ha, hb]; exact pqLen_diff (by omega), rfl⟩
    · simp at hz
  rcases hmem_span n k v hv with ⟨u₁, v₁, h1', rfl⟩ | ⟨u₁, v₁, h1', rfl⟩ <;>
  rcases hmem_span n' k' w hw with ⟨u₂, v₂, h2', rfl⟩ | ⟨u₂, v₂, h2', rfl⟩
  · exact heHat_charge (by omega)
  · dsimp only [thetaPsiDiag]
    rw [inner_sub_real_r, heHat_charge (by simp; omega), heHat_charge (by simp; omega)]; simp
  · dsimp only [thetaPsiDiag]
    rw [inner_sub_real_l, heHat_charge (by simp; omega), heHat_charge (by simp; omega)]; simp
  · dsimp only [thetaPsiDiag]
    rw [inner_sub_real_l, inner_sub_real_r, inner_sub_real_r,
      heHat_charge (by simp; omega), heHat_charge (by simp; omega),
      heHat_charge (by simp; omega), heHat_charge (by simp; omega)]; simp

private theorem thetaSliceBasis_orth_pair {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {n n' : ℕ} {k k' : ℤ} (hne : (n, k) ≠ (n', k'))
    {v w : ω.GNS} (hv : v ∈ thetaSliceBasis s₁ s₂ ω n k) (hw : w ∈ thetaSliceBasis s₁ s₂ ω n' k') :
    ⟪v, w⟫_ℂ = 0 := by
  have hlt_case : ∀ {m m' : ℕ} {j : ℤ}, m < m' →
      ∀ x ∈ thetaSliceBasis s₁ s₂ ω m j, ∀ y ∈ thetaSliceBasis s₁ s₂ ω m' j, ⟪x, y⟫_ℂ = 0 := by
    intro m m' j hlt x hx y hy
    obtain ⟨d, rfl⟩ : ∃ d, m' = m + 1 + d := ⟨m' - m - 1, by omega⟩
    dsimp only [thetaSliceBasis] at hx
    split_ifs at hx with hlt0 heq0
    · rcases List.mem_flatMap.mp hx with ⟨⟨a, b⟩, hab, hx'⟩
      rcases (pairList_mem _ _ _).mp hab with ⟨ha, hb⟩
      have hsucc := pqLen_succ (m := m - 1) (k := j) (by omega)
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at hsucc
      simp only [thetaBlock, List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl
      · dsimp only [thetaPsiDiag]
        rw [inner_sub_real_l,
          thetaEHat_orth_sliceBasis_gt hK d m j (a ++ [false]) (b ++ [false]) (by omega)
            (by simp [ha, hsucc.1]) (by simp [hb, hsucc.2]) hy,
          thetaEHat_orth_sliceBasis_gt hK d m j (a ++ [true]) (b ++ [true]) (by omega)
            (by simp [ha, hsucc.1]) (by simp [hb, hsucc.2]) hy]
        simp
      · exact thetaEHat_orth_sliceBasis_gt hK d m j (a ++ [false]) (b ++ [true]) (by omega)
          (by simp [ha, hsucc.1]) (by simp [hb, hsucc.2]) hy
      · exact thetaEHat_orth_sliceBasis_gt hK d m j (a ++ [true]) (b ++ [false]) (by omega)
          (by simp [ha, hsucc.1]) (by simp [hb, hsucc.2]) hy
    · rcases List.mem_map.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
      rcases (pairList_mem _ _ _).mp hab with ⟨ha, hb⟩
      exact thetaEHat_orth_sliceBasis_gt hK d m j a b (by omega) ha hb hy
    · simp at hx
  by_cases hkk : k = k'
  · subst hkk
    have hnn : n ≠ n' := fun h ↦ hne (Prod.ext h rfl)
    rcases lt_or_gt_of_ne hnn with hlt | hgt
    · exact hlt_case hlt v hv w hw
    · rw [← inner_conj_symm, hlt_case hgt w hw v hv, map_zero]
  · exact thetaSliceBasis_charge_orth hK hkk hv hw

private theorem thetaFlat3_getElem (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ)
    (xs : List (List Bool × List Bool)) (i : ℕ)
    (hi : i < (xs.flatMap (thetaBlock s₁ s₂ ω)).length) :
    (xs.flatMap (thetaBlock s₁ s₂ ω))[i]'hi =
      (thetaBlock s₁ s₂ ω (xs[i / 3]'(by
        have hxl := thetaFlat3_len s₁ s₂ ω xs; omega)))[i % 3]'(by simp [thetaBlock]; omega) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    change (thetaBlock s₁ s₂ ω hd ++ tl.flatMap (thetaBlock s₁ s₂ ω))[i]'hi = _
    by_cases h3 : i < 3
    · rw [List.getElem_append_left (by simpa [thetaBlock] using h3)]
      have hd0 : i / 3 = 0 := Nat.div_eq_of_lt h3
      have hm : i % 3 = i := Nat.mod_eq_of_lt h3
      simp [hd0, hm]
    · rw [List.getElem_append_right (by simpa [thetaBlock] using Nat.le_of_not_lt h3)]
      have hf3 : (thetaBlock s₁ s₂ ω hd).length = 3 := rfl
      simp only [hf3]
      have hi' : i - 3 < (tl.flatMap (thetaBlock s₁ s₂ ω)).length := by
        have hfl : (thetaBlock s₁ s₂ ω hd ++ tl.flatMap (thetaBlock s₁ s₂ ω)).length =
            3 + (tl.flatMap (thetaBlock s₁ s₂ ω)).length := by rw [List.length_append, hf3]
        change i < (thetaBlock s₁ s₂ ω hd ++ tl.flatMap (thetaBlock s₁ s₂ ω)).length at hi
        omega
      rw [ih (i - 3) hi']
      have hdiv : i / 3 = (i - 3) / 3 + 1 := by omega
      have hmod : i % 3 = (i - 3) % 3 := by omega
      simp [hdiv, hmod]

private theorem thetaBlock_inner {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    {p q : ℕ} {x y : List Bool × List Bool} (a b : Fin 3)
    (hx1 : x.1.length = p) (hx2 : x.2.length = q) (hy1 : y.1.length = p) (hy2 : y.2.length = q) :
    ⟪(thetaBlock s₁ s₂ ω x)[a.1]'(by simp [thetaBlock]),
        (thetaBlock s₁ s₂ ω y)[b.1]'(by simp [thetaBlock])⟫_ℂ =
      if x = y ∧ a = b then 1 else 0 := by
  rcases x with ⟨u₁, v₁⟩
  rcases y with ⟨u₂, v₂⟩
  have hft : ¬ (u₁ ++ [false] = u₂ ++ [true] ∧ v₁ ++ [true] = v₂ ++ [false]) := fun h ↦ by
    have := congrArg List.getLast? h.1; simp at this
  have htf : ¬ (u₁ ++ [true] = u₂ ++ [false] ∧ v₁ ++ [false] = v₂ ++ [true]) := fun h ↦ by
    have := congrArg List.getLast? h.1; simp at this
  fin_cases a <;> fin_cases b <;> simp only [thetaBlock, List.getElem_cons_zero,
    List.getElem_cons_succ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [thetaPsiDiag_inner_psiDiag hK (hx1.trans hy1.symm) (hx2.trans hy2.symm)]
    simp only [Prod.mk.injEq, and_true]
  · rw [thetaPsiDiag_inner_off hK (hx1.trans hy1.symm) (hx2.trans hy2.symm) Bool.false_ne_true]
    exact (ite_eq_right (fun h : _ ∧ _ ↦ absurd h.2 (by decide))).symm
  · rw [thetaPsiDiag_inner_off hK (hx1.trans hy1.symm) (hx2.trans hy2.symm)
      Bool.false_ne_true.symm]
    exact (ite_eq_right (fun h : _ ∧ _ ↦ absurd h.2 (by decide))).symm
  · rw [← inner_conj_symm,
      thetaPsiDiag_inner_off hK (hy1.trans hx1.symm) (hy2.trans hx2.symm) Bool.false_ne_true,
      map_zero]
    exact (ite_eq_right (fun h : _ ∧ _ ↦ absurd h.2 (by decide))).symm
  · rw [thetaEHat_inner_eq_len hK (by simp [hx1, hy1]) (by simp [hx2, hy2])]
    by_cases h : u₁ = u₂ ∧ v₁ = v₂
    · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    · have h' : ¬ (u₁ ++ [false] = u₂ ++ [false] ∧ v₁ ++ [true] = v₂ ++ [true]) := fun h'' ↦
        h ⟨List.append_inj_left' h''.1 rfl, List.append_inj_left' h''.2 rfl⟩
      rw [ite_eq_right h',
        ite_eq_right (fun h'' : _ ∧ _ ↦ h ⟨(Prod.mk.inj h''.1).1, (Prod.mk.inj h''.1).2⟩)]
  · rw [thetaEHat_inner_eq_len hK (by simp [hx1, hy1]) (by simp [hx2, hy2]), ite_eq_right hft]
    exact (ite_eq_right (fun h : _ ∧ _ ↦ absurd h.2 (by decide))).symm
  · rw [← inner_conj_symm,
      thetaPsiDiag_inner_off hK (hy1.trans hx1.symm) (hy2.trans hx2.symm) Bool.false_ne_true.symm,
      map_zero]
    exact (ite_eq_right (fun h : _ ∧ _ ↦ absurd h.2 (by decide))).symm
  · rw [thetaEHat_inner_eq_len hK (by simp [hx1, hy1]) (by simp [hx2, hy2]), ite_eq_right htf]
    exact (ite_eq_right (fun h : _ ∧ _ ↦ absurd h.2 (by decide))).symm
  · rw [thetaEHat_inner_eq_len hK (by simp [hx1, hy1]) (by simp [hx2, hy2])]
    by_cases h : u₁ = u₂ ∧ v₁ = v₂
    · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    · have h' : ¬ (u₁ ++ [true] = u₂ ++ [true] ∧ v₁ ++ [false] = v₂ ++ [false]) := fun h'' ↦
        h ⟨List.append_inj_left' h''.1 rfl, List.append_inj_left' h''.2 rfl⟩
      rw [ite_eq_right h',
        ite_eq_right (fun h'' : _ ∧ _ ↦ h ⟨(Prod.mk.inj h''.1).1, (Prod.mk.inj h''.1).2⟩)]

private theorem thetaSliceBasis_onb {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (n : ℕ) (k : ℤ) :
    (∀ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
      ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, (thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2⟫_ℂ = 1) ∧
    (∀ i j : Fin (thetaSliceBasis s₁ s₂ ω n k).length, i ≠ j →
      ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, (thetaSliceBasis s₁ s₂ ω n k)[j.1]'j.2⟫_ℂ = 0) := by
  have hfrom_pairs : ∀ (p q : ℕ),
      let L := (pairList p q).flatMap (thetaBlock s₁ s₂ ω)
      (∀ i : Fin L.length, ⟪L[i.1]'i.2, L[i.1]'i.2⟫_ℂ = 1) ∧
      (∀ i j : Fin L.length, i ≠ j → ⟪L[i.1]'i.2, L[j.1]'j.2⟫_ℂ = 0) := by
    intro p q
    let ps := pairList p q
    have hL_len : (ps.flatMap (thetaBlock s₁ s₂ ω)).length = ps.length * 3 :=
      thetaFlat3_len s₁ s₂ ω ps
    have hpair_mem : ∀ idx (hidx : idx < ps.length),
        (ps[idx]'hidx).1.length = p ∧ (ps[idx]'hidx).2.length = q := fun idx hidx ↦
      (pairList_mem p q (ps[idx]'hidx)).mp (List.getElem_mem hidx)
    constructor
    · intro ⟨i, hi⟩
      change ⟪(ps.flatMap (thetaBlock s₁ s₂ ω))[i]'hi,
        (ps.flatMap (thetaBlock s₁ s₂ ω))[i]'hi⟫_ℂ = 1
      rw [thetaFlat3_getElem s₁ s₂ ω ps i hi]
      have hidx : i / 3 < ps.length := by rw [hL_len] at hi; omega
      have hm := hpair_mem (i / 3) hidx
      simpa using thetaBlock_inner hK
        (x := ps[i / 3]'hidx) (y := ps[i / 3]'hidx)
        ⟨i % 3, Nat.mod_lt _ (by decide)⟩ ⟨i % 3, Nat.mod_lt _ (by decide)⟩
        hm.1 hm.2 hm.1 hm.2
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change ⟪(ps.flatMap (thetaBlock s₁ s₂ ω))[i]'hi,
        (ps.flatMap (thetaBlock s₁ s₂ ω))[j]'hj⟫_ℂ = 0
      rw [thetaFlat3_getElem s₁ s₂ ω ps i hi, thetaFlat3_getElem s₁ s₂ ω ps j hj]
      have hi' : i / 3 < ps.length := by rw [hL_len] at hi; omega
      have hj' : j / 3 < ps.length := by rw [hL_len] at hj; omega
      have hmi := hpair_mem (i / 3) hi'
      have hmj := hpair_mem (j / 3) hj'
      rw [thetaBlock_inner hK (x := ps[i / 3]'hi') (y := ps[j / 3]'hj')
        ⟨i % 3, Nat.mod_lt _ (by decide)⟩ ⟨j % 3, Nat.mod_lt _ (by decide)⟩
        hmi.1 hmi.2 hmj.1 hmj.2, ite_eq_right]
      rintro ⟨hp_eq, hmod_eq⟩
      have hdiv_eq : i / 3 = j / 3 :=
        (List.Nodup.getElem_inj_iff (pairList_nodup p q)).mp hp_eq
      have hm_eq : i % 3 = j % 3 := Fin.mk.inj hmod_eq
      have hi_dm := Nat.div_add_mod i 3
      have hj_dm := Nat.div_add_mod j 3
      have hij_val : i = j := by omega
      exact hij (Fin.ext hij_val)
  have hslice_cases :
      (∃ p q, thetaSliceBasis s₁ s₂ ω n k = (pairList p q).flatMap (thetaBlock s₁ s₂ ω)) ∨
      (∃ p q, thetaSliceBasis s₁ s₂ ω n k = (pairList p q).map fun x ↦ thetaEHat s₁ s₂ ω x.1 x.2) ∨
      thetaSliceBasis s₁ s₂ ω n k = [] := by
    dsimp only [thetaSliceBasis]
    split_ifs
    · exact Or.inl ⟨pLen (n - 1) k, qLen (n - 1) k, rfl⟩
    · exact Or.inr (Or.inl ⟨pLen n k, qLen n k, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have hslice_aux : ∀ L : List ω.GNS,
      ((∃ p q, L = (pairList p q).flatMap (thetaBlock s₁ s₂ ω)) ∨
        (∃ p q, L = (pairList p q).map fun x ↦ thetaEHat s₁ s₂ ω x.1 x.2) ∨
        L = []) →
      (∀ i : Fin L.length, ⟪L[i.1]'i.2, L[i.1]'i.2⟫_ℂ = 1) ∧
      (∀ i j : Fin L.length, i ≠ j → ⟪L[i.1]'i.2, L[j.1]'j.2⟫_ℂ = 0) := by
    rintro L (⟨p, q, rfl⟩ | ⟨p, q, rfl⟩ | rfl)
    · exact hfrom_pairs p q
    · let ps := pairList p q
      constructor
      · intro ⟨i, hi⟩
        have hi' : i < ps.length := by simpa using hi
        change ⟪(ps.map fun x ↦ thetaEHat s₁ s₂ ω x.1 x.2)[i]'hi,
          (ps.map fun x ↦ thetaEHat s₁ s₂ ω x.1 x.2)[i]'hi⟫_ℂ = 1
        rw [List.getElem_map]
        simpa using thetaEHat_inner_eq_len hK (u := (ps[i]'hi').1) (v := (ps[i]'hi').2)
          (a := (ps[i]'hi').1) (b := (ps[i]'hi').2) rfl rfl
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        have hi' : i < ps.length := by simpa using hi
        have hj' : j < ps.length := by simpa using hj
        change ⟪(ps.map fun x ↦ thetaEHat s₁ s₂ ω x.1 x.2)[i]'hi,
          (ps.map fun x ↦ thetaEHat s₁ s₂ ω x.1 x.2)[j]'hj⟫_ℂ = 0
        rw [List.getElem_map, List.getElem_map]
        have hmi := (pairList_mem p q (ps[i]'hi')).mp (List.getElem_mem hi')
        have hmj := (pairList_mem p q (ps[j]'hj')).mp (List.getElem_mem hj')
        rw [thetaEHat_inner_eq_len hK (hmi.1.trans hmj.1.symm) (hmi.2.trans hmj.2.symm),
          ite_eq_right]
        rintro ⟨h1', h2'⟩
        have heq_p : ps[i]'hi' = ps[j]'hj' := Prod.ext h1' h2'
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff (pairList_nodup p q)).mp heq_p))
    · exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  exact hslice_aux (thetaSliceBasis s₁ s₂ ω n k) hslice_cases

private theorem thetaQ_apply (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (n : ℕ) (k : ℤ) (ξ : ω.GNS) :
    thetaQ s₁ s₂ ω n k ξ = ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
      ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, ξ⟫_ℂ •
        (thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2 := by
  have hfold : ∀ (L : List ω.GNS),
      (L.foldr (fun v acc ↦ rankOneOp v + acc) (0 : ω.GNS →L[ℂ] ω.GNS)) ξ =
        ∑ i : Fin L.length, ⟪L[i.1]'i.2, ξ⟫_ℂ • L[i.1]'i.2 := by
    intro L
    induction L with
    | nil => simp
    | cons hd tl ih =>
      rw [List.foldr_cons, add_apply, rankOneOp_apply, ih]
      simpa only [List.length_cons, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ] using
        (Fin.sum_univ_succ (n := tl.length)
          (f := fun i : Fin (hd :: tl).length ↦
            ⟪(hd :: tl)[i.1]'i.2, ξ⟫_ℂ • (hd :: tl)[i.1]'i.2)).symm
  exact hfold (thetaSliceBasis s₁ s₂ ω n k)

private theorem thetaQ_sa (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (n : ℕ) (k : ℤ) :
    IsSelfAdjoint (thetaQ s₁ s₂ ω n k) := by
  have hfold : ∀ (L : List ω.GNS),
      IsSelfAdjoint (L.foldr (fun v acc ↦ rankOneOp v + acc) (0 : ω.GNS →L[ℂ] ω.GNS)) := by
    intro L
    induction L with
    | nil => exact IsSelfAdjoint.zero _
    | cons hd tl ih => exact (rankOneOp_sa hd).add ih
  exact hfold (thetaSliceBasis s₁ s₂ ω n k)

private theorem thetaQ_idem {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (n : ℕ) (k : ℤ) :
    (thetaQ s₁ s₂ ω n k).comp (thetaQ s₁ s₂ ω n k) = thetaQ s₁ s₂ ω n k := by
  rcases thetaSliceBasis_onb hK n k with ⟨hself, horth⟩
  ext ξ
  rw [ContinuousLinearMap.comp_apply, thetaQ_apply, thetaQ_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, hself i, mul_one]
  · intro j _ hji; rw [inner_smul_right, horth i j hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem thetaQ_orth {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {n n' : ℕ} {k k' : ℤ} (hne : (n, k) ≠ (n', k')) :
    (thetaQ s₁ s₂ ω n k).comp (thetaQ s₁ s₂ ω n' k') = 0 := by
  ext ξ
  rw [ContinuousLinearMap.comp_apply, thetaQ_apply, thetaQ_apply, zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
      ∑ j : Fin (thetaSliceBasis s₁ s₂ ω n' k').length,
        ⟪(thetaSliceBasis s₁ s₂ ω n' k')[j.1]'j.2, ξ⟫_ℂ •
          (thetaSliceBasis s₁ s₂ ω n' k')[j.1]'j.2⟫_ℂ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right,
      thetaSliceBasis_orth_pair hK hne (List.getElem_mem i.2) (List.getElem_mem j.2), mul_zero]
  rw [h0, zero_smul]

private theorem thetaQ_fixes_basis {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (n : ℕ) (k : ℤ) (i : Fin (thetaSliceBasis s₁ s₂ ω n k).length) :
    thetaQ s₁ s₂ ω n k ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2) =
      (thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2 := by
  rcases thetaSliceBasis_onb hK n k with ⟨hself, horth⟩
  rw [thetaQ_apply, Finset.sum_eq_single i]
  · rw [hself i, one_smul]
  · intro j _ hji; rw [horth j i hji, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem thetaQ_fixes_mem {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (n : ℕ) (k : ℤ) {v : ω.GNS} (hv : v ∈ thetaSliceBasis s₁ s₂ ω n k) :
    thetaQ s₁ s₂ ω n k v = v := by
  rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
  exact thetaQ_fixes_basis hK n k ⟨i, hi⟩

private theorem thetaQ_norm {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {n : ℕ} {k : ℤ} (hk : k.natAbs ≤ n) :
    ‖thetaQ s₁ s₂ ω n k‖ = 1 := by
  refine proj_opNorm_eq_one (thetaQ_idem hK n k) (thetaQ_sa s₁ s₂ ω n k) fun h0 ↦ ?_
  have hnonempty : (thetaSliceBasis s₁ s₂ ω n k).length ≠ 0 := by
    dsimp only [thetaSliceBasis]
    split_ifs with hlt heq
    · rw [thetaFlat3_len, pairList_length]; positivity
    · rw [List.length_map, pairList_length]; positivity
    · omega
  have hpos : 0 < (thetaSliceBasis s₁ s₂ ω n k).length := Nat.pos_of_ne_zero hnonempty
  let i₀ : Fin (thetaSliceBasis s₁ s₂ ω n k).length := ⟨0, hpos⟩
  have hv := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦
    ⟪(thetaSliceBasis s₁ s₂ ω n k)[i₀.1]'i₀.2,
      T ((thetaSliceBasis s₁ s₂ ω n k)[i₀.1]'i₀.2)⟫_ℂ) h0
  rw [thetaQ_fixes_basis hK n k i₀, (thetaSliceBasis_onb hK n k).1 i₀,
    zero_apply, inner_zero_right] at hv
  exact one_ne_zero hv

private theorem thetaPlevel_fixes_eHat {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (d : ℕ) (k : ℤ) (u v : List Bool)
    (hu : u.length = pLen (k.natAbs + d) k) (hv : v.length = qLen (k.natAbs + d) k) :
    thetaPlevel s₁ s₂ ω (k.natAbs + d) k (thetaEHat s₁ s₂ ω u v) = thetaEHat s₁ s₂ ω u v := by
  have hsum := hK.2.2.1
  have hω1 := hK.2.2.2.1
  have hw1_pos := hK.2.2.2.2.1
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hK.2.2.2.2.2.1
  have hw_sum : (ω (s₁ * star s₁)).re + (ω (s₂ * star s₂)).re = 1 := by
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  induction d generalizing u v with
  | zero =>
    dsimp only [thetaPlevel]
    rw [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
    refine thetaQ_fixes_mem hK k.natAbs k ?_
    dsimp only [thetaSliceBasis]
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    exact List.mem_map.mpr ⟨(u, v), (pairList_mem _ _ _).mpr ⟨hu, hv⟩, rfl⟩
  | succ d ih =>
    have hm_ge : k.natAbs ≤ k.natAbs + d := Nat.le_add_right _ _
    have hsucc := pqLen_succ hm_ge
    have hadd : k.natAbs + (d + 1) = (k.natAbs + d) + 1 := by omega
    rw [hadd] at hu hv ⊢
    have hsplit : thetaPlevel s₁ s₂ ω (k.natAbs + d + 1) k =
        thetaPlevel s₁ s₂ ω (k.natAbs + d) k + thetaQ s₁ s₂ ω (k.natAbs + d + 1) k := by
      dsimp only [thetaPlevel]; rw [← Finset.sum_Icc_succ_top (by omega)]
    rw [hsplit, add_apply]
    have hu_ne : u ≠ [] := fun h0 ↦ by rw [h0] at hu; simp [hsucc.1] at hu
    have hv_ne : v ≠ [] := fun h0 ↦ by rw [h0] at hv; simp [hsucc.2] at hv
    rcases List.eq_nil_or_concat u with rfl | ⟨u', b₁, rfl⟩
    · exact absurd rfl hu_ne
    rcases List.eq_nil_or_concat v with rfl | ⟨v', b₂, rfl⟩
    · exact absurd rfl hv_ne
    rw [List.concat_eq_append] at hu ⊢
    rw [List.concat_eq_append] at hv ⊢
    have hu' : u'.length = pLen (k.natAbs + d) k := by simp [hsucc.1] at hu; omega
    have hv' : v'.length = qLen (k.natAbs + d) k := by simp [hsucc.2] at hv; omega
    have hmem_pair : (u', v') ∈ pairList (pLen (k.natAbs + d) k) (qLen (k.natAbs + d) k) :=
      (pairList_mem _ _ _).mpr ⟨hu', hv'⟩
    have hQ_mem : ∀ w ∈ thetaBlock s₁ s₂ ω (u', v'),
        w ∈ thetaSliceBasis s₁ s₂ ω (k.natAbs + d + 1) k := fun w hw ↦ by
      dsimp only [thetaSliceBasis]
      rw [ite_eq_left (by omega)]
      have hsub : k.natAbs + d + 1 - 1 = k.natAbs + d := by omega
      rw [hsub]
      exact List.mem_flatMap.mpr ⟨(u', v'), hmem_pair, hw⟩
    have hQ_orth_P : ∀ w ∈ thetaSliceBasis s₁ s₂ ω (k.natAbs + d + 1) k,
        thetaPlevel s₁ s₂ ω (k.natAbs + d) k w = 0 := by
      intro w hw
      dsimp only [thetaPlevel]
      rw [sum_apply]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hlt : m < k.natAbs + d + 1 := by have := (Finset.mem_Icc.mp hm).2; omega
      have h0 := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T w)
        (thetaQ_orth hK (n := m) (n' := k.natAbs + d + 1) (k := k) (k' := k)
          (fun h ↦ hlt.ne (Prod.mk.inj h).1))
      rwa [ContinuousLinearMap.comp_apply, thetaQ_fixes_mem hK _ _ hw, zero_apply] at h0
    have hQ_kills_base : thetaQ s₁ s₂ ω (k.natAbs + d + 1) k (thetaEHat s₁ s₂ ω u' v') = 0 := by
      have h0 := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T (thetaEHat s₁ s₂ ω u' v'))
        (show (thetaQ s₁ s₂ ω (k.natAbs + d + 1) k).comp
            (thetaPlevel s₁ s₂ ω (k.natAbs + d) k) = 0 by
          dsimp only [thetaPlevel]
          rw [comp_sum_clm]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hlt : m < k.natAbs + d + 1 := by have := (Finset.mem_Icc.mp hm).2; omega
          exact thetaQ_orth hK fun h ↦ hlt.ne' (Prod.mk.inj h).1)
      rwa [ContinuousLinearMap.comp_apply, ih u' v' hu' hv', zero_apply] at h0
    have hsm_r : ∀ (a b : ℝ) (z : ω.GNS),
        ((a : ℝ) : ℂ) • ((b : ℝ) : ℂ) • z = ((a * b : ℝ) : ℂ) • z := fun a b z ↦ by
      rw [smul_smul, ← Complex.ofReal_mul]
    cases b₁ <;> cases b₂
    · have hlin : thetaEHat s₁ s₂ ω (u' ++ [false]) (v' ++ [false]) =
          ((Real.sqrt (ω (s₁ * star s₁)).re : ℝ) : ℂ) • thetaEHat s₁ s₂ ω u' v' +
            ((Real.sqrt (ω (s₂ * star s₂)).re : ℝ) : ℂ) • thetaPsiDiag s₁ s₂ ω u' v' := by
        rw [thetaEHat_refine hK u' v']; dsimp only [thetaPsiDiag]
        rw [smul_add, smul_sub,
          hsm_r _ _ (thetaEHat s₁ s₂ ω (u' ++ [false]) (v' ++ [false])),
          hsm_r _ _ (thetaEHat s₁ s₂ ω (u' ++ [true]) (v' ++ [true])),
          hsm_r _ _ (thetaEHat s₁ s₂ ω (u' ++ [false]) (v' ++ [false])),
          hsm_r _ _ (thetaEHat s₁ s₂ ω (u' ++ [true]) (v' ++ [true])),
          Real.mul_self_sqrt hw1_pos.le, Real.mul_self_sqrt hw2_pos.le]
        have hcomm :
            Real.sqrt (ω (s₁ * star s₁)).re * Real.sqrt (ω (s₂ * star s₂)).re =
              Real.sqrt (ω (s₂ * star s₂)).re * Real.sqrt (ω (s₁ * star s₁)).re := mul_comm _ _
        rw [hcomm]
        calc thetaEHat s₁ s₂ ω (u' ++ [false]) (v' ++ [false])
            = (((ω (s₁ * star s₁)).re + (ω (s₂ * star s₂)).re : ℝ) : ℂ) •
                thetaEHat s₁ s₂ ω (u' ++ [false]) (v' ++ [false]) := by
              rw [hw_sum, Complex.ofReal_one, one_smul]
          _ = _ := by rw [Complex.ofReal_add, add_smul]; abel
      have hmem_ψ := hQ_mem (thetaPsiDiag s₁ s₂ ω u' v') (by simp [thetaBlock])
      rw [hlin, map_add, map_add,
        (thetaPlevel s₁ s₂ ω (k.natAbs + d) k).map_smul _ (thetaEHat s₁ s₂ ω u' v'),
        (thetaPlevel s₁ s₂ ω (k.natAbs + d) k).map_smul _ (thetaPsiDiag s₁ s₂ ω u' v'),
        (thetaQ s₁ s₂ ω (k.natAbs + d + 1) k).map_smul _ (thetaEHat s₁ s₂ ω u' v'),
        (thetaQ s₁ s₂ ω (k.natAbs + d + 1) k).map_smul _ (thetaPsiDiag s₁ s₂ ω u' v'),
        ih u' v' hu' hv', hQ_orth_P _ hmem_ψ, hQ_kills_base,
        thetaQ_fixes_mem hK _ _ hmem_ψ, smul_zero, smul_zero, add_zero, zero_add]
    · have hm := hQ_mem (thetaEHat s₁ s₂ ω (u' ++ [false]) (v' ++ [true])) (by simp [thetaBlock])
      rw [hQ_orth_P _ hm, thetaQ_fixes_mem hK _ _ hm, zero_add]
    · have hm := hQ_mem (thetaEHat s₁ s₂ ω (u' ++ [true]) (v' ++ [false])) (by simp [thetaBlock])
      rw [hQ_orth_P _ hm, thetaQ_fixes_mem hK _ _ hm, zero_add]
    · have hlin : thetaEHat s₁ s₂ ω (u' ++ [true]) (v' ++ [true]) =
          ((Real.sqrt (ω (s₂ * star s₂)).re : ℝ) : ℂ) • thetaEHat s₁ s₂ ω u' v' -
            ((Real.sqrt (ω (s₁ * star s₁)).re : ℝ) : ℂ) • thetaPsiDiag s₁ s₂ ω u' v' := by
        rw [thetaEHat_refine hK u' v']; dsimp only [thetaPsiDiag]
        rw [smul_add, smul_sub,
          hsm_r _ _ (thetaEHat s₁ s₂ ω (u' ++ [false]) (v' ++ [false])),
          hsm_r _ _ (thetaEHat s₁ s₂ ω (u' ++ [true]) (v' ++ [true])),
          hsm_r _ _ (thetaEHat s₁ s₂ ω (u' ++ [false]) (v' ++ [false])),
          hsm_r _ _ (thetaEHat s₁ s₂ ω (u' ++ [true]) (v' ++ [true])),
          Real.mul_self_sqrt hw1_pos.le, Real.mul_self_sqrt hw2_pos.le]
        have hcomm :
            Real.sqrt (ω (s₂ * star s₂)).re * Real.sqrt (ω (s₁ * star s₁)).re =
              Real.sqrt (ω (s₁ * star s₁)).re * Real.sqrt (ω (s₂ * star s₂)).re := mul_comm _ _
        rw [hcomm]
        calc thetaEHat s₁ s₂ ω (u' ++ [true]) (v' ++ [true])
            = (((ω (s₁ * star s₁)).re + (ω (s₂ * star s₂)).re : ℝ) : ℂ) •
                thetaEHat s₁ s₂ ω (u' ++ [true]) (v' ++ [true]) := by
              rw [hw_sum, Complex.ofReal_one, one_smul]
          _ = _ := by rw [Complex.ofReal_add, add_smul]; abel
      have hmem_ψ := hQ_mem (thetaPsiDiag s₁ s₂ ω u' v') (by simp [thetaBlock])
      rw [hlin, map_sub, map_sub,
        (thetaPlevel s₁ s₂ ω (k.natAbs + d) k).map_smul _ (thetaEHat s₁ s₂ ω u' v'),
        (thetaPlevel s₁ s₂ ω (k.natAbs + d) k).map_smul _ (thetaPsiDiag s₁ s₂ ω u' v'),
        (thetaQ s₁ s₂ ω (k.natAbs + d + 1) k).map_smul _ (thetaEHat s₁ s₂ ω u' v'),
        (thetaQ s₁ s₂ ω (k.natAbs + d + 1) k).map_smul _ (thetaPsiDiag s₁ s₂ ω u' v'),
        ih u' v' hu' hv', hQ_orth_P _ hmem_ψ, hQ_kills_base,
        thetaQ_fixes_mem hK _ _ hmem_ψ, smul_zero, smul_zero, sub_zero, zero_sub, sub_eq_add_neg]

private theorem thetaPn_sa (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (N : ℕ) :
    IsSelfAdjoint (thetaPn s₁ s₂ ω N) := by
  have hQn_sa : ∀ n : ℕ, IsSelfAdjoint (thetaQn s₁ s₂ ω n) := fun n ↦ by
    change star (∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaQ s₁ s₂ ω n k) = _
    rw [star_sum]; exact Finset.sum_congr rfl fun k _ ↦ (thetaQ_sa s₁ s₂ ω n k).star_eq
  change star (∑ n ∈ Finset.range (N + 1), thetaQn s₁ s₂ ω n) = _
  rw [star_sum]; exact Finset.sum_congr rfl fun n _ ↦ (hQn_sa n).star_eq

private theorem thetaPn_idem {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) (N : ℕ) :
    (thetaPn s₁ s₂ ω N).comp (thetaPn s₁ s₂ ω N) = thetaPn s₁ s₂ ω N := by
  have hQn_idem : ∀ n : ℕ, (thetaQn s₁ s₂ ω n).comp (thetaQn s₁ s₂ ω n) = thetaQn s₁ s₂ ω n := by
    intro n
    dsimp only [thetaQn]
    rw [sum_comp_clm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [comp_sum_clm, Finset.sum_eq_single k]
    · exact thetaQ_idem hK n k
    · intro k' _ hne; exact thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).2.symm
    · intro h; exact absurd hk h
  have hQn_orth : ∀ {m n : ℕ}, m ≠ n → (thetaQn s₁ s₂ ω m).comp (thetaQn s₁ s₂ ω n) = 0 := by
    intro m n hmn
    dsimp only [thetaQn]
    rw [sum_comp_clm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [comp_sum_clm]
    refine Finset.sum_eq_zero fun k' _ ↦ thetaQ_orth hK fun h ↦ hmn (Prod.mk.inj h).1
  dsimp only [thetaPn]
  rw [sum_comp_clm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [comp_sum_clm, Finset.sum_eq_single n]
  · exact hQn_idem n
  · intro n' _ hne; exact hQn_orth hne.symm
  · intro h; exact absurd hn h

private theorem thetaPn_norm_le {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) (N : ℕ) :
    ‖thetaPn s₁ s₂ ω N‖ ≤ 1 := by
  by_cases h0 : thetaPn s₁ s₂ ω N = 0
  · rw [h0, norm_zero]; exact zero_le_one
  · exact (proj_opNorm_eq_one (thetaPn_idem hK N) (thetaPn_sa s₁ s₂ ω N) h0).le

private theorem thetaPn_fixes_mUnit {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (N : ℕ) (u v : List Bool) (hu : u.length ≤ N) (hv : v.length ≤ N) :
    thetaPn s₁ s₂ ω N (ω.gnsStarAlgHom (mUnit s₁ s₂ u v) (cycVec ω)) =
      ω.gnsStarAlgHom (mUnit s₁ s₂ u v) (cycVec ω) := by
  have hw1_pos := hK.2.2.2.2.1
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hK.2.2.2.2.2.1
  let n₀ : ℕ := max u.length v.length
  let k₀ : ℤ := (u.length : ℤ) - v.length
  have hk₀_le : k₀.natAbs ≤ n₀ := by dsimp only [n₀, k₀]; omega
  have hn₀_le : n₀ ≤ N := max_le hu hv
  have hu_p : u.length = pLen n₀ k₀ := by dsimp only [pLen, n₀, k₀]; split_ifs <;> omega
  have hv_q : v.length = qLen n₀ k₀ := by dsimp only [qLen, n₀, k₀]; split_ifs <;> omega
  have heq_eHat : ω.gnsStarAlgHom (mUnit s₁ s₂ u v) (cycVec ω) =
      ((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re v) : ℝ) : ℂ) •
        thetaEHat s₁ s₂ ω u v := by
    dsimp only [thetaEHat]
    rw [smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (wordWt_pos hw1_pos hw2_pos v)).ne',
      Complex.ofReal_one, one_smul]
  rw [heq_eHat, map_smul]; congr 1
  have hPl : thetaPlevel s₁ s₂ ω n₀ k₀ (thetaEHat s₁ s₂ ω u v) = thetaEHat s₁ s₂ ω u v := by
    have hn_eq : n₀ = k₀.natAbs + (n₀ - k₀.natAbs) := by omega
    have h := thetaPlevel_fixes_eHat hK (n₀ - k₀.natAbs) k₀ u v
      (by rwa [← hn_eq]) (by rwa [← hn_eq])
    rwa [← hn_eq] at h
  have hP_comp_Pl : (thetaPn s₁ s₂ ω N).comp (thetaPlevel s₁ s₂ ω n₀ k₀) =
      thetaPlevel s₁ s₂ ω n₀ k₀ := by
    dsimp only [thetaPn, thetaPlevel]
    rw [comp_sum_clm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ N := le_trans (Finset.mem_Icc.mp hm).2 hn₀_le
    have hm_k : k₀.natAbs ≤ m := (Finset.mem_Icc.mp hm).1
    rw [sum_comp_clm, Finset.sum_eq_single m]
    · dsimp only [thetaQn]
      rw [sum_comp_clm, Finset.sum_eq_single k₀]
      · exact thetaQ_idem hK m k₀
      · intro k' _ hne; exact thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).2
      · intro hk_mem; exact absurd (Finset.mem_Icc.mpr (by omega)) hk_mem
    · intro n' _ hne
      dsimp only [thetaQn]
      rw [sum_comp_clm]
      refine Finset.sum_eq_zero fun k' _ ↦ thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).1
    · intro hm_mem; exact absurd (Finset.mem_range.mpr (by omega)) hm_mem
  have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T (thetaEHat s₁ s₂ ω u v)) hP_comp_Pl
  rwa [ContinuousLinearMap.comp_apply, hPl] at h

private theorem thetaQ_orth_sum_norm_sq {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (M₁ M₂ : ℕ) (f : ℕ → ℤ → ℝ) (ξ : ω.GNS) :
    ‖(∑ n ∈ Finset.Ico M₁ M₂, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ((f n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) ξ‖ ^ 2 =
      ∑ n ∈ Finset.Ico M₁ M₂, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (f n k) ^ 2 * ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 := by
  have hinner :
      ⟪(∑ n ∈ Finset.Ico M₁ M₂, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ((f n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) ξ,
        (∑ n ∈ Finset.Ico M₁ M₂, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ((f n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) ξ⟫_ℂ =
      ∑ n ∈ Finset.Ico M₁ M₂, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (((f n k) ^ 2 * ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sum_apply, smul_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.coe_algebraMap]
        ring
      · intro k' _ hne
        rw [inner_smul_left, inner_smul_right]
        have h0 : ⟪thetaQ s₁ s₂ ω n k' ξ, thetaQ s₁ s₂ ω n k ξ⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            (thetaQ_sa s₁ s₂ ω n k').star_eq]
          have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ ⟪ξ, T ξ⟫_ℂ)
            (thetaQ_orth hK (n := n) (n' := n) (k := k') (k' := k) fun h' ↦
              hne (Prod.mk.inj h').2)
          simpa only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right] using h
        rw [h0, mul_zero, mul_zero]
      · intro h; exact absurd hk h
    · intro n' _ hne
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      rw [inner_smul_left, inner_smul_right]
      have h0 : ⟪thetaQ s₁ s₂ ω n' k' ξ, thetaQ s₁ s₂ ω n k ξ⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          (thetaQ_sa s₁ s₂ ω n' k').star_eq]
        have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ ⟪ξ, T ξ⟫_ℂ)
          (thetaQ_orth hK (n := n') (n' := n) (k := k') (k' := k) fun h' ↦
            hne (Prod.mk.inj h').1)
        simpa only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right] using h
      rw [h0, mul_zero, mul_zero]
    · intro h; exact absurd hn h
  have hre := congrArg Complex.re hinner
  rw [inner_self_eq_norm_sq_to_K] at hre
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  simpa [sq] using hre

private theorem thetaBessel {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (M : ℕ) (ξ : ω.GNS) :
    ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have h1' := thetaQ_orth_sum_norm_sq hK 0 (M + 1) (fun _ _ ↦ 1) ξ
  simp only [Nat.Ico_zero_eq_range, Complex.ofReal_one, one_smul, one_pow, one_mul] at h1'
  rw [← h1']
  have hnorm : ‖thetaPn s₁ s₂ ω M ξ‖ ≤ ‖ξ‖ := by
    calc ‖thetaPn s₁ s₂ ω M ξ‖ ≤ ‖thetaPn s₁ s₂ ω M‖ * ‖ξ‖ := (thetaPn s₁ s₂ ω M).le_opNorm ξ
      _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right (thetaPn_norm_le hK M) (norm_nonneg ξ)
      _ = ‖ξ‖ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private theorem thetaBessel_summable {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (ξ : ω.GNS) :
    Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2) := by
  refine summable_of_sum_range_le (c := ‖ξ‖ ^ 2)
    (fun n ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun N ↦ ?_
  cases N with
  | zero => simp [sq_nonneg ‖ξ‖]
  | succ M => exact thetaBessel hK M ξ

private theorem thetaSpan_dense {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    (ξ : ω.GNS) (hξ : ∀ u v : List Bool, ⟪ω.gnsStarAlgHom (mUnit s₁ s₂ u v) (cycVec ω), ξ⟫_ℂ = 0) :
    ξ = 0 := by
  rcases hK with ⟨h1, h2, hsum, hω1, _, _, _, _, _, _, _, _, _⟩
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  let S : StarSubalgebra ℂ A :=
    { toSubalgebra :=
        { carrier := { a : A | ∀ (_u _v : List Bool),
            a ∈ (Submodule.span ℂ
              (Set.range fun p : List Bool × List Bool ↦ mUnit s₁ s₂ p.1 p.2) : Set A) }
          mul_mem' := fun {a b} ha hb _ _ ↦ by
            have ha' := ha [] []
            have hb' := hb [] []
            clear ha hb
            induction ha' using Submodule.span_induction with
            | mem x hx =>
              rcases hx with ⟨⟨u₁, v₁⟩, rfl⟩
              induction hb' using Submodule.span_induction with
              | mem y hy =>
                rcases hy with ⟨⟨u₂, v₂⟩, rfl⟩
                change mUnit s₁ s₂ u₁ v₁ * mUnit s₁ s₂ u₂ v₂ ∈ _
                dsimp only [mUnit]
                have hassoc :
                    sWord s₁ s₂ u₁ * star (sWord s₁ s₂ v₁) *
                      (sWord s₁ s₂ u₂ * star (sWord s₁ s₂ v₂)) =
                    sWord s₁ s₂ u₁ * (star (sWord s₁ s₂ v₁) * sWord s₁ s₂ u₂) *
                      star (sWord s₁ s₂ v₂) := by simp only [mul_assoc]
                rw [hassoc]
                by_cases h1' : v₁ <+: u₂
                · rcases h1' with ⟨r, hr⟩
                  rw [sWord_star_mul_prefix h1 h2 hr.symm, ← sWord_append]
                  exact Submodule.subset_span ⟨(u₁ ++ r, v₂), rfl⟩
                · by_cases h2' : u₂ <+: v₁
                  · rcases h2' with ⟨r, hr⟩
                    rw [sWord_star_mul_prefix_symm h1 h2 hr.symm, mul_assoc, ← star_mul,
                      ← sWord_append]
                    exact Submodule.subset_span ⟨(u₁, v₂ ++ r), rfl⟩
                  · rw [sWord_star_mul_incomp h1 h2 h12 h21 h1' h2', mul_zero, zero_mul]
                    exact Submodule.zero_mem _
              | zero => rw [mul_zero]; exact Submodule.zero_mem _
              | add y₁ y₂ _ _ iy₁ iy₂ => rw [mul_add]; exact Submodule.add_mem _ iy₁ iy₂
              | smul c y _ iy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c iy
            | zero => rw [zero_mul]; exact Submodule.zero_mem _
            | add x₁ x₂ _ _ ix₁ ix₂ => rw [add_mul]; exact Submodule.add_mem _ ix₁ ix₂
            | smul c x _ ix => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ix
          one_mem' := fun _ _ ↦ Submodule.subset_span ⟨([], []), by simp [mUnit, sWord]⟩
          add_mem' := fun ha hb u v ↦ Submodule.add_mem _ (ha u v) (hb u v)
          zero_mem' := fun _ _ ↦ Submodule.zero_mem _
          algebraMap_mem' := fun c _ _ ↦ by
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c
              (Submodule.subset_span ⟨([], []), by simp [mUnit, sWord]⟩) }
      star_mem' := fun {a} ha _ _ ↦ by
        have ha' := ha [] []
        clear ha
        induction ha' using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨⟨u₁, v₁⟩, rfl⟩
          have hst : star (mUnit s₁ s₂ u₁ v₁) = mUnit s₁ s₂ v₁ u₁ := by
            dsimp only [mUnit]; rw [star_mul, star_star]
          rw [hst]
          exact Submodule.subset_span ⟨(v₁, u₁), rfl⟩
        | zero => rw [star_zero]; exact Submodule.zero_mem _
        | add x₁ x₂ _ _ ix₁ ix₂ => rw [star_add]; exact Submodule.add_mem _ ix₁ ix₂
        | smul c x _ ix => rw [star_smul]; exact Submodule.smul_mem _ (star c) ix }
  have hS_sub : ∀ a ∈ S, ⟪ω.gnsStarAlgHom a (cycVec ω), ξ⟫_ℂ = 0 := fun a ha ↦ by
    have ha' := ha [] []
    clear ha
    induction ha' using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨⟨u, v⟩, rfl⟩; exact hξ u v
    | zero => simp
    | add x y _ _ ix iy => rw [map_add, add_apply, inner_add_left, ix, iy, add_zero]
    | smul c x _ ix => rw [map_smul, smul_apply, inner_smul_left, ix, mul_zero]
  have hs1_mem : s₁ ∈ S := fun _ _ ↦
    Submodule.subset_span ⟨([false], []), by simp [mUnit, sWord, sgen]⟩
  have hs2_mem : s₂ ∈ S := fun _ _ ↦
    Submodule.subset_span ⟨([true], []), by simp [mUnit, sWord, sgen]⟩
  have hcont : Continuous (fun a : A ↦ ⟪ω.gnsStarAlgHom a (cycVec ω), ξ⟫_ℂ) := by
    have h1' : Continuous (fun a : A ↦ ω.gnsStarAlgHom a (cycVec ω)) := by
      have hlin : (fun a : A ↦ ω.gnsStarAlgHom a (cycVec ω)) =
          (fun a : A ↦ (ω.toPreGNS a : ω.GNS)) := by
        funext a
        change (ω.gnsNonUnitalStarAlgHom a) (ω.toPreGNS 1 : ω.GNS) = (ω.toPreGNS a : ω.GNS)
        rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
        congr 1; simp [PositiveLinearMap.leftMulMapPreGNS]
      rw [hlin]
      exact (Completion.continuous_coe _).comp
        ((LinearMap.mkContinuous ω.toPreGNS.toLinearMap (Real.sqrt (ω 1).re) fun a ↦ by
          have hsq : ‖ω.toPreGNS a‖ ^ 2 ≤ (ω 1).re * ‖a‖ ^ 2 := by
            rw [PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS,
              Real.sq_sqrt (Complex.le_def.mp (posMap_nn ω (star_mul_self_nonneg a))).1]
            have hle := posMap_norm_le ω (star a * a)
            have hre_le : (ω (star a * a)).re ≤ ‖ω (star a * a)‖ := Complex.re_le_norm _
            have hnorm_aa : ‖star a * a‖ = ‖a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
            rw [hnorm_aa] at hle
            exact hre_le.trans hle
          have h1'' : ‖ω.toPreGNS a‖ ≤ Real.sqrt ((ω 1).re * ‖a‖ ^ 2) :=
            Real.le_sqrt_of_sq_le hsq
          rw [Real.sqrt_mul (by rw [hω1, Complex.one_re]; exact zero_le_one),
            Real.sqrt_sq (norm_nonneg a)] at h1''
          exact h1'').continuous)
    exact h1'.inner continuous_const
  have hcl : (StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) :
      Set A) ⊆ { a : A | ⟪ω.gnsStarAlgHom a (cycVec ω), ξ⟫_ℂ = 0 } := by
    refine closure_minimal (fun a ha ↦ hS_sub a ?_) (isClosed_eq hcont continuous_const)
    have hle : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A) ≤ S := by
      rw [StarAlgebra.adjoin_le_iff]; rintro y (rfl | rfl) <;> assumption
    exact hle ha
  have hall : ∀ a : A, ⟪ω.gnsStarAlgHom a (cycVec ω), ξ⟫_ℂ = 0 := fun a ↦
    hcl (by rw [hgen]; trivial)
  have hzero_all : ∀ η : ω.GNS, ⟪η, ξ⟫_ℂ = 0 := fun η ↦ by
    have hcl2 : IsClosed { ζ : ω.GNS | ⟪ζ, ξ⟫_ℂ = 0 } :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact (cycVec_denseRange ω).induction_on η hcl2 hall
  exact inner_self_eq_zero.mp (hzero_all ξ)

private theorem thetaKer_zero {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    (ξ : ω.GNS) (hξ : ∀ (n : ℕ) (k : ℤ), thetaQ s₁ s₂ ω n k ξ = 0) : ξ = 0 := by
  refine thetaSpan_dense hK hgen ξ fun u v ↦ ?_
  let N := max u.length v.length
  have hfix := thetaPn_fixes_mUnit hK N u v (le_max_left _ _) (le_max_right _ _)
  have hPN0 : thetaPn s₁ s₂ ω N ξ = 0 := by
    dsimp only [thetaPn, thetaQn]
    simp only [sum_apply, hξ, Finset.sum_const_zero]
  rw [← hfix, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    (thetaPn_sa s₁ s₂ ω N).star_eq, hPN0, inner_zero_right]

private theorem thetaPn_tendsto {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    (ξ : ω.GNS) : Filter.Tendsto (fun N ↦ thetaPn s₁ s₂ ω N ξ) Filter.atTop (𝓝 ξ) := by
  have hdiff_cauchy : CauchySeq (fun N ↦ thetaPn s₁ s₂ ω N ξ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc := (thetaBessel_summable hK ξ).hasSum.tendsto_sum_nat.cauchySeq
    rcases Metric.cauchySeq_iff.mp hc (ε ^ 2) (sq_pos_of_pos hε) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩
    wlog hle : M₁ ≤ M₂ generalizing M₁ M₂
    · rw [dist_comm]; exact this M₂ hM₂ M₁ hM₁ (Nat.le_of_not_le hle)
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    have hsum_split : Finset.range (M₂ + 1) =
        Finset.range (M₁ + 1) ∪ Finset.Ico (M₁ + 1) (M₂ + 1) := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (M₁ + 1)) (Finset.Ico (M₁ + 1) (M₂ + 1)) := by
      rw [Finset.disjoint_left]; intro n h1' h2'
      simp only [Finset.mem_range, Finset.mem_Ico] at h1' h2'; omega
    have hdiff_eq : thetaPn s₁ s₂ ω M₂ ξ - thetaPn s₁ s₂ ω M₁ ξ =
        (∑ n ∈ Finset.Ico (M₁ + 1) (M₂ + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ((1 : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) ξ := by
      dsimp only [thetaPn, thetaQn]
      simp only [Complex.ofReal_one, one_smul, sum_apply]
      rw [hsum_split, Finset.sum_union hdisj, add_sub_cancel_left]
    have hsq_eq : ‖thetaPn s₁ s₂ ω M₂ ξ - thetaPn s₁ s₂ ω M₁ ξ‖ ^ 2 =
        ∑ n ∈ Finset.Ico (M₁ + 1) (M₂ + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 := by
      rw [hdiff_eq, thetaQ_orth_sum_norm_sq hK]; simp
    have hbd := hN₀ (M₂ + 1) (by omega) (M₁ + 1) (by omega)
    rw [Real.dist_eq, hsum_split, Finset.sum_union hdisj, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hbd
    have hsq_lt : ‖thetaPn s₁ s₂ ω M₂ ξ - thetaPn s₁ s₂ ω M₁ ξ‖ ^ 2 < ε ^ 2 := by rwa [hsq_eq]
    nlinarith only [hsq_lt, hε, norm_nonneg (thetaPn s₁ s₂ ω M₂ ξ - thetaPn s₁ s₂ ω M₁ ξ)]
  rcases cauchySeq_tendsto_of_complete hdiff_cauchy with ⟨ζ, hζ⟩
  have hζ_eq : ζ = ξ := by
    refine sub_eq_zero.mp (thetaKer_zero hK hgen (ζ - ξ) fun n k ↦ ?_)
    have ht1 : Filter.Tendsto (fun N ↦ thetaQ s₁ s₂ ω n k (thetaPn s₁ s₂ ω N ξ)) Filter.atTop
        (𝓝 (thetaQ s₁ s₂ ω n k ζ)) :=
      (thetaQ s₁ s₂ ω n k).continuous.tendsto ζ |>.comp hζ
    have hev : ∀ᶠ N in Filter.atTop,
        thetaQ s₁ s₂ ω n k (thetaPn s₁ s₂ ω N ξ) = thetaQ s₁ s₂ ω n k ξ := by
      refine Filter.eventually_atTop.mpr ⟨n, fun N hN ↦ ?_⟩
      by_cases hk : k.natAbs ≤ n
      · have hcomp : (thetaQ s₁ s₂ ω n k).comp (thetaPn s₁ s₂ ω N) = thetaQ s₁ s₂ ω n k := by
          dsimp only [thetaPn]
          rw [comp_sum_clm, Finset.sum_eq_single n]
          · dsimp only [thetaQn]
            rw [comp_sum_clm, Finset.sum_eq_single k]
            · exact thetaQ_idem hK n k
            · intro k' _ hne; exact thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).2.symm
            · intro h; exact absurd (Finset.mem_Icc.mpr (by omega)) h
          · intro n' _ hne
            dsimp only [thetaQn]
            rw [comp_sum_clm]
            refine Finset.sum_eq_zero fun k' _ ↦
              thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).1.symm
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        exact congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T ξ) hcomp
      · have hQ0 : thetaQ s₁ s₂ ω n k = 0 := by
          ext η; rw [thetaQ_apply, zero_apply]
          have hlen0 : (thetaSliceBasis s₁ s₂ ω n k).length = 0 := by
            dsimp only [thetaSliceBasis]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
          refine Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim
        rw [hQ0, zero_apply, zero_apply]
    have ht2 : Filter.Tendsto (fun N ↦ thetaQ s₁ s₂ ω n k (thetaPn s₁ s₂ ω N ξ)) Filter.atTop
        (𝓝 (thetaQ s₁ s₂ ω n k ξ)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    rw [map_sub, sub_eq_zero]
    exact tendsto_nhds_unique ht1 ht2
  rwa [hζ_eq] at hζ

private theorem thetaLam_ge1 (n : ℕ) (k : ℤ) : 1 ≤ thetaLam n k := by
  dsimp only [thetaLam]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + (n : ℝ) ^ 2 + (k : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg (n : ℝ), sq_nonneg (k : ℝ)])

private theorem thetaLam_pos (n : ℕ) (k : ℤ) : 0 < thetaLam n k :=
  lt_of_lt_of_le zero_lt_one (thetaLam_ge1 n k)

private theorem thetaMu_pos (n : ℕ) (k : ℤ) : 0 < thetaMu n k :=
  inv_pos.mpr (thetaLam_pos n k)

private theorem thetaMu_le1 (n : ℕ) (k : ℤ) : thetaMu n k ≤ 1 :=
  inv_le_one_of_one_le₀ (thetaLam_ge1 n k)

private theorem thetaMu_le_inv (n : ℕ) (k : ℤ) (hn : 1 ≤ n) : thetaMu n k ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  dsimp only [thetaMu, thetaLam]
  refine inv_anti₀ hn_pos ?_
  calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hn_pos.le).symm
    _ ≤ Real.sqrt (1 + (n : ℝ) ^ 2 + (k : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg (k : ℝ)])

private theorem thetaLam_lip (n n' : ℕ) (k k' : ℤ)
    (hdn : ((n' : ℤ) - (n : ℤ)).natAbs ≤ 1) (hdk : (k' - k).natAbs ≤ 1) :
    |thetaLam n' k' - thetaLam n k| ≤ Real.sqrt 2 := by
  have hdn2 : ((n' : ℝ) - (n : ℝ)) ^ 2 ≤ 1 := by
    have h : -(1 : ℤ) ≤ (n' : ℤ) - (n : ℤ) ∧ (n' : ℤ) - (n : ℤ) ≤ 1 := by omega
    have h1' : -(1 : ℝ) ≤ (n' : ℝ) - (n : ℝ) := by exact_mod_cast h.1
    have h2' : (n' : ℝ) - (n : ℝ) ≤ 1 := by exact_mod_cast h.2
    nlinarith only [h1', h2']
  have hdk2 : ((k' : ℝ) - (k : ℝ)) ^ 2 ≤ 1 := by
    have h : -(1 : ℤ) ≤ k' - k ∧ k' - k ≤ 1 := by omega
    have h1' : -(1 : ℝ) ≤ (k' : ℝ) - (k : ℝ) := by exact_mod_cast h.1
    have h2' : (k' : ℝ) - (k : ℝ) ≤ 1 := by exact_mod_cast h.2
    nlinarith only [h1', h2']
  have hcs : (1 + (n' : ℝ) * (n : ℝ) + (k' : ℝ) * (k : ℝ)) ^ 2 ≤
      (1 + (n' : ℝ) ^ 2 + (k' : ℝ) ^ 2) * (1 + (n : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
    nlinarith [sq_nonneg ((n' : ℝ) - (n : ℝ)), sq_nonneg ((k' : ℝ) - (k : ℝ)),
      sq_nonneg ((n' : ℝ) * (k : ℝ) - (k' : ℝ) * (n : ℝ))]
  have hprod : 1 + (n' : ℝ) * (n : ℝ) + (k' : ℝ) * (k : ℝ) ≤ thetaLam n' k' * thetaLam n k := by
    dsimp only [thetaLam]
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : (thetaLam n' k' - thetaLam n k) ^ 2 ≤ 2 := by
    have h1' : thetaLam n' k' ^ 2 = 1 + (n' : ℝ) ^ 2 + (k' : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
    have h2' : thetaLam n k ^ 2 = 1 + (n : ℝ) ^ 2 + (k : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith only [hdn2, hdk2, hprod, h1', h2']
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private theorem thetaPartialR_cauchy {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) :
    CauchySeq (thetaPartialR s₁ s₂ ω) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
  refine ⟨N₀, fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩
  wlog hle : M₁ ≤ M₂ generalizing M₁ M₂
  · rw [dist_comm]; exact this M₂ hM₂ M₁ hM₁ (Nat.le_of_not_le hle)
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  have hdiff : thetaPartialR s₁ s₂ ω M₂ - thetaPartialR s₁ s₂ ω M₁ =
      ∑ n ∈ Finset.Ico (M₁ + 1) (M₂ + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
    dsimp only [thetaPartialR]
    have hsum_split : Finset.range (M₂ + 1) =
        Finset.range (M₁ + 1) ∪ Finset.Ico (M₁ + 1) (M₂ + 1) := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (M₁ + 1)) (Finset.Ico (M₁ + 1) (M₂ + 1)) := by
      rw [Finset.disjoint_left]; intro n h1' h2'
      simp only [Finset.mem_range, Finset.mem_Ico] at h1' h2'; omega
    rw [hsum_split, Finset.sum_union hdisj, add_sub_cancel_left]
  have hbd : ‖thetaPartialR s₁ s₂ ω M₂ - thetaPartialR s₁ s₂ ω M₁‖ ≤ ((M₁ + 1 : ℝ))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    have hsq : ‖(thetaPartialR s₁ s₂ ω M₂ - thetaPartialR s₁ s₂ ω M₁) ξ‖ ^ 2 ≤
        (((M₁ + 1 : ℝ))⁻¹ * ‖ξ‖) ^ 2 := by
      rw [hdiff, thetaQ_orth_sum_norm_sq hK, mul_pow]
      calc ∑ n ∈ Finset.Ico (M₁ + 1) (M₂ + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            (thetaMu n k) ^ 2 * ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2
          ≤ ∑ n ∈ Finset.Ico (M₁ + 1) (M₂ + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            (((M₁ + 1 : ℝ))⁻¹) ^ 2 * ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 := by
            refine Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun k _ ↦ ?_
            have hnge : M₁ + 1 ≤ n := (Finset.mem_Ico.mp hn).1
            have hle' : thetaMu n k ≤ ((M₁ + 1 : ℝ))⁻¹ :=
              (thetaMu_le_inv n k (by omega)).trans
                (inv_anti₀ (by positivity) (by exact_mod_cast hnge))
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (thetaMu_pos n k).le hle' 2) (sq_nonneg _)
        _ = (((M₁ + 1 : ℝ))⁻¹) ^ 2 *
            ∑ n ∈ Finset.Ico (M₁ + 1) (M₂ + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
              ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by rw [Finset.mul_sum]
        _ ≤ (((M₁ + 1 : ℝ))⁻¹) ^ 2 * ‖ξ‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hsub : Finset.Ico (M₁ + 1) (M₂ + 1) ⊆ Finset.range (M₂ + 1) := fun n hn ↦
              Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (thetaBessel hK M₂ ξ)
    have hnn : 0 ≤ ((M₁ + 1 : ℝ))⁻¹ * ‖ξ‖ := mul_nonneg (by positivity) (norm_nonneg ξ)
    nlinarith only [hsq, hnn, norm_nonneg ((thetaPartialR s₁ s₂ ω M₂ - thetaPartialR s₁ s₂ ω M₁) ξ)]
  have hlt : ((M₁ + 1 : ℝ))⁻¹ < ε := by
    have h1' : ((M₁ + 1 : ℝ))⁻¹ ≤ 1 / ((N₀ : ℝ) + 1) := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hM₁ 1)
    exact lt_of_le_of_lt h1' hN₀
  exact lt_of_le_of_lt hbd hlt

private noncomputable def thetaResolvent {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) : ω.GNS →L[ℂ] ω.GNS :=
  Classical.choose (cauchySeq_tendsto_of_complete (thetaPartialR_cauchy hK))

private theorem thetaResolvent_tendsto {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) :
    Filter.Tendsto (thetaPartialR s₁ s₂ ω) Filter.atTop (𝓝 (thetaResolvent hK)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (thetaPartialR_cauchy hK))

private theorem thetaResolvent_sa {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) :
    IsSelfAdjoint (thetaResolvent hK) := by
  have hSR_sa : ∀ M : ℕ, star (thetaPartialR s₁ s₂ ω M) = thetaPartialR s₁ s₂ ω M := fun M ↦ by
    dsimp only [thetaPartialR]
    rw [star_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_smul, (thetaQ_sa s₁ s₂ ω n k).star_eq, Complex.star_def, Complex.conj_ofReal]
  have ht2 : Filter.Tendsto (fun M ↦ star (thetaPartialR s₁ s₂ ω M)) Filter.atTop
      (𝓝 (star (thetaResolvent hK))) :=
    (continuous_star.tendsto (thetaResolvent hK)).comp (thetaResolvent_tendsto hK)
  simp_rw [hSR_sa] at ht2
  exact tendsto_nhds_unique ht2 (thetaResolvent_tendsto hK)

private theorem thetaResolvent_comp_Q {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    {n : ℕ} {k : ℤ} (hk : k.natAbs ≤ n) :
    (thetaResolvent hK).comp (thetaQ s₁ s₂ ω n k) =
      ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
  have ht1 : Filter.Tendsto (fun M ↦ (thetaPartialR s₁ s₂ ω M).comp (thetaQ s₁ s₂ ω n k))
      Filter.atTop (𝓝 ((thetaResolvent hK).comp (thetaQ s₁ s₂ ω n k))) :=
    (((ContinuousLinearMap.compL ℂ ω.GNS ω.GNS ω.GNS).flip
      (thetaQ s₁ s₂ ω n k)).continuous.tendsto (thetaResolvent hK)).comp (thetaResolvent_tendsto hK)
  have hev : ∀ᶠ M in Filter.atTop,
      (thetaPartialR s₁ s₂ ω M).comp (thetaQ s₁ s₂ ω n k) =
        ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
    refine Filter.eventually_atTop.mpr ⟨n, fun M hM ↦ ?_⟩
    dsimp only [thetaPartialR]
    rw [sum_comp_clm, Finset.sum_eq_single n]
    · rw [sum_comp_clm, Finset.sum_eq_single k]
      · rw [ContinuousLinearMap.smul_comp, thetaQ_idem hK n k]
      · intro k' _ hne
        rw [ContinuousLinearMap.smul_comp, thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).2, smul_zero]
      · intro h; exact absurd (Finset.mem_Icc.mpr (by omega)) h
    · intro n' _ hne
      rw [sum_comp_clm]
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      rw [ContinuousLinearMap.smul_comp, thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).1, smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

private theorem thetaQ_comp_resolvent {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    {n : ℕ} {k : ℤ} (hk : k.natAbs ≤ n) :
    (thetaQ s₁ s₂ ω n k).comp (thetaResolvent hK) =
      ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
  have h := congrArg star (thetaResolvent_comp_Q hK hk)
  change star (thetaResolvent hK * thetaQ s₁ s₂ ω n k) =
    star (((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) at h
  rwa [star_mul, star_smul, (thetaResolvent_sa hK).star_eq, (thetaQ_sa s₁ s₂ ω n k).star_eq,
    Complex.star_def, Complex.conj_ofReal] at h

private theorem thetaResolvent_Q_norm {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    {n : ℕ} {k : ℤ} (hk : k.natAbs ≤ n) :
    ‖(thetaResolvent hK).comp (thetaQ s₁ s₂ ω n k)‖ = thetaMu n k := by
  rw [thetaResolvent_comp_Q hK hk, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (thetaMu_pos n k).le, thetaQ_norm hK hk, mul_one]

private theorem thetaQ00_eq (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (ξ : ω.GNS) :
    thetaQ s₁ s₂ ω 0 0 ξ = ⟪cycVec ω, ξ⟫_ℂ • cycVec ω := by
  have hlist : thetaSliceBasis s₁ s₂ ω 0 0 = [cycVec ω] := by
    have h1' : thetaEHat s₁ s₂ ω [] [] = cycVec ω := by
      dsimp only [thetaEHat, mUnit, sWord, wordWt]
      simp only [List.foldr_nil, star_one, mul_one, Real.sqrt_one, inv_one, Complex.ofReal_one,
        one_smul, map_one, one_apply_eq_self]
    simp [thetaSliceBasis, pairList, pLen, qLen, wordsOfLen, h1']
  rw [thetaQ_apply]
  have hlen : (thetaSliceBasis s₁ s₂ ω 0 0).length = 1 := by rw [hlist]; rfl
  have hu : (Finset.univ : Finset (Fin (thetaSliceBasis s₁ s₂ ω 0 0).length)) =
      {⟨0, by omega⟩} := by
    ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
  rw [hu, Finset.sum_singleton]
  have h0 : (thetaSliceBasis s₁ s₂ ω 0 0)[0]'(by omega) = cycVec ω := by simp [hlist]
  simp only [h0]

private theorem thetaResolvent_cycVec {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) :
    thetaResolvent hK (cycVec ω) = cycVec ω := by
  have hQΩ : thetaQ s₁ s₂ ω 0 0 (cycVec ω) = cycVec ω := by
    rw [thetaQ00_eq, cycVec_inner_self ω hK.2.2.2.1, one_smul]
  have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T (cycVec ω))
    (thetaResolvent_comp_Q hK (n := 0) (k := 0) (by decide))
  rw [ContinuousLinearMap.comp_apply, smul_apply, hQΩ] at h
  have hmu0 : thetaMu 0 0 = 1 := by simp [thetaMu, thetaLam]
  rwa [hmu0, Complex.ofReal_one, one_smul] at h

private theorem thetaResolvent_norm {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) :
    ‖thetaResolvent hK‖ = 1 := by
  apply le_antisymm
  · have hSR_le : ∀ M : ℕ, ‖thetaPartialR s₁ s₂ ω M‖ ≤ 1 := fun M ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
      have hsq : ‖thetaPartialR s₁ s₂ ω M ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        have h1' := thetaQ_orth_sum_norm_sq hK 0 (M + 1) thetaMu ξ
        simp only [Nat.Ico_zero_eq_range] at h1'
        change ‖(∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2
        rw [h1']
        calc ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
              (thetaMu n k) ^ 2 * ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2
            ≤ ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
              1 * ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 := by
              refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              simpa using pow_le_pow_left₀ (thetaMu_pos n k).le (thetaMu_le1 n k) 2
          _ ≤ ‖ξ‖ ^ 2 := by simpa only [one_mul] using thetaBessel hK M ξ
      rw [one_mul]
      nlinarith only [hsq, norm_nonneg (thetaPartialR s₁ s₂ ω M ξ), norm_nonneg ξ]
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp (thetaResolvent_tendsto hK))
      (Filter.Eventually.of_forall hSR_le)
  · have hle := (thetaResolvent hK).le_opNorm (cycVec ω)
    rwa [thetaResolvent_cycVec hK, cycVec_norm_one ω hK.2.2.2.1, mul_one] at hle

private theorem thetaResolvent_inj {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤) :
    Function.Injective (thetaResolvent hK) := by
  intro ξ η hxy
  refine sub_eq_zero.mp (thetaKer_zero hK hgen (ξ - η) fun n k ↦ ?_)
  have h0 : thetaResolvent hK (ξ - η) = 0 := by rw [map_sub, hxy, sub_self]
  by_cases hk : k.natAbs ≤ n
  · have h1' := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T (ξ - η)) (thetaQ_comp_resolvent hK hk)
    rw [ContinuousLinearMap.comp_apply, h0, map_zero, smul_apply] at h1'
    exact (smul_eq_zero.mp h1'.symm).resolve_left (Complex.ofReal_ne_zero.mpr (thetaMu_pos n k).ne')
  · rw [thetaQ_apply]
    have hlen0 : (thetaSliceBasis s₁ s₂ ω n k).length = 0 := by
      dsimp only [thetaSliceBasis]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    refine Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim

private theorem thetaResolvent_not_surj {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) :
    ¬ Function.Surjective (thetaResolvent hK) := by
  refine not_surjective_of_approx_eig (thetaResolvent_sa hK) fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hlen_pos : 0 < (thetaSliceBasis s₁ s₂ ω (N + 1) 0).length := by
    dsimp only [thetaSliceBasis]
    rw [ite_eq_left (by omega), thetaFlat3_len, pairList_length]
    positivity
  let v : ω.GNS := (thetaSliceBasis s₁ s₂ ω (N + 1) 0)[0]'hlen_pos
  have hv_self : ⟪v, v⟫_ℂ = 1 := (thetaSliceBasis_onb hK (N + 1) 0).1 ⟨0, hlen_pos⟩
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ * ‖v‖ = 1 := by
      have h := congrArg Complex.re hv_self
      rw [inner_self_eq_norm_sq_to_K] at h; simpa [sq] using h
    nlinarith only [hsq, norm_nonneg v]
  have hRDv : thetaResolvent hK v = ((thetaMu (N + 1) 0 : ℝ) : ℂ) • v := by
    have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T v)
      (thetaResolvent_comp_Q hK (n := N + 1) (k := 0) (by omega))
    rwa [ContinuousLinearMap.comp_apply, smul_apply,
      thetaQ_fixes_basis hK (N + 1) 0 ⟨0, hlen_pos⟩] at h
  have hmu_lt : thetaMu (N + 1) 0 < δ := by
    have h1' : thetaMu (N + 1) 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := thetaMu_le_inv (N + 1) 0 (by omega)
    rw [← one_div] at h1'
    exact lt_of_le_of_lt (by simpa [Nat.cast_add, Nat.cast_one] using h1') hN
  exact ⟨v, thetaMu (N + 1) 0, hv_norm, (thetaMu_pos _ _).le, hmu_lt, hRDv⟩

private theorem thetaP1_Q01 {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) :
    thetaQ s₁ s₂ ω 0 0 (ω.gnsStarAlgHom (s₁ * star s₁) (cycVec ω)) +
      thetaQ s₁ s₂ ω 1 0 (ω.gnsStarAlgHom (s₁ * star s₁) (cycVec ω)) =
    ω.gnsStarAlgHom (s₁ * star s₁) (cycVec ω) := by
  have hw1_pos := hK.2.2.2.2.1
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hK.2.2.2.2.2.1
  have hP1_m : s₁ * star s₁ = mUnit s₁ s₂ [false] [false] := by simp [mUnit, sWord, sgen]
  have hfix := thetaPlevel_fixes_eHat hK 1 0 [false] [false] (by simp [pLen]) (by simp [qLen])
  dsimp only [thetaPlevel] at hfix
  have hIcc : (Finset.Icc 0 1 : Finset ℕ) = {0, 1} := by decide
  rw [Int.natAbs_zero, Nat.zero_add, hIcc, Finset.sum_pair (by decide), add_apply] at hfix
  have heq : ω.gnsStarAlgHom (s₁ * star s₁) (cycVec ω) =
      ((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [false]) : ℝ) : ℂ) •
        thetaEHat s₁ s₂ ω [false] [false] := by
    dsimp only [thetaEHat]
    rw [← hP1_m, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (wordWt_pos hw1_pos hw2_pos _)).ne',
      Complex.ofReal_one, one_smul]
  rw [heq, (thetaQ s₁ s₂ ω 0 0).map_smul, (thetaQ s₁ s₂ ω 1 0).map_smul, ← smul_add, hfix]

private theorem thetaQ20_eR {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) :
    thetaQ s₁ s₂ ω 2 0 (ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) (cycVec ω)) =
      ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) (cycVec ω) := by
  have hw1_pos := hK.2.2.2.2.1
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hK.2.2.2.2.2.1
  have hm : s₁ * s₁ * star s₂ * star s₁ = mUnit s₁ s₂ [false, false] [false, true] := by
    simp [mUnit, sWord, sgen, star_mul, mul_assoc]
  rw [hm]
  have heq : ω.gnsStarAlgHom (mUnit s₁ s₂ [false, false] [false, true]) (cycVec ω) =
      ((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [false, true]) : ℝ) : ℂ) •
        thetaEHat s₁ s₂ ω [false, false] [false, true] := by
    dsimp only [thetaEHat]
    rw [smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (wordWt_pos hw1_pos hw2_pos _)).ne',
      Complex.ofReal_one, one_smul]
  rw [heq, map_smul]; congr 1
  refine thetaQ_fixes_mem hK 2 0 ?_
  dsimp only [thetaSliceBasis]
  rw [ite_eq_left (by decide)]
  exact List.mem_flatMap.mpr ⟨([false], [false]),
    (pairList_mem (pLen (2 - 1) 0) (qLen (2 - 1) 0) _).mpr ⟨by decide, by decide⟩,
    by simp [thetaBlock]⟩

private theorem thetaQ20_eRstar {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω) :
    thetaQ s₁ s₂ ω 2 0 (ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) (cycVec ω)) =
      ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) (cycVec ω) := by
  have hw1_pos := hK.2.2.2.2.1
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hK.2.2.2.2.2.1
  have hm : s₁ * s₂ * star s₁ * star s₁ = mUnit s₁ s₂ [false, true] [false, false] := by
    simp [mUnit, sWord, sgen, star_mul, mul_assoc]
  rw [hm]
  have heq : ω.gnsStarAlgHom (mUnit s₁ s₂ [false, true] [false, false]) (cycVec ω) =
      ((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [false, false]) : ℝ) : ℂ) •
        thetaEHat s₁ s₂ ω [false, true] [false, false] := by
    dsimp only [thetaEHat]
    rw [smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (wordWt_pos hw1_pos hw2_pos _)).ne',
      Complex.ofReal_one, one_smul]
  rw [heq, map_smul]; congr 1
  refine thetaQ_fixes_mem hK 2 0 ?_
  dsimp only [thetaSliceBasis]
  rw [ite_eq_left (by decide)]
  exact List.mem_flatMap.mpr ⟨([false], [false]),
    (pairList_mem (pLen (2 - 1) 0) (qLen (2 - 1) 0) _).mpr ⟨by decide, by decide⟩,
    by simp [thetaBlock]⟩

private theorem thetaSgen_sub_s {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (b : Bool) (n : ℕ) (k : ℤ) {v : ω.GNS}
    (hv : v ∈ thetaSliceBasis s₁ s₂ ω n k) :
    thetaPlevel s₁ s₂ ω (n + 1) (k + 1) (ω.gnsStarAlgHom (sgen s₁ s₂ b) v) =
      ω.gnsStarAlgHom (sgen s₁ s₂ b) v := by
  have hw1_pos := hK.2.2.2.2.1
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hK.2.2.2.2.2.1
  have hmul_s : ∀ (u w : List Bool),
      sgen s₁ s₂ b * mUnit s₁ s₂ u w = mUnit s₁ s₂ (b :: u) w := fun u w ↦ by
    dsimp only [mUnit, sWord]; simp only [List.foldr_cons, mul_assoc]
  have heHat_s : ∀ (u w : List Bool),
      u.length ≤ n → w.length ≤ n → (u.length : ℤ) - w.length = k →
      thetaPlevel s₁ s₂ ω (n + 1) (k + 1)
          (ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaEHat s₁ s₂ ω u w)) =
        ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaEHat s₁ s₂ ω u w) := fun u w hu hw hdiff ↦ by
    dsimp only [thetaEHat]
    rw [map_smul, map_smul, gns_mul_apply, hmul_s]; congr 1
    let n₁ := max (b :: u).length w.length
    have hn₁_le : n₁ ≤ n + 1 := max_le (by simp; omega) (by omega)
    have hk₁_le : (k + 1).natAbs ≤ n₁ := by dsimp only [n₁]; simp; omega
    have hup : (b :: u).length = pLen n₁ (k + 1) := by
      dsimp only [pLen, n₁]; split_ifs <;> simp <;> omega
    have hwq : w.length = qLen n₁ (k + 1) := by
      dsimp only [qLen, n₁]; split_ifs <;> simp <;> omega
    have hPl1 : thetaPlevel s₁ s₂ ω n₁ (k + 1)
        (ω.gnsStarAlgHom (mUnit s₁ s₂ (b :: u) w) (cycVec ω)) =
        ω.gnsStarAlgHom (mUnit s₁ s₂ (b :: u) w) (cycVec ω) := by
      have h1' : ω.gnsStarAlgHom (mUnit s₁ s₂ (b :: u) w) (cycVec ω) =
          ((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re w) : ℝ) : ℂ) •
            thetaEHat s₁ s₂ ω (b :: u) w := by
        dsimp only [thetaEHat]
        rw [smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (wordWt_pos hw1_pos hw2_pos w)).ne',
          Complex.ofReal_one, one_smul]
      rw [h1', map_smul]; congr 1
      have hne : n₁ = (k + 1).natAbs + (n₁ - (k + 1).natAbs) := by omega
      have h := thetaPlevel_fixes_eHat hK (n₁ - (k + 1).natAbs) (k + 1) (b :: u) w
        (by rwa [← hne]) (by rwa [← hne])
      rwa [← hne] at h
    have hcomp : (thetaPlevel s₁ s₂ ω (n + 1) (k + 1)).comp (thetaPlevel s₁ s₂ ω n₁ (k + 1)) =
        thetaPlevel s₁ s₂ ω n₁ (k + 1) := by
      dsimp only [thetaPlevel]
      rw [comp_sum_clm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [sum_comp_clm, Finset.sum_eq_single m]
      · exact thetaQ_idem hK m (k + 1)
      · intro m' _ hne; exact thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).1
      · intro hmem
        have hm' := Finset.mem_Icc.mp hm
        exact absurd (Finset.mem_Icc.mpr ⟨hm'.1, hm'.2.trans hn₁_le⟩) hmem
    have h := congrArg
      (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T (ω.gnsStarAlgHom (mUnit s₁ s₂ (b :: u) w) (cycVec ω))) hcomp
    rwa [ContinuousLinearMap.comp_apply, hPl1] at h
  dsimp only [thetaSliceBasis] at hv
  split_ifs at hv with hlt heq
  · rcases List.mem_flatMap.mp hv with ⟨⟨u, w⟩, huw, hv'⟩
    rcases (pairList_mem _ _ _).mp huw with ⟨hu, hw⟩
    have hdiff : (u.length : ℤ) - w.length = k := by rw [hu, hw]; exact pqLen_diff (by omega)
    have hu_le : u.length + 1 ≤ n := by rw [hu]; dsimp only [pLen]; split_ifs <;> omega
    have hw_le : w.length + 1 ≤ n := by rw [hw]; dsimp only [qLen]; split_ifs <;> omega
    simp only [thetaBlock, List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl
    · dsimp only [thetaPsiDiag]
      simp only [map_sub, map_smul]
      rw [heHat_s (u ++ [false]) (w ++ [false]) (by simp; omega) (by simp; omega) (by simp; omega),
        heHat_s (u ++ [true]) (w ++ [true]) (by simp; omega) (by simp; omega) (by simp; omega)]
    · exact heHat_s (u ++ [false]) (w ++ [true]) (by simp; omega) (by simp; omega) (by simp; omega)
    · exact heHat_s (u ++ [true]) (w ++ [false]) (by simp; omega) (by simp; omega) (by simp; omega)
  · rcases List.mem_map.mp hv with ⟨⟨u, w⟩, huw, rfl⟩
    rcases (pairList_mem _ _ _).mp huw with ⟨hu, hw⟩
    have hdiff : (u.length : ℤ) - w.length = k := by rw [hu, hw]; exact pqLen_diff (by omega)
    have hu_le : u.length ≤ n := by rw [hu]; dsimp only [pLen]; split_ifs <;> omega
    have hw_le : w.length ≤ n := by rw [hw]; dsimp only [qLen]; split_ifs <;> omega
    exact heHat_s u w hu_le hw_le hdiff
  · simp at hv

private theorem thetaSgen_sub_star_s {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (b : Bool) (n : ℕ) (k : ℤ) {v : ω.GNS}
    (hv : v ∈ thetaSliceBasis s₁ s₂ ω n k) :
    thetaPlevel s₁ s₂ ω (n + 1) (k - 1) (ω.gnsStarAlgHom (star (sgen s₁ s₂ b)) v) =
      ω.gnsStarAlgHom (star (sgen s₁ s₂ b)) v := by
  have h1 := hK.1
  have h2 := hK.2.1
  have hsum := hK.2.2.1
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  have hw1_pos := hK.2.2.2.2.1
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hK.2.2.2.2.2.1
  have hmul_star_s : ∀ (u w : List Bool),
      star (sgen s₁ s₂ b) * mUnit s₁ s₂ u w =
        match u with
        | [] => mUnit s₁ s₂ [] (w ++ [b])
        | c :: tu => if c = b then mUnit s₁ s₂ tu w else 0 := fun u w ↦ by
    cases u with
    | nil =>
      dsimp only [mUnit]
      have hwb : sWord s₁ s₂ (w ++ [b]) = sWord s₁ s₂ w * sgen s₁ s₂ b := by
        rw [sWord_append]; simp [sWord]
      rw [hwb, star_mul]; simp [sWord]
    | cons c tu =>
      dsimp only [mUnit]
      change star (sgen s₁ s₂ b) * ((sgen s₁ s₂ c * sWord s₁ s₂ tu) * star (sWord s₁ s₂ w)) = _
      by_cases hcb : c = b
      · subst hcb
        rw [ite_eq_left rfl, ← mul_assoc, ← mul_assoc, sgen_iso h1 h2 c, one_mul]
      · rw [ite_eq_right hcb, ← mul_assoc, ← mul_assoc, sgen_orth h12 h21 (Ne.symm hcb),
          zero_mul, zero_mul]
  have heHat_star_s : ∀ (u w : List Bool),
      u.length ≤ n → w.length ≤ n → (u.length : ℤ) - w.length = k →
      thetaPlevel s₁ s₂ ω (n + 1) (k - 1)
          (ω.gnsStarAlgHom (star (sgen s₁ s₂ b)) (thetaEHat s₁ s₂ ω u w)) =
        ω.gnsStarAlgHom (star (sgen s₁ s₂ b)) (thetaEHat s₁ s₂ ω u w) := fun u w hu hw hdiff ↦ by
    dsimp only [thetaEHat]
    rw [map_smul, map_smul, gns_mul_apply, hmul_star_s]; congr 1
    cases u with
    | nil =>
      dsimp only
      let n₁ := (w ++ [b]).length
      have hn₁_le : n₁ ≤ n + 1 := by simp [n₁]; omega
      have hPl1 : thetaPlevel s₁ s₂ ω n₁ (k - 1)
          (ω.gnsStarAlgHom (mUnit s₁ s₂ [] (w ++ [b])) (cycVec ω)) =
          ω.gnsStarAlgHom (mUnit s₁ s₂ [] (w ++ [b])) (cycVec ω) := by
        have h1' : ω.gnsStarAlgHom (mUnit s₁ s₂ [] (w ++ [b])) (cycVec ω) =
            ((Real.sqrt
              (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re (w ++ [b])) : ℝ) : ℂ) •
              thetaEHat s₁ s₂ ω [] (w ++ [b]) := by
          dsimp only [thetaEHat]
          rw [smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (Real.sqrt_pos.mpr (wordWt_pos hw1_pos hw2_pos _)).ne',
            Complex.ofReal_one, one_smul]
        rw [h1', map_smul]; congr 1
        have hk_eq : (k - 1).natAbs = n₁ := by simp [n₁] at hdiff ⊢; omega
        have h := thetaPlevel_fixes_eHat hK 0 (k - 1) [] (w ++ [b])
          (by rw [Nat.add_zero]; dsimp only [pLen]; split_ifs <;> simp at hdiff ⊢; omega)
          (by rw [Nat.add_zero]; dsimp only [qLen]; split_ifs <;> (simp at hdiff ⊢; omega))
        rwa [Nat.add_zero, hk_eq] at h
      have hcomp : (thetaPlevel s₁ s₂ ω (n + 1) (k - 1)).comp (thetaPlevel s₁ s₂ ω n₁ (k - 1)) =
          thetaPlevel s₁ s₂ ω n₁ (k - 1) := by
        dsimp only [thetaPlevel]
        rw [comp_sum_clm]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [sum_comp_clm, Finset.sum_eq_single m]
        · exact thetaQ_idem hK m (k - 1)
        · intro m' _ hne; exact thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).1
        · intro hmem
          have hm' := Finset.mem_Icc.mp hm
          exact absurd (Finset.mem_Icc.mpr ⟨hm'.1, hm'.2.trans hn₁_le⟩) hmem
      have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦
        T (ω.gnsStarAlgHom (mUnit s₁ s₂ [] (w ++ [b])) (cycVec ω))) hcomp
      rwa [ContinuousLinearMap.comp_apply, hPl1] at h
    | cons c tu =>
      dsimp only
      by_cases hcb : c = b
      · rw [ite_eq_left hcb]
        let n₁ := max tu.length w.length
        have hn₁_le : n₁ ≤ n + 1 := max_le (by simp at hu; omega) (by omega)
        have hk₁_le : (k - 1).natAbs ≤ n₁ := by dsimp only [n₁]; simp at hdiff; omega
        have hup : tu.length = pLen n₁ (k - 1) := by
          dsimp only [pLen, n₁]; split_ifs <;> simp at hdiff <;> omega
        have hwq : w.length = qLen n₁ (k - 1) := by
          dsimp only [qLen, n₁]; split_ifs <;> simp at hdiff <;> omega
        have hPl1 : thetaPlevel s₁ s₂ ω n₁ (k - 1)
            (ω.gnsStarAlgHom (mUnit s₁ s₂ tu w) (cycVec ω)) =
            ω.gnsStarAlgHom (mUnit s₁ s₂ tu w) (cycVec ω) := by
          have h1' : ω.gnsStarAlgHom (mUnit s₁ s₂ tu w) (cycVec ω) =
              ((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re w) : ℝ) : ℂ) •
                thetaEHat s₁ s₂ ω tu w := by
            dsimp only [thetaEHat]
            rw [smul_smul, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (Real.sqrt_pos.mpr (wordWt_pos hw1_pos hw2_pos w)).ne',
              Complex.ofReal_one, one_smul]
          rw [h1', map_smul]; congr 1
          have hne : n₁ = (k - 1).natAbs + (n₁ - (k - 1).natAbs) := by omega
          have h := thetaPlevel_fixes_eHat hK (n₁ - (k - 1).natAbs) (k - 1) tu w
            (by rwa [← hne]) (by rwa [← hne])
          rwa [← hne] at h
        have hcomp : (thetaPlevel s₁ s₂ ω (n + 1) (k - 1)).comp (thetaPlevel s₁ s₂ ω n₁ (k - 1)) =
            thetaPlevel s₁ s₂ ω n₁ (k - 1) := by
          dsimp only [thetaPlevel]
          rw [comp_sum_clm]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [sum_comp_clm, Finset.sum_eq_single m]
          · exact thetaQ_idem hK m (k - 1)
          · intro m' _ hne; exact thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).1
          · intro hmem
            have hm' := Finset.mem_Icc.mp hm
            exact absurd (Finset.mem_Icc.mpr ⟨hm'.1, hm'.2.trans hn₁_le⟩) hmem
        have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦
          T (ω.gnsStarAlgHom (mUnit s₁ s₂ tu w) (cycVec ω))) hcomp
        rwa [ContinuousLinearMap.comp_apply, hPl1] at h
      · rw [ite_eq_right hcb, map_zero, zero_apply, map_zero]
  dsimp only [thetaSliceBasis] at hv
  split_ifs at hv with hlt heq
  · rcases List.mem_flatMap.mp hv with ⟨⟨u, w⟩, huw, hv'⟩
    rcases (pairList_mem _ _ _).mp huw with ⟨hu, hw⟩
    have hdiff : (u.length : ℤ) - w.length = k := by rw [hu, hw]; exact pqLen_diff (by omega)
    have hu_le : u.length + 1 ≤ n := by rw [hu]; dsimp only [pLen]; split_ifs <;> omega
    have hw_le : w.length + 1 ≤ n := by rw [hw]; dsimp only [qLen]; split_ifs <;> omega
    simp only [thetaBlock, List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl
    · dsimp only [thetaPsiDiag]
      simp only [map_sub, map_smul]
      rw [heHat_star_s (u ++ [false]) (w ++ [false]) (by simp; omega) (by simp; omega)
            (by simp; omega),
        heHat_star_s (u ++ [true]) (w ++ [true]) (by simp; omega) (by simp; omega) (by simp; omega)]
    · exact heHat_star_s (u ++ [false]) (w ++ [true]) (by simp; omega) (by simp; omega)
        (by simp; omega)
    · exact heHat_star_s (u ++ [true]) (w ++ [false]) (by simp; omega) (by simp; omega)
        (by simp; omega)
  · rcases List.mem_map.mp hv with ⟨⟨u, w⟩, huw, rfl⟩
    rcases (pairList_mem _ _ _).mp huw with ⟨hu, hw⟩
    have hdiff : (u.length : ℤ) - w.length = k := by rw [hu, hw]; exact pqLen_diff (by omega)
    have hu_le : u.length ≤ n := by rw [hu]; dsimp only [pLen]; split_ifs <;> omega
    have hw_le : w.length ≤ n := by rw [hw]; dsimp only [qLen]; split_ifs <;> omega
    exact heHat_star_s u w hu_le hw_le hdiff
  · simp at hv

private theorem thetaSgen_band {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (b : Bool) (n n' : ℕ) (k k' : ℤ)
    (hcond : ¬ (k' = k + 1 ∧ ((n' : ℤ) - (n : ℤ)).natAbs ≤ 1)) :
    (thetaQ s₁ s₂ ω n' k').comp
      ((ω.gnsStarAlgHom (sgen s₁ s₂ b)).comp (thetaQ s₁ s₂ ω n k)) = 0 := by
  ext ξ
  refine ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, zero_apply,
    inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, (thetaQ_sa s₁ s₂ ω n' k').star_eq,
    thetaQ_apply s₁ s₂ ω n' k', thetaQ_apply s₁ s₂ ω n k, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right]
  have h0 : ⟪(thetaSliceBasis s₁ s₂ ω n' k')[i.1]'i.2,
      ω.gnsStarAlgHom (sgen s₁ s₂ b) ((thetaSliceBasis s₁ s₂ ω n k)[j.1]'j.2)⟫_ℂ = 0 := by
    by_cases hhigh : k' ≠ k + 1 ∨ n + 1 < n'
    · rw [← thetaSgen_sub_s hK b n k (List.getElem_mem j.2)]
      dsimp only [thetaPlevel]
      rw [sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_le : m ≤ n + 1 := (Finset.mem_Icc.mp hm).2
      have hne : (n', k') ≠ (m, k + 1) := by
        intro heq
        have h1' := (Prod.mk.inj heq).1
        have h2' := (Prod.mk.inj heq).2
        rcases hhigh with hk_ne | hn_gt <;> omega
      rw [← thetaQ_fixes_basis hK n' k' i, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, (thetaQ_sa s₁ s₂ ω n' k').star_eq]
      have hz := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦
        ⟪(thetaSliceBasis s₁ s₂ ω n' k')[i.1]'i.2,
          T (ω.gnsStarAlgHom (sgen s₁ s₂ b) ((thetaSliceBasis s₁ s₂ ω n k)[j.1]'j.2))⟫_ℂ)
        (thetaQ_orth hK hne)
      simpa only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right] using hz
    · have hk_eq : k' = k + 1 := by omega
      have hn_gt : n' + 1 < n := by omega
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← thetaSgen_sub_star_s hK b n' k' (List.getElem_mem i.2)]
      dsimp only [thetaPlevel]
      rw [sum_apply, sum_inner]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_le : m ≤ n' + 1 := (Finset.mem_Icc.mp hm).2
      have hne : (m, k' - 1) ≠ (n, k) := fun heq ↦ by have := (Prod.mk.inj heq).1; omega
      rw [← thetaQ_fixes_basis hK n k j, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, (thetaQ_sa s₁ s₂ ω m (k' - 1)).star_eq]
      have hz := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦
        ⟪ω.gnsStarAlgHom (star (sgen s₁ s₂ b)) ((thetaSliceBasis s₁ s₂ ω n' k')[i.1]'i.2),
          T ((thetaSliceBasis s₁ s₂ ω n k)[j.1]'j.2)⟫_ℂ)
        (thetaQ_orth hK hne)
      simpa only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right] using hz
  rw [h0, mul_zero, mul_zero]

private noncomputable def thetaTermD (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (b : Bool)
    (δ : ℤ) (n : ℕ) (k : ℤ) (ξ : ω.GNS) : ω.GNS :=
  if 0 ≤ (n : ℤ) + δ ∧ (k + 1).natAbs ≤ ((n : ℤ) + δ).toNat then
    ((thetaLam ((n : ℤ) + δ).toNat (k + 1) - thetaLam n k : ℝ) : ℂ) •
      thetaQ s₁ s₂ ω ((n : ℤ) + δ).toNat (k + 1)
        (ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaQ s₁ s₂ ω n k ξ))
  else 0

private noncomputable def thetaPartD (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (b : Bool)
    (δ : ℤ) (M : ℕ) (ξ : ω.GNS) : ω.GNS :=
  ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaTermD s₁ s₂ ω b δ n k ξ

private theorem thetaTermD_norm {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    (b : Bool) (δ : ℤ) (hδ : δ.natAbs ≤ 1) (n : ℕ) (k : ℤ) (ξ : ω.GNS) :
    ‖thetaTermD s₁ s₂ ω b δ n k ξ‖ ^ 2 ≤ 2 * ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 := by
  have hT_norm : ‖ω.gnsStarAlgHom (sgen s₁ s₂ b)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun η ↦ ?_
    have hsq : ‖ω.gnsStarAlgHom (sgen s₁ s₂ b) η‖ ^ 2 = ‖η‖ ^ 2 := by
      have h := congrArg Complex.re
        (show ⟪ω.gnsStarAlgHom (sgen s₁ s₂ b) η, ω.gnsStarAlgHom (sgen s₁ s₂ b) η⟫_ℂ = ⟪η, η⟫_ℂ by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star, gns_mul_apply, sgen_iso hK.1 hK.2.1 b, map_one, one_apply_eq_self])
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h; simpa [sq] using h
    rw [one_mul]
    nlinarith only [hsq, norm_nonneg (ω.gnsStarAlgHom (sgen s₁ s₂ b) η), norm_nonneg η]
  dsimp only [thetaTermD]
  split_ifs with h
  · have hnn : (((n : ℤ) + δ).toNat : ℤ) = (n : ℤ) + δ := Int.toNat_of_nonneg h.1
    have hlip : |thetaLam ((n : ℤ) + δ).toNat (k + 1) - thetaLam n k| ≤ Real.sqrt 2 :=
      thetaLam_lip n _ k (k + 1) (by omega) (by omega)
    have hQ_le :
        ‖thetaQ s₁ s₂ ω ((n : ℤ) + δ).toNat (k + 1)
          (ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaQ s₁ s₂ ω n k ξ))‖ ≤
        ‖thetaQ s₁ s₂ ω n k ξ‖ := by
      calc ‖thetaQ s₁ s₂ ω ((n : ℤ) + δ).toNat (k + 1)
              (ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaQ s₁ s₂ ω n k ξ))‖
          ≤ ‖thetaQ s₁ s₂ ω ((n : ℤ) + δ).toNat (k + 1)‖ *
              ‖ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaQ s₁ s₂ ω n k ξ)‖ :=
            (thetaQ s₁ s₂ ω _ _).le_opNorm _
        _ = ‖ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaQ s₁ s₂ ω n k ξ)‖ := by
            rw [thetaQ_norm hK h.2, one_mul]
        _ ≤ ‖ω.gnsStarAlgHom (sgen s₁ s₂ b)‖ * ‖thetaQ s₁ s₂ ω n k ξ‖ :=
            (ω.gnsStarAlgHom (sgen s₁ s₂ b)).le_opNorm _
        _ ≤ 1 * ‖thetaQ s₁ s₂ ω n k ξ‖ := mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)
        _ = ‖thetaQ s₁ s₂ ω n k ξ‖ := one_mul _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hlip2 : |thetaLam ((n : ℤ) + δ).toNat (k + 1) - thetaLam n k| ^ 2 ≤ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlip 2
      rwa [Real.sq_sqrt (by norm_num)] at this
    exact mul_le_mul hlip2 (pow_le_pow_left₀ (norm_nonneg _) hQ_le 2) (sq_nonneg _) (by norm_num)
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]; positivity

private theorem thetaTermD_orth {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    (b : Bool) (δ : ℤ) {n₁ n₂ : ℕ} {k₁ k₂ : ℤ} (ξ : ω.GNS) (hne : (n₁, k₁) ≠ (n₂, k₂)) :
    ⟪thetaTermD s₁ s₂ ω b δ n₁ k₁ ξ, thetaTermD s₁ s₂ ω b δ n₂ k₂ ξ⟫_ℂ = 0 := by
  dsimp only [thetaTermD]
  split_ifs with h1' h2'
  · rw [inner_smul_left, inner_smul_right]
    have hne' : (((n₁ : ℤ) + δ).toNat, k₁ + 1) ≠ (((n₂ : ℤ) + δ).toNat, k₂ + 1) := by
      intro h; apply hne
      have ha := (Prod.mk.inj h).1
      have hb := (Prod.mk.inj h).2
      have h1'' : (((n₁ : ℤ) + δ).toNat : ℤ) = (n₁ : ℤ) + δ := Int.toNat_of_nonneg h1'.1
      have h2'' : (((n₂ : ℤ) + δ).toNat : ℤ) = (n₂ : ℤ) + δ := Int.toNat_of_nonneg h2'.1
      exact Prod.ext (by omega) (by omega)
    have h0_in :
        ⟪thetaQ s₁ s₂ ω ((n₁ : ℤ) + δ).toNat (k₁ + 1)
            (ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaQ s₁ s₂ ω n₁ k₁ ξ)),
          thetaQ s₁ s₂ ω ((n₂ : ℤ) + δ).toNat (k₂ + 1)
            (ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaQ s₁ s₂ ω n₂ k₂ ξ))⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (thetaQ_sa s₁ s₂ ω _ _).star_eq]
      have h0 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦
        ⟪ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaQ s₁ s₂ ω n₁ k₁ ξ),
          S (ω.gnsStarAlgHom (sgen s₁ s₂ b) (thetaQ s₁ s₂ ω n₂ k₂ ξ))⟫_ℂ)
        (thetaQ_orth hK hne')
      simpa only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right] using h0
    rw [h0_in, mul_zero, mul_zero]
  · simp
  · simp
  · simp

private theorem thetaPartD_sum_norm_sq {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    (b : Bool) (δ : ℤ) (s : Finset ℕ) (ξ : ω.GNS) :
    ‖∑ n ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaTermD s₁ s₂ ω b δ n k ξ‖ ^ 2 =
      ∑ n ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖thetaTermD s₁ s₂ ω b δ n k ξ‖ ^ 2 := by
  have hinner :
      ⟪∑ n ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaTermD s₁ s₂ ω b δ n k ξ,
        ∑ n ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaTermD s₁ s₂ ω b δ n k ξ⟫_ℂ =
      ∑ n ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ((‖thetaTermD s₁ s₂ ω b δ n k ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single k]
      · rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      · intro k' _ hne; exact thetaTermD_orth hK b δ ξ fun h ↦ hne (Prod.mk.inj h).2
      · intro h; exact absurd hk h
    · intro n' _ hne
      refine Finset.sum_eq_zero fun k' _ ↦
        thetaTermD_orth hK b δ ξ fun h ↦ hne (Prod.mk.inj h).1
    · intro h; exact absurd hn h
  have hre := congrArg Complex.re hinner
  rw [inner_self_eq_norm_sq_to_K] at hre
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  simpa [sq] using hre

private theorem thetaMkShiftOp {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    (b : Bool) (δ : ℤ) (hδ : δ.natAbs ≤ 1) :
    ∃ Bδ : ω.GNS →L[ℂ] ω.GNS,
      ∀ ξ : ω.GNS, Filter.Tendsto (fun M ↦ thetaPartD s₁ s₂ ω b δ M ξ) Filter.atTop (𝓝 (Bδ ξ)) := by
  have hcauchy : ∀ ξ : ω.GNS, CauchySeq (fun M ↦ thetaPartD s₁ s₂ ω b δ M ξ) := fun ξ ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc := (thetaBessel_summable hK ξ).hasSum.tendsto_sum_nat.cauchySeq
    rcases Metric.cauchySeq_iff.mp hc (ε ^ 2 / 2) (by positivity) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩
    wlog hle : M₁ ≤ M₂ generalizing M₁ M₂
    · rw [dist_comm]; exact this M₂ hM₂ M₁ hM₁ (Nat.le_of_not_le hle)
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    have hsum_split : Finset.range (M₂ + 1) =
        Finset.range (M₁ + 1) ∪ Finset.Ico (M₁ + 1) (M₂ + 1) := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (M₁ + 1)) (Finset.Ico (M₁ + 1) (M₂ + 1)) := by
      rw [Finset.disjoint_left]; intro n h1' h2'
      simp only [Finset.mem_range, Finset.mem_Ico] at h1' h2'; omega
    have hdiff : thetaPartD s₁ s₂ ω b δ M₂ ξ - thetaPartD s₁ s₂ ω b δ M₁ ξ =
        ∑ n ∈ Finset.Ico (M₁ + 1) (M₂ + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          thetaTermD s₁ s₂ ω b δ n k ξ := by
      dsimp only [thetaPartD]; rw [hsum_split, Finset.sum_union hdisj, add_sub_cancel_left]
    have hsq : ‖thetaPartD s₁ s₂ ω b δ M₂ ξ - thetaPartD s₁ s₂ ω b δ M₁ ξ‖ ^ 2 ≤
        2 * ∑ n ∈ Finset.Ico (M₁ + 1) (M₂ + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 := by
      rw [hdiff, thetaPartD_sum_norm_sq hK, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ thetaTermD_norm hK b δ hδ n k ξ
    have hbd := hN₀ (M₂ + 1) (by omega) (M₁ + 1) (by omega)
    rw [Real.dist_eq, hsum_split, Finset.sum_union hdisj, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hbd
    have hsq_lt : ‖thetaPartD s₁ s₂ ω b δ M₂ ξ - thetaPartD s₁ s₂ ω b δ M₁ ξ‖ ^ 2 < ε ^ 2 := by
      linarith only [hsq, hbd]
    nlinarith only [hsq_lt, hε,
      norm_nonneg (thetaPartD s₁ s₂ ω b δ M₂ ξ - thetaPartD s₁ s₂ ω b δ M₁ ξ)]
  let ffun : ω.GNS → ω.GNS := fun ξ ↦
    Classical.choose (cauchySeq_tendsto_of_complete (hcauchy ξ))
  have hftend : ∀ ξ : ω.GNS,
      Filter.Tendsto (fun M ↦ thetaPartD s₁ s₂ ω b δ M ξ) Filter.atTop (𝓝 (ffun ξ)) :=
    fun ξ ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy ξ))
  have hpart_add : ∀ M ξ η,
      thetaPartD s₁ s₂ ω b δ M (ξ + η) =
        thetaPartD s₁ s₂ ω b δ M ξ + thetaPartD s₁ s₂ ω b δ M η := fun M ξ η ↦ by
    dsimp only [thetaPartD, thetaTermD]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [map_add, smul_add]
  have hpart_smul : ∀ M (c : ℂ) ξ,
      thetaPartD s₁ s₂ ω b δ M (c • ξ) = c • thetaPartD s₁ s₂ ω b δ M ξ := fun M c ξ ↦ by
    dsimp only [thetaPartD, thetaTermD]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [map_smul, map_smul, map_smul, smul_comm]
    · rw [smul_zero]
  let flin : ω.GNS →ₗ[ℂ] ω.GNS :=
    { toFun := ffun
      map_add' := fun ξ η ↦ by
        have ht := (hftend ξ).add (hftend η)
        simp_rw [← hpart_add] at ht
        exact tendsto_nhds_unique (hftend (ξ + η)) ht
      map_smul' := fun c ξ ↦ by
        have ht := (hftend ξ).const_smul c
        simp_rw [← hpart_smul] at ht
        exact tendsto_nhds_unique (hftend (c • ξ)) ht }
  have hbd : ∀ ξ : ω.GNS, ‖flin ξ‖ ≤ Real.sqrt 2 * ‖ξ‖ := fun ξ ↦ by
    have hpart_le : ∀ M : ℕ, ‖thetaPartD s₁ s₂ ω b δ M ξ‖ ≤ Real.sqrt 2 * ‖ξ‖ := fun M ↦ by
      have hsq : ‖thetaPartD s₁ s₂ ω b δ M ξ‖ ^ 2 ≤ (Real.sqrt 2 * ‖ξ‖) ^ 2 := by
        dsimp only [thetaPartD]
        rw [thetaPartD_sum_norm_sq hK, mul_pow, Real.sq_sqrt (by norm_num)]
        calc ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
              ‖thetaTermD s₁ s₂ ω b δ n k ξ‖ ^ 2
            ≤ ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
                2 * ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 :=
              Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k _ ↦
                thetaTermD_norm hK b δ hδ n k ξ
          _ = 2 * ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
                ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
          _ ≤ 2 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_left (thetaBessel hK M ξ) (by norm_num)
      nlinarith only [hsq, norm_nonneg (thetaPartD s₁ s₂ ω b δ M ξ),
        mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg ξ)]
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp (hftend ξ))
      (Filter.Eventually.of_forall hpart_le)
  exact ⟨flin.mkContinuous (Real.sqrt 2) hbd, hftend⟩

private theorem thetaSgen_decomp {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    (b : Bool) (n : ℕ) (k : ℤ) (ξ : ω.GNS) :
    let T := ω.gnsStarAlgHom (sgen s₁ s₂ b)
    T (thetaQ s₁ s₂ ω n k ξ) =
      (if 0 ≤ (n : ℤ) + (-1) ∧ (k + 1).natAbs ≤ ((n : ℤ) + (-1)).toNat then
          thetaQ s₁ s₂ ω ((n : ℤ) + (-1)).toNat (k + 1) (T (thetaQ s₁ s₂ ω n k ξ)) else 0) +
      (if 0 ≤ (n : ℤ) + 0 ∧ (k + 1).natAbs ≤ ((n : ℤ) + 0).toNat then
          thetaQ s₁ s₂ ω ((n : ℤ) + 0).toNat (k + 1) (T (thetaQ s₁ s₂ ω n k ξ)) else 0) +
      (if 0 ≤ (n : ℤ) + 1 ∧ (k + 1).natAbs ≤ ((n : ℤ) + 1).toNat then
          thetaQ s₁ s₂ ω ((n : ℤ) + 1).toNat (k + 1) (T (thetaQ s₁ s₂ ω n k ξ)) else 0) := by
  let T := ω.gnsStarAlgHom (sgen s₁ s₂ b)
  have hPn_eq : thetaPn s₁ s₂ ω (n + 1) (T (thetaQ s₁ s₂ ω n k ξ)) = T (thetaQ s₁ s₂ ω n k ξ) := by
    have hev : ∀ᶠ M in Filter.atTop,
        thetaPn s₁ s₂ ω M (T (thetaQ s₁ s₂ ω n k ξ)) =
          thetaPn s₁ s₂ ω (n + 1) (T (thetaQ s₁ s₂ ω n k ξ)) := by
      refine Filter.eventually_atTop.mpr ⟨n + 1, fun M hM ↦ ?_⟩
      dsimp only [thetaPn, thetaQn]
      simp only [sum_apply]
      have hsum_split : Finset.range (M + 1) =
          Finset.range (n + 2) ∪ Finset.Ico (n + 2) (M + 1) := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (n + 2)) (Finset.Ico (n + 2) (M + 1)) := by
        rw [Finset.disjoint_left]; intro m h1' h2'
        simp only [Finset.mem_range, Finset.mem_Ico] at h1' h2'; omega
      rw [hsum_split, Finset.sum_union hdisj, add_eq_left]
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
      have hm_gt : n + 2 ≤ m := (Finset.mem_Ico.mp hm).1
      have hz := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ)
        (thetaSgen_band hK b n m k k' (by omega))
      simpa only [ContinuousLinearMap.comp_apply, zero_apply] using hz
    exact (tendsto_nhds_unique (thetaPn_tendsto hK hgen (T (thetaQ s₁ s₂ ω n k ξ)))
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))).symm
  dsimp only
  conv_lhs => rw [← hPn_eq]
  dsimp only [thetaPn, thetaQn]
  simp only [sum_apply]
  have hzero_other : ∀ m ∈ Finset.range (n + 2), ∀ k' ∈ Finset.Icc (-(m : ℤ)) m,
      ¬ (k' = k + 1 ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ 1) →
      thetaQ s₁ s₂ ω m k' (T (thetaQ s₁ s₂ ω n k ξ)) = 0 := by
    intro m _ k' _ hnot
    have hz := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) (thetaSgen_band hK b n m k k' hnot)
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using hz
  have hstep_m : ∀ m ∈ Finset.range (n + 2),
      (∑ k' ∈ Finset.Icc (-(m : ℤ)) m, thetaQ s₁ s₂ ω m k' (T (thetaQ s₁ s₂ ω n k ξ))) =
        if (k + 1).natAbs ≤ m ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ 1 then
          thetaQ s₁ s₂ ω m (k + 1) (T (thetaQ s₁ s₂ ω n k ξ))
        else 0 := fun m hm ↦ by
    by_cases h : (k + 1).natAbs ≤ m ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ 1
    · rw [ite_eq_left h, Finset.sum_eq_single (k + 1)]
      · intro k' hk' hne; exact hzero_other m hm k' hk' (fun hc ↦ hne hc.1)
      · intro hmem; exact absurd (Finset.mem_Icc.mpr (by omega)) hmem
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun k' hk' ↦ hzero_other m hm k' hk' fun hc ↦ ?_
      have hk'_le : k'.natAbs ≤ m := by have := Finset.mem_Icc.mp hk'; omega
      rw [hc.1] at hk'_le
      exact h ⟨hk'_le, hc.2⟩
  rw [Finset.sum_congr rfl hstep_m]
  cases n with
  | zero =>
    by_cases hk0 : k = 0
    · subst hk0
      have hrg : (Finset.range 2 : Finset ℕ) = {0, 1} := by decide
      rw [hrg, Finset.sum_pair (by decide)]
      have hc0 : ¬ ((0 + 1 : ℤ).natAbs ≤ 0 ∧
          (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)).natAbs ≤ 1) := by decide
      have hc1 : (0 + 1 : ℤ).natAbs ≤ 1 ∧ (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)).natAbs ≤ 1 := by decide
      have hr1 : ¬ ((0 : ℤ) ≤ (0 : ℕ) + (-1) ∧
          (0 + 1 : ℤ).natAbs ≤ (((0 : ℕ) : ℤ) + (-1)).toNat) := by decide
      have hr2 : ¬ ((0 : ℤ) ≤ (0 : ℕ) + 0 ∧
          (0 + 1 : ℤ).natAbs ≤ (((0 : ℕ) : ℤ) + 0).toNat) := by decide
      have hr3 : (0 : ℤ) ≤ (0 : ℕ) + 1 ∧
          (0 + 1 : ℤ).natAbs ≤ (((0 : ℕ) : ℤ) + 1).toNat := by decide
      have ht3 : (((0 : ℕ) : ℤ) + 1).toNat = 1 := by decide
      rw [ite_eq_right hc0, ite_eq_left hc1, ite_eq_right hr1, ite_eq_right hr2,
        ite_eq_left hr3, ht3, zero_add, zero_add, zero_add, zero_add]
    · have hQ0 : thetaQ s₁ s₂ ω 0 k = 0 := by
        ext η; rw [thetaQ_apply, zero_apply]
        have hlen0 : (thetaSliceBasis s₁ s₂ ω 0 k).length = 0 := by
          dsimp only [thetaSliceBasis]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        refine Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim
      simp [hQ0]
  | succ n' =>
    have hsub : {n', n' + 1, n' + 2} ⊆ Finset.range (n' + 1 + 2) := by
      intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Finset.mem_range]; rcases hm with rfl | rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · have hni1 : n' ∉ ({n' + 1, n' + 2} : Finset ℕ) := by simp
      have hni2 : n' + 1 ≠ n' + 2 := by omega
      rw [Finset.sum_insert hni1, Finset.sum_pair hni2]
      have ha : (((n' + 1 : ℕ) : ℤ) + (-1)).toNat = n' := by omega
      have hb : (((n' + 1 : ℕ) : ℤ) + 0).toNat = n' + 1 := by omega
      have hc : (((n' + 1 : ℕ) : ℤ) + 1).toNat = n' + 2 := by omega
      have h0a : (0 : ℤ) ≤ (n' + 1 : ℕ) + (-1) := by omega
      have h0b : (0 : ℤ) ≤ (n' + 1 : ℕ) + 0 := by omega
      have h0c : (0 : ℤ) ≤ (n' + 1 : ℕ) + 1 := by omega
      have hd1 : ((n' : ℤ) - ((n' + 1 : ℕ) : ℤ)).natAbs ≤ 1 := by omega
      have hd2 : (((n' + 1 : ℕ) : ℤ) - ((n' + 1 : ℕ) : ℤ)).natAbs ≤ 1 := by omega
      have hd3 : (((n' + 2 : ℕ) : ℤ) - ((n' + 1 : ℕ) : ℤ)).natAbs ≤ 1 := by omega
      simp only [ha, hb, hc, h0a, h0b, h0c, hd1, hd2, hd3, true_and, and_true]
      abel
    · intro m hm hnot
      rw [ite_eq_right]; rintro ⟨_, hdist⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [Finset.mem_range] at hm; omega

private theorem thetaDiracComm_sgen_exists {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    (b : Bool) :
    let R_D := thetaResolvent hK
    ∃ C : ω.GNS →L[ℂ] ω.GNS,
      (R_D.comp C).comp R_D =
        -(R_D.comp (ω.gnsStarAlgHom (sgen s₁ s₂ b)) -
          (ω.gnsStarAlgHom (sgen s₁ s₂ b)).comp R_D) ∧
      C ≠ 0 := by
  let R_D := thetaResolvent hK
  let T := ω.gnsStarAlgHom (sgen s₁ s₂ b)
  rcases thetaMkShiftOp hK b (-1) (by decide) with ⟨Bm1, hBm1⟩
  rcases thetaMkShiftOp hK b 0 (by decide) with ⟨B0, hB0⟩
  rcases thetaMkShiftOp hK b 1 (by decide) with ⟨B1, hB1⟩
  let C : ω.GNS →L[ℂ] ω.GNS := Bm1 + B0 + B1
  have hBm : ∀ (δ : ℤ) (Bδ : ω.GNS →L[ℂ] ω.GNS) (n : ℕ) (k : ℤ) (_ : k.natAbs ≤ n) (ξ : ω.GNS),
      (∀ ζ, Filter.Tendsto (fun M ↦ thetaPartD s₁ s₂ ω b δ M ζ) Filter.atTop (𝓝 (Bδ ζ))) →
      Bδ (thetaQ s₁ s₂ ω n k ξ) = thetaTermD s₁ s₂ ω b δ n k ξ := fun δ Bδ n k hk ξ hBδ ↦ by
    have hev : ∀ᶠ M in Filter.atTop,
        thetaPartD s₁ s₂ ω b δ M (thetaQ s₁ s₂ ω n k ξ) = thetaTermD s₁ s₂ ω b δ n k ξ := by
      refine Filter.eventually_atTop.mpr ⟨n, fun M hM ↦ ?_⟩
      dsimp only [thetaPartD]
      rw [Finset.sum_eq_single n]
      · rw [Finset.sum_eq_single k]
        · dsimp only [thetaTermD]
          have hqq := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) (thetaQ_idem hK n k)
          rw [ContinuousLinearMap.comp_apply] at hqq; simp only [hqq]
        · intro k' _ hne
          dsimp only [thetaTermD]
          have hqq := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ)
            (thetaQ_orth hK (n := n) (n' := n) (k := k') (k' := k) fun h ↦ hne (Prod.mk.inj h).2)
          rw [ContinuousLinearMap.comp_apply, zero_apply] at hqq; simp [hqq]
        · intro h; exact absurd (Finset.mem_Icc.mpr (by omega)) h
      · intro n' _ hne
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        dsimp only [thetaTermD]
        have hqq := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ)
          (thetaQ_orth hK (n := n') (n' := n) (k := k') (k' := k) fun h ↦ hne (Prod.mk.inj h).1)
        rw [ContinuousLinearMap.comp_apply, zero_apply] at hqq; simp [hqq]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    exact tendsto_nhds_unique (hBδ (thetaQ s₁ s₂ ω n k ξ))
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hC_on_Q : ∀ (n : ℕ) (k : ℤ) (_ : k.natAbs ≤ n) (ξ : ω.GNS),
      R_D (C (R_D (thetaQ s₁ s₂ ω n k ξ))) = (T.comp R_D - R_D.comp T) (thetaQ s₁ s₂ ω n k ξ) := by
    intro n k hk ξ
    have hRDQ : R_D (thetaQ s₁ s₂ ω n k ξ) = ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k ξ := by
      simpa only [ContinuousLinearMap.comp_apply, smul_apply] using
        congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) (thetaResolvent_comp_Q hK hk)
    have hterm_comb : ∀ δ : ℤ,
        ((thetaMu n k : ℝ) : ℂ) • R_D (thetaTermD s₁ s₂ ω b δ n k ξ) =
          ((thetaMu n k : ℝ) : ℂ) •
            (if 0 ≤ (n : ℤ) + δ ∧ (k + 1).natAbs ≤ ((n : ℤ) + δ).toNat then
              thetaQ s₁ s₂ ω ((n : ℤ) + δ).toNat (k + 1) (T (thetaQ s₁ s₂ ω n k ξ)) else 0) -
          (if 0 ≤ (n : ℤ) + δ ∧ (k + 1).natAbs ≤ ((n : ℤ) + δ).toNat then
            ((thetaMu ((n : ℤ) + δ).toNat (k + 1) : ℝ) : ℂ) •
              thetaQ s₁ s₂ ω ((n : ℤ) + δ).toNat (k + 1) (T (thetaQ s₁ s₂ ω n k ξ)) else 0) := by
      intro δ
      dsimp only [thetaTermD]
      split_ifs with h
      · rw [map_smul]
        have h1' := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (T (thetaQ s₁ s₂ ω n k ξ)))
          (thetaResolvent_comp_Q hK h.2)
        rw [ContinuousLinearMap.comp_apply, smul_apply] at h1'
        rw [h1', smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hcoef : thetaMu n k * (thetaLam ((n : ℤ) + δ).toNat (k + 1) - thetaLam n k) *
            thetaMu ((n : ℤ) + δ).toNat (k + 1) =
            thetaMu n k - thetaMu ((n : ℤ) + δ).toNat (k + 1) := by
          have hl1 : thetaLam ((n : ℤ) + δ).toNat (k + 1) ≠ 0 := (thetaLam_pos _ _).ne'
          have hl2 : thetaLam n k ≠ 0 := (thetaLam_pos _ _).ne'
          dsimp only [thetaMu]; field_simp [hl1, hl2]
        rw [hcoef, Complex.ofReal_sub, sub_smul]
      · simp
    have hT_decomp := thetaSgen_decomp hK hgen b n k ξ
    have hRD_T : R_D (T (thetaQ s₁ s₂ ω n k ξ)) =
        (if 0 ≤ (n : ℤ) + (-1) ∧ (k + 1).natAbs ≤ ((n : ℤ) + (-1)).toNat then
            ((thetaMu ((n : ℤ) + (-1)).toNat (k + 1) : ℝ) : ℂ) •
              thetaQ s₁ s₂ ω ((n : ℤ) + (-1)).toNat (k + 1) (T (thetaQ s₁ s₂ ω n k ξ)) else 0) +
        (if 0 ≤ (n : ℤ) + 0 ∧ (k + 1).natAbs ≤ ((n : ℤ) + 0).toNat then
            ((thetaMu ((n : ℤ) + 0).toNat (k + 1) : ℝ) : ℂ) •
              thetaQ s₁ s₂ ω ((n : ℤ) + 0).toNat (k + 1) (T (thetaQ s₁ s₂ ω n k ξ)) else 0) +
        (if 0 ≤ (n : ℤ) + 1 ∧ (k + 1).natAbs ≤ ((n : ℤ) + 1).toNat then
            ((thetaMu ((n : ℤ) + 1).toNat (k + 1) : ℝ) : ℂ) •
              thetaQ s₁ s₂ ω ((n : ℤ) + 1).toNat (k + 1) (T (thetaQ s₁ s₂ ω n k ξ)) else 0) := by
      conv_lhs => rw [hT_decomp]
      rw [map_add, map_add]
      have hstep : ∀ δ : ℤ,
          R_D (if 0 ≤ (n : ℤ) + δ ∧ (k + 1).natAbs ≤ ((n : ℤ) + δ).toNat then
              thetaQ s₁ s₂ ω ((n : ℤ) + δ).toNat (k + 1) (T (thetaQ s₁ s₂ ω n k ξ)) else 0) =
            if 0 ≤ (n : ℤ) + δ ∧ (k + 1).natAbs ≤ ((n : ℤ) + δ).toNat then
              ((thetaMu ((n : ℤ) + δ).toNat (k + 1) : ℝ) : ℂ) •
                thetaQ s₁ s₂ ω ((n : ℤ) + δ).toNat (k + 1) (T (thetaQ s₁ s₂ ω n k ξ)) else 0 := by
        intro δ; split_ifs with h
        · simpa only [ContinuousLinearMap.comp_apply, smul_apply] using
            congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (T (thetaQ s₁ s₂ ω n k ξ)))
              (thetaResolvent_comp_Q hK h.2)
        · rw [map_zero]
      rw [hstep (-1), hstep 0, hstep 1]
    rw [hRDQ, map_smul, map_smul]
    dsimp only [C]
    rw [add_apply, add_apply, hBm (-1) Bm1 n k hk ξ hBm1, hBm 0 B0 n k hk ξ hB0,
      hBm 1 B1 n k hk ξ hB1, map_add, map_add, smul_add, smul_add,
      hterm_comb (-1), hterm_comb 0, hterm_comb 1]
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hRDQ, map_smul]
    conv_rhs =>
      rw [hRD_T]
      arg 1
      rw [hT_decomp, smul_add, smul_add]
    abel
  have hC_id : (R_D.comp C).comp R_D = -(R_D.comp T - T.comp R_D) := by
    ext ξ
    have hpart : ∀ M : ℕ,
        ((R_D.comp C).comp R_D) (thetaPn s₁ s₂ ω M ξ) =
          (-(R_D.comp T - T.comp R_D)) (thetaPn s₁ s₂ ω M ξ) := fun M ↦ by
      dsimp only [thetaPn, thetaQn]
      simp only [sum_apply, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k.natAbs ≤ n := by have := Finset.mem_Icc.mp hk; omega
      have h := hC_on_Q n k hk_le ξ
      change R_D (C (R_D (thetaQ s₁ s₂ ω n k ξ))) =
        -(R_D (T (thetaQ s₁ s₂ ω n k ξ)) - T (R_D (thetaQ s₁ s₂ ω n k ξ)))
      rw [h, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]; abel
    have ht1 := (((R_D.comp C).comp R_D).continuous.tendsto ξ).comp (thetaPn_tendsto hK hgen ξ)
    have ht2 := ((-(R_D.comp T - T.comp R_D)).continuous.tendsto ξ).comp (thetaPn_tendsto hK hgen ξ)
    simp_rw [Function.comp_def, hpart] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hC_ne0 : C ≠ 0 := by
    intro h0
    have hcomm0 : R_D.comp T - T.comp R_D = 0 := by
      have h := hC_id
      rw [h0, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] at h
      exact neg_eq_zero.mp h.symm
    have hvec := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (cycVec ω)) hcomm0
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      thetaResolvent_cycVec hK, zero_apply, sub_eq_zero] at hvec
    have hmem11 : thetaEHat s₁ s₂ ω [b] [] ∈ thetaSliceBasis s₁ s₂ ω 1 1 := by
      dsimp only [thetaSliceBasis]
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      exact List.mem_map.mpr ⟨([b], []),
        (pairList_mem (pLen 1 1) (qLen 1 1) _).mpr ⟨by simp [pLen], by simp [qLen]⟩, rfl⟩
    have hsb_eq : T (cycVec ω) = thetaEHat s₁ s₂ ω [b] [] := by
      dsimp only [T, thetaEHat, mUnit, sWord, wordWt]; simp [Real.sqrt_one]
    have hQ11_s : thetaQ s₁ s₂ ω 1 1 (T (cycVec ω)) = T (cycVec ω) := by
      rw [hsb_eq]; exact thetaQ_fixes_mem hK 1 1 hmem11
    have hRD_s : R_D (T (cycVec ω)) = ((thetaMu 1 1 : ℝ) : ℂ) • T (cycVec ω) := by
      have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (T (cycVec ω)))
        (thetaResolvent_comp_Q hK (n := 1) (k := 1) (by decide))
      rwa [ContinuousLinearMap.comp_apply, smul_apply, hQ11_s] at h
    rw [hRD_s] at hvec
    have hne_s : T (cycVec ω) ≠ 0 := by
      intro hz
      have h1' : ⟪thetaEHat s₁ s₂ ω [b] [], thetaEHat s₁ s₂ ω [b] []⟫_ℂ = 1 := by
        simpa using thetaEHat_inner_eq_len hK (u := [b]) (v := []) (a := [b]) (b := []) rfl rfl
      rw [← hsb_eq, hz, inner_zero_right] at h1'
      exact one_ne_zero h1'.symm
    have hmu11_eq1 : ((thetaMu 1 1 : ℝ) : ℂ) = 1 := by
      have hsub : (((thetaMu 1 1 : ℝ) : ℂ) - 1) • T (cycVec ω) = 0 := by
        rw [sub_smul, one_smul, hvec, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne_s)
    have hmu11_lt1 : thetaMu 1 1 < 1 := by
      dsimp only [thetaMu, thetaLam]
      have hgt : (1 : ℝ) < Real.sqrt (1 + ((1 : ℕ) : ℝ) ^ 2 + ((1 : ℤ) : ℝ) ^ 2) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact inv_lt_one_of_one_lt₀ hgt
    exact hmu11_lt1.ne (Complex.ofReal_injective (by rw [hmu11_eq1, Complex.ofReal_one]))
  exact ⟨C, hC_id, hC_ne0⟩

private noncomputable def thetaHeatWt (t : ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  Real.exp (-(t * ((n : ℝ) ^ 2 + (k : ℝ) ^ 2)))

private noncomputable def thetaHeatBd (t : ℝ) (n : ℕ) : ℝ :=
  ((2 * n + 1 : ℝ) * (3 * (4 : ℝ) ^ n)) * Real.exp (-(t * (n : ℝ) ^ 2))

private theorem thetaHeatBd_summable {t : ℝ} (ht_pos : 0 < t) :
    Summable (thetaHeatBd t) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Real.log 4 + 2) / t)
  have hgeom : Summable (fun n : ℕ ↦ (9 : ℝ) * (Real.exp (-1)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left 9
  refine Summable.of_nonneg_of_le (f := fun n : ℕ ↦
      if n < N₀ then thetaHeatBd t n else (9 : ℝ) * (Real.exp (-1)) ^ n)
    (fun n ↦ by dsimp only [thetaHeatBd]; positivity) (fun n ↦ ?_) ?_
  · by_cases hlt : n < N₀
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt]
      have hnge : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_not_lt hlt
      have htn : Real.log 4 + 2 ≤ t * (n : ℝ) := by
        have h1' : Real.log 4 + 2 < (N₀ : ℝ) * t := (div_lt_iff₀ ht_pos).mp hN₀
        have h2' : t * (N₀ : ℝ) ≤ t * (n : ℝ) := mul_le_mul_of_nonneg_left hnge ht_pos.le
        linarith only [h1', h2', mul_comm (N₀ : ℝ) t]
      have hlin_exp : (2 * (n : ℝ) + 1) ≤ 3 * Real.exp (n : ℝ) := by
        have h1' : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := Real.add_one_le_exp (n : ℝ)
        linarith only [h1', Real.exp_pos (n : ℝ)]
      have h4_eq : (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]
        exact (Real.rpow_natCast 4 n).symm
      have hexp_pow : (Real.exp (-1)) ^ n = Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hcomb : (n : ℝ) + (n : ℝ) * Real.log 4 + -(t * (n : ℝ) ^ 2) ≤ -(n : ℝ) := by
        nlinarith only [htn, Nat.cast_nonneg (α := ℝ) n]
      dsimp only [thetaHeatBd]
      calc ((2 * (n : ℝ) + 1) * (3 * (4 : ℝ) ^ n)) * Real.exp (-(t * (n : ℝ) ^ 2))
          ≤ ((3 * Real.exp (n : ℝ)) * (3 * Real.exp ((n : ℝ) * Real.log 4))) *
              Real.exp (-(t * (n : ℝ) ^ 2)) := by
            rw [h4_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlin_exp (by positivity)) (Real.exp_pos _).le
        _ = 9 * (Real.exp (n : ℝ) * Real.exp ((n : ℝ) * Real.log 4) *
              Real.exp (-(t * (n : ℝ) ^ 2))) := by ring
        _ = 9 * Real.exp ((n : ℝ) + (n : ℝ) * Real.log 4 + -(t * (n : ℝ) ^ 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ 9 * Real.exp (-(n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomb) (by norm_num)
        _ = 9 * (Real.exp (-1)) ^ n := by rw [hexp_pow]
  · refine hgeom.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_lt_nat N₀).subset fun n hn ↦ ?_
    by_contra hge
    have hnot : ¬ n < N₀ := hge
    exact hn (by simp [hnot])

private noncomputable def thetaHeatTerm (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (t : ℝ) (n : ℕ) :
    ω.GNS →L[ℂ] ω.GNS :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((thetaHeatWt t n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k

private noncomputable def thetaTrTerm (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (t : ℝ) (a : A) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((thetaHeatWt t n k : ℝ) : ℂ) *
    ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
      ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
        ω.gnsStarAlgHom a ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ

private theorem thetaHeatTerm_summable {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    {t : ℝ} (ht_pos : 0 < t) : Summable (thetaHeatTerm s₁ s₂ ω t) := by
  refine Summable.of_norm_bounded (thetaHeatBd_summable ht_pos) fun n ↦ ?_
  dsimp only [thetaHeatTerm]
  calc ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((thetaHeatWt t n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k‖
      ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖((thetaHeatWt t n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc (-(n : ℤ)) n, Real.exp (-(t * (n : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_le : k.natAbs ≤ n := by have := Finset.mem_Icc.mp hk; omega
        rw [norm_smul, Complex.norm_real]
        dsimp only [thetaHeatWt]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, thetaQ_norm hK hk_le, mul_one]
        exact Real.exp_le_exp.mpr (by nlinarith only [ht_pos, sq_nonneg (k : ℝ)])
    _ = (2 * (n : ℝ) + 1) * Real.exp (-(t * (n : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by rw [Int.card_Icc]; omega
        rw [hcard]; push_cast; rfl
    _ ≤ thetaHeatBd t n := by
        dsimp only [thetaHeatBd]
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact le_mul_of_one_le_right (by positivity) (by linarith only [h4])

private theorem thetaTrTerm_summable {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    {t : ℝ} (ht_pos : 0 < t) (a : A) : Summable (thetaTrTerm s₁ s₂ ω t a) := by
  refine Summable.of_norm_bounded ((thetaHeatBd_summable ht_pos).mul_left ‖a‖) fun n ↦ ?_
  dsimp only [thetaTrTerm]
  have hpi_le : ‖ω.gnsStarAlgHom a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom a
  calc ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((thetaHeatWt t n k : ℝ) : ℂ) *
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
              ω.gnsStarAlgHom a ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ‖
      ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖((thetaHeatWt t n k : ℝ) : ℂ) *
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
              ω.gnsStarAlgHom a ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc (-(n : ℤ)) n,
          ‖a‖ * (3 * (4 : ℝ) ^ n) * Real.exp (-(t * (n : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ thetaHeatWt t n k from (Real.exp_pos _).le)]
        have hinner_le :
            ‖∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                ω.gnsStarAlgHom a ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ‖ ≤
            ‖a‖ * (3 * (4 : ℝ) ^ n) := by
          calc ‖∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                  ω.gnsStarAlgHom a ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ‖
              ≤ ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                  ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                    ω.gnsStarAlgHom a ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, ‖a‖ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hvi : ‖(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2‖ = 1 := by
                  have hsq : ‖(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2‖ ^ 2 = 1 := by
                    have h := congrArg Complex.re ((thetaSliceBasis_onb hK n k).1 i)
                    rw [inner_self_eq_norm_sq_to_K] at h; simpa [sq] using h
                  nlinarith only [hsq, norm_nonneg ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)]
                calc ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                        ω.gnsStarAlgHom a ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ‖
                    ≤ ‖(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2‖ *
                        ‖ω.gnsStarAlgHom a ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ :=
                      norm_inner_le_norm _ _
                  _ ≤ 1 * (‖ω.gnsStarAlgHom a‖ * 1) := by
                      rw [hvi]
                      exact mul_le_mul_of_nonneg_left
                        ((ω.gnsStarAlgHom a).le_opNorm _ |>.trans (by rw [hvi])) zero_le_one
                  _ ≤ ‖a‖ := by linarith only [hpi_le]
            _ = ((thetaSliceBasis s₁ s₂ ω n k).length : ℝ) * ‖a‖ := by simp
            _ ≤ (3 * (4 : ℝ) ^ n) * ‖a‖ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast thetaSliceBasis_len_le s₁ s₂ ω n k)
                  (norm_nonneg a)
            _ = ‖a‖ * (3 * (4 : ℝ) ^ n) := mul_comm _ _
        have hhwt_le : thetaHeatWt t n k ≤ Real.exp (-(t * (n : ℝ) ^ 2)) :=
          Real.exp_le_exp.mpr (by nlinarith only [ht_pos, sq_nonneg (k : ℝ)])
        calc thetaHeatWt t n k * ‖∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                  ω.gnsStarAlgHom a ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ‖
            ≤ Real.exp (-(t * (n : ℝ) ^ 2)) * (‖a‖ * (3 * (4 : ℝ) ^ n)) :=
              mul_le_mul hhwt_le hinner_le (norm_nonneg _) (Real.exp_pos _).le
          _ = ‖a‖ * (3 * (4 : ℝ) ^ n) * Real.exp (-(t * (n : ℝ) ^ 2)) := by ring
    _ = ‖a‖ * thetaHeatBd t n := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by rw [Int.card_Icc]; omega
        rw [hcard]; dsimp only [thetaHeatBd]; push_cast; ring

private theorem thetaTrTerm_nonneg (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) (t : ℝ)
    {p : A} (hp : (0 : A) ≤ p) (n : ℕ) : (0 : ℂ) ≤ thetaTrTerm s₁ s₂ ω t p n := by
  dsimp only [thetaTrTerm]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hsum_nn : (0 : ℂ) ≤ ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
      ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
        ω.gnsStarAlgHom p ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ :=
    Finset.sum_nonneg fun i _ ↦ gns_inner_nn ω ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2) hp
  rw [Complex.le_def] at hsum_nn ⊢
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (Real.exp_pos _).le hsum_nn.1
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← hsum_nn.2, Complex.zero_im, mul_zero]

private noncomputable def thetaHeatTrace {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    {t : ℝ} (ht_pos : 0 < t) : A →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun a ↦ ∑' n : ℕ, thetaTrTerm s₁ s₂ ω t a n
      map_add' := fun a b ↦ by
        have hpt : ∀ n, thetaTrTerm s₁ s₂ ω t (a + b) n =
            thetaTrTerm s₁ s₂ ω t a n + thetaTrTerm s₁ s₂ ω t b n := fun n ↦ by
          dsimp only [thetaTrTerm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [map_add, add_apply, inner_add_right]
        simp_rw [hpt]
        exact (thetaTrTerm_summable hK ht_pos a).tsum_add (thetaTrTerm_summable hK ht_pos b)
      map_smul' := fun c a ↦ by
        have hpt : ∀ n, thetaTrTerm s₁ s₂ ω t (c • a) n =
            c * thetaTrTerm s₁ s₂ ω t a n := fun n ↦ by
          dsimp only [thetaTrTerm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_left_comm]
          refine congrArg _ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_apply, inner_smul_right]
        simp_rw [hpt]
        exact tsum_mul_left }
  monotone' := fun x y hxy ↦ by
    have hsub_nn : (0 : A) ≤ y - x := sub_nonneg.mpr hxy
    have hpt_sub : ∀ n, thetaTrTerm s₁ s₂ ω t y n - thetaTrTerm s₁ s₂ ω t x n =
        thetaTrTerm s₁ s₂ ω t (y - x) n := fun n ↦ by
      dsimp only [thetaTrTerm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_sub, sub_apply, inner_sub_right]
    change ∑' n : ℕ, thetaTrTerm s₁ s₂ ω t x n ≤ ∑' n : ℕ, thetaTrTerm s₁ s₂ ω t y n
    rw [← sub_nonneg,
      ← (thetaTrTerm_summable hK ht_pos y).tsum_sub (thetaTrTerm_summable hK ht_pos x)]
    simp_rw [hpt_sub]
    have hnn := thetaTrTerm_nonneg s₁ s₂ ω t hsub_nn
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [show (∑' n, thetaTrTerm s₁ s₂ ω t (y - x) n).re =
          ∑' n, (thetaTrTerm s₁ s₂ ω t (y - x) n).re from
        Complex.reCLM.map_tsum (thetaTrTerm_summable hK ht_pos (y - x))]
      exact tsum_nonneg fun n ↦ (Complex.le_def.mp (hnn n)).1
    · rw [show (∑' n, thetaTrTerm s₁ s₂ ω t (y - x) n).im =
          ∑' n, (thetaTrTerm s₁ s₂ ω t (y - x) n).im from
        Complex.imCLM.map_tsum (thetaTrTerm_summable hK ht_pos (y - x))]
      have hz : ∀ n, (thetaTrTerm s₁ s₂ ω t (y - x) n).im = 0 := fun n ↦
        (Complex.le_def.mp (hnn n)).2.symm
      simp [hz]

private theorem thetaHeatKernel_exists {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    (s : A) (hs : s ≠ 0) :
    let R_D := thetaResolvent hK
    ∃ (H_t : ω.GNS →L[ℂ] ω.GNS) (τ_t : A →ₚ[ℂ] ℂ),
      IsSelfAdjoint H_t ∧
      Function.Injective H_t ∧
      H_t.comp (thetaQ s₁ s₂ ω 0 0) = thetaQ s₁ s₂ ω 0 0 ∧
      ‖H_t.comp (thetaQ s₁ s₂ ω 1 0)‖ =
        NormedSpace.exp
          (-(‖s‖ * ((‖R_D.comp (thetaQ s₁ s₂ ω 1 0)‖ * ‖R_D.comp (thetaQ s₁ s₂ ω 1 0)‖)⁻¹ - 1))) ∧
      ‖H_t.comp (thetaQ s₁ s₂ ω 1 1)‖ =
        NormedSpace.exp
          (-(‖s‖ * ((‖R_D.comp (thetaQ s₁ s₂ ω 1 1)‖ * ‖R_D.comp (thetaQ s₁ s₂ ω 1 1)‖)⁻¹ - 1))) ∧
      ‖H_t.comp (thetaQ s₁ s₂ ω 1 (-1))‖ =
        NormedSpace.exp (-(‖s‖ *
          ((‖R_D.comp (thetaQ s₁ s₂ ω 1 (-1))‖ * ‖R_D.comp (thetaQ s₁ s₂ ω 1 (-1))‖)⁻¹ - 1))) ∧
      ‖H_t.comp (thetaQ s₁ s₂ ω 2 0)‖ =
        NormedSpace.exp
          (-(‖s‖ * ((‖R_D.comp (thetaQ s₁ s₂ ω 2 0)‖ * ‖R_D.comp (thetaQ s₁ s₂ ω 2 0)‖)⁻¹ - 1))) ∧
      (∀ ξ : ω.GNS, ⟪ξ, H_t (thetaQ s₁ s₂ ω 1 0 ξ)⟫_ℂ =
        ((‖H_t.comp (thetaQ s₁ s₂ ω 1 0)‖ : ℝ) : ℂ) * ⟪ξ, thetaQ s₁ s₂ ω 1 0 ξ⟫_ℂ) ∧
      (∀ ξ : ω.GNS, ⟪ξ, H_t (thetaQ s₁ s₂ ω 1 1 ξ)⟫_ℂ =
        ((‖H_t.comp (thetaQ s₁ s₂ ω 1 1)‖ : ℝ) : ℂ) * ⟪ξ, thetaQ s₁ s₂ ω 1 1 ξ⟫_ℂ) ∧
      (∀ ξ : ω.GNS, ⟪ξ, H_t (thetaQ s₁ s₂ ω 1 (-1) ξ)⟫_ℂ =
        ((‖H_t.comp (thetaQ s₁ s₂ ω 1 (-1))‖ : ℝ) : ℂ) * ⟪ξ, thetaQ s₁ s₂ ω 1 (-1) ξ⟫_ℂ) ∧
      (∀ ξ : ω.GNS, ⟪ξ, H_t (thetaQ s₁ s₂ ω 2 0 ξ)⟫_ℂ =
        ((‖H_t.comp (thetaQ s₁ s₂ ω 2 0)‖ : ℝ) : ℂ) * ⟪ξ, thetaQ s₁ s₂ ω 2 0 ξ⟫_ℂ) ∧
      1 < (τ_t 1).re ∧
      (∀ a : A, 0 ≤ a → (ω a).re ≤ (τ_t a).re) ∧
      (∀ v : ω.GNS, 0 ≤ (⟪v, H_t v⟫_ℂ).re ∧ (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re * (⟪v, v⟫_ℂ).re) ∧
      (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
        (⟪ω.gnsStarAlgHom a (cycVec ω), H_t (ω.gnsStarAlgHom a (cycVec ω))⟫_ℂ +
          ⟪ω.gnsStarAlgHom b (cycVec ω), H_t (ω.gnsStarAlgHom b (cycVec ω))⟫_ℂ).re ≤
          (τ_t 1).re) := by
  let t : ℝ := ‖s‖
  have ht_pos : 0 < t := norm_pos_iff.mpr hs
  have hH_summ := thetaHeatTerm_summable hK ht_pos
  let H_t : ω.GNS →L[ℂ] ω.GNS := ∑' n : ℕ, thetaHeatTerm s₁ s₂ ω t n
  let τ_t : A →ₚ[ℂ] ℂ := thetaHeatTrace hK ht_pos
  have hHt_sa : IsSelfAdjoint H_t := by
    have hterm_sa : ∀ n : ℕ, star (thetaHeatTerm s₁ s₂ ω t n) = thetaHeatTerm s₁ s₂ ω t n := by
      intro n
      dsimp only [thetaHeatTerm]; rw [star_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_smul, (thetaQ_sa s₁ s₂ ω n k).star_eq, Complex.star_def, Complex.conj_ofReal]
    have hs1 : HasSum (thetaHeatTerm s₁ s₂ ω t) H_t := hH_summ.hasSum
    have hs2 : HasSum (fun n ↦ star (thetaHeatTerm s₁ s₂ ω t n)) (star H_t) := by
      rw [HasSum]
      simpa only [Function.comp_def, star_sum] using (continuous_star.tendsto H_t).comp hs1
    simp_rw [hterm_sa] at hs2
    exact hs2.unique hs1
  have hHt_comp_Q : ∀ {n : ℕ} {k : ℤ}, k.natAbs ≤ n →
      H_t.comp (thetaQ s₁ s₂ ω n k) = ((thetaHeatWt t n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
    intro n k hk
    have hs1 : HasSum (fun m ↦ (thetaHeatTerm s₁ s₂ ω t m).comp (thetaQ s₁ s₂ ω n k))
        (H_t.comp (thetaQ s₁ s₂ ω n k)) :=
      ((ContinuousLinearMap.compL ℂ ω.GNS ω.GNS ω.GNS).flip
        (thetaQ s₁ s₂ ω n k)).hasSum hH_summ.hasSum
    have hterm_eq : ∀ m : ℕ, (thetaHeatTerm s₁ s₂ ω t m).comp (thetaQ s₁ s₂ ω n k) =
        if m = n then ((thetaHeatWt t n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k else 0 := fun m ↦ by
      dsimp only [thetaHeatTerm]
      rw [sum_comp_clm]
      by_cases hmn : m = n
      · subst hmn
        rw [ite_eq_left rfl, Finset.sum_eq_single k]
        · rw [ContinuousLinearMap.smul_comp, thetaQ_idem hK m k]
        · intro k' _ hne
          rw [ContinuousLinearMap.smul_comp, thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).2,
            smul_zero]
        · intro hmem; exact absurd (Finset.mem_Icc.mpr (by omega)) hmem
      · rw [ite_eq_right hmn]
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        rw [ContinuousLinearMap.smul_comp, thetaQ_orth hK fun h ↦ hmn (Prod.mk.inj h).1, smul_zero]
    simp_rw [hterm_eq] at hs1
    exact hs1.unique (hasSum_ite_eq n _)
  have hHt_inj : Function.Injective H_t := by
    intro ξ η hxy
    refine sub_eq_zero.mp (thetaKer_zero hK hgen (ξ - η) fun n k ↦ ?_)
    have h0 : H_t (ξ - η) = 0 := by rw [map_sub, hxy, sub_self]
    by_cases hk : k.natAbs ≤ n
    · have hQ_comp : (thetaQ s₁ s₂ ω n k).comp H_t =
          ((thetaHeatWt t n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
        have h := congrArg star (hHt_comp_Q hk)
        change star (H_t * thetaQ s₁ s₂ ω n k) =
          star (((thetaHeatWt t n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) at h
        rwa [star_mul, star_smul, hHt_sa.star_eq, (thetaQ_sa s₁ s₂ ω n k).star_eq,
          Complex.star_def, Complex.conj_ofReal] at h
      have h1' := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T (ξ - η)) hQ_comp
      rw [ContinuousLinearMap.comp_apply, h0, map_zero, smul_apply] at h1'
      exact (smul_eq_zero.mp h1'.symm).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    · rw [thetaQ_apply]
      have hlen0 : (thetaSliceBasis s₁ s₂ ω n k).length = 0 := by
        dsimp only [thetaSliceBasis]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      refine Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim
  have htr0 : ∀ a : A, thetaTrTerm s₁ s₂ ω t a 0 = ω a := fun a ↦ by
    dsimp only [thetaTrTerm]
    have h0 : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by decide
    rw [h0, Finset.sum_singleton]
    have hh0 : thetaHeatWt t 0 0 = 1 := by simp [thetaHeatWt]
    rw [hh0, Complex.ofReal_one, one_mul]
    have hlist : thetaSliceBasis s₁ s₂ ω 0 0 = [cycVec ω] := by
      have h1' : thetaEHat s₁ s₂ ω [] [] = cycVec ω := by
        dsimp only [thetaEHat, mUnit, sWord, wordWt]
        simp only [List.foldr_nil, star_one, mul_one, Real.sqrt_one, inv_one, Complex.ofReal_one,
          one_smul, map_one, one_apply_eq_self]
      simp [thetaSliceBasis, pairList, pLen, qLen, wordsOfLen, h1']
    have hlen : (thetaSliceBasis s₁ s₂ ω 0 0).length = 1 := by rw [hlist]; rfl
    have hu : (Finset.univ : Finset (Fin (thetaSliceBasis s₁ s₂ ω 0 0).length)) =
        {⟨0, by omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
    rw [hu, Finset.sum_singleton]
    have h0' : (thetaSliceBasis s₁ s₂ ω 0 0)[0]'(by omega) = cycVec ω := by simp [hlist]
    rw [h0', cycVec_expect]
  have htr1_re : ∀ n : ℕ, (thetaTrTerm s₁ s₂ ω t 1 n).re =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        thetaHeatWt t n k * ((thetaSliceBasis s₁ s₂ ω n k).length : ℝ) := fun n ↦ by
    dsimp only [thetaTrTerm]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum_i : ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
          ω.gnsStarAlgHom 1 ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ =
        ((thetaSliceBasis s₁ s₂ ω n k).length : ℂ) := by
      simp only [map_one, one_apply_eq_self]
      rw [Finset.sum_congr rfl fun i _ ↦ (thetaSliceBasis_onb hK n k).1 i]; simp
    rw [hsum_i, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hτ1_re_tsum : (τ_t 1).re = ∑' n : ℕ, (thetaTrTerm s₁ s₂ ω t 1 n).re :=
    Complex.reCLM.map_tsum (thetaTrTerm_summable hK ht_pos 1)
  have hs1_re : Summable (fun n : ℕ ↦ (thetaTrTerm s₁ s₂ ω t 1 n).re) :=
    (Complex.reCLM.hasSum (thetaTrTerm_summable hK ht_pos 1).hasSum).summable
  have hτ1_gt1 : 1 < (τ_t 1).re := by
    rw [hτ1_re_tsum]
    have h01 : (thetaTrTerm s₁ s₂ ω t 1 0).re + (thetaTrTerm s₁ s₂ ω t 1 1).re ≤
        ∑' n : ℕ, (thetaTrTerm s₁ s₂ ω t 1 n).re := by
      have h := hs1_re.sum_le_tsum ({0, 1} : Finset ℕ) fun n _ ↦
        (Complex.le_def.mp (thetaTrTerm_nonneg s₁ s₂ ω t zero_le_one n)).1
      rwa [Finset.sum_pair (by decide)] at h
    have h0 : (thetaTrTerm s₁ s₂ ω t 1 0).re = 1 := by rw [htr0 1, hK.2.2.2.1, Complex.one_re]
    have h1_pos : 0 < (thetaTrTerm s₁ s₂ ω t 1 1).re := by
      rw [htr1_re 1]
      have hmem : (0 : ℤ) ∈ Finset.Icc (-(1 : ℤ)) 1 := by decide
      have hle : thetaHeatWt t 1 0 * ((thetaSliceBasis s₁ s₂ ω 1 0).length : ℝ) ≤
          ∑ k ∈ Finset.Icc (-(1 : ℤ)) 1,
            thetaHeatWt t 1 k * ((thetaSliceBasis s₁ s₂ ω 1 k).length : ℝ) :=
        Finset.single_le_sum
          (f := fun k ↦ thetaHeatWt t 1 k * ((thetaSliceBasis s₁ s₂ ω 1 k).length : ℝ))
          (fun k _ ↦ by dsimp only [thetaHeatWt]; positivity) hmem
      have hlen10 : 0 < (thetaSliceBasis s₁ s₂ ω 1 0).length := by
        dsimp only [thetaSliceBasis]
        rw [ite_eq_left (by decide), thetaFlat3_len, pairList_length]; positivity
      have hpos : 0 < thetaHeatWt t 1 0 * ((thetaSliceBasis s₁ s₂ ω 1 0).length : ℝ) :=
        mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr hlen10)
      exact lt_of_lt_of_le hpos (by simpa using hle)
    linarith only [h01, h0, h1_pos]
  have hτ_dom_ω : ∀ a : A, 0 ≤ a → (ω a).re ≤ (τ_t a).re := fun a ha ↦ by
    have hs_a : Summable (fun n ↦ (thetaTrTerm s₁ s₂ ω t a n).re) :=
      (Complex.reCLM.hasSum (thetaTrTerm_summable hK ht_pos a).hasSum).summable
    have hre : (τ_t a).re = ∑' n : ℕ, (thetaTrTerm s₁ s₂ ω t a n).re :=
      Complex.reCLM.map_tsum (thetaTrTerm_summable hK ht_pos a)
    rw [hre, ← htr0 a]
    have h := hs_a.sum_le_tsum ({0} : Finset ℕ) fun n _ ↦
      (Complex.le_def.mp (thetaTrTerm_nonneg s₁ s₂ ω t ha n)).1
    simpa using h
  have hHt_inner_tsum : ∀ v : ω.GNS,
      (⟪v, H_t v⟫_ℂ).re = ∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        thetaHeatWt t n k * ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ‖ ^ 2 := by
    intro v
    have hs_v : HasSum (fun n ↦ ⟪v, thetaHeatTerm s₁ s₂ ω t n v⟫_ℂ) ⟪v, H_t v⟫_ℂ :=
      ((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ ω.GNS v)).hasSum hH_summ.hasSum
    have hs_re : HasSum (fun n ↦ (⟪v, thetaHeatTerm s₁ s₂ ω t n v⟫_ℂ).re) (⟪v, H_t v⟫_ℂ).re :=
      Complex.reCLM.hasSum hs_v
    have hpt : ∀ n : ℕ, (⟪v, thetaHeatTerm s₁ s₂ ω t n v⟫_ℂ).re =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          thetaHeatWt t n k * ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ‖ ^ 2 := fun n ↦ by
      dsimp only [thetaHeatTerm]
      rw [sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_apply, inner_smul_right, thetaQ_apply, inner_sum]
      have hsum_i :
          (∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ⟪v, ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ •
              (thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2⟫_ℂ) =
          ((∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, ← inner_conj_symm ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2) v,
          mul_comm, Complex.mul_conj', Complex.norm_conj, ← Complex.ofReal_pow]
      rw [hsum_i, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hpt] at hs_re
    exact hs_re.tsum_eq.symm
  have hHt_le_1 : ∀ v : ω.GNS, ‖v‖ = 1 → (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re := by
    intro v hv
    rw [hHt_inner_tsum v, hτ1_re_tsum]
    have hterm_le : ∀ n : ℕ,
        (∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaHeatWt t n k *
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ‖ ^ 2) ≤
        (thetaTrTerm s₁ s₂ ω t 1 n).re := fun n ↦ by
      rw [htr1_re n]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hsum_le : ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ‖ ^ 2 ≤
          ∑ _i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hvi : ‖(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2‖ = 1 := by
          have hsq : ‖(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2‖ ^ 2 = 1 := by
            have h := congrArg Complex.re ((thetaSliceBasis_onb hK n k).1 i)
            rw [inner_self_eq_norm_sq_to_K] at h; simpa [sq] using h
          nlinarith only [hsq, norm_nonneg ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)]
        have hle : ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ‖ ≤ 1 :=
          (norm_inner_le_norm _ v).trans_eq (by rw [hvi, hv, mul_one])
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (one_pow 2)
      exact hsum_le.trans_eq (by simp)
    have hs_lhs : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        thetaHeatWt t n k * ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        dsimp only [thetaHeatWt]; positivity) hterm_le hs1_re
    exact hs_lhs.tsum_le_tsum hterm_le hs1_re
  have hHt_le_2 : ∀ u v : ω.GNS, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℂ = 0 →
      (⟪u, H_t u⟫_ℂ + ⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re := by
    intro u v hu hv huv
    rw [Complex.add_re, hHt_inner_tsum u, hHt_inner_tsum v, hτ1_re_tsum]
    have hterm_le_2 : ∀ n : ℕ,
        (∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaHeatWt t n k *
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, u⟫_ℂ‖ ^ 2) +
        (∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaHeatWt t n k *
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ‖ ^ 2) ≤
        (thetaTrTerm s₁ s₂ ω t 1 n).re := fun n ↦ by
      rw [htr1_re n, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            (‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, u⟫_ℂ‖ ^ 2 +
              ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ‖ ^ 2)
          ≤ ∑ _i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            let e := (thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2
            have he1 : ⟪e, e⟫_ℂ = 1 := (thetaSliceBasis_onb hK n k).1 i
            have hu1 : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
            have hv1 : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
            have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
            let z := e - ⟪u, e⟫_ℂ • u - ⟪v, e⟫_ℂ • v
            have hz_nn : 0 ≤ (⟪z, z⟫_ℂ).re := by
              rw [inner_self_eq_norm_sq_to_K]
              simpa [sq] using mul_nonneg (norm_nonneg z) (norm_nonneg z)
            have hzz : ⟪z, z⟫_ℂ = 1 - ((‖⟪e, u⟫_ℂ‖ ^ 2 + ‖⟪e, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              have hcu : starRingEnd ℂ ⟪u, e⟫_ℂ = ⟪e, u⟫_ℂ := inner_conj_symm e u
              have hcv : starRingEnd ℂ ⟪v, e⟫_ℂ = ⟪e, v⟫_ℂ := inner_conj_symm e v
              have hnorm_u : ⟪e, u⟫_ℂ * ⟪u, e⟫_ℂ = ((‖⟪e, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
                rw [← hcu, mul_comm, Complex.mul_conj', Complex.norm_conj, ← Complex.ofReal_pow]
              have hnorm_v : ⟪e, v⟫_ℂ * ⟪v, e⟫_ℂ = ((‖⟪e, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
                rw [← hcv, mul_comm, Complex.mul_conj', Complex.norm_conj, ← Complex.ofReal_pow]
              dsimp only [z]
              simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
                he1, hu1, hv1, huv, hvu, hcu, hcv, mul_one, mul_zero, sub_zero]
              rw [Complex.ofReal_add, ← hnorm_u, ← hnorm_v]; ring
            rw [hzz, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hz_nn
            linarith only [hz_nn]
        _ = ((thetaSliceBasis s₁ s₂ ω n k).length : ℝ) := by simp
    have hsu : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        thetaHeatWt t n k * ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, u⟫_ℂ‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        dsimp only [thetaHeatWt]; positivity)
        (fun n ↦ le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by
          dsimp only [thetaHeatWt]; positivity)) (hterm_le_2 n)) hs1_re
    have hsv : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        thetaHeatWt t n k * ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, v⟫_ℂ‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        dsimp only [thetaHeatWt]; positivity)
        (fun n ↦ le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by
          dsimp only [thetaHeatWt]; positivity)) (hterm_le_2 n)) hs1_re
    rw [← hsu.tsum_add hsv]
    exact (hsu.add hsv).tsum_le_tsum hterm_le_2 hs1_re
  have hexp_slice : ∀ (n : ℕ) (k : ℤ), k.natAbs ≤ n →
      H_t.comp (thetaQ s₁ s₂ ω n k) =
        ((NormedSpace.exp (-(‖s‖ * ((‖(thetaResolvent hK).comp (thetaQ s₁ s₂ ω n k)‖ *
          ‖(thetaResolvent hK).comp (thetaQ s₁ s₂ ω n k)‖)⁻¹ - 1))) : ℝ) : ℂ) •
          thetaQ s₁ s₂ ω n k := fun n k hk ↦ by
    rw [hHt_comp_Q hk, thetaResolvent_Q_norm hK hk, ← Real.exp_eq_exp_ℝ]
    congr 2
    have hsq : (thetaMu n k * thetaMu n k)⁻¹ - 1 = (n : ℝ) ^ 2 + (k : ℝ) ^ 2 := by
      dsimp only [thetaMu, thetaLam]
      rw [mul_inv, inv_inv, Real.mul_self_sqrt (by positivity)]; ring
    rw [hsq]; rfl
  have hexp_norm : ∀ (n : ℕ) (k : ℤ), k.natAbs ≤ n →
      ‖H_t.comp (thetaQ s₁ s₂ ω n k)‖ =
        NormedSpace.exp (-(‖s‖ * ((‖(thetaResolvent hK).comp (thetaQ s₁ s₂ ω n k)‖ *
          ‖(thetaResolvent hK).comp (thetaQ s₁ s₂ ω n k)‖)⁻¹ - 1))) := fun n k hk ↦ by
    rw [hexp_slice n k hk, norm_smul, Complex.norm_real, thetaQ_norm hK hk, mul_one,
      ← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp_quad : ∀ (n : ℕ) (k : ℤ), k.natAbs ≤ n → ∀ ξ : ω.GNS,
      ⟪ξ, H_t (thetaQ s₁ s₂ ω n k ξ)⟫_ℂ =
        ((‖H_t.comp (thetaQ s₁ s₂ ω n k)‖ : ℝ) : ℂ) * ⟪ξ, thetaQ s₁ s₂ ω n k ξ⟫_ℂ := by
    intro n k hk ξ
    have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T ξ) (hexp_slice n k hk)
    rw [ContinuousLinearMap.comp_apply, smul_apply] at h
    rw [h, inner_smul_right, hexp_norm n k hk]
  have hHt_00 : H_t.comp (thetaQ s₁ s₂ ω 0 0) = thetaQ s₁ s₂ ω 0 0 := by
    rw [hHt_comp_Q (n := 0) (k := 0) (by decide)]
    have h0 : thetaHeatWt t 0 0 = 1 := by simp [thetaHeatWt]
    rw [h0, Complex.ofReal_one, one_smul]
  have hHt_quad_all : ∀ v : ω.GNS,
      0 ≤ (⟪v, H_t v⟫_ℂ).re ∧ (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re * (⟪v, v⟫_ℂ).re := fun v ↦ by
    have hnn : 0 ≤ (⟪v, H_t v⟫_ℂ).re := by
      rw [hHt_inner_tsum v]
      exact tsum_nonneg fun n ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine ⟨hnn, ?_⟩
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : ω.GNS := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
          inv_mul_cancel₀ hvn.ne']
      have h1' := hHt_le_1 u hu1
      have hscale : (⟪u, H_t u⟫_ℂ).re = (‖v‖ ^ 2)⁻¹ * (⟪v, H_t v⟫_ℂ).re := by
        dsimp only [u]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, sq, mul_inv]
      rw [hscale] at h1'
      have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [hvv]
      have hmul := mul_le_mul_of_nonneg_right h1' (sq_nonneg ‖v‖)
      rwa [mul_right_comm, inv_mul_cancel₀ (pow_pos hvn 2).ne', one_mul] at hmul
  have hHt_le_2_alg : ∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
      (⟪ω.gnsStarAlgHom a (cycVec ω), H_t (ω.gnsStarAlgHom a (cycVec ω))⟫_ℂ +
        ⟪ω.gnsStarAlgHom b (cycVec ω), H_t (ω.gnsStarAlgHom b (cycVec ω))⟫_ℂ).re ≤
        (τ_t 1).re := by
    intro a b ha hb hab
    have hnorm : ∀ x : A, ω (star x * x) = 1 → ‖ω.gnsStarAlgHom x (cycVec ω)‖ = 1 := fun x hx ↦ by
      have hsq : ‖ω.gnsStarAlgHom x (cycVec ω)‖ ^ 2 = 1 := by
        have hin : ⟪ω.gnsStarAlgHom x (cycVec ω), ω.gnsStarAlgHom x (cycVec ω)⟫_ℂ = 1 := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star, gns_mul_apply, cycVec_expect, hx]
        have hre := congrArg Complex.re hin
        rw [inner_self_eq_norm_sq_to_K, Complex.one_re] at hre; simpa [sq] using hre
      nlinarith only [hsq, norm_nonneg (ω.gnsStarAlgHom x (cycVec ω))]
    have horth : ⟪ω.gnsStarAlgHom a (cycVec ω), ω.gnsStarAlgHom b (cycVec ω)⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, gns_mul_apply, cycVec_expect, hab]
    exact hHt_le_2 _ _ (hnorm a ha) (hnorm b hb) horth
  exact ⟨H_t, τ_t, hHt_sa, hHt_inj, hHt_00,
    hexp_norm 1 0 (by decide), hexp_norm 1 1 (by decide),
    hexp_norm 1 (-1) (by decide), hexp_norm 2 0 (by decide),
    hexp_quad 1 0 (by decide), hexp_quad 1 1 (by decide),
    hexp_quad 1 (-1) (by decide), hexp_quad 2 0 (by decide),
    hτ1_gt1, hτ_dom_ω, hHt_quad_all, hHt_le_2_alg⟩

/-- Full-GNS `θ`-summable `(N, G)` spectral triple construction for any Cuntz pair `(s₁, s₂)`
generating `A` and asymmetric KMS-like state `ω`. Produces orthogonal filtration projections
`Q₀₀, Q₁₀, Q₁₁, Q₁m₁, Q₂₀`, injective non-surjective self-adjoint compact resolvent
`R_D = (1 + N² + G²)^{-1/2}`, bounded directional commutators with `s₁, s₂, star s₁, star s₂`,
and injective trace-class heat kernels with finite partition functionals for every nonzero element
`s : A`. -/
theorem exists_full_gns_theta_spectral_triple [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hw2_lt1 : (ω (s₂ * star s₂)).re < 1)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (hωc12 : ∀ y : A, ω (s₁ * y * star s₂) = 0)
    (hωc21 : ∀ y : A, ω (s₂ * y * star s₁) = 0)
    (hωL1 : ∀ y : A, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁))
    (hωL2 : ∀ y : A, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂)) :
    let Ω : ω.GNS := (ω.toPreGNS (1 : A) : ω.GNS)
    ∃ Q₀₀ Q₁₀ Q₁₁ Q₁m₁ Q₂₀ R_D C_s₁ C_s₂ C_s₁Star C_s₂Star : ω.GNS →L[ℂ] ω.GNS,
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
      R_D Ω = Ω ∧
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
      (∀ ξ : ω.GNS, ⟪Ω, Q₀₀ ξ⟫_ℂ = ⟪Ω, ξ⟫_ℂ ∧ ⟪Q₀₀ ξ, Q₀₀ ξ⟫_ℂ = star ⟪Ω, ξ⟫_ℂ * ⟪Ω, ξ⟫_ℂ) ∧
      Q₀₀ (ω.gnsStarAlgHom (s₁ * star s₁) Ω) + Q₁₀ (ω.gnsStarAlgHom (s₁ * star s₁) Ω) =
        ω.gnsStarAlgHom (s₁ * star s₁) Ω ∧
      Q₂₀ (ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) Ω) =
        ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) Ω ∧
      Q₂₀ (ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) Ω) =
        ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) Ω ∧
      (R_D.comp C_s₁).comp R_D =
        -(R_D.comp (ω.gnsStarAlgHom s₁) - (ω.gnsStarAlgHom s₁).comp R_D) ∧
      (R_D.comp C_s₂).comp R_D =
        -(R_D.comp (ω.gnsStarAlgHom s₂) - (ω.gnsStarAlgHom s₂).comp R_D) ∧
      (R_D.comp C_s₁Star).comp R_D =
        -(R_D.comp (ω.gnsStarAlgHom (star s₁)) - (ω.gnsStarAlgHom (star s₁)).comp R_D) ∧
      (R_D.comp C_s₂Star).comp R_D =
        -(R_D.comp (ω.gnsStarAlgHom (star s₂)) - (ω.gnsStarAlgHom (star s₂)).comp R_D) ∧
      C_s₁Star = -star C_s₁ ∧
      C_s₂Star = -star C_s₂ ∧
      C_s₁ ≠ 0 ∧ C_s₂ ≠ 0 ∧ C_s₁Star ≠ 0 ∧ C_s₂Star ≠ 0 ∧
      (∀ s : A, s ≠ 0 →
        ∃ (H_t : ω.GNS →L[ℂ] ω.GNS) (τ_t : A →ₚ[ℂ] ℂ),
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
          (∀ a : A, 0 ≤ a → (ω a).re ≤ (τ_t a).re) ∧
          (∀ v : ω.GNS, 0 ≤ (⟪v, H_t v⟫_ℂ).re ∧ (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re * (⟪v, v⟫_ℂ).re) ∧
          (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
            (⟪ω.gnsStarAlgHom a Ω, H_t (ω.gnsStarAlgHom a Ω)⟫_ℂ +
              ⟪ω.gnsStarAlgHom b Ω, H_t (ω.gnsStarAlgHom b Ω)⟫_ℂ).re ≤ (τ_t 1).re)) := by
  have hK : ThetaKMS s₁ s₂ ω :=
    ⟨h1, h2, hsum, hω1, hw1_pos, hw1_lt_w2, hw2_lt1, hωc11, hωc22, hωc12, hωc21, hωL1, hωL2⟩
  have hnorm2 : ‖s₁ + s₂‖ * ‖s₁ + s₂‖ = 2 := cuntz_norm_sum_sq h1 h2 hsum
  rcases thetaDiracComm_sgen_exists hK hgen false with ⟨C_s₁, hCs₁_id, hCs₁_ne0⟩
  rcases thetaDiracComm_sgen_exists hK hgen true with ⟨C_s₂, hCs₂_id, hCs₂_ne0⟩
  have hsgen_f : sgen s₁ s₂ false = s₁ := rfl
  have hsgen_t : sgen s₁ s₂ true = s₂ := rfl
  rw [hsgen_f] at hCs₁_id
  rw [hsgen_t] at hCs₂_id
  let C_s₁Star : ω.GNS →L[ℂ] ω.GNS := -star C_s₁
  let C_s₂Star : ω.GNS →L[ℂ] ω.GNS := -star C_s₂
  have hRD_sa := thetaResolvent_sa hK
  have hCs₁Star_id := gns_rcomm_star ω hRD_sa hCs₁_id
  have hCs₂Star_id := gns_rcomm_star ω hRD_sa hCs₂_id
  have hCs₁Star_ne0 : C_s₁Star ≠ 0 := fun h0 ↦ hCs₁_ne0 (by
    have h := congrArg star (neg_eq_zero.mp h0); simpa [star_star] using h)
  have hCs₂Star_ne0 : C_s₂Star ≠ 0 := fun h0 ↦ hCs₂_ne0 (by
    have h := congrArg star (neg_eq_zero.mp h0); simpa [star_star] using h)
  have hmu00 : thetaMu 0 0 = 1 := by simp [thetaMu, thetaLam]
  have hmu10_sq : thetaMu 1 0 * thetaMu 1 0 = (2 : ℝ)⁻¹ := by
    dsimp only [thetaMu, thetaLam]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hmu11_sq : thetaMu 1 1 * thetaMu 1 1 = (3 : ℝ)⁻¹ := by
    dsimp only [thetaMu, thetaLam]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hmu20_sq : thetaMu 2 0 * thetaMu 2 0 = (5 : ℝ)⁻¹ := by
    dsimp only [thetaMu, thetaLam]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hmu11_eq_1m1 : thetaMu 1 1 = thetaMu 1 (-1) := by dsimp only [thetaMu, thetaLam]; norm_num
  have hmu20_lt_10sq : thetaMu 2 0 < thetaMu 1 0 * thetaMu 1 0 := by
    rw [hmu10_sq]
    have hsq : thetaMu 2 0 * thetaMu 2 0 < (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by rw [hmu20_sq]; norm_num
    nlinarith only [hsq, thetaMu_pos 2 0]
  have hmu20_lt_11 : thetaMu 2 0 < thetaMu 1 1 := by
    have hsq : thetaMu 2 0 * thetaMu 2 0 < thetaMu 1 1 * thetaMu 1 1 := by
      rw [hmu20_sq, hmu11_sq]; norm_num
    nlinarith only [hsq, thetaMu_pos 2 0, thetaMu_pos 1 1]
  have hmu11_lt_10 : thetaMu 1 1 < thetaMu 1 0 := by
    have hsq : thetaMu 1 1 * thetaMu 1 1 < thetaMu 1 0 * thetaMu 1 0 := by
      rw [hmu11_sq, hmu10_sq]; norm_num
    nlinarith only [hsq, thetaMu_pos 1 1, thetaMu_pos 1 0]
  have hmu10_lt_00 : thetaMu 1 0 < thetaMu 0 0 := by
    have hsq : thetaMu 1 0 * thetaMu 1 0 < thetaMu 0 0 * thetaMu 0 0 := by
      rw [hmu10_sq, hmu00]; norm_num
    nlinarith only [hsq, thetaMu_pos 1 0, hmu00]
  have hQ00_spec : ∀ ξ : ω.GNS,
      ⟪cycVec ω, thetaQ s₁ s₂ ω 0 0 ξ⟫_ℂ = ⟪cycVec ω, ξ⟫_ℂ ∧
      ⟪thetaQ s₁ s₂ ω 0 0 ξ, thetaQ s₁ s₂ ω 0 0 ξ⟫_ℂ =
        star ⟪cycVec ω, ξ⟫_ℂ * ⟪cycVec ω, ξ⟫_ℂ := fun ξ ↦ by
    have hΩ1 := cycVec_inner_self ω hω1
    refine ⟨?_, ?_⟩
    · rw [thetaQ00_eq, inner_smul_right, hΩ1, mul_one]
    · rw [thetaQ00_eq, inner_smul_left, inner_smul_right, hΩ1, mul_one, Complex.star_def]
  refine ⟨thetaQ s₁ s₂ ω 0 0, thetaQ s₁ s₂ ω 1 0, thetaQ s₁ s₂ ω 1 1, thetaQ s₁ s₂ ω 1 (-1),
    thetaQ s₁ s₂ ω 2 0, thetaResolvent hK, C_s₁, C_s₂, C_s₁Star, C_s₂Star,
    thetaQ_idem hK 0 0, thetaQ_sa s₁ s₂ ω 0 0,
    thetaQ_idem hK 1 0, thetaQ_sa s₁ s₂ ω 1 0,
    thetaQ_idem hK 1 1, thetaQ_sa s₁ s₂ ω 1 1,
    thetaQ_idem hK 1 (-1), thetaQ_sa s₁ s₂ ω 1 (-1),
    thetaQ_idem hK 2 0, thetaQ_sa s₁ s₂ ω 2 0,
    thetaQ_orth hK (by decide), thetaQ_orth hK (by decide), thetaQ_orth hK (by decide),
    thetaQ_orth hK (by decide), thetaQ_orth hK (by decide), thetaQ_orth hK (by decide),
    thetaQ_orth hK (by decide), thetaQ_orth hK (by decide), thetaQ_orth hK (by decide),
    thetaQ_orth hK (by decide),
    hRD_sa, thetaResolvent_inj hK hgen, thetaResolvent_not_surj hK,
    thetaResolvent_cycVec hK, thetaResolvent_norm hK,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hQ00_spec, thetaP1_Q01 hK, thetaQ20_eR hK, thetaQ20_eRstar hK,
    hCs₁_id, hCs₂_id, hCs₁Star_id, hCs₂Star_id, rfl, rfl,
    hCs₁_ne0, hCs₂_ne0, hCs₁Star_ne0, hCs₂Star_ne0,
    fun s hs ↦ thetaHeatKernel_exists hK hgen s hs⟩
  · rw [thetaResolvent_comp_Q hK (n := 0) (k := 0) (by decide), hmu00, Complex.ofReal_one, one_smul]
  · intro ξ
    have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T ξ)
      (thetaResolvent_comp_Q hK (n := 1) (k := 0) (by decide))
    rw [ContinuousLinearMap.comp_apply, smul_apply] at h
    rw [h, inner_smul_right, thetaResolvent_Q_norm hK (n := 1) (k := 0) (by decide)]
  · intro ξ
    have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T ξ)
      (thetaResolvent_comp_Q hK (n := 2) (k := 0) (by decide))
    rw [ContinuousLinearMap.comp_apply, smul_apply] at h
    rw [h, inner_smul_right, thetaResolvent_Q_norm hK (n := 2) (k := 0) (by decide)]
  · rw [thetaResolvent_Q_norm hK (n := 2) (k := 0) (by decide)]; exact thetaMu_pos 2 0
  · rw [thetaResolvent_Q_norm hK (n := 2) (k := 0) (by decide),
      thetaResolvent_Q_norm hK (n := 1) (k := 0) (by decide)]
    exact hmu20_lt_10sq
  · rw [thetaResolvent_Q_norm hK (n := 1) (k := 0) (by decide), hmu10_sq, hnorm2]
  · rw [thetaResolvent_Q_norm hK (n := 2) (k := 0) (by decide),
      thetaResolvent_Q_norm hK (n := 1) (k := 1) (by decide)]
    exact hmu20_lt_11
  · rw [thetaResolvent_Q_norm hK (n := 1) (k := 1) (by decide),
      thetaResolvent_Q_norm hK (n := 1) (k := -1) (by decide)]
    exact hmu11_eq_1m1
  · rw [thetaResolvent_Q_norm hK (n := 1) (k := 1) (by decide),
      thetaResolvent_Q_norm hK (n := 1) (k := 0) (by decide)]
    exact hmu11_lt_10
  · rw [thetaResolvent_Q_norm hK (n := 1) (k := 0) (by decide),
      thetaResolvent_Q_norm hK (n := 0) (k := 0) (by decide)]
    exact hmu10_lt_00
  · rw [thetaResolvent_Q_norm hK (n := 0) (k := 0) (by decide), hmu00]

end FullGNSThetaSpectralTripleEngine

section FullGNSInnerFluctuationEngine

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def FluctData (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ)
    (Q₀₀ Q₁₀ Q₂₀ R_D C_s₁ C_s₂ C_s₁Star C_s₂Star : ω.GNS →L[ℂ] ω.GNS) : Prop :=
  star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
  ω 1 = 1 ∧
  0 < (ω (s₁ * star s₁)).re ∧
  (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
  (ω (s₂ * star s₂)).re < 1 ∧
  (∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y) ∧
  Q₁₀.comp Q₁₀ = Q₁₀ ∧ Q₂₀.comp Q₂₀ = Q₂₀ ∧
  IsSelfAdjoint R_D ∧ Function.Injective R_D ∧
  R_D (cycVec ω) = cycVec ω ∧ ‖R_D‖ = 1 ∧
  (∀ ξ : ω.GNS, ⟪ξ, R_D (Q₁₀ ξ)⟫_ℂ = ((‖R_D.comp Q₁₀‖ : ℝ) : ℂ) * ⟪ξ, Q₁₀ ξ⟫_ℂ) ∧
  (∀ ξ : ω.GNS, ⟪ξ, R_D (Q₂₀ ξ)⟫_ℂ = ((‖R_D.comp Q₂₀‖ : ℝ) : ℂ) * ⟪ξ, Q₂₀ ξ⟫_ℂ) ∧
  0 < ‖R_D.comp Q₂₀‖ ∧
  ‖R_D.comp Q₂₀‖ < ‖R_D.comp Q₁₀‖ * ‖R_D.comp Q₁₀‖ ∧
  ‖R_D.comp Q₁₀‖ * ‖R_D.comp Q₁₀‖ = (‖s₁ + s₂‖ * ‖s₁ + s₂‖)⁻¹ ∧
  (∀ ξ : ω.GNS,
    ⟪cycVec ω, Q₀₀ ξ⟫_ℂ = ⟪cycVec ω, ξ⟫_ℂ ∧
    ⟪Q₀₀ ξ, Q₀₀ ξ⟫_ℂ = star ⟪cycVec ω, ξ⟫_ℂ * ⟪cycVec ω, ξ⟫_ℂ) ∧
  Q₀₀ (ω.gnsStarAlgHom (s₁ * star s₁) (cycVec ω)) +
    Q₁₀ (ω.gnsStarAlgHom (s₁ * star s₁) (cycVec ω)) =
    ω.gnsStarAlgHom (s₁ * star s₁) (cycVec ω) ∧
  Q₂₀ (ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) (cycVec ω)) =
    ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) (cycVec ω) ∧
  Q₂₀ (ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) (cycVec ω)) =
    ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) (cycVec ω) ∧
  (R_D.comp C_s₁).comp R_D = -(R_D.comp (ω.gnsStarAlgHom s₁) - (ω.gnsStarAlgHom s₁).comp R_D) ∧
  (R_D.comp C_s₂).comp R_D = -(R_D.comp (ω.gnsStarAlgHom s₂) - (ω.gnsStarAlgHom s₂).comp R_D) ∧
  (R_D.comp C_s₁Star).comp R_D =
    -(R_D.comp (ω.gnsStarAlgHom (star s₁)) - (ω.gnsStarAlgHom (star s₁)).comp R_D) ∧
  (R_D.comp C_s₂Star).comp R_D =
    -(R_D.comp (ω.gnsStarAlgHom (star s₂)) - (ω.gnsStarAlgHom (star s₂)).comp R_D)

private theorem fluctPureGauge {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {R_D C_s₁ C_s₂ C_s₁Star C_s₂Star : ω.GNS →L[ℂ] ω.GNS}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hCs₁_id : (R_D.comp C_s₁).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom s₁) - (ω.gnsStarAlgHom s₁).comp R_D))
    (hCs₂_id : (R_D.comp C_s₂).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom s₂) - (ω.gnsStarAlgHom s₂).comp R_D))
    (hCs₁Star_id : (R_D.comp C_s₁Star).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star s₁)) - (ω.gnsStarAlgHom (star s₁)).comp R_D))
    (hCs₂Star_id : (R_D.comp C_s₂Star).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star s₂)) - (ω.gnsStarAlgHom (star s₂)).comp R_D)) :
    let u : A := s₁ * star s₂ + s₂ * star s₁
    let U : ω.GNS →L[ℂ] ω.GNS := ω.gnsStarAlgHom u
    ∃ C_u : ω.GNS →L[ℂ] ω.GNS,
      star u = u ∧ u * u = 1 ∧
      (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      C_u.comp (star U) + U.comp C_u = 0 ∧
      (R_D.comp C_u).comp R_D = -(R_D.comp U - U.comp R_D) ∧
      (R_D.comp C_u).comp R_D = U.comp R_D - R_D.comp U ∧
      (R_D.comp C_u).comp R_D = (star U).comp R_D - R_D.comp (star U) ∧
      R_D.comp (Ring.inverse (1 + (U.comp C_u).comp R_D)) = (U.comp R_D).comp (star U) ∧
      ‖R_D.comp (Ring.inverse (1 + (U.comp C_u).comp R_D))‖ = ‖R_D‖ := by
  have h12 := cuntz_orth_12 h1 h2 hsum
  have h21 := cuntz_orth_21 h1 h2 hsum
  let u : A := s₁ * star s₂ + s₂ * star s₁
  have hu_star : star u = u := by
    dsimp only [u]; rw [star_add, star_mul, star_mul, star_star, star_star, add_comm]
  have hu_sq : u * u = 1 := by
    dsimp only [u]
    calc (s₁ * star s₂ + s₂ * star s₁) * (s₁ * star s₂ + s₂ * star s₁)
        = s₁ * (star s₂ * s₁) * star s₂ + s₁ * (star s₂ * s₂) * star s₁ +
            s₂ * (star s₁ * s₁) * star s₂ + s₂ * (star s₁ * s₂) * star s₁ := by noncomm_ring
      _ = s₁ * star s₁ + s₂ * star s₂ := by rw [h21, h2, h1, h12]; noncomm_ring
      _ = 1 := hsum
  let U : ω.GNS →L[ℂ] ω.GNS := ω.gnsStarAlgHom u
  have hU_star : star U = U := by dsimp only [U]; rw [← map_star, hu_star]
  have hU1 : (star U).comp U = 1 := by
    rw [hU_star]; change ω.gnsStarAlgHom u * ω.gnsStarAlgHom u = 1
    rw [← map_mul, hu_sq, map_one]
  have hU2 : U.comp (star U) = 1 := by rw [hU_star]; rwa [hU_star] at hU1
  let C_u : ω.GNS →L[ℂ] ω.GNS :=
    (C_s₁.comp (ω.gnsStarAlgHom (star s₂)) + (ω.gnsStarAlgHom s₁).comp C_s₂Star) +
      (C_s₂.comp (ω.gnsStarAlgHom (star s₁)) + (ω.gnsStarAlgHom s₂).comp C_s₁Star)
  have hCu_id : (R_D.comp C_u).comp R_D = -(R_D.comp U - U.comp R_D) :=
    gns_rcomm_add ω (gns_rcomm_mul ω hCs₁_id hCs₂Star_id) (gns_rcomm_mul ω hCs₂_id hCs₁Star_id)
  have hCu_comm : (R_D.comp C_u).comp R_D = U.comp R_D - R_D.comp U := by
    rw [hCu_id]; change -(R_D * U - U * R_D) = U * R_D - R_D * U; abel
  have hCuStar_comm : (R_D.comp C_u).comp R_D = (star U).comp R_D - R_D.comp (star U) := by
    rwa [hU_star]
  have hCu_leib : C_u.comp (star U) + U.comp C_u = 0 := by
    rw [hU_star]
    refine clm_cancel_sandwich hRD_sa hRD_inj ?_
    have hmul := gns_rcomm_mul ω hCu_id hCu_id
    rw [hu_sq, map_one] at hmul
    have h0 : R_D.comp (1 : ω.GNS →L[ℂ] ω.GNS) - (1 : ω.GNS →L[ℂ] ω.GNS).comp R_D = 0 := by
      change R_D * 1 - 1 * R_D = 0; simp
    rw [hmul, h0, neg_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  have hpg : R_D.comp (Ring.inverse (1 + (U.comp C_u).comp R_D)) = (U.comp R_D).comp (star U) ∧
      ‖R_D.comp (Ring.inverse (1 + (U.comp C_u).comp R_D))‖ = ‖R_D‖ := by
    have h1' : (1 : ω.GNS →L[ℂ] ω.GNS).comp
        ((1 : ω.GNS →L[ℂ] ω.GNS) + (0 : ω.GNS →L[ℂ] ω.GNS).comp R_D) = 1 := by
      change (1 : ω.GNS →L[ℂ] ω.GNS) * (1 + 0 * R_D) = 1; simp
    have h2' : ((1 : ω.GNS →L[ℂ] ω.GNS) + (0 : ω.GNS →L[ℂ] ω.GNS).comp R_D).comp
        (1 : ω.GNS →L[ℂ] ω.GNS) = 1 := by
      change (1 + 0 * R_D) * (1 : ω.GNS →L[ℂ] ω.GNS) = 1; simp
    have hzero : R_D.comp (Ring.inverse (1 + (0 : ω.GNS →L[ℂ] ω.GNS).comp R_D)) = R_D := by
      rw [clm_fluct_eq_comp h1' h2']; change R_D * 1 = R_D; simp
    have h := clm_fluct_gauge_cov h1' h2' hU1 hU2 hCu_leib hCu_comm hCuStar_comm
    rw [hzero] at h
    simpa only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, zero_add] using h
  exact ⟨C_u, hu_star, hu_sq, hU1, hU2, hCu_leib, hCu_id, hCu_comm, hCuStar_comm, hpg.1, hpg.2⟩

private theorem fluctDepth2Alg {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y) :
    let e_R : A := s₁ * s₁ * star s₂ * star s₁
    let e_RStar : A := s₁ * s₂ * star s₁ * star s₁
    let X : A := e_R + e_RStar
    let Y : A := Complex.I • (e_R - e_RStar)
    let P₁ : A := s₁ * star s₁
    let P₁₁ : A := s₁ * P₁ * star s₁
    let P₁₂ : A := s₁ * (s₂ * star s₂) * star s₁
    star e_R = e_RStar ∧ IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
    X * Y = Complex.I • (P₁₂ - P₁₁) ∧ Y * X = Complex.I • (P₁₁ - P₁₂) ∧
    P₁ * X = X ∧ Y * P₁ = Y ∧
    ω (P₁₁ - P₁₂) = (((ω P₁).re * ((ω P₁).re - (ω (s₂ * star s₂)).re) : ℝ) : ℂ) := by
  have h21 := cuntz_orth_21 h1 h2 hsum
  have hw₁_eq := posMap_mul_star_self_real ω s₁
  have hw₂_eq := posMap_mul_star_self_real ω s₂
  let P₁ : A := s₁ * star s₁
  let P₂ : A := s₂ * star s₂
  let e_R : A := s₁ * s₁ * star s₂ * star s₁
  let e_RStar : A := s₁ * s₂ * star s₁ * star s₁
  let P₁₁ : A := s₁ * P₁ * star s₁
  let P₁₂ : A := s₁ * P₂ * star s₁
  let X : A := e_R + e_RStar
  let Y : A := Complex.I • (e_R - e_RStar)
  have heR_star : star e_R = e_RStar := by dsimp only [e_R, e_RStar]; simp [star_mul, mul_assoc]
  have heR_sq : e_R * e_R = 0 := by
    dsimp only [e_R]
    calc s₁ * s₁ * star s₂ * star s₁ * (s₁ * s₁ * star s₂ * star s₁)
        = s₁ * s₁ * star s₂ * (star s₁ * s₁) * s₁ * star s₂ * star s₁ := by simp only [mul_assoc]
      _ = s₁ * s₁ * (star s₂ * s₁) * star s₂ * star s₁ := by rw [h1, mul_one]; simp only [mul_assoc]
      _ = 0 := by rw [h21]; simp only [mul_zero, zero_mul]
  have heRs_sq : e_RStar * e_RStar = 0 := by
    have h := congrArg star heR_sq; rwa [star_mul, heR_star, star_zero] at h
  have heR_eRs : e_R * e_RStar = P₁₁ := by
    dsimp only [e_R, e_RStar, P₁₁, P₁]
    calc s₁ * s₁ * star s₂ * star s₁ * (s₁ * s₂ * star s₁ * star s₁)
        = s₁ * s₁ * star s₂ * (star s₁ * s₁) * s₂ * star s₁ * star s₁ := by simp only [mul_assoc]
      _ = s₁ * s₁ * (star s₂ * s₂) * star s₁ * star s₁ := by rw [h1, mul_one]; simp only [mul_assoc]
      _ = s₁ * (s₁ * star s₁) * star s₁ := by rw [h2, mul_one]; simp only [mul_assoc]
  have heRs_eR : e_RStar * e_R = P₁₂ := by
    dsimp only [e_R, e_RStar, P₁₂, P₂]
    calc s₁ * s₂ * star s₁ * star s₁ * (s₁ * s₁ * star s₂ * star s₁)
        = s₁ * s₂ * (star s₁ * ((star s₁ * s₁) * s₁)) * star s₂ * star s₁ := by
            simp only [mul_assoc]
      _ = s₁ * (s₂ * star s₂) * star s₁ := by rw [h1, one_mul, h1, mul_one]; simp only [mul_assoc]
  have hX_sa : IsSelfAdjoint X := by
    change star (e_R + e_RStar) = e_R + e_RStar
    rw [star_add, heR_star, ← heR_star, star_star, add_comm]
  have hY_sa : IsSelfAdjoint Y := by
    change star (Complex.I • (e_R - e_RStar)) = Complex.I • (e_R - e_RStar)
    rw [star_smul, star_sub, heR_star, ← heR_star, star_star, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  have hXY : X * Y = Complex.I • (P₁₂ - P₁₁) := by
    dsimp only [X, Y]; rw [mul_smul_comm]; congr 1
    calc (e_R + e_RStar) * (e_R - e_RStar)
        = e_R * e_R - e_R * e_RStar + e_RStar * e_R - e_RStar * e_RStar := by noncomm_ring
      _ = P₁₂ - P₁₁ := by rw [heR_sq, heRs_sq, heR_eRs, heRs_eR]; abel
  have hYX : Y * X = Complex.I • (P₁₁ - P₁₂) := by
    dsimp only [X, Y]; rw [smul_mul_assoc]; congr 1
    calc (e_R - e_RStar) * (e_R + e_RStar)
        = e_R * e_R + e_R * e_RStar - e_RStar * e_R - e_RStar * e_RStar := by noncomm_ring
      _ = P₁₁ - P₁₂ := by rw [heR_sq, heRs_sq, heR_eRs, heRs_eR]; abel
  have hP1_eR : P₁ * e_R = e_R := by
    dsimp only [P₁, e_R]
    calc s₁ * star s₁ * (s₁ * s₁ * star s₂ * star s₁)
        = s₁ * (star s₁ * s₁) * s₁ * star s₂ * star s₁ := by simp only [mul_assoc]
      _ = s₁ * s₁ * star s₂ * star s₁ := by rw [h1, mul_one]
  have hP1_eRs : P₁ * e_RStar = e_RStar := by
    dsimp only [P₁, e_RStar]
    calc s₁ * star s₁ * (s₁ * s₂ * star s₁ * star s₁)
        = s₁ * (star s₁ * s₁) * s₂ * star s₁ * star s₁ := by simp only [mul_assoc]
      _ = s₁ * s₂ * star s₁ * star s₁ := by rw [h1, mul_one]
  have heR_P1 : e_R * P₁ = e_R := by
    have h := congrArg star hP1_eRs
    have hP1s : star P₁ = P₁ := by simp [P₁, star_mul]
    rwa [star_mul, hP1s, ← heR_star, star_star] at h
  have heRs_P1 : e_RStar * P₁ = e_RStar := by
    have h := congrArg star hP1_eR
    have hP1s : star P₁ = P₁ := by simp [P₁, star_mul]
    rwa [star_mul, hP1s, heR_star] at h
  have hP1_X : P₁ * X = X := by dsimp only [X]; rw [mul_add, hP1_eR, hP1_eRs]
  have hY_P1 : Y * P₁ = Y := by dsimp only [Y]; rw [smul_mul_assoc, sub_mul, heR_P1, heRs_P1]
  have hω_diff : ω (P₁₁ - P₁₂) = (((ω P₁).re * ((ω P₁).re - (ω P₂).re) : ℝ) : ℂ) := by
    dsimp only [P₁₁, P₁₂]; rw [map_sub, hωc11, hωc11]
    conv_lhs => rw [hw₁_eq, hw₂_eq]
    push_cast; ring
  exact ⟨heR_star, hX_sa, hY_sa, hXY, hYX, hP1_X, hY_P1, hω_diff⟩

private theorem fluctDepth2Comm {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {R_D C_s₁ C_s₁Star C_s₂Star : ω.GNS →L[ℂ] ω.GNS}
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (heR_star : star (s₁ * s₁ * star s₂ * star s₁) = s₁ * s₂ * star s₁ * star s₁)
    (hY_sa : IsSelfAdjoint
      (Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁)))
    (hCs₁_id : (R_D.comp C_s₁).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom s₁) - (ω.gnsStarAlgHom s₁).comp R_D))
    (hCs₁Star_id : (R_D.comp C_s₁Star).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star s₁)) - (ω.gnsStarAlgHom (star s₁)).comp R_D))
    (hCs₂Star_id : (R_D.comp C_s₂Star).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star s₂)) - (ω.gnsStarAlgHom (star s₂)).comp R_D)) :
    let X : A := s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁
    let Y : A := Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁)
    ∃ C_X C_Y : ω.GNS →L[ℂ] ω.GNS,
      (R_D.comp C_X).comp R_D = -(R_D.comp (ω.gnsStarAlgHom X) - (ω.gnsStarAlgHom X).comp R_D) ∧
      (R_D.comp C_Y).comp R_D = -(R_D.comp (ω.gnsStarAlgHom Y) - (ω.gnsStarAlgHom Y).comp R_D) ∧
      star C_Y = -C_Y := by
  let e_R : A := s₁ * s₁ * star s₂ * star s₁
  let e_RStar : A := s₁ * s₂ * star s₁ * star s₁
  let C_s1s1 := C_s₁.comp (ω.gnsStarAlgHom s₁) + (ω.gnsStarAlgHom s₁).comp C_s₁
  have hC_s1s1 := gns_rcomm_mul ω hCs₁_id hCs₁_id
  let C_s1s1s2s :=
    C_s1s1.comp (ω.gnsStarAlgHom (star s₂)) + (ω.gnsStarAlgHom (s₁ * s₁)).comp C_s₂Star
  have hC_s1s1s2s := gns_rcomm_mul ω hC_s1s1 hCs₂Star_id
  let C_eR :=
    C_s1s1s2s.comp (ω.gnsStarAlgHom (star s₁)) + (ω.gnsStarAlgHom (s₁ * s₁ * star s₂)).comp C_s₁Star
  have hC_eR := gns_rcomm_mul ω hC_s1s1s2s hCs₁Star_id
  let C_eRStar := -star C_eR
  have hC_eRStar : (R_D.comp C_eRStar).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom e_RStar) - (ω.gnsStarAlgHom e_RStar).comp R_D) := by
    dsimp only [e_RStar]; rw [← heR_star]; exact gns_rcomm_star ω hRD_sa hC_eR
  let C_X := C_eR + C_eRStar
  have hC_X := gns_rcomm_add ω hC_eR hC_eRStar
  let C_Y := Complex.I • (C_eR - C_eRStar)
  have hC_Y := gns_rcomm_smul ω Complex.I (gns_rcomm_sub ω hC_eR hC_eRStar)
  have hCY_star : star C_Y = -C_Y := by
    have h1' := gns_rcomm_star ω hRD_sa hC_Y
    rw [hY_sa.star_eq, ← hC_Y] at h1'
    have h2' := clm_cancel_sandwich hRD_sa hRD_inj h1'
    have h3' := congrArg Neg.neg h2'; rwa [neg_neg] at h3'
  exact ⟨C_X, C_Y, hC_X, hC_Y, hCY_star⟩

private theorem fluctVDiagProps [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {Q₀₀ Q₁₀ Q₂₀ R_D C_Y : ω.GNS →L[ℂ] ω.GNS}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hQ10_idem : Q₁₀.comp Q₁₀ = Q₁₀) (hQ20_idem : Q₂₀.comp Q₂₀ = Q₂₀)
    (hRD_inj : Function.Injective R_D) (hRD_Ω : R_D (cycVec ω) = cycVec ω)
    (hRD_Q10_quad : ∀ ξ : ω.GNS, ⟪ξ, R_D (Q₁₀ ξ)⟫_ℂ = ((‖R_D.comp Q₁₀‖ : ℝ) : ℂ) * ⟪ξ, Q₁₀ ξ⟫_ℂ)
    (hRD_Q20_quad : ∀ ξ : ω.GNS, ⟪ξ, R_D (Q₂₀ ξ)⟫_ℂ = ((‖R_D.comp Q₂₀‖ : ℝ) : ℂ) * ⟪ξ, Q₂₀ ξ⟫_ℂ)
    (hμ2_pos : 0 < ‖R_D.comp Q₂₀‖)
    (hμ2_lt_μ1sq : ‖R_D.comp Q₂₀‖ < ‖R_D.comp Q₁₀‖ * ‖R_D.comp Q₁₀‖)
    (hμ1sq_eq : ‖R_D.comp Q₁₀‖ * ‖R_D.comp Q₁₀‖ = (‖s₁ + s₂‖ * ‖s₁ + s₂‖)⁻¹)
    (hQ00_spec : ∀ ξ : ω.GNS,
      ⟪cycVec ω, Q₀₀ ξ⟫_ℂ = ⟪cycVec ω, ξ⟫_ℂ ∧
      ⟪Q₀₀ ξ, Q₀₀ ξ⟫_ℂ = star ⟪cycVec ω, ξ⟫_ℂ * ⟪cycVec ω, ξ⟫_ℂ)
    (hP1_Q01 : Q₀₀ (ω.gnsStarAlgHom (s₁ * star s₁) (cycVec ω)) +
      Q₁₀ (ω.gnsStarAlgHom (s₁ * star s₁) (cycVec ω)) =
      ω.gnsStarAlgHom (s₁ * star s₁) (cycVec ω))
    (hQ20_eR : Q₂₀ (ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) (cycVec ω)) =
      ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) (cycVec ω))
    (hQ20_eRstar : Q₂₀ (ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) (cycVec ω)) =
      ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) (cycVec ω))
    (hY_P1 : (Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁)) *
      (s₁ * star s₁) =
      Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁))
    (hC_Y : (R_D.comp C_Y).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom
          (Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁))) -
        (ω.gnsStarAlgHom
          (Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁))).comp R_D)) :
    let Y : A := Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁)
    let v_diag : ω.GNS := ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)
    0 < ‖R_D.comp Q₁₀‖ ∧ (2 : ℝ)⁻¹ < ‖R_D.comp Q₁₀‖ ∧ ‖R_D.comp Q₂₀‖ < (2 : ℝ)⁻¹ ∧
    R_D v_diag = ((‖R_D.comp Q₁₀‖ : ℝ) : ℂ) • v_diag ∧
    ⟪cycVec ω, v_diag⟫_ℂ = 0 ∧ ‖v_diag‖ ≤ 1 ∧
    C_Y (cycVec ω) = ((‖R_D.comp Q₂₀‖⁻¹ - 1 : ℝ) : ℂ) • ω.gnsStarAlgHom Y (cycVec ω) ∧
    C_Y v_diag =
      (((‖R_D.comp Q₂₀‖⁻¹ - ‖R_D.comp Q₁₀‖⁻¹) * (ω (s₂ * star s₂)).re : ℝ) : ℂ) •
        ω.gnsStarAlgHom Y (cycVec ω) := by
  have hnorm2 := cuntz_norm_sum_sq h1 h2 hsum
  have hw₁_eq := posMap_mul_star_self_real ω s₁
  have hw_sum_re : (ω (s₁ * star s₁)).re + (ω (s₂ * star s₂)).re = 1 := by
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  let P₁ : A := s₁ * star s₁
  let Y : A := Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁)
  have hRD_Q10 := clm_comp_proj_eq_smul_of_quad R_D Q₁₀ hQ10_idem hRD_Q10_quad
  have hRD_Q20 := clm_comp_proj_eq_smul_of_quad R_D Q₂₀ hQ20_idem hRD_Q20_quad
  have hQ00_eq := clm_rankOne_eq_of_spec (cycVec_norm_one ω hω1) hQ00_spec
  let μ₁ : ℝ := ‖R_D.comp Q₁₀‖
  let μ₂ : ℝ := ‖R_D.comp Q₂₀‖
  have hμ1_sq : μ₁ * μ₁ = (2 : ℝ)⁻¹ := by dsimp only [μ₁]; rw [hμ1sq_eq, hnorm2]
  have hμ1_pos : 0 < μ₁ := by
    by_contra hle; push Not at hle
    have h0 : μ₁ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_mul] at hμ1_sq; norm_num at hμ1_sq
  have hμ1_gt_half : (2 : ℝ)⁻¹ < μ₁ := by nlinarith only [hμ1_sq, hμ1_pos]
  have hμ2_lt_half : μ₂ < (2 : ℝ)⁻¹ := by dsimp only [μ₂]; rwa [← hμ1_sq]
  have hRD_YΩ : R_D (ω.gnsStarAlgHom Y (cycVec ω)) =
      ((μ₂ : ℝ) : ℂ) • ω.gnsStarAlgHom Y (cycVec ω) := by
    have hQY : Q₂₀ (ω.gnsStarAlgHom Y (cycVec ω)) = ω.gnsStarAlgHom Y (cycVec ω) := by
      dsimp only [Y]; rw [map_smul, smul_apply, map_sub, sub_apply, map_smul, map_sub,
        hQ20_eR, hQ20_eRstar]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (ω.gnsStarAlgHom Y (cycVec ω))) hRD_Q20
    rwa [ContinuousLinearMap.comp_apply, smul_apply, hQY] at h
  have hCY_Ω : C_Y (cycVec ω) = ((μ₂⁻¹ - 1 : ℝ) : ℂ) • ω.gnsStarAlgHom Y (cycVec ω) := by
    refine hRD_inj ?_
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (cycVec ω)) hC_Y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hRD_Ω,
      neg_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hRD_Ω, hRD_YΩ] at h
    rw [h, R_D.map_smul, hRD_YΩ, smul_smul, ← Complex.ofReal_mul]
    have hcoef : (μ₂⁻¹ - 1) * μ₂ = 1 - μ₂ := by
      rw [sub_mul, inv_mul_cancel₀ hμ2_pos.ne', one_mul]
    rw [hcoef, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
  let v_diag : ω.GNS := ω.gnsStarAlgHom (P₁ - ω P₁ • (1 : A)) (cycVec ω)
  have hv_diag_eq : v_diag = Q₁₀ (ω.gnsStarAlgHom P₁ (cycVec ω)) := by
    have hQ0P1 : Q₀₀ (ω.gnsStarAlgHom P₁ (cycVec ω)) = ω P₁ • cycVec ω := by
      rw [hQ00_eq, cycVec_expect]
    have hsub := hP1_Q01
    rw [hQ0P1] at hsub
    dsimp only [v_diag]
    rw [map_sub, sub_apply, map_smul, smul_apply, map_one, one_apply_eq_self]
    exact (eq_sub_of_add_eq' hsub).symm
  have hRD_vdiag : R_D v_diag = ((μ₁ : ℝ) : ℂ) • v_diag := by
    rw [hv_diag_eq]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (ω.gnsStarAlgHom P₁ (cycVec ω))) hRD_Q10
    rwa [ContinuousLinearMap.comp_apply, smul_apply] at h
  have hv_diag_orth : ⟪cycVec ω, v_diag⟫_ℂ = 0 := by
    dsimp only [v_diag]
    rw [cycVec_expect, map_sub, map_smul, hω1, smul_eq_mul, mul_one, sub_self]
  have hY_vdiag : ω.gnsStarAlgHom Y v_diag =
      (((ω (s₂ * star s₂)).re : ℝ) : ℂ) • ω.gnsStarAlgHom Y (cycVec ω) := by
    dsimp only [v_diag]
    rw [gns_mul_apply, mul_sub, hY_P1, mul_smul_comm, mul_one, map_sub, sub_apply,
      map_smul ω.gnsStarAlgHom (ω P₁) Y, smul_apply, hw₁_eq]
    have h1w : (1 : ℂ) - ((ω P₁).re : ℂ) = (((ω (s₂ * star s₂)).re : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; linarith only [hw_sum_re]
    calc ω.gnsStarAlgHom Y (cycVec ω) - ((ω P₁).re : ℂ) • ω.gnsStarAlgHom Y (cycVec ω)
        = ((1 : ℂ) - ((ω P₁).re : ℂ)) • ω.gnsStarAlgHom Y (cycVec ω) := by rw [sub_smul, one_smul]
      _ = (((ω (s₂ * star s₂)).re : ℝ) : ℂ) • ω.gnsStarAlgHom Y (cycVec ω) := by rw [h1w]
  have hCY_vdiag : C_Y v_diag =
      (((μ₂⁻¹ - μ₁⁻¹) * (ω (s₂ * star s₂)).re : ℝ) : ℂ) • ω.gnsStarAlgHom Y (cycVec ω) := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v_diag) hC_Y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hRD_vdiag, C_Y.map_smul,
      R_D.map_smul, neg_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hRD_vdiag, (ω.gnsStarAlgHom Y).map_smul, hY_vdiag,
      R_D.map_smul, hRD_YΩ] at h
    refine hRD_inj ?_
    have hμ1_ne : ((μ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ1_pos.ne'
    have hRD_c : ((μ₁ : ℝ) : ℂ) • R_D (C_Y v_diag) =
        ((μ₁ : ℝ) : ℂ) • R_D ((((μ₂⁻¹ - μ₁⁻¹) * (ω (s₂ * star s₂)).re : ℝ) : ℂ) •
          ω.gnsStarAlgHom Y (cycVec ω)) := by
      rw [h, R_D.map_smul, hRD_YΩ, smul_smul, smul_smul, smul_smul, smul_smul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hcoef : μ₁ * ((μ₂⁻¹ - μ₁⁻¹) * (ω (s₂ * star s₂)).re) * μ₂ =
          μ₁ * (ω (s₂ * star s₂)).re - (ω (s₂ * star s₂)).re * μ₂ := by
        have h1' : μ₂⁻¹ * μ₂ = 1 := inv_mul_cancel₀ hμ2_pos.ne'
        have h2' : μ₁ * μ₁⁻¹ = 1 := mul_inv_cancel₀ hμ1_pos.ne'
        calc μ₁ * ((μ₂⁻¹ - μ₁⁻¹) * (ω (s₂ * star s₂)).re) * μ₂
            = μ₁ * (μ₂⁻¹ * μ₂) * (ω (s₂ * star s₂)).re -
                (μ₁ * μ₁⁻¹) * (ω (s₂ * star s₂)).re * μ₂ := by ring
          _ = μ₁ * (ω (s₂ * star s₂)).re - (ω (s₂ * star s₂)).re * μ₂ := by rw [h1', h2']; ring
      rw [hcoef, Complex.ofReal_sub, sub_smul]; abel
    have hsub0 : ((μ₁ : ℝ) : ℂ) • (R_D (C_Y v_diag) -
        R_D ((((μ₂⁻¹ - μ₁⁻¹) * (ω (s₂ * star s₂)).re : ℝ) : ℂ) •
          ω.gnsStarAlgHom Y (cycVec ω))) = 0 := by
      rw [smul_sub, hRD_c, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left hμ1_ne)
  have hvdiag_norm_le : ‖v_diag‖ ≤ 1 := by
    have hP1w_sa : IsSelfAdjoint (P₁ - ω P₁ • (1 : A)) := by
      change star (P₁ - ω P₁ • (1 : A)) = P₁ - ω P₁ • (1 : A)
      rw [star_sub, star_smul, star_one, hw₁_eq, Complex.star_def, Complex.conj_ofReal]
      simp [P₁, star_mul]
    have hsq : ‖v_diag‖ ^ 2 = (ω P₁).re * (1 - (ω P₁).re) := by
      have hP1_sq : P₁ * P₁ = P₁ := by
        dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one]
      have hin : ⟪v_diag, v_diag⟫_ℂ = (((ω P₁).re * (1 - (ω P₁).re) : ℝ) : ℂ) := by
        dsimp only [v_diag]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, hP1w_sa.star_eq, gns_mul_apply, cycVec_expect]
        have hmul : (P₁ - ω P₁ • (1 : A)) * (P₁ - ω P₁ • (1 : A)) =
            (1 - ω P₁ - ω P₁) • P₁ + (ω P₁ * ω P₁) • (1 : A) := by
          rw [sub_mul, mul_sub, mul_sub, hP1_sq, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
            smul_mul_smul_comm, mul_one, sub_smul, sub_smul, one_smul]; abel
        rw [hmul, map_add, map_smul, map_smul, hω1, smul_eq_mul, smul_eq_mul, mul_one]
        conv_lhs => rw [hw₁_eq]
        push_cast; ring
      have hre := congrArg Complex.re hin
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_re] at hre
      simpa [sq] using hre
    nlinarith only [hsq, norm_nonneg v_diag, sq_nonneg ((ω P₁).re - 1 / 2)]
  exact ⟨hμ1_pos, hμ1_gt_half, hμ2_lt_half, hRD_vdiag, hv_diag_orth, hvdiag_norm_le,
    hCY_Ω, hCY_vdiag⟩

private theorem fluctCurvedFormBounds {s₁ s₂ X Y : A} {ω : A →ₚ[ℂ] ℂ}
    {C_Y : ω.GNS →L[ℂ] ω.GNS} {μ₁ μ₂ : ℝ}
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hX_sa : IsSelfAdjoint X) (hY_sa : IsSelfAdjoint Y) (hCY_star : star C_Y = -C_Y)
    (hXY : X * Y = Complex.I • (s₁ * (s₂ * star s₂) * star s₁ - s₁ * (s₁ * star s₁) * star s₁))
    (hYX : Y * X = Complex.I • (s₁ * (s₁ * star s₁) * star s₁ - s₁ * (s₂ * star s₂) * star s₁))
    (hP1_X : (s₁ * star s₁) * X = X)
    (hω_diff : ω (s₁ * (s₁ * star s₁) * star s₁ - s₁ * (s₂ * star s₂) * star s₁) =
      (((ω (s₁ * star s₁)).re * ((ω (s₁ * star s₁)).re - (ω (s₂ * star s₂)).re) : ℝ) : ℂ))
    (hμ1_gt_half : (2 : ℝ)⁻¹ < μ₁) (hμ2_pos : 0 < μ₂) (hμ2_lt_half : μ₂ < (2 : ℝ)⁻¹)
    (hCY_Ω : C_Y (cycVec ω) = ((μ₂⁻¹ - 1 : ℝ) : ℂ) • ω.gnsStarAlgHom Y (cycVec ω))
    (hCY_vdiag :
      C_Y (ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)) =
        (((μ₂⁻¹ - μ₁⁻¹) * (ω (s₂ * star s₂)).re : ℝ) : ℂ) • ω.gnsStarAlgHom Y (cycVec ω)) :
    let A₀ : ω.GNS →L[ℂ] ω.GNS :=
      Complex.I • ((ω.gnsStarAlgHom X).comp C_Y + C_Y.comp (ω.gnsStarAlgHom X))
    let v_diag : ω.GNS := ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)
    IsSelfAdjoint A₀ ∧ 0 < -(⟪cycVec ω, A₀ (cycVec ω)⟫_ℂ).re ∧
      0 < -(⟪v_diag, A₀ (cycVec ω)⟫_ℂ).re := by
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hw1_lt_w2
  have hw₁_eq := posMap_mul_star_self_real ω s₁
  have hw_sum_re : (ω (s₁ * star s₁)).re + (ω (s₂ * star s₂)).re = 1 := by
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  let P₁ : A := s₁ * star s₁
  let v_diag : ω.GNS := ω.gnsStarAlgHom (P₁ - ω P₁ • (1 : A)) (cycVec ω)
  let A₀ : ω.GNS →L[ℂ] ω.GNS :=
    Complex.I • ((ω.gnsStarAlgHom X).comp C_Y + C_Y.comp (ω.gnsStarAlgHom X))
  have hA₀_sa : IsSelfAdjoint A₀ := by
    have hX_op : star (ω.gnsStarAlgHom X) = ω.gnsStarAlgHom X := by rw [← map_star, hX_sa.star_eq]
    change star (Complex.I • ((ω.gnsStarAlgHom X) * C_Y + C_Y * (ω.gnsStarAlgHom X))) =
      Complex.I • ((ω.gnsStarAlgHom X) * C_Y + C_Y * (ω.gnsStarAlgHom X))
    rw [star_smul, star_add, star_mul, star_mul, hCY_star, hX_op, Complex.star_def, Complex.conj_I,
      neg_mul, mul_neg, neg_smul, ← smul_neg, neg_add, neg_neg, neg_neg, add_comm]
  have hc₀_pos : 0 < -(⟪cycVec ω, A₀ (cycVec ω)⟫_ℂ).re := by
    have ht1 : ⟪cycVec ω, ω.gnsStarAlgHom X (C_Y (cycVec ω))⟫_ℂ =
        ((μ₂⁻¹ - 1 : ℝ) : ℂ) * ω (X * Y) := by
      rw [hCY_Ω, (ω.gnsStarAlgHom X).map_smul, inner_smul_right, gns_mul_apply, cycVec_expect]
    have ht2 : ⟪cycVec ω, C_Y (ω.gnsStarAlgHom X (cycVec ω))⟫_ℂ =
        -(((μ₂⁻¹ - 1 : ℝ) : ℂ) * ω (Y * X)) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hCY_star, neg_apply, hCY_Ω, inner_neg_left, inner_smul_left, Complex.conj_ofReal,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, hY_sa.star_eq, gns_mul_apply, cycVec_expect]
    have hvac : ⟪cycVec ω, A₀ (cycVec ω)⟫_ℂ =
        (((2 : ℝ) * (μ₂⁻¹ - 1) * (ω P₁).re * ((ω P₁).re - (ω (s₂ * star s₂)).re) : ℝ) : ℂ) := by
      dsimp only [A₀]
      rw [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        inner_smul_right, inner_add_right, ht1, ht2, hXY, hYX, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul,
        show s₁ * (s₂ * star s₂) * star s₁ - s₁ * P₁ * star s₁ =
          -(s₁ * P₁ * star s₁ - s₁ * (s₂ * star s₂) * star s₁) by abel,
        map_neg, hω_diff]
      set a : ℂ := ((μ₂⁻¹ - 1 : ℝ) : ℂ)
      set d : ℂ := (((ω P₁).re * ((ω P₁).re - (ω (s₂ * star s₂)).re) : ℝ) : ℂ)
      calc Complex.I * (a * (Complex.I * -d) + -(a * (Complex.I * d)))
          = -((Complex.I * Complex.I) * ((2 : ℂ) * a * d)) := by ring
        _ = (2 : ℂ) * a * d := by rw [Complex.I_mul_I]; ring
        _ = _ := by dsimp only [a, d]; push_cast; ring
    rw [hvac, Complex.ofReal_re]
    have hμ2_inv : 1 < μ₂⁻¹ := one_lt_inv₀ hμ2_pos |>.mpr (by linarith only [hμ2_lt_half])
    have h1' : 0 < 2 * (μ₂⁻¹ - 1) * (ω P₁).re := by positivity
    have h2' : 0 < (ω (s₂ * star s₂)).re - (ω P₁).re := by linarith only [hw1_lt_w2]
    have h3' := mul_pos h1' h2'
    linarith only [h3']
  have hc₁_pos : 0 < -(⟪v_diag, A₀ (cycVec ω)⟫_ℂ).re := by
    have ht1 : ⟪v_diag, ω.gnsStarAlgHom X (C_Y (cycVec ω))⟫_ℂ =
        ((μ₂⁻¹ - 1 : ℝ) : ℂ) * ((((ω (s₂ * star s₂)).re : ℝ) : ℂ) * ω (X * Y)) := by
      rw [hCY_Ω, (ω.gnsStarAlgHom X).map_smul, inner_smul_right]; congr 1
      dsimp only [v_diag]
      rw [gns_mul_apply, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, gns_mul_apply, cycVec_expect]
      have hst : star (P₁ - ω P₁ • (1 : A)) = P₁ - ω P₁ • (1 : A) := by
        rw [star_sub, star_smul, star_one, hw₁_eq, Complex.star_def, Complex.conj_ofReal]
        simp [P₁, star_mul]
      rw [hst, sub_mul, ← mul_assoc, hP1_X, smul_mul_assoc, one_mul, map_sub, map_smul,
        smul_eq_mul, hw₁_eq]
      have h1w : (1 : ℂ) - ((ω P₁).re : ℂ) = (((ω (s₂ * star s₂)).re : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; linarith only [hw_sum_re]
      calc ω (X * Y) - ((ω P₁).re : ℂ) * ω (X * Y) = ((1 : ℂ) - ((ω P₁).re : ℂ)) * ω (X * Y) := by
            ring
        _ = (((ω (s₂ * star s₂)).re : ℝ) : ℂ) * ω (X * Y) := by rw [h1w]
    have ht2 : ⟪v_diag, C_Y (ω.gnsStarAlgHom X (cycVec ω))⟫_ℂ =
        -((((μ₂⁻¹ - μ₁⁻¹) * (ω (s₂ * star s₂)).re : ℝ) : ℂ) * ω (Y * X)) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hCY_star, neg_apply, hCY_vdiag, inner_neg_left, inner_smul_left, Complex.conj_ofReal,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, hY_sa.star_eq, gns_mul_apply, cycVec_expect]
    have hdiag : ⟪v_diag, A₀ (cycVec ω)⟫_ℂ =
        ((((2 : ℝ) * μ₂⁻¹ - 1 - μ₁⁻¹) * (ω P₁).re * (ω (s₂ * star s₂)).re *
          ((ω P₁).re - (ω (s₂ * star s₂)).re) : ℝ) : ℂ) := by
      dsimp only [A₀]
      rw [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        inner_smul_right, inner_add_right, ht1, ht2, hXY, hYX, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul,
        show s₁ * (s₂ * star s₂) * star s₁ - s₁ * P₁ * star s₁ =
          -(s₁ * P₁ * star s₁ - s₁ * (s₂ * star s₂) * star s₁) by abel,
        map_neg, hω_diff]
      set a₁ : ℂ := ((μ₂⁻¹ - 1 : ℝ) : ℂ)
      set a₂ : ℂ := ((μ₂⁻¹ - μ₁⁻¹ : ℝ) : ℂ)
      set b : ℂ := (((ω (s₂ * star s₂)).re : ℝ) : ℂ)
      set d : ℂ := (((ω P₁).re * ((ω P₁).re - (ω (s₂ * star s₂)).re) : ℝ) : ℂ)
      have ha2 : (((μ₂⁻¹ - μ₁⁻¹) * (ω (s₂ * star s₂)).re : ℝ) : ℂ) = a₂ * b := by
        dsimp only [a₂, b]; push_cast; ring
      rw [ha2]
      calc Complex.I * (a₁ * (b * (Complex.I * -d)) + -(a₂ * b * (Complex.I * d)))
          = -((Complex.I * Complex.I) * ((a₁ + a₂) * b * d)) := by ring
        _ = (a₁ + a₂) * b * d := by rw [Complex.I_mul_I]; ring
        _ = _ := by dsimp only [a₁, a₂, b, d]; push_cast; ring
    rw [hdiag, Complex.ofReal_re]
    have hμ2_inv : (2 : ℝ) < μ₂⁻¹ := by simpa using inv_strictAnti₀ hμ2_pos hμ2_lt_half
    have hμ1_inv : μ₁⁻¹ < (2 : ℝ) := by
      simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) hμ1_gt_half
    have hcoef_pos : 0 < 2 * μ₂⁻¹ - 1 - μ₁⁻¹ := by linarith only [hμ2_inv, hμ1_inv]
    have h1' : 0 < (2 * μ₂⁻¹ - 1 - μ₁⁻¹) * (ω P₁).re * (ω (s₂ * star s₂)).re := by positivity
    have h2' : 0 < (ω (s₂ * star s₂)).re - (ω P₁).re := by linarith only [hw1_lt_w2]
    have h3' := mul_pos h1' h2'
    linarith only [h3']
  exact ⟨hA₀_sa, hc₀_pos, hc₁_pos⟩

private theorem fluctDepth2CurvedForm [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {Q₀₀ Q₁₀ Q₂₀ R_D C_s₁ C_s₂ C_s₁Star C_s₂Star : ω.GNS →L[ℂ] ω.GNS}
    (hF : FluctData s₁ s₂ ω Q₀₀ Q₁₀ Q₂₀ R_D C_s₁ C_s₂ C_s₁Star C_s₂Star) :
    let X : A := s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁
    let Y : A := Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁)
    let v_diag : ω.GNS := ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)
    ∃ C_X C_Y A₀ : ω.GNS →L[ℂ] ω.GNS,
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      (R_D.comp C_X).comp R_D = -(R_D.comp (ω.gnsStarAlgHom X) - (ω.gnsStarAlgHom X).comp R_D) ∧
      (R_D.comp C_Y).comp R_D = -(R_D.comp (ω.gnsStarAlgHom Y) - (ω.gnsStarAlgHom Y).comp R_D) ∧
      IsSelfAdjoint A₀ ∧
      0 < -(⟪cycVec ω, A₀ (cycVec ω)⟫_ℂ).re ∧
      0 < -(⟪v_diag, A₀ (cycVec ω)⟫_ℂ).re ∧
      0 < ‖R_D.comp Q₁₀‖ ∧
      R_D v_diag = ((‖R_D.comp Q₁₀‖ : ℝ) : ℂ) • v_diag ∧
      ⟪cycVec ω, v_diag⟫_ℂ = 0 ∧
      ‖v_diag‖ ≤ 1 := by
  rcases hF with ⟨h1, h2, hsum, hω1, hw1_pos, hw1_lt_w2, _, hωc11,
    hQ10_idem, hQ20_idem, hRD_sa, hRD_inj, hRD_Ω, _, hRD_Q10_quad, hRD_Q20_quad,
    hμ2_pos, hμ2_lt_μ1sq, hμ1sq_eq, hQ00_spec, hP1_Q01, hQ20_eR, hQ20_eRstar,
    hCs₁_id, _, hCs₁Star_id, hCs₂Star_id⟩
  rcases fluctDepth2Alg h1 h2 hsum hωc11 with
    ⟨heR_star, hX_sa, hY_sa, hXY, hYX, hP1_X, hY_P1, hω_diff⟩
  rcases fluctDepth2Comm hRD_sa hRD_inj heR_star hY_sa hCs₁_id hCs₁Star_id hCs₂Star_id with
    ⟨C_X, C_Y, hC_X, hC_Y, hCY_star⟩
  rcases fluctVDiagProps h1 h2 hsum hω1 hQ10_idem hQ20_idem hRD_inj hRD_Ω
      hRD_Q10_quad hRD_Q20_quad hμ2_pos hμ2_lt_μ1sq hμ1sq_eq hQ00_spec hP1_Q01 hQ20_eR hQ20_eRstar
      hY_P1 hC_Y with
    ⟨hμ1_pos, hμ1_gt_half, hμ2_lt_half, hRD_vdiag, hv_diag_orth, hvdiag_norm_le, hCY_Ω, hCY_vdiag⟩
  rcases fluctCurvedFormBounds hsum hω1 hw1_pos hw1_lt_w2 hX_sa hY_sa hCY_star hXY hYX hP1_X
      hω_diff hμ1_gt_half hμ2_pos hμ2_lt_half hCY_Ω hCY_vdiag with
    ⟨hA₀_sa, hc₀_pos, hc₁_pos⟩
  exact ⟨C_X, C_Y, _, hX_sa, hY_sa, hC_X, hC_Y, hA₀_sa, hc₀_pos, hc₁_pos, hμ1_pos,
    hRD_vdiag, hv_diag_orth, hvdiag_norm_le⟩

private theorem fluctSmallPerturb [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {R_D A₀ : ω.GNS →L[ℂ] ω.GNS} {μ₁ : ℝ}
    (h1 : star s₁ * s₁ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hw2_lt1 : (ω (s₂ * star s₂)).re < 1)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hA₀_sa : IsSelfAdjoint A₀)
    (hc₀_pos : 0 < -(⟪cycVec ω, A₀ (cycVec ω)⟫_ℂ).re)
    (hc₁_pos :
      0 < -(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
        A₀ (cycVec ω)⟫_ℂ).re)
    (hμ1_pos : 0 < μ₁)
    (hRD_vdiag :
      R_D (ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)) =
        ((μ₁ : ℝ) : ℂ) • ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω))
    (hv_diag_orth :
      ⟪cycVec ω, ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)⟫_ℂ = 0)
    (hvdiag_norm_le :
      ‖ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)‖ ≤ 1) :
    ∃ A' M R_A : ω.GNS →L[ℂ] ω.GNS,
      IsSelfAdjoint A' ∧
      M.comp (1 + A'.comp R_D) = 1 ∧ (1 + A'.comp R_D).comp M = 1 ∧
      R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)) ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A').comp R_A) ∧ R_A - R_D = -((R_A.comp A').comp R_D) ∧
      (⟪cycVec ω, A' (cycVec ω)⟫_ℂ).re < 0 ∧
      ‖R_D‖ < ‖R_A‖ ∧
      (⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom 1 (R_A (cycVec ω))⟫_ℂ = 1 ∧
      (ω (s₁ * star s₁)).re <
        ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re ∧
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re <
        ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₂ * star s₂) (R_A (cycVec ω))⟫_ℂ).re ∧
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₂ * star s₂) (R_A (cycVec ω))⟫_ℂ).re <
        (ω (s₂ * star s₂)).re := by
  let Ω := cycVec ω
  let P₁ : A := s₁ * star s₁
  let P₂ : A := s₂ * star s₂
  let w₁ : ℂ := ω P₁
  let w₂ : ℂ := ω P₂
  let v_diag : ω.GNS := ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) Ω
  have hΩ_norm := cycVec_norm_one ω hω1
  have hw₁_eq : w₁ = (w₁.re : ℂ) := posMap_mul_star_self_real ω s₁
  have hw_sum_re : w₁.re + w₂.re = 1 := by
    have hs : w₁ + w₂ = 1 := by dsimp only [w₁, w₂, P₁, P₂]; rw [← map_add, hsum, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  let c₀ : ℝ := -(⟪Ω, A₀ Ω⟫_ℂ).re
  let c₁ : ℝ := -(⟪v_diag, A₀ Ω⟫_ℂ).re
  let K : ℝ := ‖A₀‖ + 1
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith [norm_nonneg A₀]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  let ε : ℝ := min (min (1 / (4 * K)) (c₀ / (4 * K ^ 2)))
    (min (μ₁ * c₁ / (12 * K ^ 2)) ((w₂.re - w₁.re) / (16 * K)))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (div_pos (by linarith only [hw1_lt_w2]) (by positivity)))
  have hε_K : ε * K ≤ 1 / 4 := by
    have hle : ε ≤ 1 / (4 * K) := (min_le_left _ _).trans (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_right hle hK_pos.le
    have heq : 1 / (4 * K) * K = 1 / 4 := by field_simp [hK_pos.ne']
    linarith only [h, heq]
  have hε_c0 : 2 * ε * K ^ 2 < c₀ := by
    have hle : ε ≤ c₀ / (4 * K ^ 2) := (min_le_left _ _).trans (min_le_right _ _)
    have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * K ^ 2 by positivity)
    have heq : c₀ / (4 * K ^ 2) * (2 * K ^ 2) = c₀ / 2 := by field_simp [hK_pos.ne']; ring
    linarith only [h, heq, hc₀_pos]
  have hε_c1 : 6 * ε * K ^ 2 < μ₁ * c₁ := by
    have hle : ε ≤ μ₁ * c₁ / (12 * K ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 6 * K ^ 2 by positivity)
    have heq : μ₁ * c₁ / (12 * K ^ 2) * (6 * K ^ 2) = μ₁ * c₁ / 2 := by
      field_simp [hK_pos.ne']; ring
    have hμ1c1 : 0 < μ₁ * c₁ := mul_pos hμ1_pos hc₁_pos
    linarith only [h, heq, hμ1c1]
  have hε_gap : 8 * ε * K ≤ (w₂.re - w₁.re) / 2 := by
    have hle : ε ≤ (w₂.re - w₁.re) / (16 * K) := (min_le_right _ _).trans (min_le_right _ _)
    have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 8 * K by positivity)
    have heq : (w₂.re - w₁.re) / (16 * K) * (8 * K) = (w₂.re - w₁.re) / 2 := by
      field_simp [hK_pos.ne']; ring
    linarith only [h, heq]
  let A' : ω.GNS →L[ℂ] ω.GNS := ((ε : ℝ) : ℂ) • A₀
  have hA_sa : IsSelfAdjoint A' := by
    change star (((ε : ℝ) : ℂ) • A₀) = ((ε : ℝ) : ℂ) • A₀
    rw [star_smul, hA₀_sa.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hA_norm : ‖A'‖ ≤ ε * K := by
    dsimp only [A']
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    exact mul_le_mul_of_nonneg_left (by dsimp only [K]; linarith) hε_pos.le
  have hXA_norm : ‖A'.comp R_D‖ ≤ 1 / 2 := by
    calc ‖A'.comp R_D‖ ≤ ‖A'‖ * ‖R_D‖ := ContinuousLinearMap.opNorm_comp_le A' R_D
      _ = ‖A'‖ := by rw [hRD_norm, mul_one]
      _ ≤ ε * K := hA_norm
      _ ≤ 1 / 2 := by linarith only [hε_K]
  rcases clm_neumann_inv_of_norm_le_half hXA_norm with ⟨M, hM_norm, hM_L, hM_R⟩
  let R_A : ω.GNS →L[ℂ] ω.GNS := R_D.comp (Ring.inverse (1 + A'.comp R_D))
  have hRA_comp : R_A = R_D.comp M := clm_fluct_eq_comp hM_L hM_R
  have hRA_sa : IsSelfAdjoint R_A := clm_fluct_sa hRD_sa hA_sa hM_L hM_R
  have hRA_inj : Function.Injective R_A := clm_fluct_inj hRD_inj hM_L hM_R
  rcases clm_fluct_second_resolvent hRD_sa hA_sa hM_L hM_R with ⟨hres_r, hres_l⟩
  change R_A - R_D = -((R_D.comp A').comp R_A) at hres_r
  change R_A - R_D = -((R_A.comp A').comp R_D) at hres_l
  have hRA_expand :
      R_A = R_D - (R_D.comp A').comp R_D + ((R_D.comp A').comp R_A).comp (A'.comp R_D) :=
    clm_fluct_expand hres_r hres_l
  have hRA_norm_le : ‖R_A‖ ≤ 2 := by
    rw [hRA_comp]
    calc ‖R_D.comp M‖ ≤ ‖R_D‖ * ‖M‖ := ContinuousLinearMap.opNorm_comp_le R_D M
      _ = ‖M‖ := by rw [hRD_norm, one_mul]
      _ ≤ 2 := hM_norm
  let err₂ : ω.GNS := R_D (A' (R_A (A' Ω)))
  have herr₂_norm : ‖err₂‖ ≤ 2 * ε ^ 2 * K ^ 2 := by
    dsimp only [err₂]
    calc ‖R_D (A' (R_A (A' Ω)))‖
        ≤ ‖R_D‖ * ‖A' (R_A (A' Ω))‖ := R_D.le_opNorm _
      _ ≤ 1 * (‖A'‖ * (‖R_A‖ * (‖A'‖ * ‖Ω‖))) := by
          rw [hRD_norm]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_one
          exact (A'.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((R_A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (A'.le_opNorm _) (norm_nonneg _)))
            (norm_nonneg _))
      _ ≤ 1 * (ε * K * (2 * (ε * K * 1))) := by
          rw [hΩ_norm]
          have h1' : ‖A'‖ * 1 ≤ ε * K * 1 := mul_le_mul_of_nonneg_right hA_norm zero_le_one
          have h2' : ‖R_A‖ * (‖A'‖ * 1) ≤ 2 * (ε * K * 1) :=
            mul_le_mul hRA_norm_le h1' (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_left (mul_le_mul hA_norm h2' (by positivity) (by positivity))
            zero_le_one
      _ = 2 * ε ^ 2 * K ^ 2 := by ring
  let δ : ω.GNS := R_A Ω - Ω
  have hδ_eq : δ = -(R_D (A' Ω)) + err₂ := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S Ω) hRA_expand
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply] at h
    rw [hRD_Ω] at h; dsimp only [δ, err₂]; rw [h]; abel
  have hδ_norm : ‖δ‖ ≤ 2 * ε * K := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S Ω) hres_l
    change R_A Ω - R_D Ω = -(R_A (A' (R_D Ω))) at h
    rw [hRD_Ω] at h
    have hδ_eq' : δ = -(R_A (A' Ω)) := h
    rw [hδ_eq', norm_neg]
    calc ‖R_A (A' Ω)‖ ≤ ‖R_A‖ * ‖A' Ω‖ := R_A.le_opNorm _
      _ ≤ ‖R_A‖ * (‖A'‖ * ‖Ω‖) := mul_le_mul_of_nonneg_left (A'.le_opNorm Ω) (norm_nonneg _)
      _ ≤ 2 * (ε * K * 1) := by
          rw [hΩ_norm]
          exact mul_le_mul hRA_norm_le (mul_le_mul_of_nonneg_right hA_norm zero_le_one)
            (by positivity) (by norm_num)
      _ = 2 * ε * K := by ring
  have hA_vac_neg : (⟪Ω, A' Ω⟫_ℂ).re < 0 := by
    dsimp only [A']
    rw [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hneg : (⟪Ω, A₀ Ω⟫_ℂ).re = -c₀ := by dsimp only [c₀]; ring
    rw [hneg]; nlinarith only [hε_pos, hc₀_pos]
  have hΩ_RAΩ_gt1 : 1 < (⟪Ω, R_A Ω⟫_ℂ).re := by
    have hv_eq : R_A Ω = Ω + δ := by dsimp only [δ]; abel
    have hΩ1 := cycVec_inner_self ω hω1
    have hRD_adj : ⟪Ω, R_D (A' Ω)⟫_ℂ = ⟪Ω, A' Ω⟫_ℂ := by
      rw [sa_inner_right hRD_sa, hRD_Ω]
    rw [hv_eq, inner_add_right, hΩ1, hδ_eq, inner_add_right, inner_neg_right, hRD_adj,
      Complex.add_re, Complex.one_re, Complex.add_re, Complex.neg_re]
    have hmain : (⟪Ω, A' Ω⟫_ℂ).re = -(ε * c₀) := by
      dsimp only [A', c₀]
      rw [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; ring
    have herr_le : |(⟪Ω, err₂⟫_ℂ).re| ≤ 2 * ε ^ 2 * K ^ 2 := by
      calc |(⟪Ω, err₂⟫_ℂ).re| ≤ ‖⟪Ω, err₂⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖Ω‖ * ‖err₂‖ := norm_inner_le_norm Ω err₂
        _ = ‖err₂‖ := by rw [hΩ_norm, one_mul]
        _ ≤ 2 * ε ^ 2 * K ^ 2 := herr₂_norm
    have herr_lb : -(2 * ε ^ 2 * K ^ 2) ≤ (⟪Ω, err₂⟫_ℂ).re := (abs_le.mp herr_le).1
    have hmul0 : 2 * ε ^ 2 * K ^ 2 < ε * c₀ := by
      calc 2 * ε ^ 2 * K ^ 2 = ε * (2 * ε * K ^ 2) := by ring
        _ < ε * c₀ := mul_lt_mul_of_pos_left hε_c0 hε_pos
    rw [hmain]; linarith only [hmul0, herr_lb]
  have hRAΩ_norm_gt1 : 1 < ‖R_A Ω‖ := by
    have hle : (⟪Ω, R_A Ω⟫_ℂ).re ≤ ‖R_A Ω‖ := by
      calc (⟪Ω, R_A Ω⟫_ℂ).re ≤ ‖⟪Ω, R_A Ω⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖Ω‖ * ‖R_A Ω‖ := norm_inner_le_norm Ω (R_A Ω)
        _ = ‖R_A Ω‖ := by rw [hΩ_norm, one_mul]
    linarith only [hΩ_RAΩ_gt1, hle]
  have hRD_lt_RA : ‖R_D‖ < ‖R_A‖ := by
    rw [hRD_norm]
    have hle : ‖R_A Ω‖ ≤ ‖R_A‖ := by have h := R_A.le_opNorm Ω; rwa [hΩ_norm, mul_one] at h
    linarith only [hRAΩ_norm_gt1, hle]
  let v : ω.GNS := R_A Ω
  have hv_ne0 : v ≠ 0 := fun h0 ↦ by
    dsimp only [v] at h0; rw [h0, norm_zero] at hRAΩ_norm_gt1; linarith only [hRAΩ_norm_gt1]
  have hv_one : (⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom 1 v⟫_ℂ = 1 := by
    rw [map_one, one_apply_eq_self]; exact inv_mul_cancel₀ (inner_self_ne_zero.mpr hv_ne0)
  have hv_norm_sq_gt1 : 1 < ‖v‖ ^ 2 := by nlinarith only [hRAΩ_norm_gt1]
  have hv_norm_sq_pos : 0 < ‖v‖ ^ 2 := lt_trans zero_lt_one hv_norm_sq_gt1
  have hψA_diff : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re - w₁.re =
      (⟪v, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) v⟫_ℂ).re / ‖v‖ ^ 2 := by
    have hden : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    have h1' : (⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ - w₁ =
        (((‖v‖ ^ 2 : ℝ) : ℂ))⁻¹ * ⟪v, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) v⟫_ℂ := by
      rw [hden, map_sub, sub_apply, map_smul, smul_apply, map_one, one_apply_eq_self,
        inner_sub_right, inner_smul_right, hden, mul_sub, mul_left_comm _ w₁,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hv_norm_sq_pos.ne'), mul_one]
    have hre := congrArg Complex.re h1'
    rw [Complex.sub_re] at hre
    conv_rhs at hre =>
      rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rwa [div_eq_inv_mul]
  have hP1w_sa : IsSelfAdjoint (P₁ - w₁ • (1 : A)) := by
    change star (P₁ - w₁ • (1 : A)) = P₁ - w₁ • (1 : A)
    rw [star_sub, star_smul, star_one, hw₁_eq, Complex.star_def, Complex.conj_ofReal]
    simp [P₁, star_mul]
  have hP1w_norm : ‖P₁ - w₁ • (1 : A)‖ ≤ 2 := by
    have hs1_norm : ‖s₁‖ = 1 := by
      have hsq : ‖s₁‖ * ‖s₁‖ = 1 := by rw [← CStarRing.norm_star_mul_self, h1, norm_one]
      nlinarith only [hsq, norm_nonneg s₁]
    have hP1_norm : ‖P₁‖ ≤ 1 := by
      calc ‖s₁ * star s₁‖ ≤ ‖s₁‖ * ‖star s₁‖ := norm_mul_le _ _
        _ = 1 := by rw [norm_star, hs1_norm, mul_one]
    have hw1_norm : ‖w₁ • (1 : A)‖ ≤ 1 := by
      rw [norm_smul, norm_one, mul_one, hw₁_eq, Complex.norm_real,
        Real.norm_of_nonneg hw1_pos.le]
      linarith only [hw1_lt_w2, hw2_lt1]
    exact (norm_sub_le _ _).trans (by linarith only [hP1_norm, hw1_norm])
  let N₁ : ℝ := (⟪v, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) v⟫_ℂ).re
  have hN1_decomp : N₁ =
      2 * (⟪v_diag, δ⟫_ℂ).re + (⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ).re := by
    have hv_eq : v = Ω + δ := by dsimp only [v, δ]; abel
    dsimp only [N₁]
    rw [hv_eq, map_add, inner_add_left, inner_add_right, inner_add_right]
    have h0δ : ⟪Ω, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ = ⟪v_diag, δ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, hP1w_sa.star_eq]
    have hδ0 : ⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) Ω⟫_ℂ = starRingEnd ℂ ⟪v_diag, δ⟫_ℂ :=
      (inner_conj_symm δ v_diag).symm
    rw [hv_diag_orth, h0δ, hδ0, zero_add, Complex.add_re, Complex.add_re, Complex.conj_re]; ring
  have hterm2_abs : |(⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ).re| ≤ 8 * ε ^ 2 * K ^ 2 := by
    have hpi_le : ‖ω.gnsStarAlgHom (P₁ - w₁ • (1 : A))‖ ≤ 2 :=
      (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom _).trans hP1w_norm
    calc |(⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ).re|
        ≤ ‖⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖δ‖ * ‖ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ‖ := norm_inner_le_norm _ _
      _ ≤ ‖δ‖ * (2 * ‖δ‖) := mul_le_mul_of_nonneg_left
          (((ω.gnsStarAlgHom _).le_opNorm δ).trans
            (mul_le_mul_of_nonneg_right hpi_le (norm_nonneg δ))) (norm_nonneg δ)
      _ = 2 * ‖δ‖ ^ 2 := by ring
      _ ≤ 2 * (2 * ε * K) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg δ) hδ_norm 2) (by norm_num)
      _ = 8 * ε ^ 2 * K ^ 2 := by ring
  have hN1_pos : 0 < N₁ := by
    have hvδ : (⟪v_diag, δ⟫_ℂ).re = ε * μ₁ * c₁ + (⟪v_diag, err₂⟫_ℂ).re := by
      have hRD_adj : ⟪v_diag, R_D (A' Ω)⟫_ℂ = ((μ₁ : ℝ) : ℂ) * ⟪v_diag, A' Ω⟫_ℂ := by
        rw [sa_inner_right hRD_sa, hRD_vdiag, inner_smul_left, Complex.conj_ofReal]
      have hA_in : ⟪v_diag, A' Ω⟫_ℂ = ((ε : ℝ) : ℂ) * ⟪v_diag, A₀ Ω⟫_ℂ := by
        dsimp only [A']; rw [smul_apply, inner_smul_right]
      have hmain : ((((μ₁ : ℝ) : ℂ) * ⟪v_diag, A' Ω⟫_ℂ)).re = -(ε * μ₁ * c₁) := by
        rw [hA_in, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hc1_eq : (⟪v_diag, A₀ Ω⟫_ℂ).re = -c₁ := by dsimp only [c₁]; ring
        rw [hc1_eq]; ring
      rw [hδ_eq, inner_add_right, inner_neg_right, hRD_adj, Complex.add_re, Complex.neg_re, hmain]
      ring
    have herr1_abs : |(⟪v_diag, err₂⟫_ℂ).re| ≤ 2 * ε ^ 2 * K ^ 2 := by
      calc |(⟪v_diag, err₂⟫_ℂ).re| ≤ ‖⟪v_diag, err₂⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖v_diag‖ * ‖err₂‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (2 * ε ^ 2 * K ^ 2) := mul_le_mul hvdiag_norm_le herr₂_norm (norm_nonneg _)
            zero_le_one
        _ = 2 * ε ^ 2 * K ^ 2 := one_mul _
    have h1lb : -(2 * ε ^ 2 * K ^ 2) ≤ (⟪v_diag, err₂⟫_ℂ).re := (abs_le.mp herr1_abs).1
    have h2lb : -(8 * ε ^ 2 * K ^ 2) ≤ (⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ).re :=
      (abs_le.mp hterm2_abs).1
    have hmul1 : 6 * ε ^ 2 * K ^ 2 < ε * μ₁ * c₁ := by
      calc 6 * ε ^ 2 * K ^ 2 = ε * (6 * ε * K ^ 2) := by ring
        _ < ε * (μ₁ * c₁) := mul_lt_mul_of_pos_left hε_c1 hε_pos
        _ = ε * μ₁ * c₁ := by ring
    rw [hN1_decomp, hvδ]; linarith only [hmul1, h1lb, h2lb]
  have hN1_lt_gap : N₁ ≤ (w₂.re - w₁.re) / 2 := by
    rw [hN1_decomp]
    have ht1 : (⟪v_diag, δ⟫_ℂ).re ≤ 2 * ε * K := by
      calc (⟪v_diag, δ⟫_ℂ).re ≤ ‖⟪v_diag, δ⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖v_diag‖ * ‖δ‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (2 * ε * K) := mul_le_mul hvdiag_norm_le hδ_norm (norm_nonneg _) zero_le_one
        _ = 2 * ε * K := one_mul _
    have ht2 := (abs_le.mp hterm2_abs).2
    have hsq_le : 8 * ε ^ 2 * K ^ 2 ≤ 2 * ε * K := by
      have h := mul_le_mul_of_nonneg_left hε_K (mul_nonneg hε_pos.le hK_pos.le)
      calc 8 * ε ^ 2 * K ^ 2 = 8 * (ε * K * (ε * K)) := by ring
        _ ≤ 8 * (ε * K * (1 / 4)) := mul_le_mul_of_nonneg_left h (by norm_num)
        _ = 2 * ε * K := by ring
    linarith only [ht1, ht2, hsq_le, hε_gap, mul_nonneg hε_pos.le hK_pos.le]
  have hψA_p1_gt : (ω P₁).re < ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re := by
    have hpos : 0 < ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re - w₁.re := by
      rw [hψA_diff]; exact div_pos hN1_pos hv_norm_sq_pos
    dsimp only [w₁] at hpos; linarith only [hpos]
  have hψA_sum_re : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re +
      ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₂ v⟫_ℂ).re = 1 := by
    have hs : (⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ +
        (⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₂ v⟫_ℂ = 1 := by
      rw [← mul_add, ← inner_add_right, ← add_apply, ← map_add, hsum, hv_one]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  have hψA_p1_lt_p2 : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re <
      ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₂ v⟫_ℂ).re := by
    have hlt_strict : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re - w₁.re < N₁ := by
      rw [hψA_diff]
      have hmul := mul_lt_mul_of_pos_right hv_norm_sq_gt1 hN1_pos
      exact (div_lt_iff₀ hv_norm_sq_pos).mpr (by linarith only [hmul])
    linarith only [hlt_strict, hN1_lt_gap, hw_sum_re, hψA_sum_re]
  have hψA_p2_lt : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₂ v⟫_ℂ).re < (ω P₂).re := by
    change _ < w₂.re
    have hgt : w₁.re < ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re := hψA_p1_gt
    linarith only [hψA_sum_re, hw_sum_re, hgt]
  exact ⟨A', M, R_A, hA_sa, hM_L, hM_R, rfl, hRA_sa, hRA_inj, hres_r, hres_l, hA_vac_neg,
    hRD_lt_RA, hv_one, hψA_p1_gt, hψA_p1_lt_p2, hψA_p2_lt⟩

/-- Non-Abelian Connes inner fluctuation and resolvent-state branch-weight shift on the full-GNS
`(N, G)` spectral triple. Constructs both the depth-1 pure-gauge unitary fluctuation `U C_u` leaving
`‖R_D‖` unchanged and a depth-2 curved self-adjoint 1-form `A` with negative vacuum coupling
`⟪Ω, A Ω⟫.re < 0`, `‖R_D‖ < ‖R_{D + A}‖`, unitary gauge covariance
`R_{D + A^u} = U R_{D + A} U*`, and branch-weight shift
`(ω P₁).re < (ψ_A P₁).re < (ψ_A P₂).re < (ω P₂).re` for the resolvent-dressed state `ψ_A`. -/
theorem exists_full_gns_inner_fluctuation_perturbation [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {Q₀₀ Q₁₀ Q₂₀ R_D C_s₁ C_s₂ C_s₁Star C_s₂Star : ω.GNS →L[ℂ] ω.GNS}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hw2_lt1 : (ω (s₂ * star s₂)).re < 1)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hQ10_idem : Q₁₀.comp Q₁₀ = Q₁₀) (hQ20_idem : Q₂₀.comp Q₂₀ = Q₂₀)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hRD_Ω : R_D (ω.toPreGNS (1 : A) : ω.GNS) = (ω.toPreGNS (1 : A) : ω.GNS))
    (hRD_norm : ‖R_D‖ = 1)
    (hRD_Q10_quad : ∀ ξ : ω.GNS, ⟪ξ, R_D (Q₁₀ ξ)⟫_ℂ = ((‖R_D.comp Q₁₀‖ : ℝ) : ℂ) * ⟪ξ, Q₁₀ ξ⟫_ℂ)
    (hRD_Q20_quad : ∀ ξ : ω.GNS, ⟪ξ, R_D (Q₂₀ ξ)⟫_ℂ = ((‖R_D.comp Q₂₀‖ : ℝ) : ℂ) * ⟪ξ, Q₂₀ ξ⟫_ℂ)
    (hμ2_pos : 0 < ‖R_D.comp Q₂₀‖)
    (hμ2_lt_μ1sq : ‖R_D.comp Q₂₀‖ < ‖R_D.comp Q₁₀‖ * ‖R_D.comp Q₁₀‖)
    (hμ1sq_eq : ‖R_D.comp Q₁₀‖ * ‖R_D.comp Q₁₀‖ = (‖s₁ + s₂‖ * ‖s₁ + s₂‖)⁻¹)
    (hQ00_spec : ∀ ξ : ω.GNS,
      ⟪(ω.toPreGNS (1 : A) : ω.GNS), Q₀₀ ξ⟫_ℂ = ⟪(ω.toPreGNS (1 : A) : ω.GNS), ξ⟫_ℂ ∧
      ⟪Q₀₀ ξ, Q₀₀ ξ⟫_ℂ =
        star ⟪(ω.toPreGNS (1 : A) : ω.GNS), ξ⟫_ℂ * ⟪(ω.toPreGNS (1 : A) : ω.GNS), ξ⟫_ℂ)
    (hP1_Q01 : Q₀₀ (ω.gnsStarAlgHom (s₁ * star s₁) (ω.toPreGNS (1 : A) : ω.GNS)) +
      Q₁₀ (ω.gnsStarAlgHom (s₁ * star s₁) (ω.toPreGNS (1 : A) : ω.GNS)) =
      ω.gnsStarAlgHom (s₁ * star s₁) (ω.toPreGNS (1 : A) : ω.GNS))
    (hQ20_eR : Q₂₀ (ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) (ω.toPreGNS (1 : A) : ω.GNS)) =
      ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁) (ω.toPreGNS (1 : A) : ω.GNS))
    (hQ20_eRstar :
      Q₂₀ (ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) (ω.toPreGNS (1 : A) : ω.GNS)) =
        ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁) (ω.toPreGNS (1 : A) : ω.GNS))
    (hCs₁_id : (R_D.comp C_s₁).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom s₁) - (ω.gnsStarAlgHom s₁).comp R_D))
    (hCs₂_id : (R_D.comp C_s₂).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom s₂) - (ω.gnsStarAlgHom s₂).comp R_D))
    (hCs₁Star_id : (R_D.comp C_s₁Star).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star s₁)) - (ω.gnsStarAlgHom (star s₁)).comp R_D))
    (hCs₂Star_id : (R_D.comp C_s₂Star).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star s₂)) - (ω.gnsStarAlgHom (star s₂)).comp R_D)) :
    let Ω : ω.GNS := (ω.toPreGNS (1 : A) : ω.GNS)
    ∃ (u X Y : A) (R_A U C_u C_X C_Y A' M : ω.GNS →L[ℂ] ω.GNS),
      u = s₁ * star s₂ + s₂ * star s₁ ∧
      star u = u ∧ u * u = 1 ∧
      U = ω.gnsStarAlgHom u ∧
      (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      (R_D.comp C_u).comp R_D = -(R_D.comp (ω.gnsStarAlgHom u) - (ω.gnsStarAlgHom u).comp R_D) ∧
      R_D.comp (Ring.inverse (1 + (U.comp C_u).comp R_D)) = (U.comp R_D).comp (star U) ∧
      ‖R_D.comp (Ring.inverse (1 + (U.comp C_u).comp R_D))‖ = ‖R_D‖ ∧
      X = s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁ ∧
      Y = Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁) ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      (R_D.comp C_X).comp R_D = -(R_D.comp (ω.gnsStarAlgHom X) - (ω.gnsStarAlgHom X).comp R_D) ∧
      (R_D.comp C_Y).comp R_D = -(R_D.comp (ω.gnsStarAlgHom Y) - (ω.gnsStarAlgHom Y).comp R_D) ∧
      IsSelfAdjoint A' ∧
      M.comp (1 + A'.comp R_D) = 1 ∧ (1 + A'.comp R_D).comp M = 1 ∧
      R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)) ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A').comp R_A) ∧ R_A - R_D = -((R_A.comp A').comp R_D) ∧
      (⟪Ω, A' Ω⟫_ℂ).re < 0 ∧
      ‖R_D‖ < ‖R_A‖ ∧
      R_D.comp (Ring.inverse (1 + ((U.comp A').comp (star U) + U.comp C_u).comp R_D)) =
        (U.comp R_A).comp (star U) ∧
      ‖R_D.comp (Ring.inverse (1 + ((U.comp A').comp (star U) + U.comp C_u).comp R_D))‖ = ‖R_A‖ ∧
      (⟪R_A Ω, R_A Ω⟫_ℂ)⁻¹ * ⟪R_A Ω, ω.gnsStarAlgHom 1 (R_A Ω)⟫_ℂ = 1 ∧
      (ω (s₁ * star s₁)).re <
        ((⟪R_A Ω, R_A Ω⟫_ℂ)⁻¹ * ⟪R_A Ω, ω.gnsStarAlgHom (s₁ * star s₁) (R_A Ω)⟫_ℂ).re ∧
      ((⟪R_A Ω, R_A Ω⟫_ℂ)⁻¹ * ⟪R_A Ω, ω.gnsStarAlgHom (s₁ * star s₁) (R_A Ω)⟫_ℂ).re <
        ((⟪R_A Ω, R_A Ω⟫_ℂ)⁻¹ * ⟪R_A Ω, ω.gnsStarAlgHom (s₂ * star s₂) (R_A Ω)⟫_ℂ).re ∧
      ((⟪R_A Ω, R_A Ω⟫_ℂ)⁻¹ * ⟪R_A Ω, ω.gnsStarAlgHom (s₂ * star s₂) (R_A Ω)⟫_ℂ).re <
        (ω (s₂ * star s₂)).re := by
  have hF : FluctData s₁ s₂ ω Q₀₀ Q₁₀ Q₂₀ R_D C_s₁ C_s₂ C_s₁Star C_s₂Star :=
    ⟨h1, h2, hsum, hω1, hw1_pos, hw1_lt_w2, hw2_lt1, hωc11, hQ10_idem, hQ20_idem,
      hRD_sa, hRD_inj, hRD_Ω, hRD_norm, hRD_Q10_quad, hRD_Q20_quad, hμ2_pos, hμ2_lt_μ1sq,
      hμ1sq_eq, hQ00_spec, hP1_Q01, hQ20_eR, hQ20_eRstar, hCs₁_id, hCs₂_id, hCs₁Star_id,
      hCs₂Star_id⟩
  rcases fluctPureGauge h1 h2 hsum hRD_sa hRD_inj hCs₁_id hCs₂_id hCs₁Star_id hCs₂Star_id with
    ⟨C_u, hu_star, hu_sq, hU1, hU2, hCu_leib, hCu_id, hCu_comm, hCuStar_comm, hpg1, hpg2⟩
  rcases fluctDepth2CurvedForm hF with
    ⟨C_X, C_Y, A₀, hX_sa, hY_sa, hC_X, hC_Y, hA₀_sa, hc₀_pos, hc₁_pos, hμ1_pos,
      hRD_vdiag, hv_diag_orth, hvdiag_norm_le⟩
  rcases fluctSmallPerturb h1 hsum hω1 hw1_pos hw1_lt_w2 hw2_lt1 hRD_sa hRD_inj hRD_Ω hRD_norm
      hA₀_sa hc₀_pos hc₁_pos hμ1_pos hRD_vdiag hv_diag_orth hvdiag_norm_le with
    ⟨A', M, R_A, hA_sa, hM_L, hM_R, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hA_vac_neg,
      hRD_lt_RA, hv_one, hψA_p1_gt, hψA_p1_lt_p2, hψA_p2_lt⟩
  have hgauge := clm_fluct_gauge_cov hM_L hM_R hU1 hU2 hCu_leib hCu_comm hCuStar_comm
  rw [← hRA_eq] at hgauge
  exact ⟨s₁ * star s₂ + s₂ * star s₁,
    s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁,
    Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁),
    R_A, ω.gnsStarAlgHom (s₁ * star s₂ + s₂ * star s₁), C_u, C_X, C_Y, A', M,
    rfl, hu_star, hu_sq, rfl, hU1, hU2, hCu_id, hpg1, hpg2,
    rfl, rfl, hX_sa, hY_sa, hC_X, hC_Y, hA_sa, hM_L, hM_R, hRA_eq, hRA_sa, hRA_inj,
    hres_r, hres_l, hA_vac_neg, hRD_lt_RA, hgauge.1, hgauge.2,
    hv_one, hψA_p1_gt, hψA_p1_lt_p2, hψA_p2_lt⟩

end FullGNSInnerFluctuationEngine

section FullGNSHiggsAndHeatActionEngine

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def thetaGradeSign (k : ℤ) : ℝ :=
  if Even k then 1 else -1

private theorem thetaGradeSign_sq (k : ℤ) :
    thetaGradeSign k * thetaGradeSign k = 1 := by
  dsimp only [thetaGradeSign]; split_ifs <;> norm_num

private theorem thetaGradeSign_abs (k : ℤ) : |thetaGradeSign k| = 1 := by
  dsimp only [thetaGradeSign]; split_ifs <;> norm_num

private theorem thetaGradeSign_add_one (k : ℤ) :
    thetaGradeSign (k + 1) = -thetaGradeSign k := by
  dsimp only [thetaGradeSign]
  by_cases hk : Even k
  · have hodd : ¬ Even (k + 1) := by
      rcases hk with ⟨m, hm⟩; rintro ⟨r, hr⟩; omega
    rw [ite_eq_left hk, ite_eq_right hodd]
  · have hev : Even (k + 1) := by
      have hmod : k % 2 = 1 := by
        by_contra h
        have h0 : k % 2 = 0 := by omega
        exact hk ⟨k / 2, by omega⟩
      exact ⟨k / 2 + 1, by omega⟩
    rw [ite_eq_right hk, ite_eq_left hev]; norm_num

private noncomputable def thetaGradePart (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ)
    (M : ℕ) (ξ : ω.GNS) : ω.GNS :=
  ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    ((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k ξ

private theorem thetaGradePart_sum_norm_sq {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (s : Finset ℕ) (ξ : ω.GNS) :
    ‖∑ n ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k ξ‖ ^ 2 =
      ∑ n ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 := by
  have hinner :
      ⟪∑ n ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k ξ,
        ∑ n ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k ξ⟫_ℂ =
      ∑ n ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, thetaGradeSign_sq, Complex.ofReal_one, one_mul,
          inner_self_eq_norm_sq_to_K]
        simp [sq]
      · intro k' _ hne
        rw [inner_smul_left, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, (thetaQ_sa s₁ s₂ ω n k').star_eq]
        have hz := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ ⟪ξ, S ξ⟫_ℂ)
          (thetaQ_orth hK (n := n) (k := k') (n' := n) (k' := k) fun h ↦ hne (Prod.mk.inj h).2)
        simp only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right] at hz
        rw [hz, mul_zero, mul_zero]
      · intro h; exact absurd hk h
    · intro n' _ hne
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, (thetaQ_sa s₁ s₂ ω n' k').star_eq]
      have hz := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ ⟪ξ, S ξ⟫_ℂ)
        (thetaQ_orth hK (n := n') (k := k') (n' := n) (k' := k) fun h ↦ hne (Prod.mk.inj h).1)
      simp only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right] at hz
      rw [hz, mul_zero, mul_zero]
    · intro h; exact absurd hn h
  have hre := congrArg Complex.re hinner
  rw [inner_self_eq_norm_sq_to_K] at hre
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  simpa [sq] using hre

private theorem thetaGrading_exists {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤) :
    ∃ Γ : ω.GNS →L[ℂ] ω.GNS,
      IsSelfAdjoint Γ ∧
      Γ.comp Γ = 1 ∧
      Γ.comp (thetaResolvent hK) = (thetaResolvent hK).comp Γ ∧
      Γ (cycVec ω) = cycVec ω ∧
      (∀ (n : ℕ) (k : ℤ), k.natAbs ≤ n →
        Γ.comp (thetaQ s₁ s₂ ω n k) = ((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) ∧
      (∀ b : Bool, Γ.comp (ω.gnsStarAlgHom (sgen s₁ s₂ b)) =
        -((ω.gnsStarAlgHom (sgen s₁ s₂ b)).comp Γ)) ∧
      (∀ b : Bool, Γ.comp (ω.gnsStarAlgHom (star (sgen s₁ s₂ b))) =
        -((ω.gnsStarAlgHom (star (sgen s₁ s₂ b))).comp Γ)) := by
  have hcauchy : ∀ ξ : ω.GNS, CauchySeq (fun M ↦ thetaGradePart s₁ s₂ ω M ξ) := fun ξ ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc := (thetaBessel_summable hK ξ).hasSum.tendsto_sum_nat.cauchySeq
    rcases Metric.cauchySeq_iff.mp hc (ε ^ 2) (by positivity) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩
    wlog hle : M₁ ≤ M₂ generalizing M₁ M₂
    · rw [dist_comm]; exact this M₂ hM₂ M₁ hM₁ (Nat.le_of_not_le hle)
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    have hsum_split : Finset.range (M₂ + 1) =
        Finset.range (M₁ + 1) ∪ Finset.Ico (M₁ + 1) (M₂ + 1) := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (M₁ + 1)) (Finset.Ico (M₁ + 1) (M₂ + 1)) := by
      rw [Finset.disjoint_left]; intro n h1' h2'
      simp only [Finset.mem_range, Finset.mem_Ico] at h1' h2'; omega
    have hdiff : thetaGradePart s₁ s₂ ω M₂ ξ - thetaGradePart s₁ s₂ ω M₁ ξ =
        ∑ n ∈ Finset.Ico (M₁ + 1) (M₂ + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k ξ := by
      dsimp only [thetaGradePart]; rw [hsum_split, Finset.sum_union hdisj, add_sub_cancel_left]
    have hsq : ‖thetaGradePart s₁ s₂ ω M₂ ξ - thetaGradePart s₁ s₂ ω M₁ ξ‖ ^ 2 =
        ∑ n ∈ Finset.Ico (M₁ + 1) (M₂ + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 := by
      rw [hdiff, thetaGradePart_sum_norm_sq hK]
    have hbd := hN₀ (M₂ + 1) (by omega) (M₁ + 1) (by omega)
    rw [Real.dist_eq, hsum_split, Finset.sum_union hdisj, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hbd
    have hsq_lt : ‖thetaGradePart s₁ s₂ ω M₂ ξ - thetaGradePart s₁ s₂ ω M₁ ξ‖ ^ 2 < ε ^ 2 := by
      linarith only [hsq, hbd]
    nlinarith only [hsq_lt, hε,
      norm_nonneg (thetaGradePart s₁ s₂ ω M₂ ξ - thetaGradePart s₁ s₂ ω M₁ ξ)]
  let ffun : ω.GNS → ω.GNS := fun ξ ↦
    Classical.choose (cauchySeq_tendsto_of_complete (hcauchy ξ))
  have hftend : ∀ ξ : ω.GNS,
      Filter.Tendsto (fun M ↦ thetaGradePart s₁ s₂ ω M ξ) Filter.atTop (𝓝 (ffun ξ)) :=
    fun ξ ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy ξ))
  have hadd : ∀ ξ η, ffun (ξ + η) = ffun ξ + ffun η := fun ξ η ↦ by
    have h1 := hftend (ξ + η)
    have h2 := (hftend ξ).add (hftend η)
    have hpt : ∀ M, thetaGradePart s₁ s₂ ω M (ξ + η) =
        thetaGradePart s₁ s₂ ω M ξ + thetaGradePart s₁ s₂ ω M η := fun M ↦ by
      dsimp only [thetaGradePart]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_add, smul_add]
    simp_rw [hpt] at h1; exact tendsto_nhds_unique h1 h2
  have hsmul : ∀ (c : ℂ) ξ, ffun (c • ξ) = c • ffun ξ := fun c ξ ↦ by
    have h1 := hftend (c • ξ)
    have h2 := (hftend ξ).const_smul c
    have hpt : ∀ M, thetaGradePart s₁ s₂ ω M (c • ξ) = c • thetaGradePart s₁ s₂ ω M ξ := fun M ↦ by
      dsimp only [thetaGradePart]; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_comm]
    simp_rw [hpt] at h1; exact tendsto_nhds_unique h1 h2
  have hbound : ∀ ξ, ‖ffun ξ‖ ≤ 1 * ‖ξ‖ := fun ξ ↦ by
    rw [one_mul]
    refine le_of_tendsto ((continuous_norm.tendsto _).comp (hftend ξ))
      (Filter.Eventually.of_forall fun M ↦ ?_)
    have hsq := thetaGradePart_sum_norm_sq hK (Finset.range (M + 1)) ξ
    have hb := thetaBessel hK M ξ
    have hsq_le : ‖thetaGradePart s₁ s₂ ω M ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      dsimp only [thetaGradePart]; linarith only [hsq, hb]
    dsimp only [Function.comp_apply]
    nlinarith only [hsq_le, norm_nonneg (thetaGradePart s₁ s₂ ω M ξ), norm_nonneg ξ]
  let Γ : ω.GNS →L[ℂ] ω.GNS :=
    LinearMap.mkContinuous { toFun := ffun, map_add' := hadd, map_smul' := hsmul } 1 hbound
  have hΓ_tend : ∀ ξ, Filter.Tendsto (fun M ↦ thetaGradePart s₁ s₂ ω M ξ) Filter.atTop (𝓝 (Γ ξ)) :=
    hftend
  have hΓ_Q : ∀ (n : ℕ) (k : ℤ), k.natAbs ≤ n →
      Γ.comp (thetaQ s₁ s₂ ω n k) = ((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
    intro n k hk
    ext ξ
    rw [ContinuousLinearMap.comp_apply, smul_apply]
    have h1 := hΓ_tend (thetaQ s₁ s₂ ω n k ξ)
    have hconst : ∀ M ≥ n, thetaGradePart s₁ s₂ ω M (thetaQ s₁ s₂ ω n k ξ) =
        ((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k ξ := fun M hM ↦ by
      dsimp only [thetaGradePart]
      rw [Finset.sum_eq_single n]
      · rw [Finset.sum_eq_single k]
        · have hi := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) (thetaQ_idem hK n k)
          rw [ContinuousLinearMap.comp_apply] at hi; rw [hi]
        · intro k' _ hne
          have ho := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ)
            (thetaQ_orth hK (n := n) (k := k') (n' := n) (k' := k) fun h ↦ hne (Prod.mk.inj h).2)
          rw [ContinuousLinearMap.comp_apply, zero_apply] at ho; rw [ho, smul_zero]
        · intro hmem; exact absurd (Finset.mem_Icc.mpr (by omega)) hmem
      · intro n' _ hne
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        have ho := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ)
          (thetaQ_orth hK (n := n') (k := k') (n' := n) (k' := k) fun h ↦ hne (Prod.mk.inj h).1)
        rw [ContinuousLinearMap.comp_apply, zero_apply] at ho; rw [ho, smul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have h2 : Filter.Tendsto (fun M ↦ thetaGradePart s₁ s₂ ω M (thetaQ s₁ s₂ ω n k ξ))
        Filter.atTop (𝓝 (((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k ξ)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨n, fun M hM ↦ (hconst M hM).symm⟩)
    exact tendsto_nhds_unique h1 h2
  have hΓ_sa : IsSelfAdjoint Γ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro ξ η
    have hL : Filter.Tendsto (fun M ↦ ⟪thetaGradePart s₁ s₂ ω M ξ, η⟫_ℂ)
        Filter.atTop (𝓝 ⟪Γ ξ, η⟫_ℂ) :=
      ((innerSL ℂ (E := ω.GNS)).flip η).continuous.tendsto _ |>.comp (hΓ_tend ξ)
    have hR : Filter.Tendsto (fun M ↦ ⟪ξ, thetaGradePart s₁ s₂ ω M η⟫_ℂ)
        Filter.atTop (𝓝 ⟪ξ, Γ η⟫_ℂ) :=
      (innerSL ℂ ξ).continuous.tendsto _ |>.comp (hΓ_tend η)
    have hpt : ∀ M, ⟪thetaGradePart s₁ s₂ ω M ξ, η⟫_ℂ = ⟪ξ, thetaGradePart s₁ s₂ ω M η⟫_ℂ := by
      intro M; dsimp only [thetaGradePart]; simp only [sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (thetaQ_sa s₁ s₂ ω n k).star_eq]
    simp_rw [hpt] at hL
    exact tendsto_nhds_unique hL hR
  have hQ_Γ : ∀ (n : ℕ) (k : ℤ), k.natAbs ≤ n →
      (thetaQ s₁ s₂ ω n k).comp Γ = ((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
    intro n k hk
    have h := congrArg star (hΓ_Q n k hk)
    change star (Γ * thetaQ s₁ s₂ ω n k) =
      star (((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) at h
    rwa [star_mul, star_smul, hΓ_sa.star_eq, (thetaQ_sa s₁ s₂ ω n k).star_eq,
      Complex.star_def, Complex.conj_ofReal] at h
  have hΓ_sq : Γ.comp Γ = 1 := by
    ext ξ
    refine sub_eq_zero.mp (thetaKer_zero hK hgen (Γ (Γ ξ) - ξ) fun n k ↦ ?_)
    by_cases hk : k.natAbs ≤ n
    · rw [map_sub]
      have h1 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (Γ ξ)) (hQ_Γ n k hk)
      have h2 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) (hQ_Γ n k hk)
      rw [ContinuousLinearMap.comp_apply, smul_apply] at h1 h2
      rw [h1, h2, smul_smul, ← Complex.ofReal_mul, thetaGradeSign_sq, Complex.ofReal_one, one_smul,
        sub_self]
    · rw [thetaQ_apply]
      have hlen0 : (thetaSliceBasis s₁ s₂ ω n k).length = 0 := by
        dsimp only [thetaSliceBasis]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      refine Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim
  have hΓ_RD : Γ.comp (thetaResolvent hK) = (thetaResolvent hK).comp Γ := by
    ext ξ
    refine sub_eq_zero.mp (thetaKer_zero hK hgen
      (Γ (thetaResolvent hK ξ) - thetaResolvent hK (Γ ξ)) fun n k ↦ ?_)
    by_cases hk : k.natAbs ≤ n
    · have hQ_RD : (thetaQ s₁ s₂ ω n k).comp (thetaResolvent hK) =
          ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
        have h := congrArg star (thetaResolvent_comp_Q hK hk)
        change star (thetaResolvent hK * thetaQ s₁ s₂ ω n k) =
          star (((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) at h
        rwa [star_mul, star_smul, (thetaResolvent_sa hK).star_eq, (thetaQ_sa s₁ s₂ ω n k).star_eq,
          Complex.star_def, Complex.conj_ofReal] at h
      rw [map_sub]
      have h1 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (thetaResolvent hK ξ)) (hQ_Γ n k hk)
      have h2 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) hQ_RD
      have h3 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (Γ ξ)) hQ_RD
      have h4 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) (hQ_Γ n k hk)
      simp only [ContinuousLinearMap.comp_apply, smul_apply] at h1 h2 h3 h4
      rw [h1, h2, h3, h4, smul_comm, sub_self]
    · rw [thetaQ_apply]
      have hlen0 : (thetaSliceBasis s₁ s₂ ω n k).length = 0 := by
        dsimp only [thetaSliceBasis]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      refine Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim
  have hΓ_Ω : Γ (cycVec ω) = cycVec ω := by
    have h0 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (cycVec ω)) (hΓ_Q 0 0 (by decide))
    rw [ContinuousLinearMap.comp_apply, smul_apply, thetaQ00_eq, cycVec_inner_self ω hK.2.2.2.1,
      one_smul] at h0
    have hs0 : thetaGradeSign 0 = 1 := by simp [thetaGradeSign]
    rw [hs0, Complex.ofReal_one, one_smul] at h0; exact h0
  have hΓ_sgen : ∀ b : Bool,
      Γ.comp (ω.gnsStarAlgHom (sgen s₁ s₂ b)) = -((ω.gnsStarAlgHom (sgen s₁ s₂ b)).comp Γ) := by
    intro b
    ext ξ
    refine ext_inner_left ℂ fun η ↦ ?_
    have hkey : ∀ (n' : ℕ) (k' : ℤ), k'.natAbs ≤ n' → ∀ (n : ℕ) (k : ℤ), k.natAbs ≤ n →
        (thetaQ s₁ s₂ ω n' k').comp
          ((Γ.comp (ω.gnsStarAlgHom (sgen s₁ s₂ b)) +
            (ω.gnsStarAlgHom (sgen s₁ s₂ b)).comp Γ).comp (thetaQ s₁ s₂ ω n k)) = 0 := by
      intro n' k' hk' n k hk
      change (thetaQ s₁ s₂ ω n' k') * (Γ * ω.gnsStarAlgHom (sgen s₁ s₂ b) +
        ω.gnsStarAlgHom (sgen s₁ s₂ b) * Γ) * thetaQ s₁ s₂ ω n k = 0
      have hQΓ' : thetaQ s₁ s₂ ω n' k' * Γ = ((thetaGradeSign k' : ℝ) : ℂ) • thetaQ s₁ s₂ ω n' k' :=
        hQ_Γ n' k' hk'
      have hΓQ' : Γ * thetaQ s₁ s₂ ω n k = ((thetaGradeSign k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k :=
        hΓ_Q n k hk
      rw [mul_add, add_mul, ← mul_assoc (thetaQ s₁ s₂ ω n' k') Γ, hQΓ',
        mul_assoc (thetaQ s₁ s₂ ω n' k'), mul_assoc _ Γ (thetaQ s₁ s₂ ω n k), hΓQ']
      simp only [smul_mul_assoc, mul_smul_comm]
      by_cases hcond : k' = k + 1 ∧ ((n' : ℤ) - (n : ℤ)).natAbs ≤ 1
      · rw [hcond.1, thetaGradeSign_add_one, Complex.ofReal_neg, neg_smul, mul_assoc,
          neg_add_cancel]
      · have hz := thetaSgen_band hK b n n' k k' hcond
        change thetaQ s₁ s₂ ω n' k' * (ω.gnsStarAlgHom (sgen s₁ s₂ b) * thetaQ s₁ s₂ ω n k) = 0
          at hz
        rw [mul_assoc (thetaQ s₁ s₂ ω n' k'), hz, smul_zero, smul_zero, add_zero]
    have hzero : (Γ.comp (ω.gnsStarAlgHom (sgen s₁ s₂ b)) +
        (ω.gnsStarAlgHom (sgen s₁ s₂ b)).comp Γ) ξ = 0 := by
      refine thetaKer_zero hK hgen _ fun n' k' ↦ ?_
      by_cases hk' : k'.natAbs ≤ n'
      · refine ext_inner_left ℂ fun ζ ↦ ?_
        rw [inner_zero_right]
        let T := (thetaQ s₁ s₂ ω n' k').comp
          (Γ.comp (ω.gnsStarAlgHom (sgen s₁ s₂ b)) + (ω.gnsStarAlgHom (sgen s₁ s₂ b)).comp Γ)
        change ⟪ζ, T ξ⟫_ℂ = 0
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        have hTstar : (star T) ζ = 0 := by
          refine thetaKer_zero hK hgen _ fun n k ↦ ?_
          by_cases hk : k.natAbs ≤ n
          · have hst := congrArg star (hkey n' k' hk' n k hk)
            rw [star_zero] at hst
            change star (T * thetaQ s₁ s₂ ω n k) = 0 at hst
            rw [star_mul, (thetaQ_sa s₁ s₂ ω n k).star_eq] at hst
            have := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ζ) hst
            simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              zero_apply] using this
          · rw [thetaQ_apply]
            have hlen0 : (thetaSliceBasis s₁ s₂ ω n k).length = 0 := by
              dsimp only [thetaSliceBasis]
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
            refine Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim
        rw [hTstar, inner_zero_left]
      · rw [thetaQ_apply]
        have hlen0 : (thetaSliceBasis s₁ s₂ ω n' k').length = 0 := by
          dsimp only [thetaSliceBasis]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        refine Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim
    rw [add_apply] at hzero
    have heq : Γ (ω.gnsStarAlgHom (sgen s₁ s₂ b) ξ) = -(ω.gnsStarAlgHom (sgen s₁ s₂ b) (Γ ξ)) :=
      eq_neg_of_add_eq_zero_left hzero
    simpa only [ContinuousLinearMap.comp_apply, neg_apply] using congrArg (fun v ↦ ⟪η, v⟫_ℂ) heq
  have hΓ_star_sgen : ∀ b : Bool,
      Γ.comp (ω.gnsStarAlgHom (star (sgen s₁ s₂ b))) =
        -((ω.gnsStarAlgHom (star (sgen s₁ s₂ b))).comp Γ) := fun b ↦ by
    have h := congrArg star (hΓ_sgen b)
    change star (Γ * ω.gnsStarAlgHom (sgen s₁ s₂ b)) =
      star (-(ω.gnsStarAlgHom (sgen s₁ s₂ b) * Γ)) at h
    rw [star_mul, star_neg, star_mul, hΓ_sa.star_eq, ← map_star] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  exact ⟨Γ, hΓ_sa, hΓ_sq, hΓ_RD, hΓ_Ω, hΓ_Q, hΓ_sgen, hΓ_star_sgen⟩

private theorem thetaGrading_rcomm {ω : A →ₚ[ℂ] ℂ} {a : A}
    {R_D C_a Γ : ω.GNS →L[ℂ] ω.GNS}
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hΓ_RD : Γ.comp R_D = R_D.comp Γ)
    (hCa : (R_D.comp C_a).comp R_D = -(R_D.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp R_D))
    {σ : ℂ} (hΓ_a : Γ.comp (ω.gnsStarAlgHom a) = σ • (ω.gnsStarAlgHom a).comp Γ) :
    Γ.comp C_a = σ • C_a.comp Γ := by
  refine clm_cancel_sandwich hRD_sa hRD_inj ?_
  have hL : (R_D.comp (Γ.comp C_a)).comp R_D = Γ.comp ((R_D.comp C_a).comp R_D) := by
    ext ξ; simp only [ContinuousLinearMap.comp_apply]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (C_a (R_D ξ))) hΓ_RD
    simp only [ContinuousLinearMap.comp_apply] at h; exact h.symm
  have hR : (R_D.comp (σ • C_a.comp Γ)).comp R_D = σ • ((R_D.comp C_a).comp R_D).comp Γ := by
    ext ξ; simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) hΓ_RD
    simp only [ContinuousLinearMap.comp_apply] at h; rw [h]
  rw [hL, hR, hCa]
  ext ξ; simp only [ContinuousLinearMap.comp_apply, neg_apply, sub_apply, smul_apply, map_neg,
    map_sub]
  have h1 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (ω.gnsStarAlgHom a ξ)) hΓ_RD
  have h2 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) hΓ_a
  have h3 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (R_D ξ)) hΓ_a
  have h4 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) hΓ_RD
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul, ← smul_sub, ← smul_neg]

private theorem thetaGrading_even_odd_props {ω : A →ₚ[ℂ] ℂ}
    {Γ R_D A' M : ω.GNS →L[ℂ] ω.GNS}
    (hΓ_sa : IsSelfAdjoint Γ) (hΓ_sq : Γ.comp Γ = 1)
    (hΓ_RD : Γ.comp R_D = R_D.comp Γ) (hΓ_A : Γ.comp A' = A'.comp Γ)
    (hM_L : M.comp (1 + A'.comp R_D) = 1) (hM_R : (1 + A'.comp R_D).comp M = 1)
    (hΓ_Ω : Γ (cycVec ω) = cycVec ω) :
    let R_A := R_D.comp (Ring.inverse (1 + A'.comp R_D))
    Γ.comp R_A = R_A.comp Γ ∧
    Γ (R_A (cycVec ω)) = R_A (cycVec ω) ∧
    (∀ Q : ω.GNS →L[ℂ] ω.GNS, IsSelfAdjoint Q → Γ.comp Q = -Q → Q (R_A (cycVec ω)) = 0) ∧
    (∀ a : A, Γ.comp (ω.gnsStarAlgHom a) = -(ω.gnsStarAlgHom a).comp Γ →
      ⟪R_A (cycVec ω), ω.gnsStarAlgHom a (R_A (cycVec ω))⟫_ℂ = 0) := by
  have hRA_eq : R_D.comp (Ring.inverse (1 + A'.comp R_D)) = R_D.comp M :=
    clm_fluct_eq_comp hM_L hM_R
  have hΓRD : Γ * R_D = R_D * Γ := hΓ_RD
  have hΓA : Γ * A' = A' * Γ := hΓ_A
  have hML : M * (1 + A' * R_D) = 1 := hM_L
  have hMR : (1 + A' * R_D) * M = 1 := hM_R
  have hΓ_AR : Γ * (1 + A' * R_D) = (1 + A' * R_D) * Γ := by
    rw [mul_add, add_mul, mul_one, one_mul, ← mul_assoc, hΓA, mul_assoc, hΓRD, ← mul_assoc]
  have hΓ_M : Γ * M = M * Γ := by
    calc Γ * M = (M * (1 + A' * R_D)) * (Γ * M) := by rw [hML, one_mul]
      _ = M * (((1 + A' * R_D) * Γ) * M) := by simp only [mul_assoc]
      _ = M * ((Γ * (1 + A' * R_D)) * M) := by rw [hΓ_AR]
      _ = M * (Γ * ((1 + A' * R_D) * M)) := by simp only [mul_assoc]
      _ = M * Γ := by rw [hMR, mul_one]
  have hΓ_RA : Γ.comp (R_D.comp (Ring.inverse (1 + A'.comp R_D))) =
      (R_D.comp (Ring.inverse (1 + A'.comp R_D))).comp Γ := by
    rw [hRA_eq]
    change Γ * (R_D * M) = (R_D * M) * Γ
    rw [← mul_assoc, hΓRD, mul_assoc, hΓ_M, ← mul_assoc]
  generalize R_D.comp (Ring.inverse (1 + A'.comp R_D)) = R_A at hΓ_RA ⊢
  have hΓ_RAΩ : Γ (R_A (cycVec ω)) = R_A (cycVec ω) := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (cycVec ω)) hΓ_RA
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h, hΓ_Ω]
  refine ⟨hΓ_RA, hΓ_RAΩ, ?_, ?_⟩
  · intro Q hQ_sa hQ
    have hQ' : Q.comp Γ = -Q := by
      have h := congrArg star hQ
      change star (Γ * Q) = star (-Q) at h
      rwa [star_mul, star_neg, hΓ_sa.star_eq, hQ_sa.star_eq] at h
    have h1 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (R_A (cycVec ω))) hQ'
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at h1
    rw [hΓ_RAΩ] at h1
    have h2 : Q (R_A (cycVec ω)) + Q (R_A (cycVec ω)) = 0 :=
      add_eq_zero_iff_eq_neg.mpr h1
    have h3 : (2 : ℂ) • Q (R_A (cycVec ω)) = 0 := by rw [two_smul]; exact h2
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  · intro a ha
    let v := R_A (cycVec ω)
    have hneg : ⟪v, ω.gnsStarAlgHom a v⟫_ℂ = -⟪v, ω.gnsStarAlgHom a v⟫_ℂ := by
      calc ⟪v, ω.gnsStarAlgHom a v⟫_ℂ = ⟪Γ v, ω.gnsStarAlgHom a (Γ v)⟫_ℂ := by rw [hΓ_RAΩ]
        _ = ⟪v, Γ (ω.gnsStarAlgHom a (Γ v))⟫_ℂ := (sa_inner_right hΓ_sa v _).symm
        _ = ⟪v, -(ω.gnsStarAlgHom a (Γ (Γ v)))⟫_ℂ := by
              have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (Γ v)) ha
              simp only [ContinuousLinearMap.comp_apply, neg_apply] at h; rw [h]
        _ = -⟪v, ω.gnsStarAlgHom a v⟫_ℂ := by
              have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v) hΓ_sq
              simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
              rw [h, inner_neg_right]
    have h2 : (2 : ℂ) * ⟪v, ω.gnsStarAlgHom a v⟫_ℂ = 0 := by
      rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem gns_inner_expect (ω : A →ₚ[ℂ] ℂ) (a b : A) :
    ⟪ω.gnsStarAlgHom a (cycVec ω), ω.gnsStarAlgHom b (cycVec ω)⟫_ℂ = ω (star a * b) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, gns_mul_apply, cycVec_expect]

private theorem thetaQ11_sgen {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (b : Bool) :
    thetaQ s₁ s₂ ω 1 1 (ω.gnsStarAlgHom (sgen s₁ s₂ b) (cycVec ω)) =
      ω.gnsStarAlgHom (sgen s₁ s₂ b) (cycVec ω) := by
  have hmem : thetaEHat s₁ s₂ ω [b] [] ∈ thetaSliceBasis s₁ s₂ ω 1 1 := by
    dsimp only [thetaSliceBasis]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine List.mem_map.mpr ⟨([b], []), ?_, rfl⟩
    rw [pairList_mem]
    refine ⟨?_, ?_⟩
    · dsimp only [pLen]; rw [ite_eq_left (by decide)]; rfl
    · dsimp only [qLen]; rw [ite_eq_left (by decide)]; rfl
  rcases List.getElem_of_mem hmem with ⟨idx, hidx, heq⟩
  have hfix := thetaQ_fixes_basis hK 1 1 ⟨idx, hidx⟩
  rw [heq] at hfix
  have h1' : thetaEHat s₁ s₂ ω [b] [] = ω.gnsStarAlgHom (sgen s₁ s₂ b) (cycVec ω) := by
    dsimp only [thetaEHat, mUnit, sWord, wordWt]
    simp only [List.foldr_cons, List.foldr_nil, mul_one, star_one, Real.sqrt_one, inv_one,
      Complex.ofReal_one, one_smul]
  rwa [h1'] at hfix

private theorem thetaQ1m1_star_sgen {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (b : Bool) :
    thetaQ s₁ s₂ ω 1 (-1) (ω.gnsStarAlgHom (star (sgen s₁ s₂ b)) (cycVec ω)) =
      ω.gnsStarAlgHom (star (sgen s₁ s₂ b)) (cycVec ω) := by
  have hmem : thetaEHat s₁ s₂ ω [] [b] ∈ thetaSliceBasis s₁ s₂ ω 1 (-1) := by
    dsimp only [thetaSliceBasis]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine List.mem_map.mpr ⟨([], [b]), ?_, rfl⟩
    rw [pairList_mem]
    refine ⟨?_, ?_⟩
    · dsimp only [pLen]; rw [ite_eq_right (by decide)]; rfl
    · dsimp only [qLen]; rw [ite_eq_right (by decide)]; rfl
  rcases List.getElem_of_mem hmem with ⟨idx, hidx, heq⟩
  have hfix := thetaQ_fixes_basis hK 1 (-1) ⟨idx, hidx⟩
  rw [heq] at hfix
  have hw_pos : 0 < wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [b] :=
    wordWt_pos hK.2.2.2.2.1 (lt_trans hK.2.2.2.2.1 hK.2.2.2.2.2.1) [b]
  have h1' : ((Real.sqrt (wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [b]) : ℝ) : ℂ) •
      thetaEHat s₁ s₂ ω [] [b] = ω.gnsStarAlgHom (star (sgen s₁ s₂ b)) (cycVec ω) := by
    dsimp only [thetaEHat, mUnit, sWord]
    simp only [List.foldr_cons, List.foldr_nil, one_mul, mul_one]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hw_pos).ne',
      Complex.ofReal_one, one_smul]
  rw [← h1', map_smul, hfix]

private theorem thetaHiggsForm_vev {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) :
    let Ω := cycVec ω
    let v_p := (-(((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ)) •
      (ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom s₂ Ω)
    let v_m := (((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ) •
      (ω.gnsStarAlgHom (star s₁) Ω + ω.gnsStarAlgHom (star s₂) Ω)
    (⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, -(((thetaMu 1 1 : ℝ) : ℂ) • (v_p + v_m))⟫_ℂ).re =
      (1 - thetaMu 1 1) * (ω (s₂ * star s₂)).re := by
  have h1 := hK.1
  have h2 := hK.2.1
  have hsum := hK.2.2.1
  have hω1 := hK.2.2.2.1
  have h12 : star s₁ * s₂ = 0 := cuntz_orth_12 h1 h2 hsum
  have hmu11_pos : 0 < thetaMu 1 1 := thetaMu_pos 1 1
  let Ω := cycVec ω
  have hQ11_1 : thetaQ s₁ s₂ ω 1 1 (ω.gnsStarAlgHom s₁ Ω) = ω.gnsStarAlgHom s₁ Ω :=
    thetaQ11_sgen hK false
  have hQ11_2 : thetaQ s₁ s₂ ω 1 1 (ω.gnsStarAlgHom s₂ Ω) = ω.gnsStarAlgHom s₂ Ω :=
    thetaQ11_sgen hK true
  have hQ1m1_1 : thetaQ s₁ s₂ ω 1 (-1) (ω.gnsStarAlgHom (star s₁) Ω) =
      ω.gnsStarAlgHom (star s₁) Ω :=
    thetaQ1m1_star_sgen hK false
  have hQ1m1_2 : thetaQ s₁ s₂ ω 1 (-1) (ω.gnsStarAlgHom (star s₂) Ω) =
      ω.gnsStarAlgHom (star s₂) Ω :=
    thetaQ1m1_star_sgen hK true
  have hcoef_prod : thetaMu 1 1 * ((thetaMu 1 1)⁻¹ - 1) = 1 - thetaMu 1 1 := by
    rw [mul_sub, mul_inv_cancel₀ hmu11_pos.ne', mul_one]
  have h_op : -(((thetaMu 1 1 : ℝ) : ℂ) •
      ((-(((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ)) • (ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom s₂ Ω) +
        (((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ) •
          (ω.gnsStarAlgHom (star s₁) Ω + ω.gnsStarAlgHom (star s₂) Ω))) =
      ((1 - thetaMu 1 1 : ℝ) : ℂ) • (ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom s₂ Ω) +
      (-((1 - thetaMu 1 1 : ℝ) : ℂ)) •
        (ω.gnsStarAlgHom (star s₁) Ω + ω.gnsStarAlgHom (star s₂) Ω) := by
    rw [smul_add, neg_add, smul_smul, smul_smul, mul_neg, neg_smul, neg_neg, ← neg_smul,
      ← Complex.ofReal_mul, hcoef_prod]
  have horth_pm : ∀ (x y : ω.GNS), thetaQ s₁ s₂ ω 1 1 x = x →
      thetaQ s₁ s₂ ω 1 (-1) y = y → ⟪x, y⟫_ℂ = 0 := fun x y hx hy ↦ by
    rw [← hx, ← hy, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, (thetaQ_sa s₁ s₂ ω 1 1).star_eq]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ ⟪x, S y⟫_ℂ)
      (thetaQ_orth hK (n := 1) (k := 1) (n' := 1) (k' := -1) (by decide))
    simpa only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right] using h
  have horth_mp : ∀ (x y : ω.GNS), thetaQ s₁ s₂ ω 1 (-1) x = x →
      thetaQ s₁ s₂ ω 1 1 y = y → ⟪x, y⟫_ℂ = 0 := fun x y hx hy ↦ by
    rw [← inner_conj_symm, horth_pm y x hy hx, map_zero]
  have h11 : ⟪ω.gnsStarAlgHom s₁ Ω, ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom s₂ Ω⟫_ℂ = 1 := by
    rw [inner_add_right, gns_inner_expect, gns_inner_expect, h1, hω1, h12, map_zero, add_zero]
  have h22 : ⟪ω.gnsStarAlgHom (star s₁) Ω,
      ω.gnsStarAlgHom (star s₁) Ω + ω.gnsStarAlgHom (star s₂) Ω⟫_ℂ = ω (s₁ * star s₁) := by
    rw [inner_add_right, gns_inner_expect, gns_inner_expect, star_star,
      show s₁ * star s₂ = s₁ * 1 * star s₂ by rw [mul_one], hK.2.2.2.2.2.2.2.2.2.1 1, add_zero]
  have h12' : ⟪ω.gnsStarAlgHom s₁ Ω,
      ω.gnsStarAlgHom (star s₁) Ω + ω.gnsStarAlgHom (star s₂) Ω⟫_ℂ = 0 :=
    horth_pm _ _ hQ11_1 (by rw [map_add, hQ1m1_1, hQ1m1_2])
  have h21' : ⟪ω.gnsStarAlgHom (star s₁) Ω,
      ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom s₂ Ω⟫_ℂ = 0 :=
    horth_mp _ _ hQ1m1_1 (by rw [map_add, hQ11_1, hQ11_2])
  have hlhs : ω.gnsStarAlgHom (s₁ + star s₁) Ω =
      ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom (star s₁) Ω := by
    rw [map_add, add_apply]
  have hsub1 : (1 : ℂ) - ω (s₁ * star s₁) = ω (s₂ * star s₂) := by
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    exact (eq_sub_of_add_eq' hs).symm
  have heval : ⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω,
      -(((thetaMu 1 1 : ℝ) : ℂ) •
        ((-(((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ)) • (ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom s₂ Ω) +
          (((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ) •
            (ω.gnsStarAlgHom (star s₁) Ω + ω.gnsStarAlgHom (star s₂) Ω)))⟫_ℂ =
      ((1 - thetaMu 1 1 : ℝ) : ℂ) * ω (s₂ * star s₂) := by
    rw [hlhs, h_op, inner_add_right, inner_smul_right, inner_smul_right, inner_add_left,
      inner_add_left, h11, h21', h12', h22, add_zero, zero_add, ← hsub1]
    ring
  have hw2_eq := posMap_mul_star_self_real ω s₂
  dsimp only
  rw [heval]
  conv_lhs => rw [hw2_eq]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

private theorem thetaHiggsForm_props {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    {C_s₁ C_s₂ Γ : ω.GNS →L[ℂ] ω.GNS}
    (hRD_inj : Function.Injective (thetaResolvent hK))
    (hΓ_RD : Γ.comp (thetaResolvent hK) = (thetaResolvent hK).comp Γ)
    (hΓ_sgen : ∀ b : Bool, Γ.comp (ω.gnsStarAlgHom (sgen s₁ s₂ b)) =
      -((ω.gnsStarAlgHom (sgen s₁ s₂ b)).comp Γ))
    (hΓ_star_sgen : ∀ b : Bool, Γ.comp (ω.gnsStarAlgHom (star (sgen s₁ s₂ b))) =
      -((ω.gnsStarAlgHom (star (sgen s₁ s₂ b))).comp Γ))
    (hCs₁_id : ((thetaResolvent hK).comp C_s₁).comp (thetaResolvent hK) =
      -((thetaResolvent hK).comp (ω.gnsStarAlgHom s₁) -
        (ω.gnsStarAlgHom s₁).comp (thetaResolvent hK)))
    (hCs₂_id : ((thetaResolvent hK).comp C_s₂).comp (thetaResolvent hK) =
      -((thetaResolvent hK).comp (ω.gnsStarAlgHom s₂) -
        (ω.gnsStarAlgHom s₂).comp (thetaResolvent hK))) :
    let R_D := thetaResolvent hK
    let C_s₁Star := -star C_s₁
    let C_s₂Star := -star C_s₂
    let Φ₀ : ω.GNS →L[ℂ] ω.GNS := (C_s₁Star - C_s₁) + (C_s₂Star - C_s₂)
    let Ω := cycVec ω
    IsSelfAdjoint Φ₀ ∧
    Γ.comp Φ₀ = -(Φ₀.comp Γ) ∧
    thetaQ s₁ s₂ ω 0 0 (Φ₀ Ω) = 0 ∧
    thetaQ s₁ s₂ ω 1 1 (Φ₀ Ω) =
      (-(((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ)) •
        (ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom s₂ Ω) ∧
    thetaQ s₁ s₂ ω 1 (-1) (Φ₀ Ω) =
      (((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ) •
        (ω.gnsStarAlgHom (star s₁) Ω + ω.gnsStarAlgHom (star s₂) Ω) ∧
    Φ₀ Ω = thetaQ s₁ s₂ ω 1 1 (Φ₀ Ω) + thetaQ s₁ s₂ ω 1 (-1) (Φ₀ Ω) ∧
    R_D (Φ₀ Ω) = ((thetaMu 1 1 : ℝ) : ℂ) • Φ₀ Ω ∧
    thetaQ s₁ s₂ ω 1 1 (Φ₀ Ω) ≠ 0 ∧
    thetaQ s₁ s₂ ω 1 (-1) (Φ₀ Ω) ≠ 0 ∧
    (⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, -(R_D (Φ₀ Ω))⟫_ℂ).re =
      (1 - thetaMu 1 1) * (ω (s₂ * star s₂)).re := by
  intro R_D C_s₁Star C_s₂Star Φ₀ Ω
  have h1 := hK.1
  have h2 := hK.2.1
  have hsum := hK.2.2.1
  have hω1 := hK.2.2.2.1
  have hw1_pos := hK.2.2.2.2.1
  have h12 : star s₁ * s₂ = 0 := cuntz_orth_12 h1 h2 hsum
  have hRD_sa := thetaResolvent_sa hK
  have hRD_Ω := thetaResolvent_cycVec hK
  have hCs₁Star_id := gns_rcomm_star ω hRD_sa hCs₁_id
  have hCs₂Star_id := gns_rcomm_star ω hRD_sa hCs₂_id
  have hΦ₀_sa : IsSelfAdjoint Φ₀ := by
    change star ((-star C_s₁ - C_s₁) + (-star C_s₂ - C_s₂)) =
      (-star C_s₁ - C_s₁) + (-star C_s₂ - C_s₂)
    rw [star_add, star_sub, star_sub, star_neg, star_neg, star_star, star_star]
    abel
  have hΓ_C1 : Γ.comp C_s₁ = -(C_s₁.comp Γ) := by
    have h := thetaGrading_rcomm hRD_sa hRD_inj hΓ_RD hCs₁_id (σ := -1)
      (by rw [neg_one_smul]; exact hΓ_sgen false)
    rwa [neg_one_smul] at h
  have hΓ_C2 : Γ.comp C_s₂ = -(C_s₂.comp Γ) := by
    have h := thetaGrading_rcomm hRD_sa hRD_inj hΓ_RD hCs₂_id (σ := -1)
      (by rw [neg_one_smul]; exact hΓ_sgen true)
    rwa [neg_one_smul] at h
  have hΓ_C1s : Γ.comp C_s₁Star = -(C_s₁Star.comp Γ) := by
    have h := thetaGrading_rcomm hRD_sa hRD_inj hΓ_RD hCs₁Star_id (σ := -1)
      (by rw [neg_one_smul]; exact hΓ_star_sgen false)
    rwa [neg_one_smul] at h
  have hΓ_C2s : Γ.comp C_s₂Star = -(C_s₂Star.comp Γ) := by
    have h := thetaGrading_rcomm hRD_sa hRD_inj hΓ_RD hCs₂Star_id (σ := -1)
      (by rw [neg_one_smul]; exact hΓ_star_sgen true)
    rwa [neg_one_smul] at h
  have hΓ_Φ₀ : Γ.comp Φ₀ = -(Φ₀.comp Γ) := by
    dsimp only [Φ₀]
    change Γ * ((C_s₁Star - C_s₁) + (C_s₂Star - C_s₂)) =
      -(((C_s₁Star - C_s₁) + (C_s₂Star - C_s₂)) * Γ)
    rw [mul_add, mul_sub, mul_sub, add_mul, sub_mul, sub_mul]
    have h1' : Γ * C_s₁ = -(C_s₁ * Γ) := hΓ_C1
    have h2' : Γ * C_s₂ = -(C_s₂ * Γ) := hΓ_C2
    have h1s' : Γ * C_s₁Star = -(C_s₁Star * Γ) := hΓ_C1s
    have h2s' : Γ * C_s₂Star = -(C_s₂Star * Γ) := hΓ_C2s
    rw [h1', h2', h1s', h2s']; abel
  have hmu11_eq : thetaMu 1 (-1) = thetaMu 1 1 := by dsimp only [thetaMu, thetaLam]; norm_num
  have hmu11_pos : 0 < thetaMu 1 1 := thetaMu_pos 1 1
  have hmu11_lt1 : thetaMu 1 1 < 1 := by
    have hsq : thetaMu 1 1 * thetaMu 1 1 = (3 : ℝ)⁻¹ := by
      dsimp only [thetaMu, thetaLam]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, hmu11_pos]
  have hRD_Q11 : ∀ v, thetaQ s₁ s₂ ω 1 1 v = v → R_D v = ((thetaMu 1 1 : ℝ) : ℂ) • v := by
    intro v hv
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v)
      (thetaResolvent_comp_Q hK (n := 1) (k := 1) (by decide))
    rw [ContinuousLinearMap.comp_apply, smul_apply, hv] at h; exact h
  have hRD_Q1m1 : ∀ v, thetaQ s₁ s₂ ω 1 (-1) v = v → R_D v = ((thetaMu 1 1 : ℝ) : ℂ) • v := by
    intro v hv
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v)
      (thetaResolvent_comp_Q hK (n := 1) (k := -1) (by decide))
    rw [ContinuousLinearMap.comp_apply, smul_apply, hv, hmu11_eq] at h; exact h
  have hCa_Ω : ∀ {a : A} {C_a : ω.GNS →L[ℂ] ω.GNS},
      (R_D.comp C_a).comp R_D = -(R_D.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp R_D) →
      R_D (ω.gnsStarAlgHom a Ω) = ((thetaMu 1 1 : ℝ) : ℂ) • ω.gnsStarAlgHom a Ω →
      C_a Ω = (((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ) • ω.gnsStarAlgHom a Ω := by
    intro a C_a hCid hRa
    refine hRD_inj ?_
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S Ω) hCid
    simp only [ContinuousLinearMap.comp_apply, neg_apply, sub_apply] at h
    rw [hRD_Ω, hRa] at h
    rw [h, map_smul, hRa, smul_smul, ← Complex.ofReal_mul]
    have hcoef : ((thetaMu 1 1)⁻¹ - 1) * thetaMu 1 1 = 1 - thetaMu 1 1 := by
      rw [sub_mul, inv_mul_cancel₀ hmu11_pos.ne', one_mul]
    rw [hcoef, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
  have hQ11_1 : thetaQ s₁ s₂ ω 1 1 (ω.gnsStarAlgHom s₁ Ω) = ω.gnsStarAlgHom s₁ Ω :=
    thetaQ11_sgen hK false
  have hQ11_2 : thetaQ s₁ s₂ ω 1 1 (ω.gnsStarAlgHom s₂ Ω) = ω.gnsStarAlgHom s₂ Ω :=
    thetaQ11_sgen hK true
  have hQ1m1_1 : thetaQ s₁ s₂ ω 1 (-1) (ω.gnsStarAlgHom (star s₁) Ω) =
      ω.gnsStarAlgHom (star s₁) Ω :=
    thetaQ1m1_star_sgen hK false
  have hQ1m1_2 : thetaQ s₁ s₂ ω 1 (-1) (ω.gnsStarAlgHom (star s₂) Ω) =
      ω.gnsStarAlgHom (star s₂) Ω :=
    thetaQ1m1_star_sgen hK true
  have hC1_Ω : C_s₁ Ω = (((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ) • ω.gnsStarAlgHom s₁ Ω :=
    hCa_Ω hCs₁_id (hRD_Q11 _ hQ11_1)
  have hC2_Ω : C_s₂ Ω = (((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ) • ω.gnsStarAlgHom s₂ Ω :=
    hCa_Ω hCs₂_id (hRD_Q11 _ hQ11_2)
  have hC1s_Ω : C_s₁Star Ω = (((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ) • ω.gnsStarAlgHom (star s₁) Ω :=
    hCa_Ω hCs₁Star_id (hRD_Q1m1 _ hQ1m1_1)
  have hC2s_Ω : C_s₂Star Ω = (((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ) • ω.gnsStarAlgHom (star s₂) Ω :=
    hCa_Ω hCs₂Star_id (hRD_Q1m1 _ hQ1m1_2)
  let c : ℂ := (((thetaMu 1 1)⁻¹ - 1 : ℝ) : ℂ)
  let v_p : ω.GNS := (-c) • (ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom s₂ Ω)
  let v_m : ω.GNS := c • (ω.gnsStarAlgHom (star s₁) Ω + ω.gnsStarAlgHom (star s₂) Ω)
  have hQ11_vp : thetaQ s₁ s₂ ω 1 1 v_p = v_p := by
    dsimp only [v_p]; rw [map_smul, map_add, hQ11_1, hQ11_2]
  have hQ1m1_vm : thetaQ s₁ s₂ ω 1 (-1) v_m = v_m := by
    dsimp only [v_m]; rw [map_smul, map_add, hQ1m1_1, hQ1m1_2]
  have hΦ₀_Ω : Φ₀ Ω = v_p + v_m := by
    change (C_s₁Star Ω - C_s₁ Ω) + (C_s₂Star Ω - C_s₂ Ω) = v_p + v_m
    rw [hC1_Ω, hC2_Ω, hC1s_Ω, hC2s_Ω]
    dsimp only [v_p, v_m, c]
    rw [neg_smul, smul_add, smul_add, neg_add]; abel
  have hQ00_vp : thetaQ s₁ s₂ ω 0 0 v_p = 0 := by
    rw [← hQ11_vp]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v_p)
      (thetaQ_orth hK (n := 0) (k := 0) (n' := 1) (k' := 1) (by decide))
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using h
  have hQ00_vm : thetaQ s₁ s₂ ω 0 0 v_m = 0 := by
    rw [← hQ1m1_vm]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v_m)
      (thetaQ_orth hK (n := 0) (k := 0) (n' := 1) (k' := -1) (by decide))
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using h
  have hQ11_vm : thetaQ s₁ s₂ ω 1 1 v_m = 0 := by
    rw [← hQ1m1_vm]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v_m)
      (thetaQ_orth hK (n := 1) (k := 1) (n' := 1) (k' := -1) (by decide))
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using h
  have hQ1m1_vp : thetaQ s₁ s₂ ω 1 (-1) v_p = 0 := by
    rw [← hQ11_vp]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v_p)
      (thetaQ_orth hK (n := 1) (k := -1) (n' := 1) (k' := 1) (by decide))
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using h
  have hQ00_Φ : thetaQ s₁ s₂ ω 0 0 (Φ₀ Ω) = 0 := by
    rw [hΦ₀_Ω, map_add, hQ00_vp, hQ00_vm, add_zero]
  have hQ11_Φ : thetaQ s₁ s₂ ω 1 1 (Φ₀ Ω) = v_p := by
    rw [hΦ₀_Ω, map_add, hQ11_vp, hQ11_vm, add_zero]
  have hQ1m1_Φ : thetaQ s₁ s₂ ω 1 (-1) (Φ₀ Ω) = v_m := by
    rw [hΦ₀_Ω, map_add, hQ1m1_vp, hQ1m1_vm, zero_add]
  have hRD_Φ : R_D (Φ₀ Ω) = ((thetaMu 1 1 : ℝ) : ℂ) • Φ₀ Ω := by
    rw [hΦ₀_Ω, map_add, hRD_Q11 v_p hQ11_vp, hRD_Q1m1 v_m hQ1m1_vm, ← smul_add]
  have hcoef_ne : c ≠ 0 := by
    dsimp only [c]
    refine Complex.ofReal_ne_zero.mpr ?_
    have hgt : 1 < (thetaMu 1 1)⁻¹ := (one_lt_inv₀ hmu11_pos).mpr hmu11_lt1
    linarith only [hgt]
  have hvp_ne : v_p ≠ 0 := fun h0 ↦ by
    have hsum0 : ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom s₂ Ω = 0 :=
      (smul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hcoef_ne)
    have hin : ⟪ω.gnsStarAlgHom s₁ Ω, ω.gnsStarAlgHom s₁ Ω + ω.gnsStarAlgHom s₂ Ω⟫_ℂ = 0 := by
      rw [hsum0, inner_zero_right]
    rw [inner_add_right, gns_inner_expect, gns_inner_expect, h1, hω1, h12, map_zero, add_zero]
      at hin
    exact one_ne_zero hin
  have hvm_ne : v_m ≠ 0 := fun h0 ↦ by
    have hsum0 : ω.gnsStarAlgHom (star s₁) Ω + ω.gnsStarAlgHom (star s₂) Ω = 0 :=
      (smul_eq_zero.mp h0).resolve_left hcoef_ne
    have hin : ⟪ω.gnsStarAlgHom (star s₁) Ω,
        ω.gnsStarAlgHom (star s₁) Ω + ω.gnsStarAlgHom (star s₂) Ω⟫_ℂ = 0 := by
      rw [hsum0, inner_zero_right]
    rw [inner_add_right, gns_inner_expect, gns_inner_expect, star_star,
      show s₁ * star s₂ = s₁ * 1 * star s₂ by rw [mul_one], hK.2.2.2.2.2.2.2.2.2.1 1, add_zero]
      at hin
    have hre := congrArg Complex.re hin
    rw [Complex.zero_re] at hre; linarith only [hre, hw1_pos]
  have hvev_inner : (⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, -(R_D (Φ₀ Ω))⟫_ℂ).re =
      (1 - thetaMu 1 1) * (ω (s₂ * star s₂)).re := by
    rw [hRD_Φ, hΦ₀_Ω]; exact thetaHiggsForm_vev hK
  exact ⟨hΦ₀_sa, hΓ_Φ₀, hQ00_Φ, hQ11_Φ, hQ1m1_Φ, by rw [hQ11_Φ, hQ1m1_Φ]; exact hΦ₀_Ω,
    hRD_Φ, by rw [hQ11_Φ]; exact hvp_ne, by rw [hQ1m1_Φ]; exact hvm_ne, hvev_inner⟩

private theorem thetaQ20_D2 {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) :
    let P₁ := s₁ * star s₁
    let D₂ := s₁ * P₁ * star s₁ - ω P₁ • P₁
    thetaQ s₁ s₂ ω 2 0 (ω.gnsStarAlgHom D₂ (cycVec ω)) = ω.gnsStarAlgHom D₂ (cycVec ω) ∧
    ‖ω.gnsStarAlgHom D₂ (cycVec ω)‖ ≤ 1 := by
  have hsum := hK.2.2.1
  have hω1 := hK.2.2.2.1
  have hw1_pos := hK.2.2.2.2.1
  have hw2_pos : 0 < (ω (s₂ * star s₂)).re := lt_trans hw1_pos hK.2.2.2.2.2.1
  have hw2_lt1 := hK.2.2.2.2.2.2.1
  have hw1_lt1 : (ω (s₁ * star s₁)).re < 1 := lt_trans hK.2.2.2.2.2.1 hw2_lt1
  have hw1_eq := posMap_mul_star_self_real ω s₁
  have hw2_eq := posMap_mul_star_self_real ω s₂
  have hw_sum : (ω (s₁ * star s₁)).re + (ω (s₂ * star s₂)).re = 1 := by
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  let P₁ := s₁ * star s₁
  let P₂ := s₂ * star s₂
  let D₂ := s₁ * P₁ * star s₁ - ω P₁ • P₁
  have hmem : thetaPsiDiag s₁ s₂ ω [false] [false] ∈ thetaSliceBasis s₁ s₂ ω 2 0 := by
    dsimp only [thetaSliceBasis]
    rw [ite_eq_left (by decide)]
    refine List.mem_flatMap.mpr ⟨([false], [false]), ?_, by simp [thetaBlock]⟩
    rw [pairList_mem]
    refine ⟨?_, ?_⟩
    · dsimp only [pLen]; rw [ite_eq_left (by decide)]; rfl
    · dsimp only [qLen]; rw [ite_eq_left (by decide)]; rfl
  rcases List.getElem_of_mem hmem with ⟨idx, hidx, heq⟩
  have hfix := thetaQ_fixes_basis hK 2 0 ⟨idx, hidx⟩
  rw [heq] at hfix
  have hwt1 : wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [false, false] =
      (ω P₁).re * (ω P₁).re := by
    simp [wordWt, P₁]
  have hwt2 : wordWt (ω (s₁ * star s₁)).re (ω (s₂ * star s₂)).re [false, true] =
      (ω P₁).re * (ω P₂).re := by
    simp [wordWt, P₁, P₂]
  have hm1 : mUnit s₁ s₂ [false, false] [false, false] = s₁ * P₁ * star s₁ := by
    simp [mUnit, sWord, sgen, P₁, star_mul, mul_assoc]
  have hm2 : mUnit s₁ s₂ [false, true] [false, true] = s₁ * P₂ * star s₁ := by
    simp [mUnit, sWord, sgen, P₂, star_mul, mul_assoc]
  have hD2_eq : D₂ = ω P₂ • (s₁ * P₁ * star s₁) - ω P₁ • (s₁ * P₂ * star s₁) := by
    have hP1_split : P₁ = s₁ * P₁ * star s₁ + s₁ * P₂ * star s₁ := by
      dsimp only [P₁, P₂]; rw [← add_mul, ← mul_add, hsum, mul_one]
    have h1w : (1 : ℂ) - ω P₁ = ω P₂ := by
      have hs : ω P₁ + ω P₂ = 1 := by rw [← map_add, hsum, hω1]
      exact (eq_sub_of_add_eq' hs).symm
    calc D₂ = s₁ * P₁ * star s₁ - ω P₁ • (s₁ * P₁ * star s₁ + s₁ * P₂ * star s₁) := by
          dsimp only [D₂]; rw [← hP1_split]
      _ = ((1 : ℂ) - ω P₁) • (s₁ * P₁ * star s₁) - ω P₁ • (s₁ * P₂ * star s₁) := by
          rw [smul_add, sub_add_eq_sub_sub, sub_smul, one_smul]
      _ = ω P₂ • (s₁ * P₁ * star s₁) - ω P₁ • (s₁ * P₂ * star s₁) := by rw [h1w]
  have hscale : (((ω P₁).re * Real.sqrt (ω P₂).re : ℝ) : ℂ) •
      thetaPsiDiag s₁ s₂ ω [false] [false] = ω.gnsStarAlgHom D₂ (cycVec ω) := by
    dsimp only [thetaPsiDiag, thetaEHat]
    simp only [List.cons_append, List.nil_append, hwt1, hwt2, hm1, hm2]
    rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.sqrt_mul_self hw1_pos.le, Real.sqrt_mul hw1_pos.le]
    have hc1 : (ω P₁).re * Real.sqrt (ω P₂).re * Real.sqrt (ω (s₂ * star s₂)).re *
        ((ω (s₁ * star s₁)).re)⁻¹ = (ω P₂).re := by
      dsimp only [P₁, P₂]
      calc (ω (s₁ * star s₁)).re * Real.sqrt (ω (s₂ * star s₂)).re *
            Real.sqrt (ω (s₂ * star s₂)).re * ((ω (s₁ * star s₁)).re)⁻¹
          = ((ω (s₁ * star s₁)).re * ((ω (s₁ * star s₁)).re)⁻¹) *
              (Real.sqrt (ω (s₂ * star s₂)).re * Real.sqrt (ω (s₂ * star s₂)).re) := by ring
        _ = (ω (s₂ * star s₂)).re := by
            rw [mul_inv_cancel₀ hw1_pos.ne', Real.mul_self_sqrt hw2_pos.le, one_mul]
    have hc2 : (ω P₁).re * Real.sqrt (ω P₂).re * Real.sqrt (ω (s₁ * star s₁)).re *
        (Real.sqrt (ω (s₁ * star s₁)).re * Real.sqrt (ω P₂).re)⁻¹ = (ω P₁).re := by
      dsimp only [P₁, P₂]; rw [mul_inv]
      calc (ω (s₁ * star s₁)).re * Real.sqrt (ω (s₂ * star s₂)).re *
            Real.sqrt (ω (s₁ * star s₁)).re *
            ((Real.sqrt (ω (s₁ * star s₁)).re)⁻¹ * (Real.sqrt (ω (s₂ * star s₂)).re)⁻¹)
          = (ω (s₁ * star s₁)).re *
              (Real.sqrt (ω (s₁ * star s₁)).re * (Real.sqrt (ω (s₁ * star s₁)).re)⁻¹) *
              (Real.sqrt (ω (s₂ * star s₂)).re * (Real.sqrt (ω (s₂ * star s₂)).re)⁻¹) := by ring
        _ = (ω (s₁ * star s₁)).re := by
            rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hw1_pos).ne',
              mul_inv_cancel₀ (Real.sqrt_pos.mpr hw2_pos).ne', mul_one, mul_one]
    rw [hc1, hc2, ← hw2_eq, ← hw1_eq, hD2_eq, map_sub, map_smul, map_smul, sub_apply, smul_apply,
      smul_apply]
  have hQ20_D2 : thetaQ s₁ s₂ ω 2 0 (ω.gnsStarAlgHom D₂ (cycVec ω)) =
      ω.gnsStarAlgHom D₂ (cycVec ω) := by
    rw [← hscale, map_smul, hfix]
  have hnorm_le : ‖ω.gnsStarAlgHom D₂ (cycVec ω)‖ ≤ 1 := by
    have hu1 : ‖thetaPsiDiag s₁ s₂ ω [false] [false]‖ = 1 := by
      have h := congrArg Complex.re
        (thetaPsiDiag_inner_psiDiag hK (u₁ := [false]) (v₁ := [false]) rfl rfl)
      rw [inner_self_eq_norm_sq_to_K] at h
      have hsq : ‖thetaPsiDiag s₁ s₂ ω [false] [false]‖ ^ 2 = 1 := by simpa [sq] using h
      nlinarith only [hsq, norm_nonneg (thetaPsiDiag s₁ s₂ ω [false] [false])]
    rw [← hscale, norm_smul, hu1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hw1_pos.le (Real.sqrt_nonneg _))]
    have hsq : Real.sqrt (ω P₂).re ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hw2_lt1.le
    nlinarith only [hw1_pos, hw1_lt1, hsq, Real.sqrt_nonneg (ω P₂).re]
  exact ⟨hQ20_D2, hnorm_le⟩

private theorem fluctDepth2Defect_inner {s₁ s₂ X Y : A} {ω : A →ₚ[ℂ] ℂ}
    {Q₂₀ R_D C_Y : ω.GNS →L[ℂ] ω.GNS}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hRD_sa : IsSelfAdjoint R_D)
    (hQ20_D2 : Q₂₀ (ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁ -
      ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω)) =
      ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁ -
        ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω))
    (hQ20_X : Q₂₀ (ω.gnsStarAlgHom X (cycVec ω)) = ω.gnsStarAlgHom X (cycVec ω))
    (hRD_Q20 : ∀ ξ : ω.GNS, R_D (Q₂₀ ξ) = ((‖R_D.comp Q₂₀‖ : ℝ) : ℂ) • Q₂₀ ξ)
    (hμ2_pos : 0 < ‖R_D.comp Q₂₀‖) (hμ2_lt1 : ‖R_D.comp Q₂₀‖ < 1)
    (hC_Y : (R_D.comp C_Y).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom Y) - (ω.gnsStarAlgHom Y).comp R_D))
    (hCY_Ω : C_Y (cycVec ω) = ((‖R_D.comp Q₂₀‖⁻¹ - 1 : ℝ) : ℂ) • ω.gnsStarAlgHom Y (cycVec ω))
    (hXY : X * Y = Complex.I • (s₁ * (s₂ * star s₂) * star s₁ - s₁ * (s₁ * star s₁) * star s₁)) :
    let P₁ := s₁ * star s₁
    let D₂ := s₁ * P₁ * star s₁ - ω P₁ • P₁
    let A₀ : ω.GNS →L[ℂ] ω.GNS :=
      Complex.I • ((ω.gnsStarAlgHom X).comp C_Y + C_Y.comp (ω.gnsStarAlgHom X))
    0 < (⟪ω.gnsStarAlgHom D₂ (cycVec ω), A₀ (cycVec ω)⟫_ℂ).re ∧
    ⟪cycVec ω, ω.gnsStarAlgHom D₂ (cycVec ω)⟫_ℂ = 0 := by
  let P₁ := s₁ * star s₁
  let P₂ := s₂ * star s₂
  let P₁₁ := s₁ * P₁ * star s₁
  let P₁₂ := s₁ * P₂ * star s₁
  let D₂ := P₁₁ - ω P₁ • P₁
  let Ω := cycVec ω
  let μ₂ := ‖R_D.comp Q₂₀‖
  let A₀ : ω.GNS →L[ℂ] ω.GNS :=
    Complex.I • ((ω.gnsStarAlgHom X).comp C_Y + C_Y.comp (ω.gnsStarAlgHom X))
  have hw2_pos : 0 < (ω P₂).re := lt_trans hw1_pos hw1_lt_w2
  have hw1_eq := posMap_mul_star_self_real ω s₁
  have hw2_eq := posMap_mul_star_self_real ω s₂
  have h12 : star s₁ * s₂ = 0 := cuntz_orth_12 h1 h2 hsum
  have h21 : star s₂ * s₁ = 0 := by have h := congrArg star h12; simpa [star_mul] using h
  have hP11_sq : P₁₁ * P₁₁ = P₁₁ := by
    dsimp only [P₁₁, P₁]
    calc s₁ * (s₁ * star s₁) * star s₁ * (s₁ * (s₁ * star s₁) * star s₁)
        = s₁ * s₁ * (star s₁ * ((star s₁ * s₁) * s₁)) * star s₁ * star s₁ := by
            simp only [mul_assoc]
      _ = s₁ * (s₁ * star s₁) * star s₁ := by
            rw [h1, one_mul, h1, mul_one]; simp only [mul_assoc]
  have hP12_sq : P₁₂ * P₁₂ = P₁₂ := by
    dsimp only [P₁₂, P₂]
    calc s₁ * (s₂ * star s₂) * star s₁ * (s₁ * (s₂ * star s₂) * star s₁)
        = s₁ * s₂ * (star s₂ * ((star s₁ * s₁) * s₂)) * star s₂ * star s₁ := by
            simp only [mul_assoc]
      _ = s₁ * (s₂ * star s₂) * star s₁ := by
            rw [h1, one_mul, h2, mul_one]; simp only [mul_assoc]
  have hP11_12 : P₁₁ * P₁₂ = 0 := by
    dsimp only [P₁₁, P₁₂, P₁, P₂]
    calc s₁ * (s₁ * star s₁) * star s₁ * (s₁ * (s₂ * star s₂) * star s₁)
        = s₁ * s₁ * (star s₁ * ((star s₁ * s₁) * s₂)) * star s₂ * star s₁ := by
            simp only [mul_assoc]
      _ = 0 := by rw [h1, one_mul, h12, mul_zero, zero_mul, zero_mul]
  have hP12_11 : P₁₂ * P₁₁ = 0 := by
    have h := congrArg star hP11_12
    have hs1 : star P₁₁ = P₁₁ := by dsimp only [P₁₁, P₁]; simp only [star_mul, star_star, mul_assoc]
    have hs2 : star P₁₂ = P₁₂ := by dsimp only [P₁₂, P₂]; simp only [star_mul, star_star, mul_assoc]
    rwa [star_mul, star_zero, hs1, hs2] at h
  have hD2_sa : star D₂ = D₂ := by
    dsimp only [D₂, P₁₁, P₁]
    rw [star_sub, star_smul, hw1_eq, Complex.star_def, Complex.conj_ofReal]
    simp only [star_mul, star_star, mul_assoc]
  have hD2_split : D₂ = ω P₂ • P₁₁ - ω P₁ • P₁₂ := by
    have hP1_split : P₁ = P₁₁ + P₁₂ := by
      dsimp only [P₁, P₁₁, P₁₂, P₂]; rw [← add_mul, ← mul_add, hsum, mul_one]
    have h1w : (1 : ℂ) - ω P₁ = ω P₂ := by
      have hs : ω P₁ + ω P₂ = 1 := by rw [← map_add, hsum, hω1]
      exact (eq_sub_of_add_eq' hs).symm
    calc D₂ = P₁₁ - ω P₁ • (P₁₁ + P₁₂) := by dsimp only [D₂]; rw [← hP1_split]
      _ = ((1 : ℂ) - ω P₁) • P₁₁ - ω P₁ • P₁₂ := by
          rw [smul_add, sub_add_eq_sub_sub, sub_smul, one_smul]
      _ = ω P₂ • P₁₁ - ω P₁ • P₁₂ := by rw [h1w]
  have hRD_D2 : R_D (ω.gnsStarAlgHom D₂ Ω) = ((μ₂ : ℝ) : ℂ) • ω.gnsStarAlgHom D₂ Ω := by
    have h := hRD_Q20 (ω.gnsStarAlgHom D₂ Ω); rwa [hQ20_D2] at h
  have hRD_X : R_D (ω.gnsStarAlgHom X Ω) = ((μ₂ : ℝ) : ℂ) • ω.gnsStarAlgHom X Ω := by
    have h := hRD_Q20 (ω.gnsStarAlgHom X Ω); rwa [hQ20_X] at h
  have ht2 : ⟪ω.gnsStarAlgHom D₂ Ω, C_Y (ω.gnsStarAlgHom X Ω)⟫_ℂ = 0 := by
    have hμ2_ne : (((μ₂ : ℝ) : ℂ) * ((μ₂ : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ2_pos.ne') (Complex.ofReal_ne_zero.mpr hμ2_pos.ne')
    have h0 : (((μ₂ : ℝ) : ℂ) * ((μ₂ : ℝ) : ℂ)) *
        ⟪ω.gnsStarAlgHom D₂ Ω, C_Y (ω.gnsStarAlgHom X Ω)⟫_ℂ = 0 := by
      calc (((μ₂ : ℝ) : ℂ) * ((μ₂ : ℝ) : ℂ)) *
            ⟪ω.gnsStarAlgHom D₂ Ω, C_Y (ω.gnsStarAlgHom X Ω)⟫_ℂ
          = ⟪R_D (ω.gnsStarAlgHom D₂ Ω), C_Y (R_D (ω.gnsStarAlgHom X Ω))⟫_ℂ := by
              rw [hRD_D2, hRD_X, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
              ring
        _ = ⟪ω.gnsStarAlgHom D₂ Ω, ((R_D.comp C_Y).comp R_D) (ω.gnsStarAlgHom X Ω)⟫_ℂ := by
              rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
              exact (sa_inner_right hRD_sa _ _).symm
        _ = ⟪ω.gnsStarAlgHom D₂ Ω,
              -(R_D (ω.gnsStarAlgHom Y (ω.gnsStarAlgHom X Ω)) -
                ω.gnsStarAlgHom Y (R_D (ω.gnsStarAlgHom X Ω)))⟫_ℂ := by
              rw [hC_Y]; rfl
        _ = -(⟪R_D (ω.gnsStarAlgHom D₂ Ω), ω.gnsStarAlgHom Y (ω.gnsStarAlgHom X Ω)⟫_ℂ -
              ⟪ω.gnsStarAlgHom D₂ Ω, ω.gnsStarAlgHom Y (R_D (ω.gnsStarAlgHom X Ω))⟫_ℂ) := by
              rw [inner_neg_right, inner_sub_right, sa_inner_right hRD_sa]
        _ = 0 := by
              rw [hRD_D2, hRD_X, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
                sub_self, neg_zero]
    exact (mul_eq_zero.mp h0).resolve_left hμ2_ne
  have ht1 : ⟪ω.gnsStarAlgHom D₂ Ω, ω.gnsStarAlgHom X (C_Y Ω)⟫_ℂ =
      ((μ₂⁻¹ - 1 : ℝ) : ℂ) *
        (Complex.I * -(((2 : ℝ) * (ω P₁).re * (ω P₁).re * (ω P₂).re : ℝ) : ℂ)) := by
    rw [hCY_Ω, map_smul, inner_smul_right, gns_mul_apply, gns_inner_expect, hD2_sa, hXY,
      mul_smul_comm, map_smul, smul_eq_mul]
    congr 2
    have hmul : D₂ * (P₁₂ - P₁₁) = -(ω P₂ • P₁₁ + ω P₁ • P₁₂) := by
      rw [hD2_split, sub_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, hP11_12, hP11_sq, hP12_sq, hP12_11, smul_zero, smul_zero, zero_sub,
        sub_zero]; abel
    rw [hmul, map_neg, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hωc11 P₁, hωc11 P₂]
    conv_lhs => rw [hw1_eq, hw2_eq]
    push_cast; ring
  have hval : ⟪ω.gnsStarAlgHom D₂ Ω, A₀ Ω⟫_ℂ =
      (((2 : ℝ) * (μ₂⁻¹ - 1) * (ω P₁).re * (ω P₁).re * (ω P₂).re : ℝ) : ℂ) := by
    dsimp only [A₀]
    rw [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      inner_smul_right, inner_add_right, ht1, ht2, add_zero]
    set a : ℂ := ((μ₂⁻¹ - 1 : ℝ) : ℂ)
    set b : ℂ := (((2 : ℝ) * (ω P₁).re * (ω P₁).re * (ω P₂).re : ℝ) : ℂ)
    calc Complex.I * (a * (Complex.I * -b)) = -((Complex.I * Complex.I) * (a * b)) := by ring
      _ = a * b := by rw [Complex.I_mul_I]; ring
      _ = _ := by dsimp only [a, b]; push_cast; ring
  have hpos : 0 < (⟪ω.gnsStarAlgHom D₂ Ω, A₀ Ω⟫_ℂ).re := by
    rw [hval, Complex.ofReal_re]
    have hinv : 1 < μ₂⁻¹ := (one_lt_inv₀ hμ2_pos).mpr hμ2_lt1
    have h1' : 0 < μ₂⁻¹ - 1 := by linarith only [hinv]
    positivity
  have horth : ⟪Ω, ω.gnsStarAlgHom D₂ Ω⟫_ℂ = 0 := by
    rw [cycVec_expect]
    dsimp only [D₂, P₁₁]
    rw [map_sub, map_smul, smul_eq_mul, hωc11 P₁, sub_self]
  exact ⟨hpos, horth⟩

private theorem fluct_eval_linear_shift {ω : A →ₚ[ℂ] ℂ} {T : A}
    {R_D A₀ A' : ω.GNS →L[ℂ] ω.GNS} {v δ err₂ : ω.GNS} {ε K μ : ℝ}
    (hT_sa : IsSelfAdjoint T) (hT_norm : ‖T‖ ≤ 2)
    (hRD_sa : IsSelfAdjoint R_D)
    (hRD_vT : R_D (ω.gnsStarAlgHom T (cycVec ω)) = ((μ : ℝ) : ℂ) • ω.gnsStarAlgHom T (cycVec ω))
    (hvT_orth : ⟪cycVec ω, ω.gnsStarAlgHom T (cycVec ω)⟫_ℂ = 0)
    (hvT_norm : ‖ω.gnsStarAlgHom T (cycVec ω)‖ ≤ 1)
    (hv_eq : v = cycVec ω + δ) (hδ_eq : δ = -(R_D (A' (cycVec ω))) + err₂)
    (hA'_eq : A' = ((ε : ℝ) : ℂ) • A₀)
    (hδ_norm : ‖δ‖ ≤ 2 * ε * K) (herr_norm : ‖err₂‖ ≤ 2 * ε ^ 2 * K ^ 2) :
    |(⟪v, ω.gnsStarAlgHom T v⟫_ℂ).re -
      (-(2 * ε * μ * (⟪ω.gnsStarAlgHom T (cycVec ω), A₀ (cycVec ω)⟫_ℂ).re))| ≤
      12 * ε ^ 2 * K ^ 2 := by
  let Ω := cycVec ω
  let v_T := ω.gnsStarAlgHom T Ω
  have hdecomp : (⟪v, ω.gnsStarAlgHom T v⟫_ℂ).re =
      2 * (⟪v_T, δ⟫_ℂ).re + (⟪δ, ω.gnsStarAlgHom T δ⟫_ℂ).re := by
    rw [hv_eq, map_add, inner_add_left, inner_add_right, inner_add_right]
    have h0δ : ⟪Ω, ω.gnsStarAlgHom T δ⟫_ℂ = ⟪v_T, δ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, hT_sa.star_eq]
    have hδ0 : ⟪δ, ω.gnsStarAlgHom T Ω⟫_ℂ = starRingEnd ℂ ⟪v_T, δ⟫_ℂ :=
      (inner_conj_symm δ v_T).symm
    rw [hvT_orth, h0δ, hδ0, zero_add, Complex.add_re, Complex.add_re, Complex.conj_re]; ring
  have hvδ : (⟪v_T, δ⟫_ℂ).re =
      -(ε * μ * (⟪v_T, A₀ Ω⟫_ℂ).re) + (⟪v_T, err₂⟫_ℂ).re := by
    have hRD_adj : ⟪v_T, R_D (A' Ω)⟫_ℂ = ((μ : ℝ) : ℂ) * ⟪v_T, A' Ω⟫_ℂ := by
      rw [sa_inner_right hRD_sa, hRD_vT, inner_smul_left, Complex.conj_ofReal]
    have hA_in : ⟪v_T, A' Ω⟫_ℂ = ((ε : ℝ) : ℂ) * ⟪v_T, A₀ Ω⟫_ℂ := by
      rw [hA'_eq, smul_apply, inner_smul_right]
    have hmain : ((((μ : ℝ) : ℂ) * ⟪v_T, A' Ω⟫_ℂ)).re =
        ε * μ * (⟪v_T, A₀ Ω⟫_ℂ).re := by
      rw [hA_in, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    rw [hδ_eq, inner_add_right, inner_neg_right, hRD_adj, Complex.add_re, Complex.neg_re, hmain]
  have h1 : |(⟪v_T, err₂⟫_ℂ).re| ≤ 2 * ε ^ 2 * K ^ 2 :=
    calc |(⟪v_T, err₂⟫_ℂ).re| ≤ ‖⟪v_T, err₂⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v_T‖ * ‖err₂‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (2 * ε ^ 2 * K ^ 2) := mul_le_mul hvT_norm herr_norm (norm_nonneg _) zero_le_one
      _ = 2 * ε ^ 2 * K ^ 2 := one_mul _
  have h2 : |(⟪δ, ω.gnsStarAlgHom T δ⟫_ℂ).re| ≤ 8 * ε ^ 2 * K ^ 2 := by
    have hpi : ‖ω.gnsStarAlgHom T‖ ≤ 2 :=
      (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom T).trans hT_norm
    calc |(⟪δ, ω.gnsStarAlgHom T δ⟫_ℂ).re|
        ≤ ‖⟪δ, ω.gnsStarAlgHom T δ⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖δ‖ * ‖ω.gnsStarAlgHom T δ‖ := norm_inner_le_norm _ _
      _ ≤ ‖δ‖ * (2 * ‖δ‖) := mul_le_mul_of_nonneg_left
          (((ω.gnsStarAlgHom T).le_opNorm δ).trans
            (mul_le_mul_of_nonneg_right hpi (norm_nonneg δ))) (norm_nonneg δ)
      _ = 2 * ‖δ‖ ^ 2 := by ring
      _ ≤ 2 * (2 * ε * K) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg δ) hδ_norm 2) (by norm_num)
      _ = 8 * ε ^ 2 * K ^ 2 := by ring
  have hdiff : (⟪v, ω.gnsStarAlgHom T v⟫_ℂ).re -
      (-(2 * ε * μ * (⟪v_T, A₀ Ω⟫_ℂ).re)) =
      2 * (⟪v_T, err₂⟫_ℂ).re + (⟪δ, ω.gnsStarAlgHom T δ⟫_ℂ).re := by
    rw [hdecomp, hvδ]; ring
  rw [hdiff]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, h2])

private theorem fluctGaugePerturb_core [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {R_D A₀ : ω.GNS →L[ℂ] ω.GNS} {μ₁ μ₂ η : ℝ}
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hA₀_sa : IsSelfAdjoint A₀)
    (hc₀_pos : 0 < -(⟪cycVec ω, A₀ (cycVec ω)⟫_ℂ).re)
    (hc₁_pos :
      0 < -(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
        A₀ (cycVec ω)⟫_ℂ).re)
    (hμ1_pos : 0 < μ₁)
    (hc₂_pos :
      0 < (⟪ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁ -
        ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω), A₀ (cycVec ω)⟫_ℂ).re)
    (hμ2_pos : 0 < μ₂) (hη_pos : 0 < η) :
    let K : ℝ := ‖A₀‖ + 1
    let Ω := cycVec ω
    ∃ (ε : ℝ) (A' M R_A : ω.GNS →L[ℂ] ω.GNS),
      0 < ε ∧ ε * K ≤ 1 / 4 ∧ 2 * ε * K ≤ η ∧
      6 * ε * K ^ 2 < μ₁ * -(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) Ω,
        A₀ Ω⟫_ℂ).re ∧
      8 * ε * K ≤ ((ω (s₂ * star s₂)).re - (ω (s₁ * star s₁)).re) / 2 ∧
      6 * ε * K ^ 2 < μ₂ * (⟪ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁ -
        ω (s₁ * star s₁) • (s₁ * star s₁)) Ω, A₀ Ω⟫_ℂ).re ∧
      8 * ε * K < (ω (s₁ * star s₁)).re * (ω (s₁ * star s₁)).re ∧
      A' = ((ε : ℝ) : ℂ) • A₀ ∧ IsSelfAdjoint A' ∧
      M.comp (1 + A'.comp R_D) = 1 ∧ (1 + A'.comp R_D).comp M = 1 ∧
      R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)) ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A').comp R_A) ∧ R_A - R_D = -((R_A.comp A').comp R_D) ∧
      (⟪Ω, A' Ω⟫_ℂ).re < 0 ∧ 1 < ‖R_A Ω‖ ∧ ‖R_D‖ < ‖R_A‖ ∧
      ‖R_A‖ ≤ 2 ∧ ‖R_A - R_D‖ ≤ 2 * ε * K ∧
      R_A Ω - Ω = -(R_D (A' Ω)) + R_D (A' (R_A (A' Ω))) ∧
      ‖R_A Ω - Ω‖ ≤ 2 * ε * K ∧ ‖R_D (A' (R_A (A' Ω)))‖ ≤ 2 * ε ^ 2 * K ^ 2 := by
  intro K Ω
  let P₁ : A := s₁ * star s₁
  let P₂ : A := s₂ * star s₂
  let P₁₁ : A := s₁ * P₁ * star s₁
  let w₁ : ℂ := ω P₁
  let w₂ : ℂ := ω P₂
  let D₂ : A := P₁₁ - w₁ • P₁
  let v_diag : ω.GNS := ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) Ω
  have hΩ_norm := cycVec_norm_one ω hω1
  let c₀ : ℝ := -(⟪Ω, A₀ Ω⟫_ℂ).re
  let c₁ : ℝ := -(⟪v_diag, A₀ Ω⟫_ℂ).re
  let c₂ : ℝ := (⟪ω.gnsStarAlgHom D₂ Ω, A₀ Ω⟫_ℂ).re
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith [norm_nonneg A₀]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε * K ≤ 1 / 4 ∧ 2 * ε * K ≤ η ∧ 2 * ε * K ^ 2 < c₀ ∧
      6 * ε * K ^ 2 < μ₁ * c₁ ∧ 8 * ε * K ≤ (w₂.re - w₁.re) / 2 ∧
      6 * ε * K ^ 2 < μ₂ * c₂ ∧ 8 * ε * K < w₁.re * w₁.re := by
    let ε₁ : ℝ := min (min (1 / (4 * K)) (η / (4 * K)))
      (min (c₀ / (4 * K ^ 2)) (μ₁ * c₁ / (12 * K ^ 2)))
    let ε₂ : ℝ := min ((w₂.re - w₁.re) / (16 * K))
      (min (μ₂ * c₂ / (12 * K ^ 2)) (w₁.re * w₁.re / (16 * K)))
    refine ⟨min ε₁ ε₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [ε₁, ε₂]
      refine lt_min
        (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
        (lt_min (div_pos (by linarith only [hw1_lt_w2]) (by positivity))
          (lt_min (by positivity) (by positivity)))
    · have hle : min ε₁ ε₂ ≤ 1 / (4 * K) :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      have h := mul_le_mul_of_nonneg_right hle hK_pos.le
      have heq : 1 / (4 * K) * K = 1 / 4 := by field_simp [hK_pos.ne']
      linarith only [h, heq]
    · have hle : min ε₁ ε₂ ≤ η / (4 * K) :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * K by positivity)
      have heq : η / (4 * K) * (2 * K) = η / 2 := by field_simp [hK_pos.ne']; ring
      linarith only [h, heq, hη_pos]
    · have hle : min ε₁ ε₂ ≤ c₀ / (4 * K ^ 2) :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * K ^ 2 by positivity)
      have heq : c₀ / (4 * K ^ 2) * (2 * K ^ 2) = c₀ / 2 := by field_simp [hK_pos.ne']; ring
      linarith only [h, heq, hc₀_pos]
    · have hle : min ε₁ ε₂ ≤ μ₁ * c₁ / (12 * K ^ 2) :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 6 * K ^ 2 by positivity)
      have heq : μ₁ * c₁ / (12 * K ^ 2) * (6 * K ^ 2) = μ₁ * c₁ / 2 := by
        field_simp [hK_pos.ne']; ring
      have hpos : 0 < μ₁ * c₁ := mul_pos hμ1_pos hc₁_pos
      linarith only [h, heq, hpos]
    · have hle : min ε₁ ε₂ ≤ (w₂.re - w₁.re) / (16 * K) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 8 * K by positivity)
      have heq : (w₂.re - w₁.re) / (16 * K) * (8 * K) = (w₂.re - w₁.re) / 2 := by
        field_simp [hK_pos.ne']; ring
      linarith only [h, heq]
    · have hle : min ε₁ ε₂ ≤ μ₂ * c₂ / (12 * K ^ 2) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 6 * K ^ 2 by positivity)
      have heq : μ₂ * c₂ / (12 * K ^ 2) * (6 * K ^ 2) = μ₂ * c₂ / 2 := by
        field_simp [hK_pos.ne']; ring
      have hpos : 0 < μ₂ * c₂ := mul_pos hμ2_pos hc₂_pos
      linarith only [h, heq, hpos]
    · have hle : min ε₁ ε₂ ≤ w₁.re * w₁.re / (16 * K) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 8 * K by positivity)
      have heq : w₁.re * w₁.re / (16 * K) * (8 * K) = w₁.re * w₁.re / 2 := by
        field_simp [hK_pos.ne']; ring
      have hpos : 0 < w₁.re * w₁.re := mul_pos hw1_pos hw1_pos
      linarith only [h, heq, hpos]
  rcases hε_ex with ⟨ε, hε_pos, hε_K, hε_η, hε_c0, hε_c1, hε_gap, hε_c2, hε_w1sq⟩
  obtain ⟨A', hA'_eq⟩ : ∃ A' : ω.GNS →L[ℂ] ω.GNS, A' = ((ε : ℝ) : ℂ) • A₀ := ⟨_, rfl⟩
  have hA_sa : IsSelfAdjoint A' := by
    rw [hA'_eq]
    change star (((ε : ℝ) : ℂ) • A₀) = ((ε : ℝ) : ℂ) • A₀
    rw [star_smul, hA₀_sa.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hA_norm : ‖A'‖ ≤ ε * K := by
    rw [hA'_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    exact mul_le_mul_of_nonneg_left (by dsimp only [K]; linarith) hε_pos.le
  have hXA_norm : ‖A'.comp R_D‖ ≤ 1 / 2 :=
    (ContinuousLinearMap.opNorm_comp_le A' R_D).trans
      (by rw [hRD_norm, mul_one]; linarith only [hA_norm, hε_K])
  rcases clm_neumann_inv_of_norm_le_half hXA_norm with ⟨M, hM_norm, hM_L, hM_R⟩
  obtain ⟨R_A, hRA_eq⟩ : ∃ R_A : ω.GNS →L[ℂ] ω.GNS,
      R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)) := ⟨_, rfl⟩
  have hRA_comp : R_A = R_D.comp M := by rw [hRA_eq]; exact clm_fluct_eq_comp hM_L hM_R
  have hRA_sa : IsSelfAdjoint R_A := by rw [hRA_eq]; exact clm_fluct_sa hRD_sa hA_sa hM_L hM_R
  have hRA_inj : Function.Injective R_A := by rw [hRA_eq]; exact clm_fluct_inj hRD_inj hM_L hM_R
  rcases clm_fluct_second_resolvent hRD_sa hA_sa hM_L hM_R with ⟨hres_r, hres_l⟩
  rw [← hRA_eq] at hres_r hres_l
  have hRA_expand :
      R_A = R_D - (R_D.comp A').comp R_D + ((R_D.comp A').comp R_A).comp (A'.comp R_D) :=
    clm_fluct_expand hres_r hres_l
  have hRA_norm_le : ‖R_A‖ ≤ 2 := by
    rw [hRA_comp]
    exact (ContinuousLinearMap.opNorm_comp_le R_D M).trans
      (by rw [hRD_norm, one_mul]; exact hM_norm)
  have hRA_diff_norm : ‖R_A - R_D‖ ≤ 2 * ε * K := by
    rw [hres_l, norm_neg]
    calc ‖(R_A.comp A').comp R_D‖ ≤ ‖R_A.comp A'‖ * ‖R_D‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖R_A‖ * ‖A'‖) * 1 := by
          rw [hRD_norm]
          exact mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_comp_le _ _) zero_le_one
      _ ≤ (2 * (ε * K)) * 1 := mul_le_mul_of_nonneg_right
          (mul_le_mul hRA_norm_le hA_norm (norm_nonneg _) (by norm_num)) zero_le_one
      _ = 2 * ε * K := by ring
  let err₂ : ω.GNS := R_D (A' (R_A (A' Ω)))
  have herr₂_norm : ‖err₂‖ ≤ 2 * ε ^ 2 * K ^ 2 := by
    dsimp only [err₂]
    calc ‖R_D (A' (R_A (A' Ω)))‖ ≤ ‖R_D‖ * ‖A' (R_A (A' Ω))‖ := R_D.le_opNorm _
      _ ≤ 1 * (‖A'‖ * (‖R_A‖ * (‖A'‖ * ‖Ω‖))) := by
          rw [hRD_norm]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_one
          exact (A'.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((R_A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (A'.le_opNorm _) (norm_nonneg _)))
            (norm_nonneg _))
      _ ≤ 1 * (ε * K * (2 * (ε * K * 1))) := by
          rw [hΩ_norm]
          have h1' : ‖A'‖ * 1 ≤ ε * K * 1 := mul_le_mul_of_nonneg_right hA_norm zero_le_one
          have h2' : ‖R_A‖ * (‖A'‖ * 1) ≤ 2 * (ε * K * 1) :=
            mul_le_mul hRA_norm_le h1' (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_left (mul_le_mul hA_norm h2' (by positivity) (by positivity))
            zero_le_one
      _ = 2 * ε ^ 2 * K ^ 2 := by ring
  let δ : ω.GNS := R_A Ω - Ω
  have hδ_eq : δ = -(R_D (A' Ω)) + err₂ := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S Ω) hRA_expand
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply] at h
    rw [hRD_Ω] at h; dsimp only [δ, err₂]; rw [h]; abel
  have hδ_norm : ‖δ‖ ≤ 2 * ε * K := by
    have h : δ = (R_A - R_D) Ω := by change R_A Ω - Ω = R_A Ω - R_D Ω; rw [hRD_Ω]
    rw [h]
    exact ((R_A - R_D).le_opNorm Ω).trans (by rw [hΩ_norm, mul_one]; exact hRA_diff_norm)
  have hA_vac_neg : (⟪Ω, A' Ω⟫_ℂ).re < 0 := by
    rw [hA'_eq, smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hneg : (⟪Ω, A₀ Ω⟫_ℂ).re = -c₀ := by dsimp only [c₀]; ring
    rw [hneg]; nlinarith only [hε_pos, hc₀_pos]
  have hRAΩ_norm_gt1 : 1 < ‖R_A Ω‖ := by
    have hΩ_RAΩ_gt1 : 1 < (⟪Ω, R_A Ω⟫_ℂ).re := by
      have hv_eq : R_A Ω = Ω + δ := by dsimp only [δ]; abel
      have hRD_adj : ⟪Ω, R_D (A' Ω)⟫_ℂ = ⟪Ω, A' Ω⟫_ℂ := by rw [sa_inner_right hRD_sa, hRD_Ω]
      rw [hv_eq, inner_add_right, cycVec_inner_self ω hω1, hδ_eq, inner_add_right, inner_neg_right,
        hRD_adj, Complex.add_re, Complex.one_re, Complex.add_re, Complex.neg_re]
      have hmain : (⟪Ω, A' Ω⟫_ℂ).re = -(ε * c₀) := by
        rw [hA'_eq, smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        dsimp only [c₀]; ring
      have herr_le : |(⟪Ω, err₂⟫_ℂ).re| ≤ 2 * ε ^ 2 * K ^ 2 :=
        (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm Ω err₂).trans
          (by rw [hΩ_norm, one_mul]; exact herr₂_norm))
      have hmul0 : 2 * ε ^ 2 * K ^ 2 < ε * c₀ := by
        calc 2 * ε ^ 2 * K ^ 2 = ε * (2 * ε * K ^ 2) := by ring
          _ < ε * c₀ := mul_lt_mul_of_pos_left hε_c0 hε_pos
      rw [hmain]; linarith only [hmul0, (abs_le.mp herr_le).1]
    have hle : (⟪Ω, R_A Ω⟫_ℂ).re ≤ ‖R_A Ω‖ :=
      (Complex.re_le_norm _).trans
        ((norm_inner_le_norm Ω (R_A Ω)).trans_eq (by rw [hΩ_norm, one_mul]))
    linarith only [hΩ_RAΩ_gt1, hle]
  have hRD_lt_RA : ‖R_D‖ < ‖R_A‖ := by
    rw [hRD_norm]
    have hle : ‖R_A Ω‖ ≤ ‖R_A‖ := by have h := R_A.le_opNorm Ω; rwa [hΩ_norm, mul_one] at h
    linarith only [hRAΩ_norm_gt1, hle]
  exact ⟨ε, A', M, R_A, hε_pos, hε_K, hε_η, hε_c1, hε_gap, hε_c2, hε_w1sq, hA'_eq, hA_sa,
    hM_L, hM_R, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hA_vac_neg, hRAΩ_norm_gt1, hRD_lt_RA,
    hRA_norm_le, hRA_diff_norm, hδ_eq, hδ_norm, herr₂_norm⟩

private theorem fluctGaugePerturbWithDefect [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {R_D A₀ : ω.GNS →L[ℂ] ω.GNS} {μ₁ μ₂ η : ℝ}
    (h1 : star s₁ * s₁ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hw2_lt1 : (ω (s₂ * star s₂)).re < 1)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hA₀_sa : IsSelfAdjoint A₀)
    (hc₀_pos : 0 < -(⟪cycVec ω, A₀ (cycVec ω)⟫_ℂ).re)
    (hc₁_pos :
      0 < -(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
        A₀ (cycVec ω)⟫_ℂ).re)
    (hμ1_pos : 0 < μ₁)
    (hRD_vdiag :
      R_D (ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)) =
        ((μ₁ : ℝ) : ℂ) • ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω))
    (hv_diag_orth :
      ⟪cycVec ω, ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)⟫_ℂ = 0)
    (hvdiag_norm_le :
      ‖ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)‖ ≤ 1)
    (hc₂_pos :
      0 < (⟪ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁ -
        ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω), A₀ (cycVec ω)⟫_ℂ).re)
    (hμ2_pos : 0 < μ₂)
    (hRD_D2 :
      R_D (ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁ -
        ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω)) =
        ((μ₂ : ℝ) : ℂ) • ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁ -
          ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω))
    (hD2_orth :
      ⟪cycVec ω, ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁ -
        ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω)⟫_ℂ = 0)
    (hD2_norm_le :
      ‖ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁ -
        ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω)‖ ≤ 1)
    (hη_pos : 0 < η) :
    ∃ (ε : ℝ) (A' M R_A : ω.GNS →L[ℂ] ω.GNS),
      0 < ε ∧ 2 * ε * (‖A₀‖ + 1) ≤ η ∧ A' = ((ε : ℝ) : ℂ) • A₀ ∧
      IsSelfAdjoint A' ∧
      M.comp (1 + A'.comp R_D) = 1 ∧ (1 + A'.comp R_D).comp M = 1 ∧
      R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)) ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A').comp R_A) ∧ R_A - R_D = -((R_A.comp A').comp R_D) ∧
      (⟪cycVec ω, A' (cycVec ω)⟫_ℂ).re < 0 ∧
      1 < ‖R_A (cycVec ω)‖ ∧ ‖R_D‖ < ‖R_A‖ ∧
      ‖R_A‖ ≤ 2 ∧ ‖R_A - R_D‖ ≤ η ∧ ‖R_A (cycVec ω) - cycVec ω‖ ≤ η ∧
      (⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom 1 (R_A (cycVec ω))⟫_ℂ = 1 ∧
      (ω (s₁ * star s₁)).re <
        ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re ∧
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re <
        ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₂ * star s₂) (R_A (cycVec ω))⟫_ℂ).re ∧
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₂ * star s₂) (R_A (cycVec ω))⟫_ℂ).re <
        (ω (s₂ * star s₂)).re ∧
      0 < ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁) (R_A (cycVec ω))⟫_ℂ).re ∧
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * (s₁ * star s₁) * star s₁) (R_A (cycVec ω))⟫_ℂ).re <
        (ω (s₁ * star s₁)).re *
          ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
            ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re := by
  rcases fluctGaugePerturb_core hω1 hw1_pos hw1_lt_w2 hRD_sa hRD_inj hRD_Ω hRD_norm hA₀_sa
      hc₀_pos hc₁_pos hμ1_pos hc₂_pos hμ2_pos hη_pos with
    ⟨ε, A', M, R_A, hε_pos, hε_K, hε_η, hε_c1, hε_gap, hε_c2, hε_w1sq, hA'_eq, hA_sa, hM_L, hM_R,
      hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hA_vac_neg, hRAΩ_norm_gt1, hRD_lt_RA, hRA_norm_le,
      hRA_diff_norm, hδ_eq, hδ_norm, herr₂_norm⟩
  let Ω := cycVec ω
  let P₁ : A := s₁ * star s₁
  let P₂ : A := s₂ * star s₂
  let P₁₁ : A := s₁ * P₁ * star s₁
  let w₁ : ℂ := ω P₁
  let w₂ : ℂ := ω P₂
  let D₂ : A := P₁₁ - w₁ • P₁
  let v_diag : ω.GNS := ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) Ω
  let K : ℝ := ‖A₀‖ + 1
  have hK_pos : 0 < K := by dsimp only [K]; linarith [norm_nonneg A₀]
  let c₁ : ℝ := -(⟪v_diag, A₀ Ω⟫_ℂ).re
  let c₂ : ℝ := (⟪ω.gnsStarAlgHom D₂ Ω, A₀ Ω⟫_ℂ).re
  have hΩ_norm := cycVec_norm_one ω hω1
  have hw₁_eq : w₁ = (w₁.re : ℂ) := posMap_mul_star_self_real ω s₁
  have hw_sum_re : w₁.re + w₂.re = 1 := by
    have hs : w₁ + w₂ = 1 := by dsimp only [w₁, w₂, P₁, P₂]; rw [← map_add, hsum, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  let δ : ω.GNS := R_A Ω - Ω
  let err₂ : ω.GNS := R_D (A' (R_A (A' Ω)))
  let v : ω.GNS := R_A Ω
  have hv_ne0 : v ≠ 0 := fun h0 ↦ by
    dsimp only [v] at h0; rw [h0, norm_zero] at hRAΩ_norm_gt1; linarith only [hRAΩ_norm_gt1]
  have hv_one : (⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom 1 v⟫_ℂ = 1 := by
    rw [map_one, one_apply_eq_self]; exact inv_mul_cancel₀ (inner_self_ne_zero.mpr hv_ne0)
  have hv_norm_sq_gt1 : 1 < ‖v‖ ^ 2 := by nlinarith only [hRAΩ_norm_gt1]
  have hv_norm_sq_pos : 0 < ‖v‖ ^ 2 := lt_trans zero_lt_one hv_norm_sq_gt1
  have hs1_norm : ‖s₁‖ = 1 := by
    have hsq : ‖s₁‖ * ‖s₁‖ = 1 := by rw [← CStarRing.norm_star_mul_self, h1, norm_one]
    nlinarith only [hsq, norm_nonneg s₁]
  have hP1_norm : ‖P₁‖ ≤ 1 :=
    (norm_mul_le s₁ (star s₁)).trans_eq (by rw [norm_star, hs1_norm, mul_one])
  have hP11_norm : ‖P₁₁‖ ≤ 1 := by
    dsimp only [P₁₁]
    calc ‖s₁ * P₁ * star s₁‖ ≤ ‖s₁ * P₁‖ * ‖star s₁‖ := norm_mul_le _ _
      _ ≤ (‖s₁‖ * ‖P₁‖) * ‖star s₁‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := by
          rw [norm_star, hs1_norm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hP1_norm zero_le_one) zero_le_one
      _ = 1 := by ring
  have hw1_norm_le : ‖w₁‖ ≤ 1 := by
    rw [hw₁_eq, Complex.norm_real, Real.norm_of_nonneg hw1_pos.le]
    linarith only [hw1_lt_w2, hw2_lt1]
  have hP1w_sa : IsSelfAdjoint (P₁ - w₁ • (1 : A)) := by
    change star (P₁ - w₁ • (1 : A)) = P₁ - w₁ • (1 : A)
    rw [star_sub, star_smul, star_one, hw₁_eq, Complex.star_def, Complex.conj_ofReal]
    simp [P₁, star_mul]
  have hP1w_norm : ‖P₁ - w₁ • (1 : A)‖ ≤ 2 :=
    (norm_sub_le _ _).trans
      (by rw [norm_smul, norm_one, mul_one]; linarith only [hP1_norm, hw1_norm_le])
  have hD2_sa : IsSelfAdjoint D₂ := by
    change star (P₁₁ - w₁ • P₁) = P₁₁ - w₁ • P₁
    rw [star_sub, star_smul, hw₁_eq, Complex.star_def, Complex.conj_ofReal]
    simp [P₁₁, P₁, star_mul, mul_assoc]
  have hD2_norm : ‖D₂‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      rw [norm_smul]; nlinarith only [hP11_norm, hP1_norm, hw1_norm_le, norm_nonneg P₁])
  have hv_eq : v = Ω + δ := by dsimp only [v, δ]; abel
  have hsh1 := fluct_eval_linear_shift hP1w_sa hP1w_norm hRD_sa hRD_vdiag hv_diag_orth
    hvdiag_norm_le hv_eq hδ_eq hA'_eq hδ_norm herr₂_norm
  have hsh2 := fluct_eval_linear_shift hD2_sa hD2_norm hRD_sa hRD_D2 hD2_orth hD2_norm_le
    hv_eq hδ_eq hA'_eq hδ_norm herr₂_norm
  have hden_v : ∀ x : A, ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom x v⟫_ℂ).re =
      (⟪v, ω.gnsStarAlgHom x v⟫_ℂ).re / ‖v‖ ^ 2 := fun x ↦ by
    have hden : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hden, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, div_eq_inv_mul]
  have hN1_pos : 0 < (⟪v, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) v⟫_ℂ).re := by
    have h1' := (abs_le.mp hsh1).1
    have hc1_eq : -(2 * ε * μ₁ * (⟪v_diag, A₀ Ω⟫_ℂ).re) = 2 * ε * μ₁ * c₁ := by
      dsimp only [c₁]; ring
    rw [hc1_eq] at h1'
    have hmul : 12 * ε ^ 2 * K ^ 2 < 2 * ε * μ₁ * c₁ := by
      calc 12 * ε ^ 2 * K ^ 2 = 2 * ε * (6 * ε * K ^ 2) := by ring
        _ < 2 * ε * (μ₁ * c₁) := mul_lt_mul_of_pos_left hε_c1 (by positivity)
        _ = 2 * ε * μ₁ * c₁ := by ring
    linarith only [h1', hmul]
  have hN1_le_gap : (⟪v, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) v⟫_ℂ).re ≤ (w₂.re - w₁.re) / 2 := by
    have hdecomp : (⟪v, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) v⟫_ℂ).re =
        2 * (⟪v_diag, δ⟫_ℂ).re + (⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ).re := by
      rw [hv_eq, map_add, inner_add_left, inner_add_right, inner_add_right]
      have h0δ : ⟪Ω, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ = ⟪v_diag, δ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, hP1w_sa.star_eq]
      have hδ0 : ⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) Ω⟫_ℂ = starRingEnd ℂ ⟪v_diag, δ⟫_ℂ :=
        (inner_conj_symm δ v_diag).symm
      rw [hv_diag_orth, h0δ, hδ0, zero_add, Complex.add_re, Complex.add_re, Complex.conj_re]; ring
    have ht1 : (⟪v_diag, δ⟫_ℂ).re ≤ 2 * ε * K :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        ((mul_le_mul hvdiag_norm_le hδ_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
    have ht2 : (⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ).re ≤ 8 * ε ^ 2 * K ^ 2 := by
      have hpi :=
        (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom (P₁ - w₁ • (1 : A))).trans hP1w_norm
      calc (⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ).re
          ≤ ‖⟪δ, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) δ⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖δ‖ * (2 * ‖δ‖) := (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (((ω.gnsStarAlgHom _).le_opNorm δ).trans
              (mul_le_mul_of_nonneg_right hpi (norm_nonneg δ))) (norm_nonneg δ))
        _ = 2 * ‖δ‖ ^ 2 := by ring
        _ ≤ 2 * (2 * ε * K) ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg δ) hδ_norm 2) (by norm_num)
        _ = 8 * ε ^ 2 * K ^ 2 := by ring
    have hsq_le : 8 * ε ^ 2 * K ^ 2 ≤ 2 * ε * K := by
      have h := mul_le_mul_of_nonneg_left hε_K (mul_nonneg hε_pos.le hK_pos.le)
      linarith only [h]
    rw [hdecomp]; linarith only [ht1, ht2, hsq_le, hε_gap, mul_nonneg hε_pos.le hK_pos.le]
  have hψA_diff : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re - w₁.re =
      (⟪v, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) v⟫_ℂ).re / ‖v‖ ^ 2 := by
    have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hden_v P₁]
    conv_rhs =>
      rw [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
        inner_sub_right, inner_smul_right, hw₁_eq, hvv, ← Complex.ofReal_mul, Complex.sub_re,
        Complex.ofReal_re, sub_div, mul_div_cancel_right₀ _ hv_norm_sq_pos.ne']
  have hψA_p1_gt : (ω P₁).re < ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re := by
    have hpos : 0 < ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re - w₁.re := by
      rw [hψA_diff]; exact div_pos hN1_pos hv_norm_sq_pos
    dsimp only [w₁] at hpos; linarith only [hpos]
  have hψA_sum_re : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re +
      ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₂ v⟫_ℂ).re = 1 := by
    have hs : (⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ +
        (⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₂ v⟫_ℂ = 1 := by
      rw [← mul_add, ← inner_add_right, ← add_apply, ← map_add, hsum, hv_one]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  have hψA_p1_lt_p2 : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re <
      ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₂ v⟫_ℂ).re := by
    have hlt_strict : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re - w₁.re <
        (⟪v, ω.gnsStarAlgHom (P₁ - w₁ • (1 : A)) v⟫_ℂ).re := by
      rw [hψA_diff]
      have hmul := mul_lt_mul_of_pos_right hv_norm_sq_gt1 hN1_pos
      exact (div_lt_iff₀ hv_norm_sq_pos).mpr (by linarith only [hmul])
    linarith only [hlt_strict, hN1_le_gap, hw_sum_re, hψA_sum_re]
  have hψA_p2_lt : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₂ v⟫_ℂ).re < (ω P₂).re := by
    change _ < w₂.re; linarith only [hψA_sum_re, hw_sum_re, hψA_p1_gt]
  have hψA_P11_lt : ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁₁ v⟫_ℂ).re <
      (ω P₁).re * ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re := by
    have h2' := (abs_le.mp hsh2).2
    have hmul : 12 * ε ^ 2 * K ^ 2 < 2 * ε * μ₂ * c₂ := by
      calc 12 * ε ^ 2 * K ^ 2 = 2 * ε * (6 * ε * K ^ 2) := by ring
        _ < 2 * ε * (μ₂ * c₂) := mul_lt_mul_of_pos_left hε_c2 (by positivity)
        _ = 2 * ε * μ₂ * c₂ := by ring
    have hD2_neg : (⟪v, ω.gnsStarAlgHom D₂ v⟫_ℂ).re < 0 := by
      change (⟪v, ω.gnsStarAlgHom D₂ v⟫_ℂ).re - (-(2 * ε * μ₂ * c₂)) ≤ 12 * ε ^ 2 * K ^ 2 at h2'
      linarith only [h2', hmul]
    rw [hden_v P₁₁, hden_v P₁, ← mul_div_assoc]
    have hsub : (⟪v, ω.gnsStarAlgHom P₁₁ v⟫_ℂ).re - w₁.re * (⟪v, ω.gnsStarAlgHom P₁ v⟫_ℂ).re =
        (⟪v, ω.gnsStarAlgHom D₂ v⟫_ℂ).re := by
      dsimp only [D₂]
      rw [map_sub, map_smul, sub_apply, smul_apply, inner_sub_right, inner_smul_right, hw₁_eq,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact div_lt_div_of_pos_right (by linarith only [hD2_neg, hsub]) hv_norm_sq_pos
  have hψA_P11_pos : 0 < ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom P₁₁ v⟫_ℂ).re := by
    rw [hden_v P₁₁]
    refine div_pos ?_ hv_norm_sq_pos
    have hP11_sa : IsSelfAdjoint P₁₁ := by
      change star (s₁ * (s₁ * star s₁) * star s₁) = s₁ * (s₁ * star s₁) * star s₁
      simp [star_mul, mul_assoc]
    have h00 : (⟪Ω, ω.gnsStarAlgHom P₁₁ Ω⟫_ℂ).re = w₁.re * w₁.re := by
      rw [cycVec_expect]; dsimp only [P₁₁]; rw [hωc11 P₁]
      change (w₁ * w₁).re = w₁.re * w₁.re
      conv_lhs => rw [hw₁_eq]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have hdecomp : (⟪v, ω.gnsStarAlgHom P₁₁ v⟫_ℂ).re =
        w₁.re * w₁.re + 2 * (⟪ω.gnsStarAlgHom P₁₁ Ω, δ⟫_ℂ).re +
          (⟪δ, ω.gnsStarAlgHom P₁₁ δ⟫_ℂ).re := by
      rw [hv_eq, map_add, inner_add_left, inner_add_right, inner_add_right]
      have h0δ : ⟪Ω, ω.gnsStarAlgHom P₁₁ δ⟫_ℂ = ⟪ω.gnsStarAlgHom P₁₁ Ω, δ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, hP11_sa.star_eq]
      have hδ0 : ⟪δ, ω.gnsStarAlgHom P₁₁ Ω⟫_ℂ = starRingEnd ℂ ⟪ω.gnsStarAlgHom P₁₁ Ω, δ⟫_ℂ :=
        (inner_conj_symm δ _).symm
      rw [h0δ, hδ0, Complex.add_re, Complex.add_re, Complex.add_re, Complex.conj_re, h00]; ring
    have hpi : ‖ω.gnsStarAlgHom P₁₁‖ ≤ 1 :=
      (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom P₁₁).trans hP11_norm
    have hP11Ω_norm : ‖ω.gnsStarAlgHom P₁₁ Ω‖ ≤ 1 :=
      ((ω.gnsStarAlgHom P₁₁).le_opNorm Ω).trans (by rw [hΩ_norm, mul_one]; exact hpi)
    have ht1 : |(⟪ω.gnsStarAlgHom P₁₁ Ω, δ⟫_ℂ).re| ≤ 2 * ε * K :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        ((mul_le_mul hP11Ω_norm hδ_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
    have ht2 : |(⟪δ, ω.gnsStarAlgHom P₁₁ δ⟫_ℂ).re| ≤ 4 * ε ^ 2 * K ^ 2 := by
      calc |(⟪δ, ω.gnsStarAlgHom P₁₁ δ⟫_ℂ).re|
          ≤ ‖⟪δ, ω.gnsStarAlgHom P₁₁ δ⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖δ‖ * (1 * ‖δ‖) := (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (((ω.gnsStarAlgHom P₁₁).le_opNorm δ).trans
              (mul_le_mul_of_nonneg_right hpi (norm_nonneg δ))) (norm_nonneg δ))
        _ = ‖δ‖ ^ 2 := by ring
        _ ≤ (2 * ε * K) ^ 2 := pow_le_pow_left₀ (norm_nonneg δ) hδ_norm 2
        _ = 4 * ε ^ 2 * K ^ 2 := by ring
    have hsq_le : 4 * ε ^ 2 * K ^ 2 ≤ ε * K := by
      have h := mul_le_mul_of_nonneg_left hε_K (mul_nonneg hε_pos.le hK_pos.le)
      linarith only [h]
    rw [hdecomp]
    linarith only [(abs_le.mp ht1).1, (abs_le.mp ht2).1, hsq_le, hε_w1sq,
      mul_nonneg hε_pos.le hK_pos.le]
  exact ⟨ε, A', M, R_A, hε_pos, hε_η, hA'_eq, hA_sa, hM_L, hM_R, hRA_eq, hRA_sa, hRA_inj, hres_r,
    hres_l, hA_vac_neg, hRAΩ_norm_gt1, hRD_lt_RA, hRA_norm_le, hRA_diff_norm.trans hε_η,
    hδ_norm.trans hε_η, hv_one, hψA_p1_gt, hψA_p1_lt_p2, hψA_p2_lt, hψA_P11_pos, hψA_P11_lt⟩

private theorem fluct_branch_weight_close {ω : A →ₚ[ℂ] ℂ} {P₁ : A} {v_A v_tot : ω.GNS}
    (hP1_norm : ‖P₁‖ ≤ 1) (hvA_gt1 : 1 < ‖v_A‖) (hvA_le2 : ‖v_A‖ ≤ 2)
    (hvtot_gt1 : 1 < ‖v_tot‖) (hvtot_le4 : ‖v_tot‖ ≤ 4) :
    |((⟪v_tot, v_tot⟫_ℂ)⁻¹ * ⟪v_tot, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ).re -
      ((⟪v_A, v_A⟫_ℂ)⁻¹ * ⟪v_A, ω.gnsStarAlgHom P₁ v_A⟫_ℂ).re| ≤
      48 * ‖v_tot - v_A‖ := by
  let w : ω.GNS := v_tot - v_A
  have hden : ∀ u : ω.GNS, ((⟪u, u⟫_ℂ)⁻¹ * ⟪u, ω.gnsStarAlgHom P₁ u⟫_ℂ).re =
      (⟪u, ω.gnsStarAlgHom P₁ u⟫_ℂ).re / ‖u‖ ^ 2 := fun u ↦ by
    have h1' : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [h1', ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, div_eq_inv_mul]
  rw [hden v_tot, hden v_A]
  have hna2 : 0 < ‖v_A‖ ^ 2 := by nlinarith only [hvA_gt1]
  have hnt2 : 0 < ‖v_tot‖ ^ 2 := by nlinarith only [hvtot_gt1]
  have hprod_ge1 : 1 ≤ ‖v_tot‖ ^ 2 * ‖v_A‖ ^ 2 := by
    have ha : 1 < ‖v_A‖ ^ 2 := by nlinarith only [hvA_gt1]
    have ht : 1 < ‖v_tot‖ ^ 2 := by nlinarith only [hvtot_gt1]
    nlinarith only [ha, ht]
  have hpiP1 : ‖ω.gnsStarAlgHom P₁‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom P₁).trans hP1_norm
  have hnum_diff : |(⟪v_tot, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ).re -
      (⟪v_A, ω.gnsStarAlgHom P₁ v_A⟫_ℂ).re| ≤ 6 * ‖w‖ := by
    have hsub : ⟪v_tot, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ - ⟪v_A, ω.gnsStarAlgHom P₁ v_A⟫_ℂ =
        ⟪w, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ + ⟪v_A, ω.gnsStarAlgHom P₁ w⟫_ℂ := by
      have hv : v_tot = v_A + w := by dsimp only [w]; abel
      conv_lhs => rw [hv, map_add, inner_add_left, inner_add_right, inner_add_right]
      rw [hv, map_add, inner_add_right]; ring
    rw [← Complex.sub_re, hsub]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have ht1 : ‖⟪w, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ‖ ≤ 4 * ‖w‖ :=
      (norm_inner_le_norm _ _).trans (by
        have h1' : ‖ω.gnsStarAlgHom P₁ v_tot‖ ≤ 4 :=
          ((ω.gnsStarAlgHom P₁).le_opNorm v_tot).trans
            ((mul_le_mul hpiP1 hvtot_le4 (norm_nonneg _) zero_le_one).trans (by norm_num))
        nlinarith only [mul_le_mul_of_nonneg_left h1' (norm_nonneg w)])
    have ht2 : ‖⟪v_A, ω.gnsStarAlgHom P₁ w⟫_ℂ‖ ≤ 2 * ‖w‖ :=
      (norm_inner_le_norm _ _).trans (by
        have h1' : ‖ω.gnsStarAlgHom P₁ w‖ ≤ ‖w‖ :=
          ((ω.gnsStarAlgHom P₁).le_opNorm w).trans
            ((mul_le_mul_of_nonneg_right hpiP1 (norm_nonneg w)).trans_eq (one_mul _))
        exact (mul_le_mul hvA_le2 h1' (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    linarith only [ht1, ht2]
  have hden_diff : |‖v_A‖ ^ 2 - ‖v_tot‖ ^ 2| ≤ 6 * ‖w‖ := by
    have hfac : ‖v_A‖ ^ 2 - ‖v_tot‖ ^ 2 = (‖v_A‖ - ‖v_tot‖) * (‖v_A‖ + ‖v_tot‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hd : |‖v_A‖ - ‖v_tot‖| ≤ ‖w‖ := by
      rw [show w = v_tot - v_A from rfl, ← abs_neg, neg_sub]
      exact abs_norm_sub_norm_le v_tot v_A
    exact (mul_le_mul hd (show ‖v_A‖ + ‖v_tot‖ ≤ 6 by linarith only [hvA_le2, hvtot_le4])
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg w)).trans_eq (by ring)
  have hA_bd : |(⟪v_A, ω.gnsStarAlgHom P₁ v_A⟫_ℂ).re| ≤ 4 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
      have h1' : ‖ω.gnsStarAlgHom P₁ v_A‖ ≤ 2 :=
        ((ω.gnsStarAlgHom P₁).le_opNorm v_A).trans
          ((mul_le_mul hpiP1 hvA_le2 (norm_nonneg _) zero_le_one).trans (by norm_num))
      exact (mul_le_mul hvA_le2 h1' (norm_nonneg _) (by norm_num)).trans (by norm_num)))
  have hna2_bd : ‖v_A‖ ^ 2 ≤ 4 := by nlinarith only [hvA_le2, norm_nonneg v_A]
  have hdiv_eq : (⟪v_tot, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ).re / ‖v_tot‖ ^ 2 -
      (⟪v_A, ω.gnsStarAlgHom P₁ v_A⟫_ℂ).re / ‖v_A‖ ^ 2 =
      (((⟪v_tot, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ).re - (⟪v_A, ω.gnsStarAlgHom P₁ v_A⟫_ℂ).re) *
        ‖v_A‖ ^ 2 + (⟪v_A, ω.gnsStarAlgHom P₁ v_A⟫_ℂ).re * (‖v_A‖ ^ 2 - ‖v_tot‖ ^ 2)) /
        (‖v_tot‖ ^ 2 * ‖v_A‖ ^ 2) := by
    field_simp [hnt2.ne', hna2.ne']; ring
  rw [hdiv_eq, abs_div, abs_of_pos (mul_pos hnt2 hna2)]
  refine (div_le_self (abs_nonneg _) hprod_ge1).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos hna2]
  have ht1 : |(⟪v_tot, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ).re -
      (⟪v_A, ω.gnsStarAlgHom P₁ v_A⟫_ℂ).re| * ‖v_A‖ ^ 2 ≤ 6 * ‖w‖ * 4 :=
    mul_le_mul hnum_diff hna2_bd hna2.le (by positivity)
  have ht2 : |(⟪v_A, ω.gnsStarAlgHom P₁ v_A⟫_ℂ).re| * |‖v_A‖ ^ 2 - ‖v_tot‖ ^ 2| ≤ 4 * (6 * ‖w‖) :=
    mul_le_mul hA_bd hden_diff (abs_nonneg _) (by norm_num)
  linarith only [ht1, ht2]

private theorem fluct_higgs_vev_pos {ω : A →ₚ[ℂ] ℂ} {O : A}
    {R_D R_A Φ₀ : ω.GNS →L[ℂ] ω.GNS} {v_A v_tot err_Φ : ω.GNS} {δ K_Φ : ℝ}
    (hω1 : ω 1 = 1) (hO_sa : IsSelfAdjoint O) (hO_norm : ‖O‖ ≤ 2)
    (hRA_norm_le : ‖R_A‖ ≤ 2) (hvA_le2 : ‖v_A‖ ≤ 2) (hvtot_gt1 : 1 < ‖v_tot‖)
    (hodd_vA : ⟪v_A, ω.gnsStarAlgHom O v_A⟫_ℂ = 0)
    (hδ_pos : 0 < δ) (hKΦ_pos : 0 < K_Φ) (hΦ0_le : ‖Φ₀‖ ≤ K_Φ)
    (hw_eq : v_tot - v_A = -(((δ : ℝ) : ℂ) • R_A (Φ₀ v_A)) + err_Φ)
    (hw_norm : ‖v_tot - v_A‖ ≤ 8 * δ * K_Φ)
    (herr_norm : ‖err_Φ‖ ≤ 16 * δ ^ 2 * K_Φ ^ 2)
    (hlin_diff : ‖R_A (Φ₀ v_A) - R_D (Φ₀ (cycVec ω))‖ ≤
      3 * K_Φ * max ‖R_A - R_D‖ ‖v_A - cycVec ω‖)
    (hmax_vev : max ‖R_A - R_D‖ ‖v_A - cycVec ω‖ ≤
      (⟪ω.gnsStarAlgHom O (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re / (28 * K_Φ))
    (hδ_vev : 256 * δ * K_Φ ^ 2 <
      (⟪ω.gnsStarAlgHom O (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re) :
    0 < ((⟪v_tot, v_tot⟫_ℂ)⁻¹ * ⟪v_tot, ω.gnsStarAlgHom O v_tot⟫_ℂ).re := by
  let Ω := cycVec ω
  let w : ω.GNS := v_tot - v_A
  let c_vev : ℝ := (⟪ω.gnsStarAlgHom O Ω, -(R_D (Φ₀ Ω))⟫_ℂ).re
  have hΩ_norm := cycVec_norm_one ω hω1
  have hden : ⟪v_tot, v_tot⟫_ℂ = ((‖v_tot‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [hden, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  refine mul_pos (inv_pos.mpr (by nlinarith only [hvtot_gt1])) ?_
  have hpiO : ‖ω.gnsStarAlgHom O‖ ≤ 2 :=
    (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom O).trans hO_norm
  have hdecomp : (⟪v_tot, ω.gnsStarAlgHom O v_tot⟫_ℂ).re =
      2 * (⟪ω.gnsStarAlgHom O v_A, w⟫_ℂ).re + (⟪w, ω.gnsStarAlgHom O w⟫_ℂ).re := by
    have hv : v_tot = v_A + w := by dsimp only [w]; abel
    rw [hv, map_add, inner_add_left, inner_add_right, inner_add_right, hodd_vA, zero_add]
    have h0w : ⟪v_A, ω.gnsStarAlgHom O w⟫_ℂ = ⟪ω.gnsStarAlgHom O v_A, w⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, hO_sa.star_eq]
    have hw0 : ⟪w, ω.gnsStarAlgHom O v_A⟫_ℂ = starRingEnd ℂ ⟪ω.gnsStarAlgHom O v_A, w⟫_ℂ :=
      (inner_conj_symm w _).symm
    rw [h0w, hw0, Complex.add_re, Complex.add_re, Complex.conj_re]; ring
  have hlin_close : |(⟪ω.gnsStarAlgHom O v_A, -(R_A (Φ₀ v_A))⟫_ℂ).re - c_vev| ≤ c_vev / 2 := by
    have hsub : ⟪ω.gnsStarAlgHom O v_A, -(R_A (Φ₀ v_A))⟫_ℂ -
        ⟪ω.gnsStarAlgHom O Ω, -(R_D (Φ₀ Ω))⟫_ℂ =
        ⟪ω.gnsStarAlgHom O (v_A - Ω), -(R_A (Φ₀ v_A))⟫_ℂ +
          ⟪ω.gnsStarAlgHom O Ω, -(R_A (Φ₀ v_A) - R_D (Φ₀ Ω))⟫_ℂ := by
      rw [map_sub, inner_sub_left, inner_neg_right, inner_neg_right, inner_neg_right,
        inner_neg_right, inner_sub_right]; ring
    rw [show c_vev = (⟪ω.gnsStarAlgHom O Ω, -(R_D (Φ₀ Ω))⟫_ℂ).re from rfl, ← Complex.sub_re, hsub]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have hRAΦ : ‖R_A (Φ₀ v_A)‖ ≤ 4 * K_Φ :=
      (R_A.le_opNorm _).trans ((mul_le_mul hRA_norm_le
        ((Φ₀.le_opNorm v_A).trans (mul_le_mul hΦ0_le hvA_le2 (norm_nonneg _) hKΦ_pos.le))
        (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    have ht1 : ‖⟪ω.gnsStarAlgHom O (v_A - Ω), -(R_A (Φ₀ v_A))⟫_ℂ‖ ≤
        8 * K_Φ * max ‖R_A - R_D‖ ‖v_A - Ω‖ :=
      (norm_inner_le_norm _ _).trans (by
        rw [norm_neg]
        have h1' : ‖ω.gnsStarAlgHom O (v_A - Ω)‖ ≤ 2 * max ‖R_A - R_D‖ ‖v_A - Ω‖ :=
          ((ω.gnsStarAlgHom O).le_opNorm _).trans
            (mul_le_mul hpiO (le_max_right _ _) (norm_nonneg _) (by norm_num))
        exact (mul_le_mul h1' hRAΦ (norm_nonneg _) (mul_nonneg (by norm_num)
          (le_trans (norm_nonneg _) (le_max_right _ _)))).trans_eq (by ring))
    have ht2 : ‖⟪ω.gnsStarAlgHom O Ω, -(R_A (Φ₀ v_A) - R_D (Φ₀ Ω))⟫_ℂ‖ ≤
        6 * K_Φ * max ‖R_A - R_D‖ ‖v_A - Ω‖ :=
      (norm_inner_le_norm _ _).trans (by
        rw [norm_neg]
        have h1' : ‖ω.gnsStarAlgHom O Ω‖ ≤ 2 :=
          ((ω.gnsStarAlgHom O).le_opNorm Ω).trans (by rw [hΩ_norm, mul_one]; exact hpiO)
        exact (mul_le_mul h1' hlin_diff (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    have hmul := mul_le_mul_of_nonneg_left hmax_vev (show 0 ≤ 14 * K_Φ by positivity)
    have heq : 14 * K_Φ * (c_vev / (28 * K_Φ)) = c_vev / 2 := by field_simp [hKΦ_pos.ne']; ring
    linarith only [ht1, ht2, hmul, heq]
  have hmain_lb : c_vev / 2 ≤ (⟪ω.gnsStarAlgHom O v_A, -(R_A (Φ₀ v_A))⟫_ℂ).re := by
    have h := (abs_le.mp hlin_close).1; linarith only [h]
  have hOvA_norm : ‖ω.gnsStarAlgHom O v_A‖ ≤ 4 :=
    ((ω.gnsStarAlgHom O).le_opNorm v_A).trans
      ((mul_le_mul hpiO hvA_le2 (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have herr_bd : |(⟪ω.gnsStarAlgHom O v_A, err_Φ⟫_ℂ).re| ≤ 64 * δ ^ 2 * K_Φ ^ 2 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul hOvA_norm herr_norm (norm_nonneg _) (by norm_num)).trans_eq (by ring)))
  have hquad_bd : |(⟪w, ω.gnsStarAlgHom O w⟫_ℂ).re| ≤ 128 * δ ^ 2 * K_Φ ^ 2 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
      have h1' : ‖ω.gnsStarAlgHom O w‖ ≤ 2 * ‖w‖ :=
        ((ω.gnsStarAlgHom O).le_opNorm w).trans (mul_le_mul_of_nonneg_right hpiO (norm_nonneg w))
      calc ‖w‖ * ‖ω.gnsStarAlgHom O w‖ ≤ ‖w‖ * (2 * ‖w‖) :=
            mul_le_mul_of_nonneg_left h1' (norm_nonneg w)
        _ = 2 * ‖w‖ ^ 2 := by ring
        _ ≤ 2 * (8 * δ * K_Φ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) (by norm_num)
        _ = 128 * δ ^ 2 * K_Φ ^ 2 := by ring))
  have hlin_term : (⟪ω.gnsStarAlgHom O v_A, w⟫_ℂ).re =
      δ * (⟪ω.gnsStarAlgHom O v_A, -(R_A (Φ₀ v_A))⟫_ℂ).re +
        (⟪ω.gnsStarAlgHom O v_A, err_Φ⟫_ℂ).re := by
    change (⟪ω.gnsStarAlgHom O v_A, v_tot - v_A⟫_ℂ).re = _
    rw [hw_eq, inner_add_right, Complex.add_re]
    congr 1
    rw [← smul_neg, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hmul_c : 256 * δ ^ 2 * K_Φ ^ 2 < δ * c_vev := by
    calc 256 * δ ^ 2 * K_Φ ^ 2 = δ * (256 * δ * K_Φ ^ 2) := by ring
      _ < δ * c_vev := mul_lt_mul_of_pos_left hδ_vev hδ_pos
  have hmul_lb : δ * (c_vev / 2) ≤ δ * (⟪ω.gnsStarAlgHom O v_A, -(R_A (Φ₀ v_A))⟫_ℂ).re :=
    mul_le_mul_of_nonneg_left hmain_lb hδ_pos.le
  rw [hdecomp, hlin_term]
  linarith only [hmul_lb, (abs_le.mp herr_bd).1, (abs_le.mp hquad_bd).1, hmul_c]

private theorem clm_fluct_even_odd_conj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Γ R_D A' Ψ M : H →L[ℂ] H}
    (hΓ_sq : Γ.comp Γ = 1) (hΓ_RD : Γ.comp R_D = R_D.comp Γ)
    (hΓ_A : Γ.comp A' = A'.comp Γ) (hΓ_Ψ : Γ.comp Ψ = -(Ψ.comp Γ))
    (hM_L : M.comp (1 + (A' + Ψ).comp R_D) = 1) (hM_R : (1 + (A' + Ψ).comp R_D).comp M = 1) :
    let M_neg := (Γ.comp M).comp Γ
    M_neg.comp (1 + (A' - Ψ).comp R_D) = 1 ∧
    (1 + (A' - Ψ).comp R_D).comp M_neg = 1 ∧
    (Γ.comp (R_D.comp (Ring.inverse (1 + (A' + Ψ).comp R_D)))).comp Γ =
      R_D.comp (Ring.inverse (1 + (A' - Ψ).comp R_D)) := by
  intro M_neg
  have hΓ2 : Γ * Γ = 1 := hΓ_sq
  have hΓR : Γ * R_D = R_D * Γ := hΓ_RD
  have hΓA : Γ * A' = A' * Γ := hΓ_A
  have hΓΨ : Γ * Ψ = -(Ψ * Γ) := hΓ_Ψ
  have hML' : M * (1 + (A' + Ψ) * R_D) = 1 := hM_L
  have hMR' : (1 + (A' + Ψ) * R_D) * M = 1 := hM_R
  have hconj_mid : Γ * (1 + (A' + Ψ) * R_D) * Γ = 1 + (A' - Ψ) * R_D := by
    calc Γ * (1 + (A' + Ψ) * R_D) * Γ
        = Γ * Γ + (Γ * A') * (R_D * Γ) + (Γ * Ψ) * (R_D * Γ) := by noncomm_ring
      _ = 1 + (A' * Γ) * (Γ * R_D) + (-(Ψ * Γ)) * (Γ * R_D) := by rw [hΓ2, hΓA, hΓΨ, hΓR]
      _ = 1 + A' * (Γ * Γ) * R_D - Ψ * (Γ * Γ) * R_D := by noncomm_ring
      _ = 1 + (A' - Ψ) * R_D := by rw [hΓ2]; noncomm_ring
  have hMneg_L : M_neg.comp (1 + (A' - Ψ).comp R_D) = 1 := by
    change (Γ * M * Γ) * (1 + (A' - Ψ) * R_D) = 1
    rw [← hconj_mid]
    calc (Γ * M * Γ) * (Γ * (1 + (A' + Ψ) * R_D) * Γ)
        = Γ * M * (Γ * Γ) * (1 + (A' + Ψ) * R_D) * Γ := by simp only [mul_assoc]
      _ = Γ * (M * (1 + (A' + Ψ) * R_D)) * Γ := by rw [hΓ2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hML', mul_one, hΓ2]
  have hMneg_R : (1 + (A' - Ψ).comp R_D).comp M_neg = 1 := by
    change (1 + (A' - Ψ) * R_D) * (Γ * M * Γ) = 1
    rw [← hconj_mid]
    calc (Γ * (1 + (A' + Ψ) * R_D) * Γ) * (Γ * M * Γ)
        = Γ * (1 + (A' + Ψ) * R_D) * (Γ * Γ) * M * Γ := by simp only [mul_assoc]
      _ = Γ * ((1 + (A' + Ψ) * R_D) * M) * Γ := by rw [hΓ2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hMR', mul_one, hΓ2]
  have hR_conj : (Γ.comp (R_D.comp (Ring.inverse (1 + (A' + Ψ).comp R_D)))).comp Γ =
      R_D.comp (Ring.inverse (1 + (A' - Ψ).comp R_D)) := by
    rw [clm_fluct_eq_comp hM_L hM_R, clm_fluct_eq_comp hMneg_L hMneg_R]
    change Γ * (R_D * M) * Γ = R_D * (Γ * M * Γ)
    calc Γ * (R_D * M) * Γ = (Γ * R_D) * M * Γ := by simp only [mul_assoc]
      _ = (R_D * Γ) * M * Γ := by rw [hΓR]
      _ = R_D * (Γ * M * Γ) := by simp only [mul_assoc]
  exact ⟨hMneg_L, hMneg_R, hR_conj⟩

private theorem clm_fluct_odd_conj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Γ R_D Ψ M : H →L[ℂ] H}
    (hΓ_sq : Γ.comp Γ = 1) (hΓ_RD : Γ.comp R_D = R_D.comp Γ)
    (hΓ_Ψ : Γ.comp Ψ = -(Ψ.comp Γ))
    (hM_L : M.comp (1 + Ψ.comp R_D) = 1) (hM_R : (1 + Ψ.comp R_D).comp M = 1) :
    let M_neg := (Γ.comp M).comp Γ
    M_neg.comp (1 + (-Ψ).comp R_D) = 1 ∧
    (1 + (-Ψ).comp R_D).comp M_neg = 1 ∧
    (Γ.comp (R_D.comp (Ring.inverse (1 + Ψ.comp R_D)))).comp Γ =
      R_D.comp (Ring.inverse (1 + (-Ψ).comp R_D)) := by
  have h := clm_fluct_even_odd_conj (A' := 0) hΓ_sq hΓ_RD (by simp) hΓ_Ψ
    (by simpa using hM_L) (by simpa using hM_R)
  simpa using h

private theorem clm_fluct_odd_vev_neg {ω : A →ₚ[ℂ] ℂ} {O : A}
    {Γ R_pos R_neg : ω.GNS →L[ℂ] ω.GNS}
    (hΓ_sa : IsSelfAdjoint Γ) (hΓ_sq : Γ.comp Γ = 1) (hΓ_Ω : Γ (cycVec ω) = cycVec ω)
    (hconj : (Γ.comp R_pos).comp Γ = R_neg)
    (hΓ_O : Γ.comp (ω.gnsStarAlgHom O) = -((ω.gnsStarAlgHom O).comp Γ)) :
    let Ω := cycVec ω
    R_neg Ω = Γ (R_pos Ω) ∧
    ‖R_neg Ω‖ = ‖R_pos Ω‖ ∧
    ⟪R_neg Ω, R_neg Ω⟫_ℂ = ⟪R_pos Ω, R_pos Ω⟫_ℂ ∧
    (⟪R_neg Ω, R_neg Ω⟫_ℂ)⁻¹ * ⟪R_neg Ω, ω.gnsStarAlgHom O (R_neg Ω)⟫_ℂ =
      -((⟪R_pos Ω, R_pos Ω⟫_ℂ)⁻¹ * ⟪R_pos Ω, ω.gnsStarAlgHom O (R_pos Ω)⟫_ℂ) := by
  intro Ω
  have hvec : R_neg Ω = Γ (R_pos Ω) := by
    have hΓ_Ω' : Γ Ω = Ω := hΓ_Ω
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S Ω) hconj
    simpa only [ContinuousLinearMap.comp_apply, hΓ_Ω'] using h.symm
  have hU1 : (star Γ).comp Γ = 1 := by rw [hΓ_sa.star_eq]; exact hΓ_sq
  have hnorm : ‖R_neg Ω‖ = ‖R_pos Ω‖ := by rw [hvec]; exact clm_unitary_iso hU1 _
  have hself : ⟪R_neg Ω, R_neg Ω⟫_ℂ = ⟪R_pos Ω, R_pos Ω⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm]
  have hodd : ⟪R_neg Ω, ω.gnsStarAlgHom O (R_neg Ω)⟫_ℂ =
      -⟪R_pos Ω, ω.gnsStarAlgHom O (R_pos Ω)⟫_ℂ := by
    rw [hvec, ← sa_inner_right hΓ_sa]
    have h1 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (Γ (R_pos Ω))) hΓ_O
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at h1
    have h2 : Γ (Γ (R_pos Ω)) = R_pos Ω := by
      have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (R_pos Ω)) hΓ_sq
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using h
    rw [h1, h2, inner_neg_right]
  refine ⟨hvec, hnorm, hself, ?_⟩
  rw [hself, hodd, mul_neg]

private theorem fluctPureHiggs_norm_lb {ω : A →ₚ[ℂ] ℂ}
    {Q₀₀ R_D Φ₀ M_pos : ω.GNS →L[ℂ] ω.GNS} {μ₁₁ δ : ℝ}
    (hω1 : ω 1 = 1) (hRD_sa : IsSelfAdjoint R_D) (hRD_Ω : R_D (cycVec ω) = cycVec ω)
    (hRD_norm : ‖R_D‖ = 1) (hQ00_spec : ∀ ξ : ω.GNS, ⟪cycVec ω, Q₀₀ ξ⟫_ℂ = ⟪cycVec ω, ξ⟫_ℂ)
    (hΦ₀_sa : IsSelfAdjoint Φ₀) (hQ00_Φ₀ : Q₀₀ (Φ₀ (cycVec ω)) = 0)
    (hRD_Φ₀ : R_D (Φ₀ (cycVec ω)) = ((μ₁₁ : ℝ) : ℂ) • Φ₀ (cycVec ω))
    (hδ_pos : 0 < δ) (hδ_sq : 4 * δ * (‖Φ₀‖ + 1) ^ 3 ≤ μ₁₁ * ‖Φ₀ (cycVec ω)‖ ^ 2)
    (hMpos_norm : ‖M_pos‖ ≤ 2)
    (hMpos_L : M_pos.comp (1 + (((δ : ℝ) : ℂ) • Φ₀).comp R_D) = 1)
    (hMpos_R : (1 + (((δ : ℝ) : ℂ) • Φ₀).comp R_D).comp M_pos = 1) :
    let Ω := cycVec ω
    let Φ := ((δ : ℝ) : ℂ) • Φ₀
    let R_pos := R_D.comp (Ring.inverse (1 + Φ.comp R_D))
    1 + δ ^ 2 * (μ₁₁ * ‖Φ₀ Ω‖ ^ 2) ≤ ‖R_pos Ω‖ ^ 2 := by
  intro Ω Φ R_pos
  let K_Φ : ℝ := ‖Φ₀‖ + 1
  have hKΦ_pos : 0 < K_Φ := by dsimp only [K_Φ]; linarith [norm_nonneg Φ₀]
  have hRD_Ω' : R_D Ω = Ω := hRD_Ω
  have hΦ_sa : IsSelfAdjoint Φ := by
    dsimp only [Φ]; change star (((δ : ℝ) : ℂ) • Φ₀) = ((δ : ℝ) : ℂ) • Φ₀
    rw [star_smul, hΦ₀_sa.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hΦ_norm : ‖Φ‖ ≤ δ * K_Φ := by
    dsimp only [Φ, K_Φ]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
  have hres_r : R_pos - R_D = -((R_D.comp Φ).comp R_pos) :=
    (clm_fluct_second_resolvent hRD_sa hΦ_sa hMpos_L hMpos_R).1
  have hRpos_norm : ‖R_pos‖ ≤ 2 := by
    dsimp only [R_pos]
    rw [clm_fluct_eq_comp hMpos_L hMpos_R]
    exact (ContinuousLinearMap.opNorm_comp_le R_D M_pos).trans
      (by rw [hRD_norm, one_mul]; exact hMpos_norm)
  have hΩ_norm : ‖Ω‖ = 1 := cycVec_norm_one ω hω1
  have hRpos_3 : R_pos =
      R_D - (R_D.comp Φ).comp R_D + ((R_D.comp Φ).comp (R_D.comp Φ)).comp R_D -
        (((R_D.comp Φ).comp (R_D.comp Φ)).comp (R_D.comp Φ)).comp R_pos := by
    have hr : R_pos = R_D - R_D * Φ * R_pos := by
      have h := sub_eq_iff_eq_add.mp hres_r
      change R_pos = -(R_D * Φ * R_pos) + R_D at h
      conv_lhs => rw [h]
      abel
    change R_pos = R_D - R_D * Φ * R_D + R_D * Φ * (R_D * Φ) * R_D -
      R_D * Φ * (R_D * Φ) * (R_D * Φ) * R_pos
    calc R_pos = R_D - R_D * Φ * R_pos := hr
      _ = R_D - R_D * Φ * (R_D - R_D * Φ * R_pos) := by conv_lhs => rw [hr]
      _ = R_D - R_D * Φ * R_D + R_D * Φ * R_D * Φ * R_pos := by noncomm_ring
      _ = R_D - R_D * Φ * R_D + R_D * Φ * R_D * Φ * (R_D - R_D * Φ * R_pos) := by
            conv_lhs => rw [hr]
      _ = R_D - R_D * Φ * R_D + R_D * Φ * (R_D * Φ) * R_D -
            R_D * Φ * (R_D * Φ) * (R_D * Φ) * R_pos := by noncomm_ring
  let v1 : ω.GNS := -(R_D (Φ Ω))
  let v2 : ω.GNS := R_D (Φ (R_D (Φ Ω)))
  let err3 : ω.GNS := -(R_D (Φ (R_D (Φ (R_D (Φ (R_pos Ω)))))))
  have hv_split : R_pos Ω = Ω + (v1 + v2 + err3) := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S Ω) hRpos_3
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, hRD_Ω'] at h
    conv_lhs => rw [h]
    dsimp only [v1, v2, err3]; abel
  have hΩ_v1 : ⟪Ω, v1⟫_ℂ = 0 := by
    dsimp only [v1]
    rw [inner_neg_right, sa_inner_right hRD_sa, hRD_Ω', ← hQ00_spec (Φ Ω)]
    dsimp only [Φ]; rw [smul_apply, map_smul, hQ00_Φ₀, smul_zero, inner_zero_right, neg_zero]
  have hΩ_v2 : (⟪Ω, v2⟫_ℂ).re = δ ^ 2 * (μ₁₁ * ‖Φ₀ Ω‖ ^ 2) := by
    dsimp only [v2]
    have h1' : ⟪Ω, R_D (Φ (R_D (Φ Ω)))⟫_ℂ = ⟪Φ Ω, R_D (Φ Ω)⟫_ℂ := by
      rw [sa_inner_right hRD_sa, hRD_Ω', sa_inner_right hΦ_sa]
    rw [h1']; dsimp only [Φ]
    rw [smul_apply, map_smul, hRD_Φ₀, inner_smul_left, inner_smul_right, inner_smul_right,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.coe_algebraMap,
      ← Complex.ofReal_pow, zero_mul, sub_zero]
    ring
  have herr3_norm : ‖err3‖ ≤ 2 * δ ^ 3 * K_Φ ^ 3 := by
    dsimp only [err3]; rw [norm_neg]
    have hstep : ∀ z : ω.GNS, ‖R_D (Φ z)‖ ≤ δ * K_Φ * ‖z‖ := fun z ↦
      (R_D.le_opNorm _).trans (by
        rw [hRD_norm, one_mul]
        exact (Φ.le_opNorm z).trans (mul_le_mul_of_nonneg_right hΦ_norm (norm_nonneg z)))
    have hRposΩ : ‖R_pos Ω‖ ≤ 2 :=
      (R_pos.le_opNorm Ω).trans (by rw [hΩ_norm, mul_one]; exact hRpos_norm)
    have h1' := hstep (R_pos Ω)
    have h2' := (hstep _).trans (mul_le_mul_of_nonneg_left h1' (by positivity))
    have h3' := (hstep _).trans (mul_le_mul_of_nonneg_left h2' (by positivity))
    calc ‖R_D (Φ (R_D (Φ (R_D (Φ (R_pos Ω))))))‖
        ≤ δ * K_Φ * (δ * K_Φ * (δ * K_Φ * ‖R_pos Ω‖)) := h3'
      _ ≤ δ * K_Φ * (δ * K_Φ * (δ * K_Φ * 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hRposΩ (by positivity)) (by positivity)) (by positivity)
      _ = 2 * δ ^ 3 * K_Φ ^ 3 := by ring
  have hΩ_err3 : |(⟪Ω, err3⟫_ℂ).re| ≤ 2 * δ ^ 3 * K_Φ ^ 3 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm Ω err3).trans
      (by rw [hΩ_norm, one_mul]; exact herr3_norm))
  let w := v1 + v2 + err3
  have hsq : ‖R_pos Ω‖ ^ 2 = 1 + 2 * (⟪Ω, w⟫_ℂ).re + ‖w‖ ^ 2 := by
    have hre := congrArg Complex.re
      (show ⟪R_pos Ω, R_pos Ω⟫_ℂ = ⟪Ω + w, Ω + w⟫_ℂ by rw [hv_split])
    rw [inner_add_left, inner_add_right Ω Ω w, inner_add_right w Ω w, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hΩ_norm,
      show ⟪w, Ω⟫_ℂ = starRingEnd ℂ ⟪Ω, w⟫_ℂ from (inner_conj_symm w Ω).symm] at hre
    simp only [Complex.add_re, Complex.conj_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re, one_pow] at hre
    linarith only [hre]
  have hΩw : (⟪Ω, w⟫_ℂ).re = δ ^ 2 * (μ₁₁ * ‖Φ₀ Ω‖ ^ 2) + (⟪Ω, err3⟫_ℂ).re := by
    dsimp only [w]
    rw [inner_add_right, inner_add_right, hΩ_v1, zero_add, Complex.add_re, hΩ_v2]
  have herr_le : 4 * δ ^ 3 * K_Φ ^ 3 ≤ δ ^ 2 * (μ₁₁ * ‖Φ₀ Ω‖ ^ 2) := by
    calc 4 * δ ^ 3 * K_Φ ^ 3 = δ ^ 2 * (4 * δ * K_Φ ^ 3) := by ring
      _ ≤ δ ^ 2 * (μ₁₁ * ‖Φ₀ Ω‖ ^ 2) := mul_le_mul_of_nonneg_left hδ_sq (sq_nonneg δ)
  have h1' := (abs_le.mp hΩ_err3).1
  nlinarith only [hsq, hΩw, herr_le, h1', sq_nonneg ‖w‖]

private theorem fluctPureHiggs_vev_pos [Nontrivial A] {s₁ : A} {ω : A →ₚ[ℂ] ℂ}
    {R_D Φ₀ M_pos : ω.GNS →L[ℂ] ω.GNS} {δ : ℝ}
    (h1 : star s₁ * s₁ = 1) (hω1 : ω 1 = 1)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hω_odd0 : ⟪cycVec ω, ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω)⟫_ℂ = 0)
    (hΦ₀_sa : IsSelfAdjoint Φ₀) (hδ_pos : 0 < δ)
    (hδ_vev : 8 * δ * (‖Φ₀‖ + 1) ^ 2 <
      (⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re)
    (hMpos_norm : ‖M_pos‖ ≤ 2)
    (hMpos_L : M_pos.comp (1 + (((δ : ℝ) : ℂ) • Φ₀).comp R_D) = 1)
    (hMpos_R : (1 + (((δ : ℝ) : ℂ) • Φ₀).comp R_D).comp M_pos = 1)
    (hRposΩ_ne0 : (R_D.comp (Ring.inverse (1 + (((δ : ℝ) : ℂ) • Φ₀).comp R_D))) (cycVec ω) ≠ 0) :
    let Ω := cycVec ω
    let Φ := ((δ : ℝ) : ℂ) • Φ₀
    let R_pos := R_D.comp (Ring.inverse (1 + Φ.comp R_D))
    0 < ((⟪R_pos Ω, R_pos Ω⟫_ℂ)⁻¹ *
      ⟪R_pos Ω, ω.gnsStarAlgHom (s₁ + star s₁) (R_pos Ω)⟫_ℂ).re := by
  intro Ω Φ R_pos
  let K_Φ : ℝ := ‖Φ₀‖ + 1
  have hKΦ_pos : 0 < K_Φ := by dsimp only [K_Φ]; linarith [norm_nonneg Φ₀]
  have hRD_Ω' : R_D Ω = Ω := hRD_Ω
  have hΩ_norm : ‖Ω‖ = 1 := cycVec_norm_one ω hω1
  have hΦ_sa : IsSelfAdjoint Φ := by
    dsimp only [Φ]; change star (((δ : ℝ) : ℂ) • Φ₀) = ((δ : ℝ) : ℂ) • Φ₀
    rw [star_smul, hΦ₀_sa.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hΦ_norm : ‖Φ‖ ≤ δ * K_Φ := by
    dsimp only [Φ, K_Φ]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
  rcases clm_fluct_second_resolvent hRD_sa hΦ_sa hMpos_L hMpos_R with ⟨hres_r, hres_l⟩
  have hres_r' : R_pos - R_D = -((R_D.comp Φ).comp R_pos) := hres_r
  have hres_l' : R_pos - R_D = -((R_pos.comp Φ).comp R_D) := hres_l
  have hRpos_norm : ‖R_pos‖ ≤ 2 := by
    dsimp only [R_pos]
    rw [clm_fluct_eq_comp hMpos_L hMpos_R]
    exact (ContinuousLinearMap.opNorm_comp_le R_D M_pos).trans
      (by rw [hRD_norm, one_mul]; exact hMpos_norm)
  have hRpos_2 :
      R_pos = R_D - (R_D.comp Φ).comp R_D + ((R_D.comp Φ).comp R_pos).comp (Φ.comp R_D) :=
    clm_fluct_expand hres_r' hres_l'
  let w2 : ω.GNS := R_pos Ω - Ω
  let err2 : ω.GNS := R_D (Φ (R_pos (Φ Ω)))
  have hw2_eq : w2 = -(R_D (Φ Ω)) + err2 := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S Ω) hRpos_2
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, hRD_Ω'] at h
    dsimp only [w2, err2]; rw [h]; abel
  have hw2_norm : ‖w2‖ ≤ 2 * δ * K_Φ := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S Ω) hres_l'
    simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply, hRD_Ω'] at h
    change w2 = -(R_pos (Φ Ω)) at h
    rw [h, norm_neg]
    calc ‖R_pos (Φ Ω)‖ ≤ ‖R_pos‖ * (‖Φ‖ * ‖Ω‖) :=
          (R_pos.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Φ.le_opNorm Ω) (norm_nonneg _))
      _ ≤ 2 * (δ * K_Φ * 1) := by
          rw [hΩ_norm]
          exact mul_le_mul hRpos_norm (mul_le_mul_of_nonneg_right hΦ_norm zero_le_one)
            (by positivity) (by norm_num)
      _ = 2 * δ * K_Φ := by ring
  have herr2_norm : ‖err2‖ ≤ 2 * δ ^ 2 * K_Φ ^ 2 := by
    dsimp only [err2]
    have h1' : ‖Φ Ω‖ ≤ δ * K_Φ :=
      (Φ.le_opNorm Ω).trans (by rw [hΩ_norm, mul_one]; exact hΦ_norm)
    have h2' : ‖R_pos (Φ Ω)‖ ≤ 2 * (δ * K_Φ) :=
      (R_pos.le_opNorm _).trans (mul_le_mul hRpos_norm h1' (norm_nonneg _) (by norm_num))
    have h3' : ‖Φ (R_pos (Φ Ω))‖ ≤ (δ * K_Φ) * (2 * (δ * K_Φ)) :=
      (Φ.le_opNorm _).trans (mul_le_mul hΦ_norm h2' (norm_nonneg _) (by positivity))
    calc ‖R_D (Φ (R_pos (Φ Ω)))‖ ≤ ‖R_D‖ * ‖Φ (R_pos (Φ Ω))‖ := R_D.le_opNorm _
      _ = ‖Φ (R_pos (Φ Ω))‖ := by rw [hRD_norm, one_mul]
      _ ≤ (δ * K_Φ) * (2 * (δ * K_Φ)) := h3'
      _ = 2 * δ ^ 2 * K_Φ ^ 2 := by ring
  have hs1_norm : ‖s₁‖ = 1 := by
    have hsq : ‖s₁‖ * ‖s₁‖ = 1 := by rw [← CStarRing.norm_star_mul_self, h1, norm_one]
    nlinarith only [hsq, norm_nonneg s₁]
  have hO_norm : ‖s₁ + star s₁‖ ≤ 2 :=
    (norm_add_le s₁ (star s₁)).trans (by rw [norm_star, hs1_norm]; norm_num)
  have hO_sa : IsSelfAdjoint (s₁ + star s₁) := by
    change star (s₁ + star s₁) = s₁ + star s₁; rw [star_add, star_star, add_comm]
  have hpiO : ‖ω.gnsStarAlgHom (s₁ + star s₁)‖ ≤ 2 :=
    (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom _).trans hO_norm
  have hden : ⟪R_pos Ω, R_pos Ω⟫_ℂ = ((‖R_pos Ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [hden, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  refine mul_pos (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hRposΩ_ne0))) ?_
  have hdecomp : (⟪R_pos Ω, ω.gnsStarAlgHom (s₁ + star s₁) (R_pos Ω)⟫_ℂ).re =
      2 * (⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, w2⟫_ℂ).re +
        (⟪w2, ω.gnsStarAlgHom (s₁ + star s₁) w2⟫_ℂ).re := by
    have hv : R_pos Ω = Ω + w2 := by dsimp only [w2]; abel
    rw [hv, map_add, inner_add_left, inner_add_right, inner_add_right, hω_odd0, zero_add]
    have h0w : ⟪Ω, ω.gnsStarAlgHom (s₁ + star s₁) w2⟫_ℂ =
        ⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, w2⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, hO_sa.star_eq]
    have hw0 : ⟪w2, ω.gnsStarAlgHom (s₁ + star s₁) Ω⟫_ℂ =
        starRingEnd ℂ ⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, w2⟫_ℂ := (inner_conj_symm w2 _).symm
    rw [h0w, hw0, Complex.add_re, Complex.add_re, Complex.conj_re]; ring
  have hlin : (⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, w2⟫_ℂ).re =
      δ * (⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, -(R_D (Φ₀ Ω))⟫_ℂ).re +
        (⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, err2⟫_ℂ).re := by
    rw [hw2_eq, inner_add_right, Complex.add_re]; congr 1
    have hΦ_neg : -(R_D (Φ Ω)) = ((δ : ℝ) : ℂ) • (-(R_D (Φ₀ Ω))) := by
      dsimp only [Φ]; rw [smul_apply, map_smul, smul_neg]
    rw [hΦ_neg, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hOΩ_norm : ‖ω.gnsStarAlgHom (s₁ + star s₁) Ω‖ ≤ 2 :=
    ((ω.gnsStarAlgHom _).le_opNorm Ω).trans (by rw [hΩ_norm, mul_one]; exact hpiO)
  have herr_bd : |(⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, err2⟫_ℂ).re| ≤ 4 * δ ^ 2 * K_Φ ^ 2 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul hOΩ_norm herr2_norm (norm_nonneg _) (by norm_num)).trans_eq (by ring)))
  have hquad_bd : |(⟪w2, ω.gnsStarAlgHom (s₁ + star s₁) w2⟫_ℂ).re| ≤ 8 * δ ^ 2 * K_Φ ^ 2 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
      have hOw : ‖ω.gnsStarAlgHom (s₁ + star s₁) w2‖ ≤ 2 * ‖w2‖ :=
        ((ω.gnsStarAlgHom _).le_opNorm w2).trans (mul_le_mul_of_nonneg_right hpiO (norm_nonneg w2))
      calc ‖w2‖ * ‖ω.gnsStarAlgHom (s₁ + star s₁) w2‖ ≤ ‖w2‖ * (2 * ‖w2‖) :=
            mul_le_mul_of_nonneg_left hOw (norm_nonneg w2)
        _ = 2 * ‖w2‖ ^ 2 := by ring
        _ ≤ 2 * (2 * δ * K_Φ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w2) hw2_norm 2) (by norm_num)
        _ = 8 * δ ^ 2 * K_Φ ^ 2 := by ring))
  have hmul : 16 * δ ^ 2 * K_Φ ^ 2 <
      2 * (δ * (⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, -(R_D (Φ₀ Ω))⟫_ℂ).re) := by
    have h := mul_lt_mul_of_pos_left hδ_vev hδ_pos
    linarith only [h]
  rw [hdecomp, hlin]
  linarith only [hmul, (abs_le.mp herr_bd).1, (abs_le.mp hquad_bd).1]

private theorem fluctPureHiggs_at [Nontrivial A] {s₁ : A} {ω : A →ₚ[ℂ] ℂ}
    {Q₀₀ Q₁₁ Q₁m₁ R_D Γ Φ₀ : ω.GNS →L[ℂ] ω.GNS} {μ₁₁ δ : ℝ}
    (h1 : star s₁ * s₁ = 1) (hω1 : ω 1 = 1)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hQ00_spec : ∀ ξ : ω.GNS, ⟪cycVec ω, Q₀₀ ξ⟫_ℂ = ⟪cycVec ω, ξ⟫_ℂ)
    (hΓ_sa : IsSelfAdjoint Γ) (hΓ_sq : Γ.comp Γ = 1) (hΓ_RD : Γ.comp R_D = R_D.comp Γ)
    (hΓ_Ω : Γ (cycVec ω) = cycVec ω)
    (hΓ_O : Γ.comp (ω.gnsStarAlgHom (s₁ + star s₁)) =
      -((ω.gnsStarAlgHom (s₁ + star s₁)).comp Γ))
    (hω_odd0 : ⟪cycVec ω, ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω)⟫_ℂ = 0)
    (hΦ₀_sa : IsSelfAdjoint Φ₀) (hΓ_Φ₀ : Γ.comp Φ₀ = -(Φ₀.comp Γ))
    (hQ00_Φ₀ : Q₀₀ (Φ₀ (cycVec ω)) = 0)
    (hΦ₀_split : Φ₀ (cycVec ω) = Q₁₁ (Φ₀ (cycVec ω)) + Q₁m₁ (Φ₀ (cycVec ω)))
    (hRD_Φ₀ : R_D (Φ₀ (cycVec ω)) = ((μ₁₁ : ℝ) : ℂ) • Φ₀ (cycVec ω))
    (hQ11_Φ₀_ne : Q₁₁ (Φ₀ (cycVec ω)) ≠ 0) (hQ1m1_Φ₀_ne : Q₁m₁ (Φ₀ (cycVec ω)) ≠ 0)
    (hμ11_pos : 0 < μ₁₁)
    (hδ_pos : 0 < δ)
    (hδ_half : δ * (‖Φ₀‖ + 1) ≤ 1 / 2)
    (hδ_sq : 4 * δ * (‖Φ₀‖ + 1) ^ 3 ≤ μ₁₁ * ‖Φ₀ (cycVec ω)‖ ^ 2)
    (hδ_vev : 8 * δ * (‖Φ₀‖ + 1) ^ 2 <
      (⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re) :
    let Ω := cycVec ω
    let Φ := ((δ : ℝ) : ℂ) • Φ₀
    let R_pos := R_D.comp (Ring.inverse (1 + Φ.comp R_D))
    let R_neg := R_D.comp (Ring.inverse (1 + (-Φ).comp R_D))
    ∃ (M_pos M_neg : ω.GNS →L[ℂ] ω.GNS),
      IsSelfAdjoint Φ ∧ Γ.comp Φ = -(Φ.comp Γ) ∧
      Q₀₀ (Φ Ω) = 0 ∧ Φ Ω = Q₁₁ (Φ Ω) + Q₁m₁ (Φ Ω) ∧ Q₁₁ (Φ Ω) ≠ 0 ∧ Q₁m₁ (Φ Ω) ≠ 0 ∧
      M_pos.comp (1 + Φ.comp R_D) = 1 ∧ (1 + Φ.comp R_D).comp M_pos = 1 ∧
      M_neg.comp (1 + (-Φ).comp R_D) = 1 ∧ (1 + (-Φ).comp R_D).comp M_neg = 1 ∧
      IsSelfAdjoint R_pos ∧ Function.Injective R_pos ∧
      IsSelfAdjoint R_neg ∧ Function.Injective R_neg ∧
      (Γ.comp R_pos).comp Γ = R_neg ∧
      1 + δ ^ 2 * (μ₁₁ * ‖Φ₀ Ω‖ ^ 2) ≤ ‖R_pos Ω‖ ^ 2 ∧
      ‖R_neg Ω‖ = ‖R_pos Ω‖ ∧
      (⟪R_pos Ω, R_pos Ω⟫_ℂ)⁻¹ * ⟪R_pos Ω, ω.gnsStarAlgHom 1 (R_pos Ω)⟫_ℂ = 1 ∧
      (⟪R_neg Ω, R_neg Ω⟫_ℂ)⁻¹ * ⟪R_neg Ω, ω.gnsStarAlgHom 1 (R_neg Ω)⟫_ℂ = 1 ∧
      (⟪R_pos Ω, R_pos Ω⟫_ℂ)⁻¹ * ⟪R_pos Ω, ω.gnsStarAlgHom (s₁ + star s₁) (R_pos Ω)⟫_ℂ =
        -((⟪R_neg Ω, R_neg Ω⟫_ℂ)⁻¹ * ⟪R_neg Ω, ω.gnsStarAlgHom (s₁ + star s₁) (R_neg Ω)⟫_ℂ) ∧
      0 < ((⟪R_pos Ω, R_pos Ω⟫_ℂ)⁻¹ * ⟪R_pos Ω, ω.gnsStarAlgHom (s₁ + star s₁) (R_pos Ω)⟫_ℂ).re ∧
      ((⟪R_neg Ω, R_neg Ω⟫_ℂ)⁻¹ *
        ⟪R_neg Ω, ω.gnsStarAlgHom (s₁ + star s₁) (R_neg Ω)⟫_ℂ).re < 0 := by
  intro Ω Φ R_pos R_neg
  have hΦ_sa : IsSelfAdjoint Φ := by
    dsimp only [Φ]; change star (((δ : ℝ) : ℂ) • Φ₀) = ((δ : ℝ) : ℂ) • Φ₀
    rw [star_smul, hΦ₀_sa.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hΓ_Φ : Γ.comp Φ = -(Φ.comp Γ) := by
    dsimp only [Φ]; rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hΓ_Φ₀,
      smul_neg]
  have hΦ_norm : ‖Φ‖ ≤ δ * (‖Φ₀‖ + 1) := by
    dsimp only [Φ]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
  have hΦRD_norm : ‖Φ.comp R_D‖ ≤ 1 / 2 :=
    (ContinuousLinearMap.opNorm_comp_le Φ R_D).trans
      (by rw [hRD_norm, mul_one]; exact hΦ_norm.trans hδ_half)
  rcases clm_neumann_inv_of_norm_le_half hΦRD_norm with ⟨M_pos, hMpos_norm, hMpos_L, hMpos_R⟩
  rcases clm_fluct_odd_conj hΓ_sq hΓ_RD hΓ_Φ hMpos_L hMpos_R with ⟨hMneg_L, hMneg_R, hR_conj⟩
  let M_neg : ω.GNS →L[ℂ] ω.GNS := (Γ.comp M_pos).comp Γ
  have hRpos_sa : IsSelfAdjoint R_pos := clm_fluct_sa hRD_sa hΦ_sa hMpos_L hMpos_R
  have hRpos_inj : Function.Injective R_pos := clm_fluct_inj hRD_inj hMpos_L hMpos_R
  have hRneg_sa : IsSelfAdjoint R_neg := clm_fluct_sa hRD_sa hΦ_sa.neg hMneg_L hMneg_R
  have hRneg_inj : Function.Injective R_neg := clm_fluct_inj hRD_inj hMneg_L hMneg_R
  have hnorm_lb : 1 + δ ^ 2 * (μ₁₁ * ‖Φ₀ Ω‖ ^ 2) ≤ ‖R_pos Ω‖ ^ 2 :=
    fluctPureHiggs_norm_lb hω1 hRD_sa hRD_Ω hRD_norm hQ00_spec hΦ₀_sa hQ00_Φ₀ hRD_Φ₀
      hδ_pos hδ_sq hMpos_norm hMpos_L hMpos_R
  have hRposΩ_ne0 : R_pos Ω ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_lb
    have hnn : 0 ≤ δ ^ 2 * (μ₁₁ * ‖Φ₀ Ω‖ ^ 2) := by positivity
    linarith only [hnorm_lb, hnn]
  rcases clm_fluct_odd_vev_neg hΓ_sa hΓ_sq hΓ_Ω hR_conj hΓ_O with
    ⟨_, hnorm_neg, _, hvev_neg⟩
  have hRnegΩ_ne0 : R_neg Ω ≠ 0 := fun h0 ↦
    hRposΩ_ne0 (norm_eq_zero.mp (by rw [← hnorm_neg, h0, norm_zero]))
  have h1_pos : (⟪R_pos Ω, R_pos Ω⟫_ℂ)⁻¹ * ⟪R_pos Ω, ω.gnsStarAlgHom 1 (R_pos Ω)⟫_ℂ = 1 := by
    rw [map_one, one_apply_eq_self]; exact inv_mul_cancel₀ (inner_self_ne_zero.mpr hRposΩ_ne0)
  have h1_neg : (⟪R_neg Ω, R_neg Ω⟫_ℂ)⁻¹ * ⟪R_neg Ω, ω.gnsStarAlgHom 1 (R_neg Ω)⟫_ℂ = 1 := by
    rw [map_one, one_apply_eq_self]; exact inv_mul_cancel₀ (inner_self_ne_zero.mpr hRnegΩ_ne0)
  have hvev_pos :
      0 < ((⟪R_pos Ω, R_pos Ω⟫_ℂ)⁻¹ * ⟪R_pos Ω, ω.gnsStarAlgHom (s₁ + star s₁) (R_pos Ω)⟫_ℂ).re :=
    fluctPureHiggs_vev_pos h1 hω1 hRD_sa hRD_Ω hRD_norm hω_odd0 hΦ₀_sa hδ_pos hδ_vev
      hMpos_norm hMpos_L hMpos_R hRposΩ_ne0
  have hvev_neg_lt :
      ((⟪R_neg Ω, R_neg Ω⟫_ℂ)⁻¹ *
        ⟪R_neg Ω, ω.gnsStarAlgHom (s₁ + star s₁) (R_neg Ω)⟫_ℂ).re < 0 := by
    rw [hvev_neg, Complex.neg_re]; linarith only [hvev_pos]
  have hQ00_Φ : Q₀₀ (Φ Ω) = 0 := by dsimp only [Φ]; rw [smul_apply, map_smul, hQ00_Φ₀, smul_zero]
  have hΦ_split : Φ Ω = Q₁₁ (Φ Ω) + Q₁m₁ (Φ Ω) := by
    dsimp only [Φ]; rw [smul_apply, map_smul, map_smul, ← smul_add, ← hΦ₀_split]
  have hQ11_Φ_ne : Q₁₁ (Φ Ω) ≠ 0 := by
    dsimp only [Φ]; rw [smul_apply, map_smul]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hδ_pos.ne') hQ11_Φ₀_ne
  have hQ1m1_Φ_ne : Q₁m₁ (Φ Ω) ≠ 0 := by
    dsimp only [Φ]; rw [smul_apply, map_smul]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hδ_pos.ne') hQ1m1_Φ₀_ne
  exact ⟨M_pos, M_neg, hΦ_sa, hΓ_Φ, hQ00_Φ, hΦ_split, hQ11_Φ_ne, hQ1m1_Φ_ne,
    hMpos_L, hMpos_R, hMneg_L, hMneg_R, hRpos_sa, hRpos_inj, hRneg_sa, hRneg_inj,
    hR_conj, hnorm_lb, hnorm_neg, h1_pos, h1_neg, by rw [hvev_neg, neg_neg],
    hvev_pos, hvev_neg_lt⟩

private theorem fluctPureHiggs_ssb_family [Nontrivial A] {s₁ : A} {ω : A →ₚ[ℂ] ℂ}
    {Q₀₀ Q₁₁ Q₁m₁ R_D Γ Φ₀ : ω.GNS →L[ℂ] ω.GNS} {μ₁₁ δ_cap : ℝ}
    (h1 : star s₁ * s₁ = 1) (hω1 : ω 1 = 1)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hQ00_spec : ∀ ξ : ω.GNS, ⟪cycVec ω, Q₀₀ ξ⟫_ℂ = ⟪cycVec ω, ξ⟫_ℂ)
    (hΓ_sa : IsSelfAdjoint Γ) (hΓ_sq : Γ.comp Γ = 1) (hΓ_RD : Γ.comp R_D = R_D.comp Γ)
    (hΓ_Ω : Γ (cycVec ω) = cycVec ω)
    (hΓ_O : Γ.comp (ω.gnsStarAlgHom (s₁ + star s₁)) =
      -((ω.gnsStarAlgHom (s₁ + star s₁)).comp Γ))
    (hω_odd0 : ⟪cycVec ω, ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω)⟫_ℂ = 0)
    (hΦ₀_sa : IsSelfAdjoint Φ₀) (hΓ_Φ₀ : Γ.comp Φ₀ = -(Φ₀.comp Γ))
    (hQ00_Φ₀ : Q₀₀ (Φ₀ (cycVec ω)) = 0)
    (hΦ₀_split : Φ₀ (cycVec ω) = Q₁₁ (Φ₀ (cycVec ω)) + Q₁m₁ (Φ₀ (cycVec ω)))
    (hRD_Φ₀ : R_D (Φ₀ (cycVec ω)) = ((μ₁₁ : ℝ) : ℂ) • Φ₀ (cycVec ω))
    (hQ11_Φ₀_ne : Q₁₁ (Φ₀ (cycVec ω)) ≠ 0) (hQ1m1_Φ₀_ne : Q₁m₁ (Φ₀ (cycVec ω)) ≠ 0)
    (hΦ₀Ω_ne : Φ₀ (cycVec ω) ≠ 0)
    (hμ11_pos : 0 < μ₁₁)
    (hvev_pos : 0 < (⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re)
    (hδ_cap_pos : 0 < δ_cap) :
    let Ω := cycVec ω
    let fl : (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) :=
      fun Ψ ↦ R_D.comp (Ring.inverse (1 + Ψ.comp R_D))
    let ev : ω.GNS → A → ℂ := fun v a ↦ (⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom a v⟫_ℂ
    ∃ s_max : A, s_max ≠ 0 ∧
      ∀ s_v : A, s_v ≠ 0 → ‖s_v‖ ≤ ‖s_max‖ →
        ∃ (δ₀ : ℝ) (M_pos M_neg : ω.GNS →L[ℂ] ω.GNS),
          0 < δ₀ ∧ δ₀ ≤ δ_cap ∧
          let Φ := ((δ₀ : ℝ) : ℂ) • Φ₀
          let R_pos := fl Φ
          let R_neg := fl (-Φ)
          IsSelfAdjoint Φ ∧ Γ.comp Φ = -(Φ.comp Γ) ∧
          Q₀₀ (Φ Ω) = 0 ∧ Φ Ω = Q₁₁ (Φ Ω) + Q₁m₁ (Φ Ω) ∧ Q₁₁ (Φ Ω) ≠ 0 ∧ Q₁m₁ (Φ Ω) ≠ 0 ∧
          M_pos.comp (1 + Φ.comp R_D) = 1 ∧ (1 + Φ.comp R_D).comp M_pos = 1 ∧
          M_neg.comp (1 + (-Φ).comp R_D) = 1 ∧ (1 + (-Φ).comp R_D).comp M_neg = 1 ∧
          IsSelfAdjoint R_pos ∧ Function.Injective R_pos ∧
          IsSelfAdjoint R_neg ∧ Function.Injective R_neg ∧
          (Γ.comp R_pos).comp Γ = R_neg ∧
          ‖R_pos Ω‖ * ‖R_pos Ω‖ = 1 + ‖s_v‖ ∧
          ‖R_neg Ω‖ * ‖R_neg Ω‖ = 1 + ‖s_v‖ ∧
          ev (R_pos Ω) 1 = 1 ∧ ev (R_neg Ω) 1 = 1 ∧
          ev (R_pos Ω) (s₁ + star s₁) = -ev (R_neg Ω) (s₁ + star s₁) ∧
          0 < (ev (R_pos Ω) (s₁ + star s₁)).re ∧
          (ev (R_neg Ω) (s₁ + star s₁)).re < 0 := by
  intro Ω fl ev
  let K_Φ : ℝ := ‖Φ₀‖ + 1
  let c₂ : ℝ := μ₁₁ * ‖Φ₀ Ω‖ ^ 2
  let c_vev : ℝ := (⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, -(R_D (Φ₀ Ω))⟫_ℂ).re
  have hKΦ_pos : 0 < K_Φ := by dsimp only [K_Φ]; linarith [norm_nonneg Φ₀]
  have hc₂_pos : 0 < c₂ := mul_pos hμ11_pos (sq_pos_of_pos (norm_pos_iff.mpr hΦ₀Ω_ne))
  let δ₁ : ℝ := min (min δ_cap (1 / (2 * K_Φ))) (min (c₂ / (4 * K_Φ ^ 3)) (c_vev / (16 * K_Φ ^ 2)))
  have hδ₁_pos : 0 < δ₁ := by
    dsimp only [δ₁]
    exact lt_min (lt_min hδ_cap_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hδ₁_cap : δ₁ ≤ δ_cap := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁_half : δ₁ * K_Φ ≤ 1 / 2 := by
    have hle : δ₁ ≤ 1 / (2 * K_Φ) := (min_le_left _ _).trans (min_le_right _ _)
    have h := mul_le_mul_of_nonneg_right hle hKΦ_pos.le
    have heq : 1 / (2 * K_Φ) * K_Φ = 1 / 2 := by field_simp [hKΦ_pos.ne']
    linarith only [h, heq]
  have hδ₁_sq : 4 * δ₁ * K_Φ ^ 3 ≤ c₂ := by
    have hle : δ₁ ≤ c₂ / (4 * K_Φ ^ 3) := (min_le_right _ _).trans (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 4 * K_Φ ^ 3 by positivity)
    have heq : c₂ / (4 * K_Φ ^ 3) * (4 * K_Φ ^ 3) = c₂ := by field_simp [hKΦ_pos.ne']
    linarith only [h, heq]
  have hδ₁_vev : 8 * δ₁ * K_Φ ^ 2 < c_vev := by
    have hle : δ₁ ≤ c_vev / (16 * K_Φ ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 8 * K_Φ ^ 2 by positivity)
    have heq : c_vev / (16 * K_Φ ^ 2) * (8 * K_Φ ^ 2) = c_vev / 2 := by
      field_simp [hKΦ_pos.ne']; ring
    linarith only [h, heq, hvev_pos]
  let g : ℝ → ℝ := fun δ ↦ ‖fl (((δ : ℝ) : ℂ) • Φ₀) Ω‖ ^ 2
  have hg_zero : g 0 = 1 := by
    dsimp only [g, fl]
    rw [Complex.ofReal_zero, zero_smul, ContinuousLinearMap.zero_comp, add_zero, Ring.inverse_one]
    have h1' : R_D.comp (1 : ω.GNS →L[ℂ] ω.GNS) = R_D := by ext ξ; simp
    rw [h1', hRD_Ω, cycVec_norm_one ω hω1, one_pow]
  have hinv_Icc : ∀ δ ∈ Set.Icc (0 : ℝ) δ₁,
      let X := (((δ : ℝ) : ℂ) • Φ₀).comp R_D
      let M := Ring.inverse (1 + X)
      ‖M‖ ≤ 2 ∧ M.comp (1 + X) = 1 ∧ (1 + X).comp M = 1 := by
    intro δ hδ X M
    have hX : ‖X‖ ≤ 1 / 2 := by
      dsimp only [X]
      calc ‖(((δ : ℝ) : ℂ) • Φ₀).comp R_D‖
          ≤ ‖((δ : ℝ) : ℂ) • Φ₀‖ * ‖R_D‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = δ * ‖Φ₀‖ := by
            rw [hRD_norm, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.1]
        _ ≤ δ₁ * K_Φ := mul_le_mul hδ.2 (by dsimp only [K_Φ]; linarith) (norm_nonneg _) hδ₁_pos.le
        _ ≤ 1 / 2 := hδ₁_half
    rcases clm_neumann_inv_of_norm_le_half hX with ⟨M', hM'n, hM'L, hM'R⟩
    have hMeq : M = M' := by
      let ux : (ω.GNS →L[ℂ] ω.GNS)ˣ := ⟨1 + X, M', hM'R, hM'L⟩
      exact Ring.inverse_unit ux
    rw [hMeq]; exact ⟨hM'n, hM'L, hM'R⟩
  have hg_cont : ContinuousOn g (Set.Icc 0 δ₁) := by
    have hvec_cont : ContinuousOn (fun δ : ℝ ↦ fl (((δ : ℝ) : ℂ) • Φ₀) Ω) (Set.Icc 0 δ₁) := by
      rw [Metric.continuousOn_iff]
      intro δ hδ ε hε
      refine ⟨ε / (4 * K_Φ), by positivity, fun δ' hδ' hdist ↦ ?_⟩
      rcases hinv_Icc δ hδ with ⟨hMn, hML, hMR⟩
      rcases hinv_Icc δ' hδ' with ⟨hM'n, hM'L, hM'R⟩
      let M := Ring.inverse (1 + (((δ : ℝ) : ℂ) • Φ₀).comp R_D)
      let M' := Ring.inverse (1 + (((δ' : ℝ) : ℂ) • Φ₀).comp R_D)
      have hdiff : M' - M =
          (M'.comp ((((δ - δ' : ℝ) : ℂ) • Φ₀).comp R_D)).comp M := by
        have hMR' : (1 + (((δ : ℝ) : ℂ) • Φ₀) * R_D) * M = 1 := hMR
        have hM'L' : M' * (1 + (((δ' : ℝ) : ℂ) • Φ₀) * R_D) = 1 := hM'L
        have hsub : (1 + (((δ : ℝ) : ℂ) • Φ₀) * R_D) - (1 + (((δ' : ℝ) : ℂ) • Φ₀) * R_D) =
            (((δ - δ' : ℝ) : ℂ) • Φ₀) * R_D := by
          rw [Complex.ofReal_sub, sub_smul, sub_mul]; abel
        change M' - M = M' * ((((δ - δ' : ℝ) : ℂ) • Φ₀) * R_D) * M
        calc M' - M = M' * (1 + (((δ : ℝ) : ℂ) • Φ₀) * R_D) * M -
              M' * (1 + (((δ' : ℝ) : ℂ) • Φ₀) * R_D) * M := by
              rw [mul_assoc M', hMR', mul_one, hM'L', one_mul]
          _ = M' * ((1 + (((δ : ℝ) : ℂ) • Φ₀) * R_D) -
                (1 + (((δ' : ℝ) : ℂ) • Φ₀) * R_D)) * M := by noncomm_ring
          _ = M' * ((((δ - δ' : ℝ) : ℂ) • Φ₀) * R_D) * M := by rw [hsub]
      have hM_dist : ‖M' - M‖ ≤ 4 * K_Φ * |δ' - δ| := by
        rw [hdiff]
        have hmid : ‖(((δ - δ' : ℝ) : ℂ) • Φ₀).comp R_D‖ ≤ K_Φ * |δ' - δ| := by
          calc ‖(((δ - δ' : ℝ) : ℂ) • Φ₀).comp R_D‖
              ≤ ‖((δ - δ' : ℝ) : ℂ) • Φ₀‖ * ‖R_D‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ = |δ - δ'| * ‖Φ₀‖ := by
                rw [hRD_norm, mul_one, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            _ = |δ' - δ| * ‖Φ₀‖ := by rw [abs_sub_comm]
            _ ≤ |δ' - δ| * K_Φ :=
                mul_le_mul_of_nonneg_left (by dsimp only [K_Φ]; linarith) (abs_nonneg _)
            _ = K_Φ * |δ' - δ| := mul_comm _ _
        calc ‖(M'.comp ((((δ - δ' : ℝ) : ℂ) • Φ₀).comp R_D)).comp M‖
            ≤ ‖M'‖ * ‖(((δ - δ' : ℝ) : ℂ) • Φ₀).comp R_D‖ * ‖M‖ :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
                  (norm_nonneg _))
          _ ≤ 2 * (K_Φ * |δ' - δ|) * 2 :=
              mul_le_mul (mul_le_mul hM'n hmid (norm_nonneg _) (by norm_num)) hMn
                (norm_nonneg _) (by positivity)
          _ = 4 * K_Φ * |δ' - δ| := by ring
      rw [dist_eq_norm]
      have heq : fl (((δ' : ℝ) : ℂ) • Φ₀) Ω - fl (((δ : ℝ) : ℂ) • Φ₀) Ω = R_D ((M' - M) Ω) := by
        dsimp only [fl, M', M]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← map_sub, sub_apply]
      rw [heq]
      have hΩ_norm := cycVec_norm_one ω hω1
      have hle : ‖R_D ((M' - M) Ω)‖ ≤ 4 * K_Φ * |δ' - δ| :=
        (R_D.le_opNorm _).trans (by
          rw [hRD_norm, one_mul]
          exact ((M' - M).le_opNorm Ω).trans (by rw [hΩ_norm, mul_one]; exact hM_dist))
      rw [Real.dist_eq] at hdist
      have hmul := mul_lt_mul_of_pos_left hdist (show 0 < 4 * K_Φ by positivity)
      have hcancel : 4 * K_Φ * (ε / (4 * K_Φ)) = ε := mul_div_cancel₀ ε (by positivity)
      linarith only [hle, hmul, hcancel]
    exact (hvec_cont.norm).pow 2
  have hg_end : 1 + δ₁ ^ 2 * c₂ ≤ g δ₁ := by
    rcases fluctPureHiggs_at h1 hω1 hRD_sa hRD_inj hRD_Ω hRD_norm hQ00_spec hΓ_sa hΓ_sq hΓ_RD
        hΓ_Ω hΓ_O hω_odd0 hΦ₀_sa hΓ_Φ₀ hQ00_Φ₀ hΦ₀_split hRD_Φ₀ hQ11_Φ₀_ne hQ1m1_Φ₀_ne hμ11_pos
        hδ₁_pos hδ₁_half hδ₁_sq hδ₁_vev with ⟨_, _, h⟩
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let s_max : A := ((δ₁ ^ 2 * c₂ : ℝ) : ℂ) • (1 : A)
  have hsmax_norm : ‖s_max‖ = δ₁ ^ 2 * c₂ := by
    dsimp only [s_max]
    rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsmax_ne : s_max ≠ 0 := fun h0 ↦ by
    have hpos : 0 < δ₁ ^ 2 * c₂ := mul_pos (sq_pos_of_pos hδ₁_pos) hc₂_pos
    rw [← hsmax_norm, h0, norm_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨s_max, hsmax_ne, fun s_v hsv_ne hsv_le ↦ ?_⟩
  have hsv_pos : 0 < ‖s_v‖ := norm_pos_iff.mpr hsv_ne
  have hmem : 1 + ‖s_v‖ ∈ Set.Icc (g 0) (g δ₁) := by
    rw [hg_zero]
    exact ⟨by linarith only [hsv_pos], by rw [hsmax_norm] at hsv_le; linarith only [hsv_le, hg_end]⟩
  rcases intermediate_value_Icc hδ₁_pos.le hg_cont hmem with ⟨δ₀, hδ₀_Icc, hδ₀_eq⟩
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_of_le_of_ne hδ₀_Icc.1 fun h0 ↦ ?_
    rw [← h0, hg_zero] at hδ₀_eq; linarith only [hδ₀_eq, hsv_pos]
  have hδ₀_le : δ₀ ≤ δ₁ := hδ₀_Icc.2
  have hδ₀_half : δ₀ * K_Φ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hδ₀_le hKΦ_pos.le).trans hδ₁_half
  have hδ₀_sq : 4 * δ₀ * K_Φ ^ 3 ≤ c₂ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₀_le (by norm_num))
      (by positivity)).trans hδ₁_sq
  have hδ₀_vev : 8 * δ₀ * K_Φ ^ 2 < c_vev :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ₀_le (by norm_num)) (by positivity)) hδ₁_vev
  rcases fluctPureHiggs_at h1 hω1 hRD_sa hRD_inj hRD_Ω hRD_norm hQ00_spec hΓ_sa hΓ_sq hΓ_RD
      hΓ_Ω hΓ_O hω_odd0 hΦ₀_sa hΓ_Φ₀ hQ00_Φ₀ hΦ₀_split hRD_Φ₀ hQ11_Φ₀_ne hQ1m1_Φ₀_ne hμ11_pos
      hδ₀_pos hδ₀_half hδ₀_sq hδ₀_vev with
    ⟨M_pos, M_neg, hΦ_sa, hΓ_Φ, hQ00_Φ, hΦ_split, hQ11_Φ_ne, hQ1m1_Φ_ne,
      hMpos_L, hMpos_R, hMneg_L, hMneg_R, hRpos_sa, hRpos_inj, hRneg_sa, hRneg_inj,
      hR_conj, _, hnorm_neg, h1_pos, h1_neg, hvev_symm, hvev_p, hvev_n⟩
  have hpos_sq : ‖fl (((δ₀ : ℝ) : ℂ) • Φ₀) Ω‖ * ‖fl (((δ₀ : ℝ) : ℂ) • Φ₀) Ω‖ = 1 + ‖s_v‖ := by
    simpa only [g, sq] using hδ₀_eq
  have hneg_sq : ‖fl (-(((δ₀ : ℝ) : ℂ) • Φ₀)) Ω‖ * ‖fl (-(((δ₀ : ℝ) : ℂ) • Φ₀)) Ω‖ = 1 + ‖s_v‖ := by
    change ‖fl (-(((δ₀ : ℝ) : ℂ) • Φ₀)) Ω‖ = ‖fl (((δ₀ : ℝ) : ℂ) • Φ₀) Ω‖ at hnorm_neg
    rw [hnorm_neg]; exact hpos_sq
  exact ⟨δ₀, M_pos, M_neg, hδ₀_pos, hδ₀_le.trans hδ₁_cap, hΦ_sa, hΓ_Φ, hQ00_Φ, hΦ_split,
    hQ11_Φ_ne, hQ1m1_Φ_ne, hMpos_L, hMpos_R, hMneg_L, hMneg_R, hRpos_sa, hRpos_inj,
    hRneg_sa, hRneg_inj, hR_conj, hpos_sq, hneg_sq, h1_pos, h1_neg, hvev_symm, hvev_p, hvev_n⟩

private theorem fluctAddHiggs_bound [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {R_D A' R_A Φ₀ Q₁₁ Q₁m₁ : ω.GNS →L[ℂ] ω.GNS} {μ₁₁ : ℝ}
    (hA'_pos : 0 < ‖A'‖)
    (hRAΩ_gt1 : 1 < ‖R_A (cycVec ω)‖)
    (hψA_p1_gt : (ω (s₁ * star s₁)).re <
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re)
    (hψA_p1_lt_p2 :
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re <
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₂ * star s₂) (R_A (cycVec ω))⟫_ℂ).re)
    (hQ11_Φ_ne : Q₁₁ (Φ₀ (cycVec ω)) ≠ 0) (hQ1m1_Φ_ne : Q₁m₁ (Φ₀ (cycVec ω)) ≠ 0)
    (hμ11_pos : 0 < μ₁₁)
    (hvev_pos : 0 < (⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re) :
    let Ω := cycVec ω
    let v_A := R_A Ω
    let K_Φ := ‖Φ₀‖ + 1
    let m_Q := min ‖Q₁₁ (Φ₀ Ω)‖ ‖Q₁m₁ (Φ₀ Ω)‖
    let c_vev := (⟪ω.gnsStarAlgHom (s₁ + star s₁) Ω, -(R_D (Φ₀ Ω))⟫_ℂ).re
    let p_A := ((⟪v_A, v_A⟫_ℂ)⁻¹ * ⟪v_A, ω.gnsStarAlgHom (s₁ * star s₁) v_A⟫_ℂ).re
    let p2_A := ((⟪v_A, v_A⟫_ℂ)⁻¹ * ⟪v_A, ω.gnsStarAlgHom (s₂ * star s₂) v_A⟫_ℂ).re
    let gap := min (p_A - (ω (s₁ * star s₁)).re) ((p2_A - p_A) / 2)
    ∃ δ_cap : ℝ, 0 < δ_cap ∧
      δ_cap * K_Φ ≤ 1 / 256 ∧ δ_cap * K_Φ ≤ ‖A'‖ ∧
      8 * δ_cap * K_Φ < ‖v_A‖ - 1 ∧
      16 * δ_cap * K_Φ ^ 2 < μ₁₁ * m_Q / 2 ∧
      256 * δ_cap * K_Φ ^ 2 < c_vev ∧ 384 * δ_cap * K_Φ < gap := by
  intro Ω v_A K_Φ m_Q c_vev p_A p2_A gap
  have hKΦ_ge1 : 1 ≤ K_Φ := by dsimp only [K_Φ]; linarith [norm_nonneg Φ₀]
  have hKΦ_pos : 0 < K_Φ := lt_of_lt_of_le zero_lt_one hKΦ_ge1
  have hmQ_pos : 0 < m_Q := lt_min (norm_pos_iff.mpr hQ11_Φ_ne) (norm_pos_iff.mpr hQ1m1_Φ_ne)
  have hgap_pos : 0 < gap := lt_min (by linarith only [hψA_p1_gt]) (by linarith only [hψA_p1_lt_p2])
  let δ₀ : ℝ := min (1 / (256 * K_Φ)) (‖A'‖ / K_Φ)
  let δ₁ : ℝ := min (min δ₀ ((‖v_A‖ - 1) / (16 * K_Φ)))
    (min (μ₁₁ * m_Q / (64 * K_Φ ^ 2)) (c_vev / (512 * K_Φ ^ 2)))
  refine ⟨min δ₁ (gap / (768 * K_Φ)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [δ₁, δ₀]
    refine lt_min
      (lt_min (lt_min (lt_min (by positivity) (by positivity))
          (div_pos (by linarith only [hRAΩ_gt1]) (by positivity)))
        (lt_min (by positivity) (by positivity))) (by positivity)
  · have hle : min δ₁ (gap / (768 * K_Φ)) ≤ 1 / (256 * K_Φ) :=
      (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_right hle hKΦ_pos.le
    have heq : 1 / (256 * K_Φ) * K_Φ = 1 / 256 := by field_simp [hKΦ_pos.ne']
    linarith only [h, heq]
  · have hle : min δ₁ (gap / (768 * K_Φ)) ≤ ‖A'‖ / K_Φ :=
      (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h := mul_le_mul_of_nonneg_right hle hKΦ_pos.le
    have heq : ‖A'‖ / K_Φ * K_Φ = ‖A'‖ := by field_simp [hKΦ_pos.ne']
    linarith only [h, heq]
  · have hle : min δ₁ (gap / (768 * K_Φ)) ≤ (‖v_A‖ - 1) / (16 * K_Φ) :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 8 * K_Φ by positivity)
    have heq : (‖v_A‖ - 1) / (16 * K_Φ) * (8 * K_Φ) = (‖v_A‖ - 1) / 2 := by
      field_simp [hKΦ_pos.ne']; ring
    linarith only [h, heq, hRAΩ_gt1]
  · have hle : min δ₁ (gap / (768 * K_Φ)) ≤ μ₁₁ * m_Q / (64 * K_Φ ^ 2) :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 16 * K_Φ ^ 2 by positivity)
    have heq : μ₁₁ * m_Q / (64 * K_Φ ^ 2) * (16 * K_Φ ^ 2) = μ₁₁ * m_Q / 4 := by
      field_simp [hKΦ_pos.ne']; ring
    have hpos : 0 < μ₁₁ * m_Q := mul_pos hμ11_pos hmQ_pos
    linarith only [h, heq, hpos]
  · have hle : min δ₁ (gap / (768 * K_Φ)) ≤ c_vev / (512 * K_Φ ^ 2) :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 256 * K_Φ ^ 2 by positivity)
    have heq : c_vev / (512 * K_Φ ^ 2) * (256 * K_Φ ^ 2) = c_vev / 2 := by
      field_simp [hKΦ_pos.ne']; ring
    linarith only [h, heq, hvev_pos]
  · have hle : min δ₁ (gap / (768 * K_Φ)) ≤ gap / (768 * K_Φ) := min_le_right _ _
    have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ 384 * K_Φ by positivity)
    have heq : gap / (768 * K_Φ) * (384 * K_Φ) = gap / 2 := by field_simp [hKΦ_pos.ne']; ring
    linarith only [h, heq, hgap_pos]

private theorem fluctAddHiggs_core [Nontrivial A] {ω : A →ₚ[ℂ] ℂ}
    {R_D A' M R_A Φ₀ Γ : ω.GNS →L[ℂ] ω.GNS} {δ : ℝ}
    (hω1 : ω 1 = 1) (hRD_sa : IsSelfAdjoint R_D) (hA_sa : IsSelfAdjoint A')
    (hML : M.comp (1 + A'.comp R_D) = 1) (hMR : (1 + A'.comp R_D).comp M = 1)
    (hRA_eq : R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)))
    (hRA_sa : IsSelfAdjoint R_A) (hRA_inj : Function.Injective R_A)
    (hRA_norm_le : ‖R_A‖ ≤ 2)
    (hΦ₀_sa : IsSelfAdjoint Φ₀) (hΓ_Φ₀ : Γ.comp Φ₀ = -(Φ₀.comp Γ))
    (hδ_pos : 0 < δ)
    (hδ_K : δ * (‖Φ₀‖ + 1) ≤ 1 / 4) :
    let Ω := cycVec ω
    let v_A := R_A Ω
    let K_Φ := ‖Φ₀‖ + 1
    let Φ := ((δ : ℝ) : ℂ) • Φ₀
    ∃ (M_tot R_tot : ω.GNS →L[ℂ] ω.GNS),
      IsSelfAdjoint Φ ∧ Γ.comp Φ = -(Φ.comp Γ) ∧
      M_tot.comp (1 + (A' + Φ).comp R_D) = 1 ∧ (1 + (A' + Φ).comp R_D).comp M_tot = 1 ∧
      R_tot = R_D.comp (Ring.inverse (1 + (A' + Φ).comp R_D)) ∧
      IsSelfAdjoint R_tot ∧ Function.Injective R_tot ∧
      R_tot - R_D = -((R_D.comp (A' + Φ)).comp R_tot) ∧
      R_tot - R_D = -((R_tot.comp (A' + Φ)).comp R_D) ∧
      R_tot - R_A = -((R_A.comp Φ).comp R_tot) ∧
      R_tot - R_A = -((R_tot.comp Φ).comp R_A) ∧
      ‖R_tot‖ ≤ 4 ∧
      R_tot Ω - v_A = -(R_A (Φ v_A)) + R_A (Φ (R_tot (Φ v_A))) ∧
      ‖R_tot Ω - v_A‖ ≤ 8 * δ * K_Φ ∧
      ‖R_A (Φ (R_tot (Φ v_A)))‖ ≤ 16 * δ ^ 2 * K_Φ ^ 2 := by
  intro Ω v_A K_Φ Φ
  have hΩ_norm := cycVec_norm_one ω hω1
  have hvA_norm_le : ‖v_A‖ ≤ 2 :=
    (R_A.le_opNorm Ω).trans (by rw [hΩ_norm, mul_one]; exact hRA_norm_le)
  have hKΦ_ge1 : 1 ≤ K_Φ := by dsimp only [K_Φ]; linarith [norm_nonneg Φ₀]
  have hKΦ_pos : 0 < K_Φ := lt_of_lt_of_le zero_lt_one hKΦ_ge1
  have hΦ_eq : Φ = ((δ : ℝ) : ℂ) • Φ₀ := rfl
  have hΦ_sa : IsSelfAdjoint Φ := by
    rw [hΦ_eq]
    change star (((δ : ℝ) : ℂ) • Φ₀) = ((δ : ℝ) : ℂ) • Φ₀
    rw [star_smul, hΦ₀_sa.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hΓ_Φ : Γ.comp Φ = -(Φ.comp Γ) := by
    rw [hΦ_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hΓ_Φ₀, smul_neg]
  have hΦ_norm : ‖Φ‖ ≤ δ * K_Φ := by
    rw [hΦ_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact mul_le_mul_of_nonneg_left (by dsimp only [K_Φ]; linarith) hδ_pos.le
  have hΦRA_norm : ‖Φ.comp R_A‖ ≤ 1 / 2 :=
    (ContinuousLinearMap.opNorm_comp_le Φ R_A).trans
      ((mul_le_mul hΦ_norm hRA_norm_le (norm_nonneg _) (by positivity)).trans
        (by linarith only [hδ_K]))
  rcases clm_neumann_inv_of_norm_le_half hΦRA_norm with ⟨M_Φ, hMΦ_norm, hMΦ_L, hMΦ_R⟩
  have hRA_comp : R_A = R_D.comp M := by rw [hRA_eq]; exact clm_fluct_eq_comp hML hMR
  have hML' : M * (1 + A' * R_D) = 1 := hML
  have hMR' : (1 + A' * R_D) * M = 1 := hMR
  have hMΦ_L' : M_Φ * (1 + Φ * R_A) = 1 := hMΦ_L
  have hMΦ_R' : (1 + Φ * R_A) * M_Φ = 1 := hMΦ_R
  have hfactor : (1 + Φ.comp R_A).comp (1 + A'.comp R_D) = 1 + (A' + Φ).comp R_D := by
    change (1 + Φ * R_A) * (1 + A' * R_D) = 1 + (A' + Φ) * R_D
    have hR : R_A * (1 + A' * R_D) = R_D := by
      rw [hRA_comp]; change R_D * M * (1 + A' * R_D) = R_D
      rw [mul_assoc, hML', mul_one]
    calc (1 + Φ * R_A) * (1 + A' * R_D)
        = (1 + A' * R_D) + Φ * (R_A * (1 + A' * R_D)) := by noncomm_ring
      _ = 1 + A' * R_D + Φ * R_D := by rw [hR]
      _ = 1 + (A' + Φ) * R_D := by noncomm_ring
  obtain ⟨M_tot, hMtot_eq⟩ : ∃ M_tot : ω.GNS →L[ℂ] ω.GNS, M_tot = M.comp M_Φ := ⟨_, rfl⟩
  have hMtot_L : M_tot.comp (1 + (A' + Φ).comp R_D) = 1 := by
    rw [hMtot_eq, ← hfactor]
    change (M * M_Φ) * ((1 + Φ * R_A) * (1 + A' * R_D)) = 1
    calc (M * M_Φ) * ((1 + Φ * R_A) * (1 + A' * R_D))
        = M * ((M_Φ * (1 + Φ * R_A)) * (1 + A' * R_D)) := by simp only [mul_assoc]
      _ = M * (1 + A' * R_D) := by rw [hMΦ_L', one_mul]
      _ = 1 := hML'
  have hMtot_R : (1 + (A' + Φ).comp R_D).comp M_tot = 1 := by
    rw [hMtot_eq, ← hfactor]
    change ((1 + Φ * R_A) * (1 + A' * R_D)) * (M * M_Φ) = 1
    calc ((1 + Φ * R_A) * (1 + A' * R_D)) * (M * M_Φ)
        = (1 + Φ * R_A) * (((1 + A' * R_D) * M) * M_Φ) := by simp only [mul_assoc]
      _ = (1 + Φ * R_A) * M_Φ := by rw [hMR', one_mul]
      _ = 1 := hMΦ_R'
  obtain ⟨R_tot, hRtot_eq⟩ : ∃ R_tot : ω.GNS →L[ℂ] ω.GNS,
      R_tot = R_D.comp (Ring.inverse (1 + (A' + Φ).comp R_D)) := ⟨_, rfl⟩
  have hRtot_as_RA : R_tot = R_A.comp (Ring.inverse (1 + Φ.comp R_A)) := by
    rw [hRtot_eq, clm_fluct_eq_comp hMtot_L hMtot_R, clm_fluct_eq_comp hMΦ_L hMΦ_R, hRA_comp,
      hMtot_eq]
    rfl
  have hAF_sa : IsSelfAdjoint (A' + Φ) := hA_sa.add hΦ_sa
  have hRtot_sa : IsSelfAdjoint R_tot := by
    rw [hRtot_eq]; exact clm_fluct_sa hRD_sa hAF_sa hMtot_L hMtot_R
  have hRtot_inj : Function.Injective R_tot := by
    rw [hRtot_as_RA]; exact clm_fluct_inj hRA_inj hMΦ_L hMΦ_R
  rcases clm_fluct_second_resolvent hRD_sa hAF_sa hMtot_L hMtot_R with ⟨hresD_r, hresD_l⟩
  rw [← hRtot_eq] at hresD_r hresD_l
  rcases clm_fluct_second_resolvent hRA_sa hΦ_sa hMΦ_L hMΦ_R with ⟨hresA_r, hresA_l⟩
  rw [← hRtot_as_RA] at hresA_r hresA_l
  have hRtot_expand :
      R_tot = R_A - (R_A.comp Φ).comp R_A + ((R_A.comp Φ).comp R_tot).comp (Φ.comp R_A) :=
    clm_fluct_expand hresA_r hresA_l
  have hRtot_norm_le : ‖R_tot‖ ≤ 4 := by
    rw [hRtot_as_RA, clm_fluct_eq_comp hMΦ_L hMΦ_R]
    exact (ContinuousLinearMap.opNorm_comp_le R_A M_Φ).trans
      ((mul_le_mul hRA_norm_le hMΦ_norm (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hw_eq : R_tot Ω - v_A = -(R_A (Φ v_A)) + R_A (Φ (R_tot (Φ v_A))) := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S Ω) hRtot_expand
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply] at h
    dsimp only [v_A]; rw [h]; abel
  have hw_norm : ‖R_tot Ω - v_A‖ ≤ 8 * δ * K_Φ := by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S Ω) hresA_l
    change R_tot Ω - v_A = -(R_tot (Φ v_A)) at h
    rw [h, norm_neg]
    calc ‖R_tot (Φ v_A)‖ ≤ ‖R_tot‖ * (‖Φ‖ * ‖v_A‖) :=
          (R_tot.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Φ.le_opNorm v_A) (norm_nonneg _))
      _ ≤ 4 * (δ * K_Φ * 2) := mul_le_mul hRtot_norm_le
          (mul_le_mul hΦ_norm hvA_norm_le (norm_nonneg _) (by positivity))
          (by positivity) (by norm_num)
      _ = 8 * δ * K_Φ := by ring
  have herr_norm : ‖R_A (Φ (R_tot (Φ v_A)))‖ ≤ 16 * δ ^ 2 * K_Φ ^ 2 := by
    have h1' : ‖Φ v_A‖ ≤ δ * K_Φ * 2 :=
      (Φ.le_opNorm v_A).trans (mul_le_mul hΦ_norm hvA_norm_le (norm_nonneg _) (by positivity))
    have h2' : ‖R_tot (Φ v_A)‖ ≤ 4 * (δ * K_Φ * 2) :=
      (R_tot.le_opNorm _).trans (mul_le_mul hRtot_norm_le h1' (norm_nonneg _) (by norm_num))
    have h3' : ‖Φ (R_tot (Φ v_A))‖ ≤ (δ * K_Φ) * (4 * (δ * K_Φ * 2)) :=
      (Φ.le_opNorm _).trans (mul_le_mul hΦ_norm h2' (norm_nonneg _) (by positivity))
    exact ((R_A.le_opNorm _).trans
      (mul_le_mul hRA_norm_le h3' (norm_nonneg _) (by norm_num))).trans_eq (by ring)
  exact ⟨M_tot, R_tot, hΦ_sa, hΓ_Φ,
    hMtot_L, hMtot_R, hRtot_eq, hRtot_sa, hRtot_inj, hresD_r, hresD_l, hresA_r, hresA_l,
    hRtot_norm_le, hw_eq, hw_norm, herr_norm⟩

private theorem fluctAddHiggs [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {R_D A' M R_A Φ₀ Γ Q₁₁ Q₁m₁ : ω.GNS →L[ℂ] ω.GNS} {μ₁₁ δ : ℝ}
    (h1 : star s₁ * s₁ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (hω1 : ω 1 = 1)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hA_sa : IsSelfAdjoint A')
    (hML : M.comp (1 + A'.comp R_D) = 1) (hMR : (1 + A'.comp R_D).comp M = 1)
    (hRA_eq : R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)))
    (hRA_sa : IsSelfAdjoint R_A) (hRA_inj : Function.Injective R_A)
    (hRA_norm_le : ‖R_A‖ ≤ 2) (hRAΩ_gt1 : 1 < ‖R_A (cycVec ω)‖)
    (hQ11_norm : ‖Q₁₁‖ ≤ 1) (hQ1m1_norm : ‖Q₁m₁‖ ≤ 1)
    (hQ11_Ω : Q₁₁ (cycVec ω) = 0)
    (hQ11_vA : Q₁₁ (R_A (cycVec ω)) = 0) (hQ1m1_vA : Q₁m₁ (R_A (cycVec ω)) = 0)
    (hodd_vA : ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ + star s₁) (R_A (cycVec ω))⟫_ℂ = 0)
    (hΦ₀_sa : IsSelfAdjoint Φ₀) (hΓ_Φ₀ : Γ.comp Φ₀ = -(Φ₀.comp Γ))
    (hRD_Φ : R_D (Φ₀ (cycVec ω)) = ((μ₁₁ : ℝ) : ℂ) • Φ₀ (cycVec ω)) (hμ11_pos : 0 < μ₁₁)
    (hRA_close : ‖R_A - R_D‖ ≤
      min (μ₁₁ * min ‖Q₁₁ (Φ₀ (cycVec ω))‖ ‖Q₁m₁ (Φ₀ (cycVec ω))‖ / (6 * (‖Φ₀‖ + 1)))
        ((⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re /
          (28 * (‖Φ₀‖ + 1))))
    (hvA_close : ‖R_A (cycVec ω) - cycVec ω‖ ≤
      min (μ₁₁ * min ‖Q₁₁ (Φ₀ (cycVec ω))‖ ‖Q₁m₁ (Φ₀ (cycVec ω))‖ / (6 * (‖Φ₀‖ + 1)))
        ((⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re /
          (28 * (‖Φ₀‖ + 1))))
    (hδ_pos : 0 < δ)
    (hδ_K : δ * (‖Φ₀‖ + 1) ≤ 1 / 4)
    (hδ_norm1 : 8 * δ * (‖Φ₀‖ + 1) < ‖R_A (cycVec ω)‖ - 1)
    (hδ_Q : 16 * δ * (‖Φ₀‖ + 1) ^ 2 < μ₁₁ * min ‖Q₁₁ (Φ₀ (cycVec ω))‖ ‖Q₁m₁ (Φ₀ (cycVec ω))‖ / 2)
    (hδ_vev : 256 * δ * (‖Φ₀‖ + 1) ^ 2 <
      (⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re)
    (hδ_gap : 384 * δ * (‖Φ₀‖ + 1) <
      min (((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re -
          (ω (s₁ * star s₁)).re)
        ((((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
            ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₂ * star s₂) (R_A (cycVec ω))⟫_ℂ).re -
          ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
            ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re) / 2)) :
    let Φ := ((δ : ℝ) : ℂ) • Φ₀
    ∃ (M_tot R_tot : ω.GNS →L[ℂ] ω.GNS),
      IsSelfAdjoint Φ ∧ Γ.comp Φ = -(Φ.comp Γ) ∧
      M_tot.comp (1 + (A' + Φ).comp R_D) = 1 ∧ (1 + (A' + Φ).comp R_D).comp M_tot = 1 ∧
      R_tot = R_D.comp (Ring.inverse (1 + (A' + Φ).comp R_D)) ∧
      IsSelfAdjoint R_tot ∧ Function.Injective R_tot ∧
      R_tot - R_D = -((R_D.comp (A' + Φ)).comp R_tot) ∧
      R_tot - R_D = -((R_tot.comp (A' + Φ)).comp R_D) ∧
      R_tot - R_A = -((R_A.comp Φ).comp R_tot) ∧
      R_tot - R_A = -((R_tot.comp Φ).comp R_A) ∧
      Q₁₁ (R_tot (cycVec ω)) ≠ 0 ∧ Q₁m₁ (R_tot (cycVec ω)) ≠ 0 ∧
      R_tot ≠ R_A ∧ R_tot ≠ R_D ∧
      1 < ‖R_tot (cycVec ω)‖ ∧ ‖R_D‖ < ‖R_tot‖ ∧
      (⟪R_tot (cycVec ω), R_tot (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_tot (cycVec ω), ω.gnsStarAlgHom 1 (R_tot (cycVec ω))⟫_ℂ = 1 ∧
      (ω (s₁ * star s₁)).re <
        ((⟪R_tot (cycVec ω), R_tot (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_tot (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_tot (cycVec ω))⟫_ℂ).re ∧
      ((⟪R_tot (cycVec ω), R_tot (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_tot (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_tot (cycVec ω))⟫_ℂ).re <
        ((⟪R_tot (cycVec ω), R_tot (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_tot (cycVec ω), ω.gnsStarAlgHom (s₂ * star s₂) (R_tot (cycVec ω))⟫_ℂ).re ∧
      ((⟪R_tot (cycVec ω), R_tot (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_tot (cycVec ω), ω.gnsStarAlgHom (s₂ * star s₂) (R_tot (cycVec ω))⟫_ℂ).re <
        (ω (s₂ * star s₂)).re ∧
      0 < ((⟪R_tot (cycVec ω), R_tot (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_tot (cycVec ω), ω.gnsStarAlgHom (s₁ + star s₁) (R_tot (cycVec ω))⟫_ℂ).re ∧
      ‖R_tot‖ ≤ 4 := by
  intro Φ
  have hΦ_eq : Φ = ((δ : ℝ) : ℂ) • Φ₀ := rfl
  rcases fluctAddHiggs_core hω1 hRD_sa hA_sa hML hMR hRA_eq
      hRA_sa hRA_inj hRA_norm_le hΦ₀_sa hΓ_Φ₀ hδ_pos hδ_K with
    ⟨M_tot, R_tot, hΦ_sa, hΓ_Φ, hMtot_L,
      hMtot_R, hRtot_eq, hRtot_sa, hRtot_inj, hresD_r, hresD_l, hresA_r, hresA_l, hRtot_norm_le,
      hw_eq, hw_norm, herr_norm⟩
  let Ω := cycVec ω
  let P₁ : A := s₁ * star s₁
  let P₂ : A := s₂ * star s₂
  let O : A := s₁ + star s₁
  let v_A : ω.GNS := R_A Ω
  let v_tot : ω.GNS := R_tot Ω
  let w : ω.GNS := v_tot - v_A
  let err_Φ : ω.GNS := R_A (Φ (R_tot (Φ v_A)))
  have hΩ_norm := cycVec_norm_one ω hω1
  have hvA_norm_le : ‖v_A‖ ≤ 2 :=
    (R_A.le_opNorm Ω).trans (by rw [hΩ_norm, mul_one]; exact hRA_norm_le)
  have hvA_ne0 : v_A ≠ 0 := fun h0 ↦ by
    dsimp only [v_A] at h0; rw [h0, norm_zero] at hRAΩ_gt1; linarith only [hRAΩ_gt1]
  let K_Φ : ℝ := ‖Φ₀‖ + 1
  have hKΦ_pos : 0 < K_Φ := by dsimp only [K_Φ]; linarith [norm_nonneg Φ₀]
  let m_Q : ℝ := min ‖Q₁₁ (Φ₀ Ω)‖ ‖Q₁m₁ (Φ₀ Ω)‖
  let p_A : ℝ := ((⟪v_A, v_A⟫_ℂ)⁻¹ * ⟪v_A, ω.gnsStarAlgHom P₁ v_A⟫_ℂ).re
  let p2_A : ℝ := ((⟪v_A, v_A⟫_ℂ)⁻¹ * ⟪v_A, ω.gnsStarAlgHom P₂ v_A⟫_ℂ).re
  let gap : ℝ := min (p_A - (ω P₁).re) ((p2_A - p_A) / 2)
  change w = -(R_A (Φ v_A)) + err_Φ at hw_eq
  change 384 * δ * K_Φ < gap at hδ_gap
  have hlin_diff : ‖R_A (Φ₀ v_A) - R_D (Φ₀ Ω)‖ ≤
      3 * K_Φ * max ‖R_A - R_D‖ ‖v_A - Ω‖ := by
    have hsplit : R_A (Φ₀ v_A) - R_D (Φ₀ Ω) = (R_A - R_D) (Φ₀ v_A) + R_D (Φ₀ (v_A - Ω)) := by
      rw [sub_apply, map_sub, map_sub]; abel
    have hΦ0_le : ‖Φ₀‖ ≤ K_Φ := by dsimp only [K_Φ]; linarith
    have ht1 : ‖(R_A - R_D) (Φ₀ v_A)‖ ≤ 2 * K_Φ * max ‖R_A - R_D‖ ‖v_A - Ω‖ :=
      ((R_A - R_D).le_opNorm _).trans (by
        calc ‖R_A - R_D‖ * ‖Φ₀ v_A‖
            ≤ max ‖R_A - R_D‖ ‖v_A - Ω‖ * (K_Φ * 2) := mul_le_mul (le_max_left _ _)
              ((Φ₀.le_opNorm v_A).trans (mul_le_mul hΦ0_le hvA_norm_le (norm_nonneg _) hKΦ_pos.le))
              (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))
          _ = 2 * K_Φ * max ‖R_A - R_D‖ ‖v_A - Ω‖ := by ring)
    have ht2 : ‖R_D (Φ₀ (v_A - Ω))‖ ≤ K_Φ * max ‖R_A - R_D‖ ‖v_A - Ω‖ :=
      (R_D.le_opNorm _).trans (by
        rw [hRD_norm, one_mul]
        exact (Φ₀.le_opNorm _).trans
          (mul_le_mul hΦ0_le (le_max_right _ _) (norm_nonneg _) hKΦ_pos.le))
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith only [ht1, ht2])
  have hmax_Q : 3 * K_Φ * max ‖R_A - R_D‖ ‖v_A - Ω‖ ≤ μ₁₁ * m_Q / 2 := by
    have hmax : max ‖R_A - R_D‖ ‖v_A - Ω‖ ≤ μ₁₁ * m_Q / (6 * K_Φ) :=
      max_le (hRA_close.trans (min_le_left _ _)) (hvA_close.trans (min_le_left _ _))
    have h := mul_le_mul_of_nonneg_left hmax (show 0 ≤ 3 * K_Φ by positivity)
    have heq : 3 * K_Φ * (μ₁₁ * m_Q / (6 * K_Φ)) = μ₁₁ * m_Q / 2 := by
      field_simp [hKΦ_pos.ne']; ring
    linarith only [h, heq]
  have hQ_ne : ∀ Q : ω.GNS →L[ℂ] ω.GNS, ‖Q‖ ≤ 1 → Q v_A = 0 → m_Q ≤ ‖Q (Φ₀ Ω)‖ → Q v_tot ≠ 0 := by
    intro Q hQ_norm hQvA hQ_lb h0
    have hQv_eq : Q v_tot = -(((δ : ℝ) : ℂ) • Q (R_A (Φ₀ v_A))) + Q err_Φ := by
      have hv_eq : v_tot = v_A + w := by dsimp only [w]; abel
      rw [hv_eq, map_add, hQvA, zero_add, hw_eq, map_add, map_neg, hΦ_eq, smul_apply, map_smul,
        map_smul]
    have hQ_lin : μ₁₁ * m_Q / 2 ≤ ‖Q (R_A (Φ₀ v_A))‖ := by
      have hdiff : ‖Q (R_A (Φ₀ v_A)) - Q (R_D (Φ₀ Ω))‖ ≤ μ₁₁ * m_Q / 2 := by
        rw [← map_sub]
        exact (Q.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)).trans
          (by rw [one_mul]; exact hlin_diff.trans hmax_Q))
      have hRD_norm' : ‖Q (R_D (Φ₀ Ω))‖ = μ₁₁ * ‖Q (Φ₀ Ω)‖ := by
        rw [hRD_Φ, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ11_pos.le]
      have htri : ‖Q (R_D (Φ₀ Ω))‖ - ‖Q (R_A (Φ₀ v_A))‖ ≤ ‖Q (R_A (Φ₀ v_A)) - Q (R_D (Φ₀ Ω))‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have hlb : μ₁₁ * m_Q ≤ ‖Q (R_D (Φ₀ Ω))‖ := by
        rw [hRD_norm']; exact mul_le_mul_of_nonneg_left hQ_lb hμ11_pos.le
      linarith only [hdiff, htri, hlb]
    have hQ_err : ‖Q err_Φ‖ ≤ 16 * δ ^ 2 * K_Φ ^ 2 :=
      (Q.le_opNorm err_Φ).trans ((mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)).trans
        (by rw [one_mul]; exact herr_norm))
    have hneg_eq : ((δ : ℝ) : ℂ) • Q (R_A (Φ₀ v_A)) = Q err_Φ := by
      rw [h0] at hQv_eq; exact neg_add_eq_zero.mp hQv_eq.symm
    have hnorm_eq : δ * ‖Q (R_A (Φ₀ v_A))‖ = ‖Q err_Φ‖ := by
      have h := congrArg norm hneg_eq
      rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at h
    have hmul1 : δ * (μ₁₁ * m_Q / 2) ≤ δ * ‖Q (R_A (Φ₀ v_A))‖ :=
      mul_le_mul_of_nonneg_left hQ_lin hδ_pos.le
    have hmul2 : 16 * δ ^ 2 * K_Φ ^ 2 < δ * (μ₁₁ * m_Q / 2) := by
      calc 16 * δ ^ 2 * K_Φ ^ 2 = δ * (16 * δ * K_Φ ^ 2) := by ring
        _ < δ * (μ₁₁ * m_Q / 2) := mul_lt_mul_of_pos_left hδ_Q hδ_pos
    linarith only [hQ_err, hnorm_eq, hmul1, hmul2]
  have hQ11_tot_ne : Q₁₁ v_tot ≠ 0 := hQ_ne Q₁₁ hQ11_norm hQ11_vA (min_le_left _ _)
  have hQ1m1_tot_ne : Q₁m₁ v_tot ≠ 0 := hQ_ne Q₁m₁ hQ1m1_norm hQ1m1_vA (min_le_right _ _)
  have hRtot_ne_RA : R_tot ≠ R_A := fun h ↦
    hQ11_tot_ne (by dsimp only [v_tot]; rw [h]; exact hQ11_vA)
  have hRtot_ne_RD : R_tot ≠ R_D := fun h ↦ hQ11_tot_ne (by
    dsimp only [v_tot]; rw [h, hRD_Ω]; exact hQ11_Ω)
  have hvtot_gt1 : 1 < ‖v_tot‖ := by
    have htri : ‖v_A‖ - ‖v_tot‖ ≤ ‖w‖ := by
      rw [show w = v_tot - v_A from rfl, norm_sub_rev]; exact norm_sub_norm_le v_A v_tot
    linarith only [htri, hw_norm, hδ_norm1]
  have hRD_lt_Rtot : ‖R_D‖ < ‖R_tot‖ := by
    rw [hRD_norm]
    have hle : ‖v_tot‖ ≤ ‖R_tot‖ := by have h := R_tot.le_opNorm Ω; rwa [hΩ_norm, mul_one] at h
    linarith only [hvtot_gt1, hle]
  have hvtot_ne0 : v_tot ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hvtot_gt1; linarith only [hvtot_gt1]
  have hvtot_one : (⟪v_tot, v_tot⟫_ℂ)⁻¹ * ⟪v_tot, ω.gnsStarAlgHom 1 v_tot⟫_ℂ = 1 := by
    rw [map_one, one_apply_eq_self]; exact inv_mul_cancel₀ (inner_self_ne_zero.mpr hvtot_ne0)
  have hs1_norm : ‖s₁‖ = 1 := by
    have hsq : ‖s₁‖ * ‖s₁‖ = 1 := by rw [← CStarRing.norm_star_mul_self, h1, norm_one]
    nlinarith only [hsq, norm_nonneg s₁]
  have hP1_norm : ‖P₁‖ ≤ 1 :=
    (norm_mul_le s₁ (star s₁)).trans_eq (by rw [norm_star, hs1_norm, mul_one])
  have hO_norm : ‖O‖ ≤ 2 :=
    (norm_add_le s₁ (star s₁)).trans (by rw [norm_star, hs1_norm]; norm_num)
  have hO_sa : IsSelfAdjoint O := by
    change star (s₁ + star s₁) = s₁ + star s₁; rw [star_add, star_star, add_comm]
  have hvtot_norm_le : ‖v_tot‖ ≤ 4 :=
    (R_tot.le_opNorm Ω).trans (by rw [hΩ_norm, mul_one]; exact hRtot_norm_le)
  have hp_close : |((⟪v_tot, v_tot⟫_ℂ)⁻¹ * ⟪v_tot, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ).re - p_A| ≤
      384 * δ * K_Φ := by
    have h := fluct_branch_weight_close hP1_norm hRAΩ_gt1 hvA_norm_le hvtot_gt1 hvtot_norm_le
    change _ ≤ 48 * ‖w‖ at h
    linarith only [h, hw_norm]
  have hsum_re : ∀ u : ω.GNS, (⟪u, u⟫_ℂ)⁻¹ * ⟪u, ω.gnsStarAlgHom 1 u⟫_ℂ = 1 →
      ((⟪u, u⟫_ℂ)⁻¹ * ⟪u, ω.gnsStarAlgHom P₁ u⟫_ℂ).re +
      ((⟪u, u⟫_ℂ)⁻¹ * ⟪u, ω.gnsStarAlgHom P₂ u⟫_ℂ).re = 1 := fun u hu1 ↦ by
    have hs : (⟪u, u⟫_ℂ)⁻¹ * ⟪u, ω.gnsStarAlgHom P₁ u⟫_ℂ +
        (⟪u, u⟫_ℂ)⁻¹ * ⟪u, ω.gnsStarAlgHom P₂ u⟫_ℂ = 1 := by
      rw [← mul_add, ← inner_add_right, ← add_apply, ← map_add, hsum, hu1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  have hvA_one : (⟪v_A, v_A⟫_ℂ)⁻¹ * ⟪v_A, ω.gnsStarAlgHom 1 v_A⟫_ℂ = 1 := by
    rw [map_one, one_apply_eq_self]; exact inv_mul_cancel₀ (inner_self_ne_zero.mpr hvA_ne0)
  have hsum_A : p_A + p2_A = 1 := hsum_re v_A hvA_one
  have hsum_tot := hsum_re v_tot hvtot_one
  have hw_sum_re : (ω P₁).re + (ω P₂).re = 1 := by
    have hs : ω P₁ + ω P₂ = 1 := by dsimp only [P₁, P₂]; rw [← map_add, hsum, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hs
  have htot_p1_gt :
      (ω P₁).re < ((⟪v_tot, v_tot⟫_ℂ)⁻¹ * ⟪v_tot, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ).re := by
    have h1' := (abs_lt.mp (hp_close.trans_lt hδ_gap)).1
    have h2' : gap ≤ p_A - (ω P₁).re := min_le_left _ _
    linarith only [h1', h2']
  have htot_p1_lt_p2 :
      ((⟪v_tot, v_tot⟫_ℂ)⁻¹ * ⟪v_tot, ω.gnsStarAlgHom P₁ v_tot⟫_ℂ).re <
      ((⟪v_tot, v_tot⟫_ℂ)⁻¹ * ⟪v_tot, ω.gnsStarAlgHom P₂ v_tot⟫_ℂ).re := by
    have h1' := (abs_lt.mp (hp_close.trans_lt hδ_gap)).2
    have h2' : gap ≤ (p2_A - p_A) / 2 := min_le_right _ _
    linarith only [h1', h2', hsum_A, hsum_tot]
  have htot_p2_lt :
      ((⟪v_tot, v_tot⟫_ℂ)⁻¹ * ⟪v_tot, ω.gnsStarAlgHom P₂ v_tot⟫_ℂ).re < (ω P₂).re := by
    linarith only [htot_p1_gt, hsum_tot, hw_sum_re]
  have hw_eq' : v_tot - v_A = -(((δ : ℝ) : ℂ) • R_A (Φ₀ v_A)) + err_Φ := by
    rw [show v_tot - v_A = w from rfl, hw_eq, hΦ_eq, smul_apply, map_smul]
  have hvev_tot_pos : 0 < ((⟪v_tot, v_tot⟫_ℂ)⁻¹ * ⟪v_tot, ω.gnsStarAlgHom O v_tot⟫_ℂ).re :=
    fluct_higgs_vev_pos hω1 hO_sa hO_norm hRA_norm_le hvA_norm_le hvtot_gt1 hodd_vA hδ_pos
      hKΦ_pos (by dsimp only [K_Φ]; linarith) hw_eq' hw_norm herr_norm hlin_diff
      (max_le (hRA_close.trans (min_le_right _ _)) (hvA_close.trans (min_le_right _ _))) hδ_vev
  exact ⟨M_tot, R_tot, hΦ_sa, hΓ_Φ, hMtot_L, hMtot_R, hRtot_eq, hRtot_sa,
    hRtot_inj, hresD_r, hresD_l, hresA_r, hresA_l, hQ11_tot_ne, hQ1m1_tot_ne, hRtot_ne_RA,
    hRtot_ne_RD, hvtot_gt1, hRD_lt_Rtot, hvtot_one, htot_p1_gt, htot_p1_lt_p2, htot_p2_lt,
    hvev_tot_pos, hRtot_norm_le⟩

private noncomputable def heatFn (t x : ℝ) : ℝ :=
  (x * x⁻¹) * NormedSpace.exp (t * (1 - (x * x)⁻¹))

private theorem heatFn_zero (t : ℝ) : heatFn t 0 = 0 := by
  simp [heatFn]

private theorem heatFn_ne_zero (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    heatFn t x = Real.exp (t * (1 - (x * x)⁻¹)) := by
  dsimp only [heatFn]
  rw [mul_inv_cancel₀ hx, one_mul, ← Real.exp_eq_exp_ℝ]

private theorem heatFn_nonneg (t x : ℝ) : 0 ≤ heatFn t x := by
  by_cases hx : x = 0
  · rw [hx, heatFn_zero]
  · rw [heatFn_ne_zero t hx]; exact (Real.exp_pos _).le

private theorem heatFn_mono {t : ℝ} (ht : 0 < t) {x y : ℝ} (hxy : |x| ≤ |y|) :
    heatFn t x ≤ heatFn t y := by
  by_cases hx : x = 0
  · rw [hx, heatFn_zero]; exact heatFn_nonneg t y
  · have hy : y ≠ 0 := fun h0 ↦ hx (abs_eq_zero.mp (le_antisymm (by rwa [h0, abs_zero] at hxy)
      (abs_nonneg x)))
    rw [heatFn_ne_zero t hx, heatFn_ne_zero t hy]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht.le)
    have hsq : x * x ≤ y * y := by
      have h := mul_le_mul hxy hxy (abs_nonneg x) (abs_nonneg y)
      simpa only [← sq, sq_abs] using h
    have hx2 : 0 < x * x := mul_self_pos.mpr hx
    have hinv : (y * y)⁻¹ ≤ (x * x)⁻¹ := inv_anti₀ hx2 hsq
    linarith only [hinv]

private theorem heatFn_continuous {t : ℝ} (ht : 0 < t) : Continuous (heatFn t) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := max 1 (2 - Real.log ε / t)
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    refine ⟨(Real.sqrt M)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hM_pos), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, heatFn_zero, sub_zero, abs_of_nonneg (heatFn_nonneg t y)]
    rw [Real.dist_eq, sub_zero] at hy
    by_cases hy0 : y = 0
    · rwa [hy0, heatFn_zero]
    · rw [heatFn_ne_zero t hy0]
      have hy2_pos : 0 < y * y := mul_self_pos.mpr hy0
      have hy2_lt : y * y < M⁻¹ := by
        have h1 : |y| * |y| < (Real.sqrt M)⁻¹ * (Real.sqrt M)⁻¹ :=
          mul_lt_mul'' hy hy (abs_nonneg y) (abs_nonneg y)
        rw [← sq, sq_abs, ← mul_inv, Real.mul_self_sqrt hM_pos.le] at h1
        simpa only [sq] using h1
      have hinv_gt : M < (y * y)⁻¹ := by
        have h := inv_strictAnti₀ hy2_pos hy2_lt
        rwa [inv_inv] at h
      have hM_ge2 : 2 - Real.log ε / t ≤ M := le_max_right _ _
      have hexp_lt : t * (1 - (y * y)⁻¹) < Real.log ε := by
        have h1 : 1 - (y * y)⁻¹ < Real.log ε / t := by linarith only [hinv_gt, hM_ge2]
        have h2 := mul_lt_mul_of_pos_left h1 ht
        rwa [mul_div_cancel₀ _ ht.ne'] at h2
      calc Real.exp (t * (1 - (y * y)⁻¹)) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr hexp_lt
        _ = ε := Real.exp_log hε
  · have hcont : ContinuousAt (fun y : ℝ ↦ Real.exp (t * (1 - (y * y)⁻¹))) x := by
      refine Real.continuous_exp.continuousAt.comp ?_
      refine continuousAt_const.mul (continuousAt_const.sub ?_)
      exact (continuousAt_id.mul continuousAt_id).inv₀ (mul_ne_zero hx hx)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (heatFn_ne_zero t hy).symm

private theorem heatFn_thetaMu (t : ℝ) (n : ℕ) (k : ℤ) :
    heatFn t (thetaMu n k) = thetaHeatWt t n k := by
  rw [heatFn_ne_zero t (thetaMu_pos n k).ne']
  dsimp only [thetaMu, thetaLam, thetaHeatWt]
  congr 1
  rw [mul_inv, inv_inv, Real.mul_self_sqrt (by positivity)]
  ring

private theorem clm_cfc_nonneg_inner_re {ω : A →ₚ[ℂ] ℂ} {T : ω.GNS →L[ℂ] ω.GNS}
    (_hT : IsSelfAdjoint T) {g : ℝ → ℝ} (hg : Continuous g)
    (hnn : ∀ x ∈ spectrum ℝ T, 0 ≤ g x) (v : ω.GNS) :
    0 ≤ (⟪v, cfc g T v⟫_ℂ).re := by
  let B : ω.GNS →L[ℂ] ω.GNS := cfc (Real.sqrt ∘ g) T
  have hB_sa : IsSelfAdjoint B := cfc_predicate (Real.sqrt ∘ g) T
  have hB_sq : B * B = cfc g T := by
    dsimp only [B]
    rw [← cfc_mul (Real.sqrt ∘ g) (Real.sqrt ∘ g) T (Real.continuous_sqrt.comp hg).continuousOn
      (Real.continuous_sqrt.comp hg).continuousOn]
    exact cfc_congr fun x hx ↦ Real.mul_self_sqrt (hnn x hx)
  have heq : ⟪v, cfc g T v⟫_ℂ = ⟪B v, B v⟫_ℂ := by
    rw [← hB_sq]; change ⟪v, B (B v)⟫_ℂ = ⟪B v, B v⟫_ℂ
    exact sa_inner_right hB_sa v (B v)
  rw [heq, inner_self_eq_norm_sq_to_K]
  simpa [sq] using mul_nonneg (norm_nonneg (B v)) (norm_nonneg (B v))

private theorem cfc_eigenvector {ω : A →ₚ[ℂ] ℂ} {T : ω.GNS →L[ℂ] ω.GNS}
    (hT : IsSelfAdjoint T) {f : ℝ → ℝ} (hf : Continuous f) {μ : ℝ} {v : ω.GNS}
    (hv : T v = ((μ : ℝ) : ℂ) • v) :
    cfc f T v = ((f μ : ℝ) : ℂ) • v := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hT₂_sa : IsSelfAdjoint (cfc f T - (f μ : ℝ) • (1 : ω.GNS →L[ℂ] ω.GNS)) :=
    (cfc_predicate f T).sub (by
      change star ((f μ : ℝ) • (1 : ω.GNS →L[ℂ] ω.GNS)) = (f μ : ℝ) • (1 : ω.GNS →L[ℂ] ω.GNS)
      rw [star_smul, star_one, star_trivial])
  have hle_eps : ∀ ε : ℝ, 0 < ε → ‖cfc f T v - ((f μ : ℝ) : ℂ) • v‖ ≤ ε * ‖v‖ := by
    intro ε hε
    rcases (isCompact_Icc (a := -‖T‖) (b := ‖T‖)).exists_bound_of_continuousOn
        (f := fun x : ℝ ↦ f x - f μ) (hf.sub continuous_const).continuousOn with ⟨M, hM⟩
    let M' : ℝ := max 0 M
    have hM'_nn : 0 ≤ M' := le_max_left _ _
    rcases Metric.continuousAt_iff.mp hf.continuousAt ε hε with ⟨δ, hδ_pos, hδ⟩
    let C : ℝ := M' ^ 2 / δ ^ 2
    have hC_nn : 0 ≤ C := by positivity
    let g : ℝ → ℝ := fun x ↦ ε ^ 2 + C * ((x - μ) * (x - μ)) - (f x - f μ) * (f x - f μ)
    have hg_nn : ∀ x ∈ spectrum ℝ T, 0 ≤ g x := fun x hx ↦ by
      dsimp only [g]
      have hx_le : |x| ≤ ‖T‖ := by
        simpa only [Real.norm_eq_abs] using
          IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) T hx hT
      have hfx : |f x - f μ| ≤ M' :=
        (hM x (abs_le.mp hx_le)).trans (le_max_right _ _)
      by_cases hclose : |x - μ| < δ
      · have hlt : |f x - f μ| < ε := by
          have h := hδ (by rwa [Real.dist_eq] : dist x μ < δ)
          rwa [Real.dist_eq] at h
        have hsq : (f x - f μ) * (f x - f μ) ≤ ε ^ 2 := by
          have h := mul_le_mul hlt.le hlt.le (abs_nonneg _) hε.le
          simpa only [← sq, sq_abs] using h
        have hCterm : 0 ≤ C * ((x - μ) * (x - μ)) := mul_nonneg hC_nn (mul_self_nonneg _)
        linarith only [hsq, hCterm]
      · push Not at hclose
        have hsq1 : (f x - f μ) * (f x - f μ) ≤ M' ^ 2 := by
          have h := mul_le_mul hfx hfx (abs_nonneg _) hM'_nn
          simpa only [← sq, sq_abs] using h
        have hsq2 : δ ^ 2 ≤ (x - μ) * (x - μ) := by
          have h := mul_le_mul hclose hclose hδ_pos.le (abs_nonneg _)
          simpa only [← sq, sq_abs] using h
        have hCmul : M' ^ 2 ≤ C * ((x - μ) * (x - μ)) := by
          have h := mul_le_mul_of_nonneg_left hsq2 hC_nn
          have heq : C * δ ^ 2 = M' ^ 2 := by dsimp only [C]; field_simp [hδ_pos.ne']
          linarith only [h, heq]
        linarith only [hsq1, hCmul, sq_nonneg ε]
    have hg_cont : Continuous g :=
      (continuous_const.add (continuous_const.mul
        ((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)))).sub
        ((hf.sub continuous_const).mul (hf.sub continuous_const))
    have hcont1 : ContinuousOn (fun x : ℝ ↦ x - μ) (spectrum ℝ T) :=
      (continuous_id.sub continuous_const).continuousOn
    have hcont2 : ContinuousOn (fun x : ℝ ↦ f x - f μ) (spectrum ℝ T) :=
      (hf.sub continuous_const).continuousOn
    let T₁ : ω.GNS →L[ℂ] ω.GNS := T - (μ : ℝ) • (1 : ω.GNS →L[ℂ] ω.GNS)
    let T₂ : ω.GNS →L[ℂ] ω.GNS := cfc f T - (f μ : ℝ) • (1 : ω.GNS →L[ℂ] ω.GNS)
    have hcfc_T1 : cfc (fun x : ℝ ↦ x - μ) T = T₁ := by
      rw [cfc_sub (a := T) (fun x : ℝ ↦ x) (fun _ ↦ μ) continuous_id.continuousOn
          continuous_const.continuousOn,
        cfc_id' ℝ T, cfc_const μ T, Algebra.algebraMap_eq_smul_one]
    have hcfc_T2 : cfc (fun x : ℝ ↦ f x - f μ) T = T₂ := by
      rw [cfc_sub (a := T) f (fun _ ↦ f μ) hf.continuousOn continuous_const.continuousOn,
        cfc_const (f μ) T, Algebra.algebraMap_eq_smul_one]
    have hS_eq : cfc g T =
        (ε ^ 2 : ℝ) • (1 : ω.GNS →L[ℂ] ω.GNS) + C • (T₁ * T₁) - T₂ * T₂ := by
      dsimp only [g]
      have hc1 : ContinuousOn (fun x : ℝ ↦ (x - μ) * (x - μ)) (spectrum ℝ T) := hcont1.mul hcont1
      have hc2 : ContinuousOn (fun x : ℝ ↦ (f x - f μ) * (f x - f μ)) (spectrum ℝ T) :=
        hcont2.mul hcont2
      rw [cfc_sub (a := T) (fun x ↦ ε ^ 2 + C * ((x - μ) * (x - μ)))
          (fun x ↦ (f x - f μ) * (f x - f μ)) (continuousOn_const.add (continuousOn_const.mul hc1))
          hc2,
        cfc_add (a := T) (fun _ ↦ ε ^ 2) (fun x ↦ C * ((x - μ) * (x - μ))) continuousOn_const
          (continuousOn_const.mul hc1),
        cfc_const (ε ^ 2) T, Algebra.algebraMap_eq_smul_one,
        cfc_const_mul C (fun x ↦ (x - μ) * (x - μ)) T hc1,
        cfc_mul (fun x ↦ x - μ) (fun x ↦ x - μ) T hcont1 hcont1,
        cfc_mul (fun x ↦ f x - f μ) (fun x ↦ f x - f μ) T hcont2 hcont2,
        hcfc_T1, hcfc_T2]
    have hT1_v : T₁ v = 0 := by
      dsimp only [T₁]
      rw [sub_apply, smul_apply, one_apply_eq_self, ← Complex.coe_smul, hv, sub_self]
    have hinner := clm_cfc_nonneg_inner_re hT hg_cont hg_nn v
    rw [hS_eq] at hinner
    have heval : (⟪v, ((ε ^ 2 : ℝ) • (1 : ω.GNS →L[ℂ] ω.GNS) + C • (T₁ * T₁) - T₂ * T₂) v⟫_ℂ).re =
        ε ^ 2 * ‖v‖ ^ 2 - ‖T₂ v‖ ^ 2 := by
      have ht1' : (C • (T₁ * T₁)) v = 0 := by
        rw [smul_apply]; change C • T₁ (T₁ v) = 0; rw [hT1_v, map_zero, smul_zero]
      have ht2 : ⟪v, (T₂ * T₂) v⟫_ℂ = ((‖T₂ v‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪v, T₂ (T₂ v)⟫_ℂ = _
        rw [sa_inner_right hT₂_sa v (T₂ v), inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have ht0 : ⟪v, ((ε ^ 2 : ℝ) • (1 : ω.GNS →L[ℂ] ω.GNS)) v⟫_ℂ =
          ((ε ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [smul_apply, one_apply_eq_self, ← Complex.coe_smul, inner_smul_right,
          inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      rw [sub_apply, add_apply, ht1', add_zero, inner_sub_right, ht0, ht2,
        Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    rw [heval] at hinner
    have hT2_v : T₂ v = cfc f T v - ((f μ : ℝ) : ℂ) • v := by
      dsimp only [T₂]; rw [sub_apply, smul_apply, one_apply_eq_self, ← Complex.coe_smul]
    rw [hT2_v] at hinner
    by_contra hlt
    push Not at hlt
    have hsq : (ε * ‖v‖) ^ 2 < ‖cfc f T v - ((f μ : ℝ) : ℂ) • v‖ ^ 2 := by
      rw [sq, sq]
      exact mul_lt_mul'' hlt hlt (mul_nonneg hε.le hv_pos.le) (mul_nonneg hε.le hv_pos.le)
    rw [mul_pow] at hsq
    linarith only [hinner, hsq]
  have hnorm0 : ‖cfc f T v - ((f μ : ℝ) : ℂ) • v‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra hgt
    push Not at hgt
    have hε : 0 < ‖cfc f T v - ((f μ : ℝ) : ℂ) • v‖ / (2 * ‖v‖) := by positivity
    have h := hle_eps _ hε
    have heq : ‖cfc f T v - ((f μ : ℝ) : ℂ) • v‖ / (2 * ‖v‖) * ‖v‖ =
        ‖cfc f T v - ((f μ : ℝ) : ℂ) • v‖ / 2 := by field_simp [hv_pos.ne']
    linarith only [h, heq, hgt]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private theorem cfc_heatFn_props {ω : A →ₚ[ℂ] ℂ} {R : ω.GNS →L[ℂ] ω.GNS} {t : ℝ}
    (hR_sa : IsSelfAdjoint R) (hR_pos : 0 < ‖R‖) (ht_pos : 0 < t) :
    let H := cfc (heatFn t) R
    IsSelfAdjoint H ∧
    (∀ v : ω.GNS, 0 ≤ (⟪v, H v⟫_ℂ).re) ∧
    ‖H‖ = NormedSpace.exp (t * (1 - (‖R‖ * ‖R‖)⁻¹)) ∧
    (∀ U : ω.GNS →L[ℂ] ω.GNS, (star U).comp U = 1 → U.comp (star U) = 1 →
      cfc (heatFn t) ((U.comp R).comp (star U)) = (U.comp H).comp (star U)) ∧
    (∀ c : ℝ, c < ‖H‖ → ∃ v : ω.GNS, ‖v‖ = 1 ∧ c < (⟪v, H v⟫_ℂ).re) := by
  intro H
  have hcont := heatFn_continuous ht_pos
  have hH_sa : IsSelfAdjoint H := cfc_predicate (heatFn t) R
  have hH_pos_quad : ∀ v : ω.GNS, 0 ≤ (⟪v, H v⟫_ℂ).re :=
    clm_cfc_nonneg_inner_re hR_sa hcont fun x _ ↦ heatFn_nonneg t x
  have : Nontrivial (ω.GNS →L[ℂ] ω.GNS) := nontrivial_of_ne R 0 (norm_pos_iff.mp hR_pos)
  have hH_norm : ‖H‖ = NormedSpace.exp (t * (1 - (‖R‖ * ‖R‖)⁻¹)) := by
    rw [← Real.exp_eq_exp_ℝ]
    refine le_antisymm ?_ ?_
    · refine norm_cfc_le (Real.exp_pos _).le fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (heatFn_nonneg t x)]
      have hx_le : |x| ≤ |‖R‖| := by
        rw [abs_of_pos hR_pos]
        simpa only [Real.norm_eq_abs] using
          IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) R hx hR_sa
      exact (heatFn_mono ht_pos hx_le).trans_eq (heatFn_ne_zero t hR_pos.ne')
    · rcases (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) R hR_sa).1
        with ⟨x₀, hx₀, hx₀_norm⟩
      have hx₀_abs : |x₀| = ‖R‖ := by simpa only [Real.norm_eq_abs] using hx₀_norm
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hR_pos.ne' (by rw [← hx₀_abs, h0, abs_zero])
      have hx₀_sq : x₀ * x₀ = ‖R‖ * ‖R‖ := by
        have h := congrArg (fun r : ℝ ↦ r ^ 2) hx₀_abs
        rw [sq_abs] at h; simpa only [sq] using h
      have hle := norm_apply_le_norm_cfc (heatFn t) R hx₀ hcont.continuousOn hR_sa
      rw [heatFn_ne_zero t hx₀_ne, hx₀_sq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hle
      exact hle
  have hcov : ∀ U : ω.GNS →L[ℂ] ω.GNS, (star U).comp U = 1 → U.comp (star U) = 1 →
      cfc (heatFn t) ((U.comp R).comp (star U)) = (U.comp H).comp (star U) := by
    intro U hU1 hU2
    have hU1' : star U * U = 1 := hU1
    have hU2' : U * star U = 1 := hU2
    let Φ : (ω.GNS →L[ℂ] ω.GNS) →⋆ₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) :=
      { toFun := fun T ↦ U * T * star U
        map_one' := by rw [mul_one, hU2']
        map_mul' := fun S T ↦ by
          calc U * (S * T) * star U = U * S * (star U * U) * T * star U := by
                rw [hU1', mul_one]; simp only [mul_assoc]
            _ = (U * S * star U) * (U * T * star U) := by simp only [mul_assoc]
        map_zero' := by simp
        map_add' := fun S T ↦ by rw [mul_add, add_mul]
        commutes' := fun c ↦ by
          simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hU2']
        map_star' := fun T ↦ by rw [star_mul, star_mul, star_star]; simp only [mul_assoc] }
    have hΦ_cont : Continuous (Φ.restrictScalars ℝ) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact (StarAlgHomClass.map_cfc (Φ.restrictScalars ℝ) (heatFn t) R (hφ := hΦ_cont)).symm
  have hnum : ∀ c : ℝ, c < ‖H‖ → ∃ v : ω.GNS, ‖v‖ = 1 ∧ c < (⟪v, H v⟫_ℂ).re := by
    intro c hc
    have hH_pos : 0 < ‖H‖ := by rw [hH_norm, ← Real.exp_eq_exp_ℝ]; exact Real.exp_pos _
    let c' : ℝ := max 0 c
    have hc'_nn : 0 ≤ c' := le_max_left _ _
    have hc'_lt : c' < ‖H‖ := max_lt hH_pos hc
    let r : ℝ := Real.sqrt (c' * ‖H‖)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_lt : r < ‖H‖ := by
      have hsq : r ^ 2 < ‖H‖ ^ 2 := by
        dsimp only [r]; rw [Real.sq_sqrt (mul_nonneg hc'_nn hH_pos.le)]
        nlinarith only [hc'_lt, hH_pos]
      nlinarith only [hsq, hr_nn, hH_pos]
    have hex : ∃ x : ω.GNS, r * ‖x‖ < ‖H x‖ := by
      by_contra hall; push Not at hall
      have hle := ContinuousLinearMap.opNorm_le_iff hr_nn |>.mpr hall
      linarith only [hle, hr_lt]
    rcases hex with ⟨x, hx⟩
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, mul_zero, map_zero, norm_zero] at hx; exact lt_irrefl 0 hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let v : ω.GNS := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hv1 : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    have hHv_gt : r < ‖H v‖ := by
      dsimp only [v]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      have h := mul_lt_mul_of_pos_left hx (inv_pos.mpr hx_pos)
      rwa [mul_left_comm, inv_mul_cancel₀ hx_pos.ne', mul_one] at h
    let S : ω.GNS →L[ℂ] ω.GNS := cfc (Real.sqrt ∘ heatFn t) R
    have hS_sa : IsSelfAdjoint S := cfc_predicate (Real.sqrt ∘ heatFn t) R
    have hS_sq : S * S = H := by
      dsimp only [S, H]
      rw [← cfc_mul (Real.sqrt ∘ heatFn t) (Real.sqrt ∘ heatFn t) R
        (Real.continuous_sqrt.comp hcont).continuousOn
        (Real.continuous_sqrt.comp hcont).continuousOn]
      exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (heatFn_nonneg t x)
    have hS_norm_sq : ‖S‖ ^ 2 = ‖H‖ := by
      have h := CStarRing.norm_star_mul_self (x := S)
      rw [hS_sa.star_eq, hS_sq] at h; simpa only [sq] using h.symm
    have hHv_le : ‖H v‖ ^ 2 ≤ ‖H‖ * (⟪v, H v⟫_ℂ).re := by
      have h1 : ‖H v‖ = ‖S (S v)‖ := by rw [← hS_sq]; rfl
      have h2 : ‖S (S v)‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖S v‖ ^ 2 := by
        have h := S.le_opNorm (S v)
        have hsq := mul_le_mul h h (norm_nonneg _) (mul_nonneg (norm_nonneg S) (norm_nonneg _))
        linarith only [hsq]
      have h3 : ‖S v‖ ^ 2 = (⟪v, H v⟫_ℂ).re := by
        have hin : ⟪v, H v⟫_ℂ = ⟪S v, S v⟫_ℂ := by
          rw [← hS_sq]; change ⟪v, S (S v)⟫_ℂ = ⟪S v, S v⟫_ℂ; exact sa_inner_right hS_sa v (S v)
        rw [hin, inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [h1, ← hS_norm_sq, ← h3]; exact h2
    have hlt_mul : c' * ‖H‖ < ‖H‖ * (⟪v, H v⟫_ℂ).re := by
      have hsq : r ^ 2 < ‖H v‖ ^ 2 :=
        mul_lt_mul'' hHv_gt hHv_gt hr_nn hr_nn |> fun h ↦ by simpa only [sq] using h
      rw [show r ^ 2 = c' * ‖H‖ from Real.sq_sqrt (mul_nonneg hc'_nn hH_pos.le)] at hsq
      exact lt_of_lt_of_le hsq hHv_le
    have hlt_c' : c' < (⟪v, H v⟫_ℂ).re := by nlinarith only [hlt_mul, hH_pos]
    exact ⟨v, hv1, lt_of_le_of_lt (le_max_right 0 c) hlt_c'⟩
  exact ⟨hH_sa, hH_pos_quad, hH_norm, hcov, hnum⟩

private theorem cfc_heatFn_thetaResolvent {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    {t : ℝ} (ht_pos : 0 < t) :
    cfc (heatFn t) (thetaResolvent hK) = ∑' n : ℕ, thetaHeatTerm s₁ s₂ ω t n := by
  let R_D := thetaResolvent hK
  let H_cfc := cfc (heatFn t) R_D
  let H_t := ∑' n : ℕ, thetaHeatTerm s₁ s₂ ω t n
  have hRD_sa := thetaResolvent_sa hK
  have hcont := heatFn_continuous ht_pos
  have hH_summ := thetaHeatTerm_summable hK ht_pos
  have hHcfc_sa : IsSelfAdjoint H_cfc := cfc_predicate (heatFn t) R_D
  have hHt_sa : IsSelfAdjoint H_t := by
    have hterm_sa : ∀ n : ℕ, star (thetaHeatTerm s₁ s₂ ω t n) = thetaHeatTerm s₁ s₂ ω t n := by
      intro n; dsimp only [thetaHeatTerm]; rw [star_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_smul, (thetaQ_sa s₁ s₂ ω n k).star_eq, Complex.star_def, Complex.conj_ofReal]
    have hs1 : HasSum (thetaHeatTerm s₁ s₂ ω t) H_t := hH_summ.hasSum
    have hs2 : HasSum (fun n ↦ star (thetaHeatTerm s₁ s₂ ω t n)) (star H_t) := by
      rw [HasSum]
      simpa only [Function.comp_def, star_sum] using (continuous_star.tendsto H_t).comp hs1
    simp_rw [hterm_sa] at hs2; exact hs2.unique hs1
  have hdiff_Q : ∀ (n : ℕ) (k : ℤ), (H_cfc - H_t).comp (thetaQ s₁ s₂ ω n k) = 0 := by
    intro n k
    by_cases hk : k.natAbs ≤ n
    · have hHcfc_Q : H_cfc.comp (thetaQ s₁ s₂ ω n k) =
          ((thetaHeatWt t n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
        ext ξ
        rw [ContinuousLinearMap.comp_apply, smul_apply]
        have heig : R_D (thetaQ s₁ s₂ ω n k ξ) =
            ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k ξ := by
          have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) (thetaResolvent_comp_Q hK hk)
          simpa only [ContinuousLinearMap.comp_apply, smul_apply] using h
        rw [cfc_eigenvector hRD_sa hcont heig, heatFn_thetaMu]
      have hHt_Q : H_t.comp (thetaQ s₁ s₂ ω n k) =
          ((thetaHeatWt t n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k := by
        have hs1 : HasSum (fun m ↦ (thetaHeatTerm s₁ s₂ ω t m).comp (thetaQ s₁ s₂ ω n k))
            (H_t.comp (thetaQ s₁ s₂ ω n k)) :=
          ((ContinuousLinearMap.compL ℂ ω.GNS ω.GNS ω.GNS).flip
            (thetaQ s₁ s₂ ω n k)).hasSum hH_summ.hasSum
        have hterm_eq : ∀ m : ℕ, (thetaHeatTerm s₁ s₂ ω t m).comp (thetaQ s₁ s₂ ω n k) =
            if m = n then ((thetaHeatWt t n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k else 0 := fun m ↦ by
          dsimp only [thetaHeatTerm]; rw [sum_comp_clm]
          by_cases hmn : m = n
          · subst hmn; rw [ite_eq_left rfl, Finset.sum_eq_single k]
            · rw [ContinuousLinearMap.smul_comp, thetaQ_idem hK m k]
            · intro k' _ hne
              rw [ContinuousLinearMap.smul_comp,
                thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).2, smul_zero]
            · intro hmem; exact absurd (Finset.mem_Icc.mpr (by omega)) hmem
          · rw [ite_eq_right hmn]
            refine Finset.sum_eq_zero fun k' _ ↦ ?_
            rw [ContinuousLinearMap.smul_comp,
              thetaQ_orth hK fun h ↦ hmn (Prod.mk.inj h).1, smul_zero]
        simp_rw [hterm_eq] at hs1; exact hs1.unique (hasSum_ite_eq n _)
      rw [ContinuousLinearMap.sub_comp, hHcfc_Q, hHt_Q, sub_self]
    · ext ξ; rw [ContinuousLinearMap.comp_apply, zero_apply]
      have hQ0 : thetaQ s₁ s₂ ω n k ξ = 0 := by
        rw [thetaQ_apply]
        have hlen0 : (thetaSliceBasis s₁ s₂ ω n k).length = 0 := by
          dsimp only [thetaSliceBasis]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        exact Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim
      rw [hQ0, map_zero]
  ext ξ
  refine sub_eq_zero.mp (thetaKer_zero hK hgen (H_cfc ξ - H_t ξ) fun n k ↦ ?_)
  have hstar := congrArg star (hdiff_Q n k)
  change star ((H_cfc - H_t) * thetaQ s₁ s₂ ω n k) = star (0 : ω.GNS →L[ℂ] ω.GNS) at hstar
  rw [star_mul, star_sub, hHcfc_sa.star_eq, hHt_sa.star_eq, (thetaQ_sa s₁ s₂ ω n k).star_eq,
    star_zero] at hstar
  have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) hstar
  change (thetaQ s₁ s₂ ω n k * (H_cfc - H_t)) ξ = 0
  simpa only [zero_apply] using h

private noncomputable def thetaDressedTrTerm (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ)
    (M : ω.GNS →L[ℂ] ω.GNS) (t : ℝ) (a : A) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((thetaHeatWt t n k : ℝ) : ℂ) *
    ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
      ⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
        ω.gnsStarAlgHom a ((star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ

private theorem thetaDressedTrTerm_summable {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    (M : ω.GNS →L[ℂ] ω.GNS) {t : ℝ} (ht_pos : 0 < t) (a : A) :
    Summable (thetaDressedTrTerm s₁ s₂ ω M t a) := by
  refine Summable.of_norm_bounded ((thetaHeatBd_summable ht_pos).mul_left (‖star M‖ ^ 2 * ‖a‖))
    fun n ↦ ?_
  dsimp only [thetaDressedTrTerm]
  have hpi_le : ‖ω.gnsStarAlgHom a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom a
  calc ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((thetaHeatWt t n k : ℝ) : ℂ) *
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
              ω.gnsStarAlgHom a ((star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ‖
      ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ‖((thetaHeatWt t n k : ℝ) : ℂ) *
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              ⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
                ω.gnsStarAlgHom a ((star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc (-(n : ℤ)) n,
          (‖star M‖ ^ 2 * ‖a‖) * (3 * (4 : ℝ) ^ n) * Real.exp (-(t * (n : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ thetaHeatWt t n k from (Real.exp_pos _).le)]
        have hinner_le :
            ‖∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              ⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
                ω.gnsStarAlgHom a ((star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ‖ ≤
            (‖star M‖ ^ 2 * ‖a‖) * (3 * (4 : ℝ) ^ n) := by
          calc _ ≤ ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                ‖⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
                  ω.gnsStarAlgHom a ((star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, (‖star M‖ ^ 2 * ‖a‖) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hvi : ‖(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2‖ = 1 := by
                  have hsq : ‖(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2‖ ^ 2 = 1 := by
                    have h := congrArg Complex.re ((thetaSliceBasis_onb hK n k).1 i)
                    rw [inner_self_eq_norm_sq_to_K] at h; simpa [sq] using h
                  nlinarith only [hsq, norm_nonneg ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)]
                have hMvi : ‖(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ≤ ‖star M‖ :=
                  ((star M).le_opNorm _).trans_eq (by rw [hvi, mul_one])
                calc ‖⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
                        ω.gnsStarAlgHom a ((star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ‖
                    ≤ ‖(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ *
                        ‖ω.gnsStarAlgHom a ((star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))‖ :=
                      norm_inner_le_norm _ _
                  _ ≤ ‖star M‖ * (‖a‖ * ‖star M‖) := by
                      refine mul_le_mul hMvi ?_ (norm_nonneg _) (norm_nonneg _)
                      exact ((ω.gnsStarAlgHom a).le_opNorm _).trans
                        (mul_le_mul hpi_le hMvi (norm_nonneg _) (norm_nonneg a))
                  _ = ‖star M‖ ^ 2 * ‖a‖ := by ring
            _ = ((thetaSliceBasis s₁ s₂ ω n k).length : ℝ) * (‖star M‖ ^ 2 * ‖a‖) := by simp
            _ ≤ (3 * (4 : ℝ) ^ n) * (‖star M‖ ^ 2 * ‖a‖) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast thetaSliceBasis_len_le s₁ s₂ ω n k)
                  (by positivity)
            _ = (‖star M‖ ^ 2 * ‖a‖) * (3 * (4 : ℝ) ^ n) := mul_comm _ _
        have hhwt_le : thetaHeatWt t n k ≤ Real.exp (-(t * (n : ℝ) ^ 2)) :=
          Real.exp_le_exp.mpr (by nlinarith only [ht_pos, sq_nonneg (k : ℝ)])
        calc thetaHeatWt t n k * _
            ≤ Real.exp (-(t * (n : ℝ) ^ 2)) * ((‖star M‖ ^ 2 * ‖a‖) * (3 * (4 : ℝ) ^ n)) :=
              mul_le_mul hhwt_le hinner_le (norm_nonneg _) (Real.exp_pos _).le
          _ = (‖star M‖ ^ 2 * ‖a‖) * (3 * (4 : ℝ) ^ n) * Real.exp (-(t * (n : ℝ) ^ 2)) := by ring
    _ = (‖star M‖ ^ 2 * ‖a‖) * thetaHeatBd t n := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by rw [Int.card_Icc]; omega
        rw [hcard]; dsimp only [thetaHeatBd]; push_cast; ring

private theorem thetaDressedTrTerm_nonneg (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ)
    (M : ω.GNS →L[ℂ] ω.GNS) (t : ℝ) {p : A} (hp : (0 : A) ≤ p) (n : ℕ) :
    (0 : ℂ) ≤ thetaDressedTrTerm s₁ s₂ ω M t p n := by
  dsimp only [thetaDressedTrTerm]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hsum_nn : (0 : ℂ) ≤ ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
      ⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
        ω.gnsStarAlgHom p ((star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ :=
    Finset.sum_nonneg fun i _ ↦ gns_inner_nn ω _ hp
  rw [Complex.le_def] at hsum_nn ⊢
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (Real.exp_pos _).le hsum_nn.1
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← hsum_nn.2, Complex.zero_im, mul_zero]

private noncomputable def thetaDressedTrace {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    (M : ω.GNS →L[ℂ] ω.GNS) {t : ℝ} (ht_pos : 0 < t) : A →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun a ↦ ∑' n : ℕ, thetaDressedTrTerm s₁ s₂ ω M t a n
      map_add' := fun a b ↦ by
        have hpt : ∀ n, thetaDressedTrTerm s₁ s₂ ω M t (a + b) n =
            thetaDressedTrTerm s₁ s₂ ω M t a n + thetaDressedTrTerm s₁ s₂ ω M t b n := fun n ↦ by
          dsimp only [thetaDressedTrTerm]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [map_add, add_apply, inner_add_right]
        simp_rw [hpt]
        exact (thetaDressedTrTerm_summable hK M ht_pos a).tsum_add
          (thetaDressedTrTerm_summable hK M ht_pos b)
      map_smul' := fun c a ↦ by
        have hpt : ∀ n, thetaDressedTrTerm s₁ s₂ ω M t (c • a) n =
            c * thetaDressedTrTerm s₁ s₂ ω M t a n := fun n ↦ by
          dsimp only [thetaDressedTrTerm]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_left_comm]; refine congrArg _ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_apply, inner_smul_right]
        simp_rw [hpt]; exact tsum_mul_left }
  monotone' := fun x y hxy ↦ by
    have hsub_nn : (0 : A) ≤ y - x := sub_nonneg.mpr hxy
    have hpt_sub : ∀ n, thetaDressedTrTerm s₁ s₂ ω M t y n - thetaDressedTrTerm s₁ s₂ ω M t x n =
        thetaDressedTrTerm s₁ s₂ ω M t (y - x) n := fun n ↦ by
      dsimp only [thetaDressedTrTerm]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_sub, sub_apply, inner_sub_right]
    change ∑' n : ℕ, thetaDressedTrTerm s₁ s₂ ω M t x n ≤
      ∑' n : ℕ, thetaDressedTrTerm s₁ s₂ ω M t y n
    rw [← sub_nonneg, ← (thetaDressedTrTerm_summable hK M ht_pos y).tsum_sub
      (thetaDressedTrTerm_summable hK M ht_pos x)]
    simp_rw [hpt_sub]
    have hnn := thetaDressedTrTerm_nonneg s₁ s₂ ω M t hsub_nn
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [show (∑' n, thetaDressedTrTerm s₁ s₂ ω M t (y - x) n).re =
          ∑' n, (thetaDressedTrTerm s₁ s₂ ω M t (y - x) n).re from
        Complex.reCLM.map_tsum (thetaDressedTrTerm_summable hK M ht_pos (y - x))]
      exact tsum_nonneg fun n ↦ (Complex.le_def.mp (hnn n)).1
    · rw [show (∑' n, thetaDressedTrTerm s₁ s₂ ω M t (y - x) n).im =
          ∑' n, (thetaDressedTrTerm s₁ s₂ ω M t (y - x) n).im from
        Complex.imCLM.map_tsum (thetaDressedTrTerm_summable hK M ht_pos (y - x))]
      have hz : ∀ n, (thetaDressedTrTerm s₁ s₂ ω M t (y - x) n).im = 0 := fun n ↦
        (Complex.le_def.mp (hnn n)).2.symm
      simp [hz]

private theorem thetaDressedTrace_props {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (hK : ThetaKMS s₁ s₂ ω)
    {M R_M : ω.GNS →L[ℂ] ω.GNS} {t : ℝ} (ht_pos : 0 < t)
    (hRM_eq : R_M = (thetaResolvent hK).comp M) (hRM_sa : IsSelfAdjoint R_M)
    (hRMΩ_ge1 : 1 ≤ ‖R_M (cycVec ω)‖) :
    let τ_M := thetaDressedTrace hK M ht_pos
    let H_t := ∑' n : ℕ, thetaHeatTerm s₁ s₂ ω t n
    let v := R_M (cycVec ω)
    ‖v‖ ^ 2 ≤ (τ_M 1).re ∧
    (∀ a : A, 0 ≤ a → ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom a v⟫_ℂ).re ≤ (τ_M a).re) ∧
    (∀ ξ : ω.GNS, 0 ≤ (⟪ξ, ((star M).comp (H_t.comp M)) ξ⟫_ℂ).re ∧
      (⟪ξ, ((star M).comp (H_t.comp M)) ξ⟫_ℂ).re ≤ (τ_M 1).re * (⟪ξ, ξ⟫_ℂ).re) := by
  intro τ_M H_t v
  have hRD_sa := thetaResolvent_sa hK
  have hRD_Ω := thetaResolvent_cycVec hK
  have hMstar_Ω : (star M) (cycVec ω) = v := by
    have h := congrArg star hRM_eq
    change star R_M = star ((thetaResolvent hK) * M) at h
    rw [hRM_sa.star_eq, star_mul, hRD_sa.star_eq] at h
    have h1 := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (cycVec ω)) h
    change v = (star M) (thetaResolvent hK (cycVec ω)) at h1
    rw [hRD_Ω] at h1; exact h1.symm
  have htr0 : ∀ a : A, thetaDressedTrTerm s₁ s₂ ω M t a 0 = ⟪v, ω.gnsStarAlgHom a v⟫_ℂ := fun a ↦ by
    dsimp only [thetaDressedTrTerm]
    have h0 : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by decide
    rw [h0, Finset.sum_singleton]
    have hh0 : thetaHeatWt t 0 0 = 1 := by simp [thetaHeatWt]
    rw [hh0, Complex.ofReal_one, one_mul]
    have hlist : thetaSliceBasis s₁ s₂ ω 0 0 = [cycVec ω] := by
      have h1' : thetaEHat s₁ s₂ ω [] [] = cycVec ω := by
        dsimp only [thetaEHat, mUnit, sWord, wordWt]
        simp only [List.foldr_nil, star_one, mul_one, Real.sqrt_one, inv_one, Complex.ofReal_one,
          one_smul, map_one, one_apply_eq_self]
      simp [thetaSliceBasis, pairList, pLen, qLen, wordsOfLen, h1']
    have hlen : (thetaSliceBasis s₁ s₂ ω 0 0).length = 1 := by rw [hlist]; rfl
    have hu : (Finset.univ : Finset (Fin (thetaSliceBasis s₁ s₂ ω 0 0).length)) =
        {⟨0, by omega⟩} := by
      ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
    rw [hu, Finset.sum_singleton]
    have h0' : (thetaSliceBasis s₁ s₂ ω 0 0)[0]'(by omega) = cycVec ω := by simp [hlist]
    rw [h0', hMstar_Ω]
  have hdom_raw : ∀ a : A, 0 ≤ a → (⟪v, ω.gnsStarAlgHom a v⟫_ℂ).re ≤ (τ_M a).re := fun a ha ↦ by
    have hs := (Complex.reCLM.hasSum (thetaDressedTrTerm_summable hK M ht_pos a).hasSum).summable
    have hre : (τ_M a).re = ∑' n : ℕ, (thetaDressedTrTerm s₁ s₂ ω M t a n).re :=
      Complex.reCLM.map_tsum (thetaDressedTrTerm_summable hK M ht_pos a)
    rw [hre, ← htr0 a]
    simpa using hs.sum_le_tsum ({0} : Finset ℕ) fun n _ ↦
      (Complex.le_def.mp (thetaDressedTrTerm_nonneg s₁ s₂ ω M t ha n)).1
  have hv_sq_le : ‖v‖ ^ 2 ≤ (τ_M 1).re := by
    have h := hdom_raw 1 zero_le_one
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
    simpa [sq] using h
  have hv_sq_ge1 : 1 ≤ ‖v‖ ^ 2 := by nlinarith only [hRMΩ_ge1]
  have hdom_ψ : ∀ a : A, 0 ≤ a →
      ((⟪v, v⟫_ℂ)⁻¹ * ⟪v, ω.gnsStarAlgHom a v⟫_ℂ).re ≤ (τ_M a).re := fun a ha ↦ by
    have hnn : 0 ≤ (⟪v, ω.gnsStarAlgHom a v⟫_ℂ).re := (Complex.le_def.mp (gns_inner_nn ω v ha)).1
    have hden : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hden, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← div_eq_inv_mul]
    exact (div_le_self hnn hv_sq_ge1).trans (hdom_raw a ha)
  have hquad : ∀ ξ : ω.GNS, 0 ≤ (⟪ξ, ((star M).comp (H_t.comp M)) ξ⟫_ℂ).re ∧
      (⟪ξ, ((star M).comp (H_t.comp M)) ξ⟫_ℂ).re ≤ (τ_M 1).re * (⟪ξ, ξ⟫_ℂ).re := by
    intro ξ
    have hH_summ := thetaHeatTerm_summable hK ht_pos
    have hinner_eq : ⟪ξ, ((star M).comp (H_t.comp M)) ξ⟫_ℂ = ⟪M ξ, H_t (M ξ)⟫_ℂ := by
      change ⟪ξ, (star M) (H_t (M ξ))⟫_ℂ = ⟪M ξ, H_t (M ξ)⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hs_v : HasSum (fun n ↦ ⟪M ξ, thetaHeatTerm s₁ s₂ ω t n (M ξ)⟫_ℂ) ⟪M ξ, H_t (M ξ)⟫_ℂ :=
      ((innerSL ℂ (M ξ)).comp (ContinuousLinearMap.apply ℂ ω.GNS (M ξ))).hasSum hH_summ.hasSum
    have hs_re : HasSum (fun n ↦ (⟪M ξ, thetaHeatTerm s₁ s₂ ω t n (M ξ)⟫_ℂ).re)
        (⟪M ξ, H_t (M ξ)⟫_ℂ).re := Complex.reCLM.hasSum hs_v
    have hpt : ∀ n : ℕ, (⟪M ξ, thetaHeatTerm s₁ s₂ ω t n (M ξ)⟫_ℂ).re =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaHeatWt t n k *
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2), ξ⟫_ℂ‖ ^ 2 := fun n ↦ by
      dsimp only [thetaHeatTerm]; rw [sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_apply, inner_smul_right, thetaQ_apply, inner_sum]
      have hsum_i :
          (∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ⟪M ξ, ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, M ξ⟫_ℂ •
              (thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2⟫_ℂ) =
          ((∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2), ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hadj : ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, M ξ⟫_ℂ =
            ⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2), ξ⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        rw [inner_smul_right, ← inner_conj_symm (M ξ) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
          hadj, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [hsum_i, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hpt] at hs_re
    rw [hinner_eq, ← hs_re.tsum_eq]
    have hnn : 0 ≤ ∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaHeatWt t n k *
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2), ξ⟫_ℂ‖ ^ 2 :=
      tsum_nonneg fun n ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine ⟨hnn, ?_⟩
    have htr1_re : ∀ n : ℕ, (thetaDressedTrTerm s₁ s₂ ω M t 1 n).re =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaHeatWt t n k *
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2 := fun n ↦ by
      dsimp only [thetaDressedTrTerm]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsum_i :
          (∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
              ω.gnsStarAlgHom 1 ((star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ) =
          ((∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [hsum_i, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hτ1_tsum : (τ_M 1).re = ∑' n : ℕ, (thetaDressedTrTerm s₁ s₂ ω M t 1 n).re :=
      Complex.reCLM.map_tsum (thetaDressedTrTerm_summable hK M ht_pos 1)
    have hs1 := (Complex.reCLM.hasSum (thetaDressedTrTerm_summable hK M ht_pos 1).hasSum).summable
    have hξξ : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hτ1_tsum, hξξ, ← tsum_mul_right]
    have hterm_le : ∀ n : ℕ,
        (∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaHeatWt t n k *
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖⟪(star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2), ξ⟫_ℂ‖ ^ 2) ≤
        (thetaDressedTrTerm s₁ s₂ ω M t 1 n).re * ‖ξ‖ ^ 2 := fun n ↦ by
      rw [htr1_re n, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Real.exp_pos _).le
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_inner_le_norm ((star M) ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)) ξ) 2).trans_eq
        (mul_pow _ _ 2)
    exact hs_re.summable.tsum_le_tsum hterm_le (hs1.mul_right _)
  exact ⟨hv_sq_le, hdom_ψ, hquad⟩

private theorem thetaHeatTrace_ir_bound [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (t : ℝ) (ht : 0 < t), T₀ ≤ t → (thetaHeatTrace hK ht 1).re < 1 + δ := by
  let r : ℝ := max 0 (Real.log (19 / δ))
  have hr_nn : 0 ≤ r := le_max_left _ _
  have hr_log : Real.log (19 / δ) ≤ r := le_max_right _ _
  have hexp_r : Real.exp (-r) ≤ δ / 19 := by
    have h1 : 19 / δ ≤ Real.exp r := by
      rw [← Real.exp_log (show (0 : ℝ) < 19 / δ by positivity)]
      exact Real.exp_le_exp.mpr hr_log
    rw [Real.exp_neg]
    have h2 := inv_anti₀ (show (0 : ℝ) < 19 / δ by positivity) h1
    rwa [inv_div] at h2
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let T₀ : ℝ := 2 + Real.log 4 + r
  refine ⟨T₀, by dsimp only [T₀]; linarith only [hlog4_nn, hr_nn], fun t ht ht_ge ↦ ?_⟩
  have hτ_re : (thetaHeatTrace hK ht 1).re = ∑' n : ℕ, (thetaTrTerm s₁ s₂ ω t 1 n).re :=
    Complex.reCLM.map_tsum (thetaTrTerm_summable hK ht 1)
  have hs_re : Summable (fun n : ℕ ↦ (thetaTrTerm s₁ s₂ ω t 1 n).re) :=
    (Complex.reCLM.hasSum (thetaTrTerm_summable hK ht 1).hasSum).summable
  rw [hτ_re, hs_re.tsum_eq_zero_add]
  have h0 : (thetaTrTerm s₁ s₂ ω t 1 0).re = 1 := by
    dsimp only [thetaTrTerm]
    have h0' : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by decide
    rw [h0', Finset.sum_singleton]
    have hh0 : thetaHeatWt t 0 0 = 1 := by simp [thetaHeatWt]
    rw [hh0, Complex.ofReal_one, one_mul]
    have hlist : thetaSliceBasis s₁ s₂ ω 0 0 = [cycVec ω] := by
      have h1' : thetaEHat s₁ s₂ ω [] [] = cycVec ω := by
        dsimp only [thetaEHat, mUnit, sWord, wordWt]
        simp only [List.foldr_nil, star_one, mul_one, Real.sqrt_one, inv_one, Complex.ofReal_one,
          one_smul, map_one, one_apply_eq_self]
      simp [thetaSliceBasis, pairList, pLen, qLen, wordsOfLen, h1']
    have hlen : (thetaSliceBasis s₁ s₂ ω 0 0).length = 1 := by rw [hlist]; rfl
    have hu : (Finset.univ : Finset (Fin (thetaSliceBasis s₁ s₂ ω 0 0).length)) =
        {⟨0, by omega⟩} := by
      ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
    rw [hu, Finset.sum_singleton]
    have h0'' : (thetaSliceBasis s₁ s₂ ω 0 0)[0]'(by omega) = cycVec ω := by simp [hlist]
    rw [h0'', cycVec_expect, hK.2.2.2.1, Complex.one_re]
  have he1_le : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
  have hgeom : Summable (fun m : ℕ ↦ (9 * Real.exp (-r)) * (Real.exp (-1)) ^ (m + 1)) := by
    have hg := summable_geometric_of_lt_one (Real.exp_pos _).le
      (lt_of_le_of_lt he1_le (by norm_num : (1 / 2 : ℝ) < 1))
    exact ((summable_nat_add_iff 1).mpr hg).mul_left _
  have hterm_le : ∀ m : ℕ, (thetaTrTerm s₁ s₂ ω t 1 (m + 1)).re ≤
      (9 * Real.exp (-r)) * (Real.exp (-1)) ^ (m + 1) := fun m ↦ by
    let n : ℕ := m + 1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hbd1 : (thetaTrTerm s₁ s₂ ω t 1 n).re ≤ thetaHeatBd t n := by
      have hre : (thetaTrTerm s₁ s₂ ω t 1 n).re ≤ ‖thetaTrTerm s₁ s₂ ω t 1 n‖ :=
        Complex.re_le_norm _
      have hnorm : ‖thetaTrTerm s₁ s₂ ω t 1 n‖ ≤ thetaHeatBd t n := by
        dsimp only [thetaTrTerm]
        calc _ ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
              ‖((thetaHeatWt t n k : ℝ) : ℂ) *
                ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                  ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                    ω.gnsStarAlgHom 1 ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Icc (-(n : ℤ)) n,
                (3 * (4 : ℝ) ^ n) * Real.exp (-(t * (n : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (show 0 ≤ thetaHeatWt t n k from (Real.exp_pos _).le)]
              have hsum_i :
                  ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                    ⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                      ω.gnsStarAlgHom 1 ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ =
                  ((thetaSliceBasis s₁ s₂ ω n k).length : ℂ) := by
                simp only [map_one, one_apply_eq_self]
                rw [Finset.sum_congr rfl fun i _ ↦ (thetaSliceBasis_onb hK n k).1 i]; simp
              rw [hsum_i, Complex.norm_natCast]
              have hlen : ((thetaSliceBasis s₁ s₂ ω n k).length : ℝ) ≤ 3 * (4 : ℝ) ^ n := by
                exact_mod_cast thetaSliceBasis_len_le s₁ s₂ ω n k
              have hhwt : thetaHeatWt t n k ≤ Real.exp (-(t * (n : ℝ) ^ 2)) :=
                Real.exp_le_exp.mpr (by nlinarith only [ht, sq_nonneg (k : ℝ)])
              exact (mul_le_mul hhwt hlen (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
                (mul_comm _ _)
          _ = thetaHeatBd t n := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by rw [Int.card_Icc]; omega
              rw [hcard]; dsimp only [thetaHeatBd]; push_cast; ring
      exact hre.trans hnorm
    have hlin : (2 * (n : ℝ) + 1) ≤ 3 * Real.exp (n : ℝ) := by
      have h1' : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := Real.add_one_le_exp (n : ℝ)
      linarith only [h1', Real.exp_pos (n : ℝ)]
    have h4 : (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]; exact (Real.rpow_natCast 4 n).symm
    have hcomb : (n : ℝ) + (n : ℝ) * Real.log 4 + -(t * (n : ℝ) ^ 2) ≤ -r + -(n : ℝ) := by
      have ht_ge' : 2 + Real.log 4 + r ≤ t := ht_ge
      have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
      have h1 : (n : ℝ) * (2 + Real.log 4 + r) ≤ t * (n : ℝ) ^ 2 := by
        nlinarith only [ht_ge', hn1, hn_le, hlog4_nn, hr_nn]
      have h2 : r ≤ r * (n : ℝ) := by nlinarith only [hn1, hr_nn]
      nlinarith only [h1, h2]
    have hbd2 : thetaHeatBd t n ≤ (9 * Real.exp (-r)) * (Real.exp (-1)) ^ n := by
      dsimp only [thetaHeatBd]
      calc ((2 * (n : ℝ) + 1) * (3 * (4 : ℝ) ^ n)) * Real.exp (-(t * (n : ℝ) ^ 2))
          ≤ ((3 * Real.exp (n : ℝ)) * (3 * Real.exp ((n : ℝ) * Real.log 4))) *
              Real.exp (-(t * (n : ℝ) ^ 2)) := by
            rw [h4]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlin (by positivity)) (Real.exp_pos _).le
        _ = 9 * (Real.exp (n : ℝ) * Real.exp ((n : ℝ) * Real.log 4) *
              Real.exp (-(t * (n : ℝ) ^ 2))) := by ring
        _ = 9 * Real.exp ((n : ℝ) + (n : ℝ) * Real.log 4 + -(t * (n : ℝ) ^ 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ 9 * Real.exp (-r + -(n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomb) (by norm_num)
        _ = (9 * Real.exp (-r)) * (Real.exp (-1)) ^ n := by
            rw [Real.exp_add, ← mul_assoc, ← Real.exp_nat_mul]; congr 2; ring
    exact hbd1.trans hbd2
  have htail_le : ∑' m : ℕ, (thetaTrTerm s₁ s₂ ω t 1 (m + 1)).re ≤ 18 * Real.exp (-r) := by
    have h1 := ((summable_nat_add_iff 1).mpr hs_re).tsum_le_tsum hterm_le hgeom
    have h2 : ∑' m : ℕ, (9 * Real.exp (-r)) * (Real.exp (-1)) ^ (m + 1) ≤
        (9 * Real.exp (-r)) * 2 := by
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hg := summable_geometric_of_lt_one (Real.exp_pos _).le
        (lt_of_le_of_lt he1_le (by norm_num : (1 / 2 : ℝ) < 1))
      have hsub : ∑' m : ℕ, (Real.exp (-1)) ^ (m + 1) ≤ ∑' n : ℕ, (Real.exp (-1)) ^ n := by
        rw [hg.tsum_eq_zero_add]; simp [pow_zero]
      have hval : ∑' n : ℕ, (Real.exp (-1)) ^ n ≤ 2 := by
        rw [tsum_geometric_of_lt_one (Real.exp_pos _).le
          (lt_of_le_of_lt he1_le (by norm_num : (1 / 2 : ℝ) < 1))]
        have hpos : (0 : ℝ) < 1 - Real.exp (-1) := by linarith only [he1_le]
        exact (inv_le_comm₀ hpos (by norm_num)).mpr (by linarith only [he1_le])
      exact hsub.trans hval
    linarith only [h1, h2]
  have h18 : 18 * Real.exp (-r) < δ := by linarith only [hexp_r, hδ]
  linarith only [h0, htail_le, h18]

private theorem thetaQ_norm_sq_eq_sum {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (n : ℕ) (k : ℤ) (ξ : ω.GNS) :
    ‖thetaQ s₁ s₂ ω n k ξ‖ ^ 2 =
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, ξ⟫_ℂ‖ ^ 2 := by
  have h1' : ⟪thetaQ s₁ s₂ ω n k ξ, thetaQ s₁ s₂ ω n k ξ⟫_ℂ =
      ⟪ξ, thetaQ s₁ s₂ ω n k ξ⟫_ℂ := by
    rw [← sa_inner_right (thetaQ_sa s₁ s₂ ω n k)]
    have hi := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ) (thetaQ_idem hK n k)
    simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun v ↦ ⟪ξ, v⟫_ℂ) hi
  have h2' : ⟪ξ, thetaQ s₁ s₂ ω n k ξ⟫_ℂ =
      ((∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [thetaQ_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm ξ ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
      Complex.mul_conj', ← Complex.ofReal_pow]
  have hre := congrArg Complex.re (h1'.trans h2')
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_re] at hre
  simpa [sq] using hre

private theorem thetaParseval {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    (ξ : ω.GNS) :
    HasSum
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, ξ⟫_ℂ‖ ^ 2)
      (‖ξ‖ ^ 2) := by
  refine hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _ |>.mpr ?_
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have ht : Filter.Tendsto (fun N : ℕ ↦ ‖thetaPn s₁ s₂ ω N ξ‖ ^ 2) Filter.atTop (𝓝 (‖ξ‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto ξ).comp (thetaPn_tendsto hK hgen ξ)
  refine ht.congr fun N ↦ ?_
  have h1' := thetaQ_orth_sum_norm_sq hK 0 (N + 1) (fun _ _ ↦ 1) ξ
  simp only [Nat.Ico_zero_eq_range, Complex.ofReal_one, one_smul, one_pow, one_mul] at h1'
  change ‖(∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      thetaQ s₁ s₂ ω n k) ξ‖ ^ 2 = _
  rw [h1']
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  exact thetaQ_norm_sq_eq_sum hK n k ξ

private theorem thetaResolvent_sq_tail_bound {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) (N : ℕ) {v : ω.GNS} (hv : thetaPn s₁ s₂ ω N v = 0) :
    ‖thetaResolvent hK v‖ ^ 2 ≤ (1 + ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ‖v‖ ^ 2 := by
  have hkill : ∀ n ≤ N, ∀ k ∈ Finset.Icc (-(n : ℤ)) n, thetaQ s₁ s₂ ω n k v = 0 := by
    intro n hn k hk
    have hcomp : (thetaQ s₁ s₂ ω n k).comp (thetaPn s₁ s₂ ω N) = thetaQ s₁ s₂ ω n k := by
      dsimp only [thetaPn]
      rw [comp_sum_clm, Finset.sum_eq_single n]
      · dsimp only [thetaQn]
        rw [comp_sum_clm, Finset.sum_eq_single k]
        · exact thetaQ_idem hK n k
        · intro k' _ hne; exact thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).2.symm
        · intro h; exact absurd hk h
      · intro n' _ hne
        dsimp only [thetaQn]
        rw [comp_sum_clm]
        refine Finset.sum_eq_zero fun k' _ ↦
          thetaQ_orth hK fun h ↦ hne (Prod.mk.inj h).1.symm
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v) hcomp
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h
    exact h.symm
  have ht : Filter.Tendsto (fun M : ℕ ↦ ‖thetaPartialR s₁ s₂ ω M v‖ ^ 2) Filter.atTop
      (𝓝 (‖thetaResolvent hK v‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp
      (((ContinuousLinearMap.apply ℂ ω.GNS v).continuous.tendsto _).comp
        (thetaResolvent_tendsto hK))
  refine le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨N + 1, fun M hM ↦ ?_⟩)
  have h1' := thetaQ_orth_sum_norm_sq hK 0 (M + 1) thetaMu v
  simp only [Nat.Ico_zero_eq_range] at h1'
  change ‖thetaPartialR s₁ s₂ ω M v‖ ^ 2 ≤ _
  rw [show thetaPartialR s₁ s₂ ω M =
      ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k from rfl, h1']
  calc ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (thetaMu n k) ^ 2 * ‖thetaQ s₁ s₂ ω n k v‖ ^ 2
      ≤ ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          (1 + ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ‖thetaQ s₁ s₂ ω n k v‖ ^ 2 := by
        refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
        by_cases hn : n ≤ N
        · rw [hkill n hn k hk, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
        · have hge : N + 1 ≤ n := by omega
          have hsq_le : (thetaMu n k) ^ 2 ≤ (1 + ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            dsimp only [thetaMu, thetaLam]
            rw [inv_pow, Real.sq_sqrt (by positivity)]
            refine inv_anti₀ (by positivity) ?_
            have hcast : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
            nlinarith only [hcast, sq_nonneg (k : ℝ)]
          exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    _ = (1 + ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ‖thetaQ s₁ s₂ ω n k v‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by rw [Finset.mul_sum]
    _ ≤ (1 + ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (thetaBessel hK M v) (by positivity)

private theorem fluct_sq_op_le {ω : A →ₚ[ℂ] ℂ} {R_D M R_M : ω.GNS →L[ℂ] ω.GNS}
    (hRD_sa : IsSelfAdjoint R_D) (hRM_eq : R_M = R_D.comp M) (hRM_sa : IsSelfAdjoint R_M) :
    (star R_M).comp R_M = ((star M).comp (R_D.comp R_D)).comp M ∧
    (∀ v : ω.GNS, ‖R_M v‖ ≤ ‖M‖ * ‖R_D v‖) ∧
    (∀ v : ω.GNS, (⟪v, ((star R_M).comp R_M) v⟫_ℂ).re ≤
      (‖M‖ * ‖M‖) * (⟪v, (R_D.comp R_D) v⟫_ℂ).re) := by
  have hRM_left : R_M = (star M).comp R_D := by
    have h := congrArg star hRM_eq
    change star R_M = star (R_D * M) at h
    rwa [hRM_sa.star_eq, star_mul, hRD_sa.star_eq] at h
  have hsq_eq : (star R_M).comp R_M = ((star M).comp (R_D.comp R_D)).comp M := by
    change star R_M * R_M = star M * (R_D * R_D) * M
    rw [hRM_sa.star_eq]
    have hmul : R_M * R_M = ((star M).comp R_D) * (R_D.comp M) :=
      congrArg₂ (· * ·) hRM_left hRM_eq
    rw [hmul]; ext v; rfl
  have hnorm_le : ∀ v : ω.GNS, ‖R_M v‖ ≤ ‖M‖ * ‖R_D v‖ := fun v ↦ by
    rw [hRM_left, ContinuousLinearMap.comp_apply]
    exact ((star M).le_opNorm (R_D v)).trans_eq (by rw [norm_star])
  have hquad : ∀ v : ω.GNS, (⟪v, ((star R_M).comp R_M) v⟫_ℂ).re ≤
      (‖M‖ * ‖M‖) * (⟪v, (R_D.comp R_D) v⟫_ℂ).re := fun v ↦ by
    have hL : (⟪v, ((star R_M).comp R_M) v⟫_ℂ).re = ‖R_M v‖ ^ 2 := by
      change (⟪v, (star R_M) (R_M v)⟫_ℂ).re = ‖R_M v‖ ^ 2
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]; simp [sq]
    have hR : (⟪v, (R_D.comp R_D) v⟫_ℂ).re = ‖R_D v‖ ^ 2 := by
      change (⟪v, R_D (R_D v)⟫_ℂ).re = ‖R_D v‖ ^ 2
      rw [sa_inner_right hRD_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hL, hR]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le v) 2
    rw [mul_pow] at hsq
    simpa only [sq] using hsq
  exact ⟨hsq_eq, hnorm_le, hquad⟩

private noncomputable def fluctLam (c : ℝ) (N : ℕ) : ℝ :=
  c ^ 2 / (1 + ((N + 1 : ℕ) : ℝ) ^ 2)

private theorem fluctLam_pos {c : ℝ} (hc : 1 ≤ c) (N : ℕ) : 0 < fluctLam c N := by
  dsimp only [fluctLam]; positivity

private theorem fluctLam_strictAnti {c : ℝ} (hc : 1 ≤ c) (N : ℕ) :
    fluctLam c (N + 1) < fluctLam c N := by
  dsimp only [fluctLam]
  refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
  have hlt : ((N + 1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (N + 1)
  nlinarith only [hlt, Nat.cast_nonneg (α := ℝ) (N + 1)]

private noncomputable def fluctRamp (c : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 ((x ^ 2 - 4 * fluctLam c (N + 1)) / (4 * fluctLam c N - 4 * fluctLam c (N + 1))))

private theorem fluctRamp_continuous (c : ℝ) (N : ℕ) : Continuous (fluctRamp c N) := by
  unfold fluctRamp
  exact continuous_const.max (continuous_const.min
    (((continuous_pow 2).sub continuous_const).div_const _))

private theorem fluctRamp_nonneg (c : ℝ) (N : ℕ) (x : ℝ) : 0 ≤ fluctRamp c N x :=
  le_max_left _ _

private theorem fluctRamp_le_one (c : ℝ) (N : ℕ) (x : ℝ) : fluctRamp c N x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem fluctRamp_eq_zero {c : ℝ} (hc : 1 ≤ c) (N : ℕ) {x : ℝ}
    (hx : x ^ 2 ≤ 4 * fluctLam c (N + 1)) : fluctRamp c N x = 0 := by
  dsimp only [fluctRamp]
  have hden : 0 < 4 * fluctLam c N - 4 * fluctLam c (N + 1) := by
    have h := fluctLam_strictAnti hc N; linarith only [h]
  have hle : (x ^ 2 - 4 * fluctLam c (N + 1)) / (4 * fluctLam c N - 4 * fluctLam c (N + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) hden.le
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

private theorem fluctRamp_eq_one {c : ℝ} (hc : 1 ≤ c) (N : ℕ) {x : ℝ}
    (hx : 4 * fluctLam c N ≤ x ^ 2) : fluctRamp c N x = 1 := by
  dsimp only [fluctRamp]
  have hden : 0 < 4 * fluctLam c N - 4 * fluctLam c (N + 1) := by
    have h := fluctLam_strictAnti hc N; linarith only [h]
  have hge : 1 ≤ (x ^ 2 - 4 * fluctLam c (N + 1)) / (4 * fluctLam c N - 4 * fluctLam c (N + 1)) :=
    (one_le_div hden).mpr (by linarith only [hx])
  rw [min_eq_left hge, max_eq_right zero_le_one]

private theorem fluctRamp_mono {c : ℝ} (hc : 1 ≤ c) (N : ℕ) (x : ℝ) :
    fluctRamp c N x ≤ fluctRamp c (N + 1) x := by
  by_cases h : x ^ 2 ≤ 4 * fluctLam c (N + 1)
  · rw [fluctRamp_eq_zero hc N h]; exact fluctRamp_nonneg c (N + 1) x
  · push Not at h
    rw [fluctRamp_eq_one hc (N + 1) h.le]; exact fluctRamp_le_one c N x

private noncomputable def fluctShell (t c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => heatFn t x * fluctRamp c 0 x
  | N + 1, x => heatFn t x * (fluctRamp c (N + 1) x - fluctRamp c N x)

private theorem fluctShell_continuous {t : ℝ} (ht : 0 < t) (c : ℝ) (N : ℕ) :
    Continuous (fluctShell t c N) := by
  cases N with
  | zero => exact (heatFn_continuous ht).mul (fluctRamp_continuous c 0)
  | succ N =>
    exact (heatFn_continuous ht).mul
      ((fluctRamp_continuous c (N + 1)).sub (fluctRamp_continuous c N))

private theorem fluctShell_nonneg {c : ℝ} (hc : 1 ≤ c) (t : ℝ) (N : ℕ) (x : ℝ) :
    0 ≤ fluctShell t c N x := by
  cases N with
  | zero => exact mul_nonneg (heatFn_nonneg t x) (fluctRamp_nonneg c 0 x)
  | succ N =>
    exact mul_nonneg (heatFn_nonneg t x) (sub_nonneg.mpr (fluctRamp_mono hc N x))

private theorem fluctShell_sum_eq (t c : ℝ) (K : ℕ) (x : ℝ) :
    ∑ N ∈ Finset.range (K + 1), fluctShell t c N x = heatFn t x * fluctRamp c K x := by
  induction K with
  | zero => simp [fluctShell]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    dsimp only [fluctShell]; ring

private theorem thetaSum_pull {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} {ι : Type}
    (K : ℕ) (s : Finset ι)
    (f : ∀ (n : ℕ) (k : ℤ), Fin (thetaSliceBasis s₁ s₂ ω n k).length → ι → ℝ) :
    ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, ∑ j ∈ s, f n k i j =
    ∑ j ∈ s, ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, f n k i j := by
  have h1 : ∀ (n : ℕ) (k : ℤ),
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, ∑ j ∈ s, f n k i j =
      ∑ j ∈ s, ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, f n k i j :=
    fun _ _ ↦ Finset.sum_comm
  have h2 : ∀ (n : ℕ),
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ j ∈ s,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, f n k i j =
      ∑ j ∈ s, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, f n k i j :=
    fun _ ↦ Finset.sum_comm
  simp_rw [h1, h2]; exact Finset.sum_comm

private theorem thetaSum_comm {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ} (K N : ℕ)
    (f : ∀ (n : ℕ) (k : ℤ), Fin (thetaSliceBasis s₁ s₂ ω n k).length →
      ∀ (m : ℕ) (l : ℤ), Fin (thetaSliceBasis s₁ s₂ ω m l).length → ℝ) :
    ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
          ∑ j : Fin (thetaSliceBasis s₁ s₂ ω m l).length, f n k i m l j =
    ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
      ∑ j : Fin (thetaSliceBasis s₁ s₂ ω m l).length,
        ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length, f n k i m l j := by
  rw [thetaSum_pull K (Finset.range (N + 1))
    (fun n k i m ↦ ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
      ∑ j : Fin (thetaSliceBasis s₁ s₂ ω m l).length, f n k i m l j)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [thetaSum_pull K (Finset.Icc (-(m : ℤ)) m)
    (fun n k i l ↦ ∑ j : Fin (thetaSliceBasis s₁ s₂ ω m l).length, f n k i m l j)]
  refine Finset.sum_congr rfl fun l _ ↦
    thetaSum_pull K Finset.univ (fun n k i j ↦ f n k i m l j)

private theorem thetaFluct_support_trace_bound {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {M R_M : ω.GNS →L[ℂ] ω.GNS}
    (hRM_eq : R_M = (thetaResolvent hK).comp M) (hRM_sa : IsSelfAdjoint R_M)
    {c B_φ : ℝ} (hc1 : 1 ≤ c) (hcM : ‖M‖ ≤ c) (hB_nn : 0 ≤ B_φ)
    (N : ℕ) {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_nn : ∀ x : ℝ, 0 ≤ φ x)
    (hφ_bd : ∀ x ∈ spectrum ℝ R_M, φ x ≤ B_φ)
    (hφ_supp : ∀ x : ℝ, x ^ 2 ≤ 4 * fluctLam c N → φ x = 0) (K : ℕ) :
    ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
            cfc φ R_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re ≤
      (‖R_M‖ ^ 2 / fluctLam c N) *
        ((((N + 1 : ℕ) : ℝ) * (2 * (N : ℝ) + 1) * (3 * (4 : ℝ) ^ N)) * B_φ) := by
  let lam : ℝ := fluctLam c N
  have hlam_pos : 0 < lam := fluctLam_pos hc1 N
  let T : ω.GNS →L[ℂ] ω.GNS := cfc φ R_M
  let S : ω.GNS →L[ℂ] ω.GNS := cfc (Real.sqrt ∘ φ) R_M
  have hS_sa : IsSelfAdjoint S := cfc_predicate (Real.sqrt ∘ φ) R_M
  have hS_sq : S * S = T := by
    dsimp only [S, T]
    rw [← cfc_mul (Real.sqrt ∘ φ) (Real.sqrt ∘ φ) R_M
      (Real.continuous_sqrt.comp hφ_cont).continuousOn
      (Real.continuous_sqrt.comp hφ_cont).continuousOn]
    exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (hφ_nn x)
  have hT_norm : ‖T‖ ≤ B_φ :=
    norm_cfc_le hB_nn fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn x)]; exact hφ_bd x hx
  have hS_norm_sq : ‖S‖ ^ 2 ≤ B_φ := by
    have h := CStarRing.norm_star_mul_self (x := S)
    rw [hS_sa.star_eq, hS_sq] at h
    simpa only [sq] using h.symm.trans_le hT_norm
  have hcomm : R_M * S = S * R_M := by
    dsimp only [S]
    have hc1' : ContinuousOn (fun x : ℝ ↦ x) (spectrum ℝ R_M) := continuous_id.continuousOn
    have hc2' : ContinuousOn (Real.sqrt ∘ φ) (spectrum ℝ R_M) :=
      (Real.continuous_sqrt.comp hφ_cont).continuousOn
    conv_lhs => arg 1; rw [← cfc_id' ℝ R_M]
    conv_rhs => arg 2; rw [← cfc_id' ℝ R_M]
    rw [← cfc_mul _ _ R_M hc1' hc2', ← cfc_mul _ _ R_M hc2' hc1']
    exact cfc_congr fun x _ ↦ mul_comm _ _
  have hquad_lb : ∀ e : ω.GNS, 4 * lam * ‖S e‖ ^ 2 ≤ ‖R_M (S e)‖ ^ 2 := fun e ↦ by
    let g : ℝ → ℝ := fun x ↦ x * x * φ x - 4 * lam * φ x
    have hg_cont : Continuous g :=
      ((continuous_id.mul continuous_id).mul hφ_cont).sub (continuous_const.mul hφ_cont)
    have hg_nn : ∀ x ∈ spectrum ℝ R_M, 0 ≤ g x := fun x _ ↦ by
      dsimp only [g]
      by_cases hx : x ^ 2 ≤ 4 * lam
      · rw [hφ_supp x hx]; ring_nf; exact le_rfl
      · push Not at hx
        have hx' : 4 * lam ≤ x * x := by simpa only [sq] using hx.le
        have hmul := mul_le_mul_of_nonneg_right hx' (hφ_nn x)
        linarith only [hmul]
    have hcfc_g : cfc g R_M = R_M * R_M * T - (4 * lam : ℝ) • T := by
      dsimp only [g, T]
      have hc_id : ContinuousOn (fun x : ℝ ↦ x) (spectrum ℝ R_M) := continuous_id.continuousOn
      have hc_sq : ContinuousOn (fun x : ℝ ↦ x * x) (spectrum ℝ R_M) := hc_id.mul hc_id
      have hc_φ : ContinuousOn φ (spectrum ℝ R_M) := hφ_cont.continuousOn
      rw [cfc_sub (a := R_M) (fun x ↦ x * x * φ x) (fun x ↦ 4 * lam * φ x)
          (hc_sq.mul hc_φ) (continuousOn_const.mul hc_φ),
        cfc_mul (fun x ↦ x * x) φ R_M hc_sq hc_φ,
        cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) R_M hc_id hc_id,
        cfc_id' ℝ R_M, cfc_const_mul (4 * lam) φ R_M hc_φ]
    have hnn := clm_cfc_nonneg_inner_re hRM_sa hg_cont hg_nn e
    rw [hcfc_g] at hnn
    have h1' : (⟪e, (R_M * R_M * T) e⟫_ℂ).re = ‖R_M (S e)‖ ^ 2 := by
      have heq : R_M * R_M * T = S * (R_M * R_M) * S := by
        rw [← hS_sq]
        calc R_M * R_M * (S * S) = R_M * (R_M * S) * S := by simp only [mul_assoc]
          _ = R_M * (S * R_M) * S := by rw [hcomm]
          _ = (R_M * S) * R_M * S := by simp only [mul_assoc]
          _ = S * (R_M * R_M) * S := by rw [hcomm]; simp only [mul_assoc]
      rw [heq]
      change (⟪e, S (R_M (R_M (S e)))⟫_ℂ).re = ‖R_M (S e)‖ ^ 2
      rw [sa_inner_right hS_sa, sa_inner_right hRM_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
    have h2' : (⟪e, ((4 * lam : ℝ) • T) e⟫_ℂ).re = 4 * lam * ‖S e‖ ^ 2 := by
      rw [smul_apply, ← Complex.coe_smul, inner_smul_right, ← hS_sq]
      change (((4 * lam : ℝ) : ℂ) * ⟪e, S (S e)⟫_ℂ).re = _
      rw [sa_inner_right hS_sa, inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [sub_apply, inner_sub_right, Complex.sub_re, h1', h2'] at hnn
    linarith only [hnn]
  have hRM_le := (fluct_sq_op_le (thetaResolvent_sa hK) hRM_eq hRM_sa).2.1
  have hpt_le : ∀ e : ω.GNS, ‖S e‖ ^ 2 ≤ (‖R_M‖ ^ 2 / lam) * ‖thetaPn s₁ s₂ ω N (S e)‖ ^ 2 := by
    intro e
    let w : ω.GNS := S e
    let w₁ : ω.GNS := thetaPn s₁ s₂ ω N w
    let w₂ : ω.GNS := w - w₁
    have hPw2 : thetaPn s₁ s₂ ω N w₂ = 0 := by
      dsimp only [w₂, w₁]
      rw [map_sub]
      have hi := congrArg (fun P : ω.GNS →L[ℂ] ω.GNS ↦ P w) (thetaPn_idem hK N)
      simpa only [ContinuousLinearMap.comp_apply, sub_self] using
        congrArg (thetaPn s₁ s₂ ω N w - ·) hi
    have hw2_le : ‖w₂‖ ≤ ‖w‖ := by
      have horth : ⟪w₁, w₂⟫_ℂ = 0 := by
        dsimp only [w₁]
        rw [← sa_inner_right (thetaPn_sa s₁ s₂ ω N), hPw2, inner_zero_right]
      have hpyth : ‖w‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := by
        have hre := congrArg Complex.re (show ⟪w, w⟫_ℂ = ⟪w₁ + w₂, w₁ + w₂⟫_ℂ by
          dsimp only [w₂]; rw [add_sub_cancel])
        rw [inner_add_left, inner_add_right, inner_add_right, horth,
          show ⟪w₂, w₁⟫_ℂ = 0 by rw [← inner_conj_symm, horth, map_zero],
          add_zero, zero_add, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
          inner_self_eq_norm_sq_to_K] at hre
        simpa only [Complex.add_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
          Complex.ofReal_re] using hre
      nlinarith only [hpyth, sq_nonneg ‖w₁‖, norm_nonneg w₂, norm_nonneg w]
    have hRM_w2 : ‖R_M w₂‖ ≤ Real.sqrt lam * ‖w‖ := by
      have htail := thetaResolvent_sq_tail_bound hK N hPw2
      have hsq : ‖R_M w₂‖ ^ 2 ≤ lam * ‖w‖ ^ 2 := by
        calc ‖R_M w₂‖ ^ 2 ≤ (‖M‖ * ‖thetaResolvent hK w₂‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hRM_le w₂) 2
          _ = ‖M‖ ^ 2 * ‖thetaResolvent hK w₂‖ ^ 2 := mul_pow _ _ _
          _ ≤ c ^ 2 * ‖thetaResolvent hK w₂‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcM 2) (sq_nonneg _)
          _ ≤ c ^ 2 * ((1 + ((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ‖w₂‖ ^ 2) :=
              mul_le_mul_of_nonneg_left htail (sq_nonneg _)
          _ = lam * ‖w₂‖ ^ 2 := by dsimp only [lam, fluctLam]; ring
          _ ≤ lam * ‖w‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw2_le 2) hlam_pos.le
      have hsq' : ‖R_M w₂‖ ^ 2 ≤ (Real.sqrt lam * ‖w‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlam_pos.le]; exact hsq
      nlinarith only [hsq', norm_nonneg (R_M w₂), mul_nonneg (Real.sqrt_nonneg lam) (norm_nonneg w)]
    have htri : 2 * Real.sqrt lam * ‖w‖ ≤ ‖R_M‖ * ‖w₁‖ + Real.sqrt lam * ‖w‖ := by
      have hlb : 2 * Real.sqrt lam * ‖w‖ ≤ ‖R_M w‖ := by
        have hsq : (2 * Real.sqrt lam * ‖w‖) ^ 2 ≤ ‖R_M w‖ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hlam_pos.le]
          have h := hquad_lb e; linarith only [h]
        have hnn : 0 ≤ 2 * Real.sqrt lam * ‖w‖ := by positivity
        nlinarith only [hsq, norm_nonneg (R_M w), hnn]
      have hsplit : R_M w = R_M w₁ + R_M w₂ := by
        rw [← map_add]; congr 1; dsimp only [w₂]; abel
      calc 2 * Real.sqrt lam * ‖w‖ ≤ ‖R_M w‖ := hlb
        _ = ‖R_M w₁ + R_M w₂‖ := by rw [hsplit]
        _ ≤ ‖R_M w₁‖ + ‖R_M w₂‖ := norm_add_le _ _
        _ ≤ ‖R_M‖ * ‖w₁‖ + Real.sqrt lam * ‖w‖ := add_le_add (R_M.le_opNorm w₁) hRM_w2
    have hsub : Real.sqrt lam * ‖w‖ ≤ ‖R_M‖ * ‖w₁‖ := by linarith only [htri]
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg lam) (norm_nonneg w)) hsub 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hlam_pos.le] at hsq
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam_pos]; linarith only [hsq]
  have hPn_norm_sq : ∀ ξ : ω.GNS, ‖thetaPn s₁ s₂ ω N ξ‖ ^ 2 =
      ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
        ∑ j : Fin (thetaSliceBasis s₁ s₂ ω m l).length,
          ‖⟪(thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2, ξ⟫_ℂ‖ ^ 2 := fun ξ ↦ by
    have h1' := thetaQ_orth_sum_norm_sq hK 0 (N + 1) (fun _ _ ↦ 1) ξ
    simp only [Nat.Ico_zero_eq_range, Complex.ofReal_one, one_smul, one_pow, one_mul] at h1'
    change ‖(∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
        thetaQ s₁ s₂ ω m l) ξ‖ ^ 2 = _
    rw [h1']
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
      thetaQ_norm_sq_eq_sum hK m l ξ
  have hinner_eq : ∀ e : ω.GNS, (⟪e, T e⟫_ℂ).re = ‖S e‖ ^ 2 := fun e ↦ by
    rw [← hS_sq]; change (⟪e, S (S e)⟫_ℂ).re = _
    rw [sa_inner_right hS_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
  have hsum_step :
      ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
              T ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re ≤
      (‖R_M‖ ^ 2 / lam) *
        ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
          ∑ j : Fin (thetaSliceBasis s₁ s₂ ω m l).length,
            ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
              ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                    S ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2)⟫_ℂ‖ ^ 2 := by
    calc _ = ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              ‖S ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun i _ ↦ hinner_eq _
      _ ≤ ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              (‖R_M‖ ^ 2 / lam) *
                ‖thetaPn s₁ s₂ ω N (S ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))‖ ^ 2 :=
            Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k _ ↦
              Finset.sum_le_sum fun i _ ↦ hpt_le _
      _ = (‖R_M‖ ^ 2 / lam) *
            ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
              ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
                  ∑ j : Fin (thetaSliceBasis s₁ s₂ ω m l).length,
                    ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                        S ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2)⟫_ℂ‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; rw [hPn_norm_sq]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sa_inner_right hS_sa, ← inner_conj_symm, Complex.norm_conj]
      _ = (‖R_M‖ ^ 2 / lam) *
            ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
              ∑ j : Fin (thetaSliceBasis s₁ s₂ ω m l).length,
                ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
                  ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                    ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                        S ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2)⟫_ℂ‖ ^ 2 :=
            congrArg ((‖R_M‖ ^ 2 / lam) * ·) (thetaSum_comm K N fun n k i m l j ↦
              ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                S ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2)⟫_ℂ‖ ^ 2)
  refine hsum_step.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
        ∑ j : Fin (thetaSliceBasis s₁ s₂ ω m l).length,
          ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                  S ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2)⟫_ℂ‖ ^ 2
      ≤ ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
          ∑ _j : Fin (thetaSliceBasis s₁ s₂ ω m l).length, B_φ := by
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l _ ↦
          Finset.sum_le_sum fun j _ ↦ ?_
        have hb : ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
              ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                    S ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2)⟫_ℂ‖ ^ 2 ≤
            ‖S ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2)‖ ^ 2 := by
          have h1' : ∀ n k, ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                  S ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2)⟫_ℂ‖ ^ 2 =
              ‖thetaQ s₁ s₂ ω n k (S ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2))‖ ^ 2 := fun n k ↦
            (thetaQ_norm_sq_eq_sum hK n k _).symm
          simp_rw [h1']; exact thetaBessel hK K _
        have he1 : ‖(thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2‖ = 1 := by
          have hsq : ‖(thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2‖ ^ 2 = 1 := by
            have h := congrArg Complex.re ((thetaSliceBasis_onb hK m l).1 j)
            rw [inner_self_eq_norm_sq_to_K] at h; simpa [sq] using h
          nlinarith only [hsq, norm_nonneg ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2)]
        have hSe : ‖S ((thetaSliceBasis s₁ s₂ ω m l)[j.1]'j.2)‖ ^ 2 ≤ B_φ := by
          have h := (S.le_opNorm _).trans_eq (by rw [he1, mul_one])
          exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hS_norm_sq
        exact hb.trans hSe
    _ ≤ ∑ _m ∈ Finset.range (N + 1),
          ((2 * (N : ℝ) + 1) * (3 * (4 : ℝ) ^ N)) * B_φ := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have h1' : ∑ l ∈ Finset.Icc (-(m : ℤ)) m,
              ∑ _j : Fin (thetaSliceBasis s₁ s₂ ω m l).length, B_φ ≤
            ∑ _l ∈ Finset.Icc (-(m : ℤ)) m, (3 * (4 : ℝ) ^ N) * B_φ := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hB_nn
          have hlen : ((thetaSliceBasis s₁ s₂ ω m l).length : ℝ) ≤ 3 * (4 : ℝ) ^ m := by
            exact_mod_cast thetaSliceBasis_len_le s₁ s₂ ω m l
          have hpow : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ N :=
            pow_le_pow_right₀ (by norm_num) hm_le
          linarith only [hlen, hpow]
        refine h1'.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        have hcard : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by rw [Int.card_Icc]; omega
        rw [hcard]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hB_nn
        have hm_cast : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le
        push_cast; linarith only [hm_cast]
    _ = (((N + 1 : ℕ) : ℝ) * (2 * (N : ℝ) + 1) * (3 * (4 : ℝ) ^ N)) * B_φ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private noncomputable def fluctShellBd (t c R_norm : ℝ) : ℕ → ℝ
  | 0 => (R_norm ^ 2 / fluctLam c 1) *
      ((((2 : ℕ) : ℝ) * (2 * (1 : ℝ) + 1) * (3 * (4 : ℝ) ^ 1)) * heatFn t R_norm)
  | N + 1 => (R_norm ^ 2 / fluctLam c (N + 2)) *
      ((((N + 3 : ℕ) : ℝ) * (2 * ((N + 2 : ℕ) : ℝ) + 1) * (3 * (4 : ℝ) ^ (N + 2))) *
        Real.exp (t * (1 - (1 + ((N + 1 : ℕ) : ℝ) ^ 2) / (4 * c ^ 2))))

private theorem fluctShellBd_summable {t c R_norm : ℝ} (ht : 0 < t) (hc : 1 ≤ c) :
    Summable (fluctShellBd t c R_norm) := by
  rw [← summable_nat_add_iff 1]
  let α : ℝ := t / (4 * c ^ 2)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let C₀ : ℝ := (R_norm ^ 2 / c ^ 2) * (108 * 16 * Real.exp (t + 16))
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Real.log 4 + 7) / α)
  have hgeom : Summable (fun N : ℕ ↦ C₀ * (Real.exp (-1)) ^ (N + 1)) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).comp_injective Nat.succ_injective).mul_left C₀
  refine Summable.of_nonneg_of_le (f := fun N : ℕ ↦
      if N < N₀ then fluctShellBd t c R_norm (N + 1) else C₀ * (Real.exp (-1)) ^ (N + 1))
    (fun N ↦ by
      dsimp only [fluctShellBd]
      have hlam := fluctLam_pos hc (N + 2)
      positivity) (fun N ↦ ?_) ?_
  · by_cases hlt : N < N₀
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt]
      have hnge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_not_lt hlt
      let m : ℝ := ((N + 1 : ℕ) : ℝ)
      have hm_ge1 : 1 ≤ m := by dsimp only [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
      have hm_ge : (N₀ : ℝ) ≤ m := by dsimp only [m]; push_cast; linarith only [hnge]
      have hαm : Real.log 4 + 7 ≤ α * m := by
        have h1' : Real.log 4 + 7 < (N₀ : ℝ) * α := (div_lt_iff₀ hα_pos).mp hN₀
        have h2' : α * (N₀ : ℝ) ≤ α * m := mul_le_mul_of_nonneg_left hm_ge hα_pos.le
        linarith only [h1', h2', mul_comm (N₀ : ℝ) α]
      have hlam_inv : (fluctLam c (N + 2))⁻¹ = (1 + (m + 2) ^ 2) / c ^ 2 := by
        dsimp only [fluctLam, m]; push_cast; field_simp; ring
      have hpoly :
          (1 + (m + 2) ^ 2) * ((m + 2) * (2 * (m + 1) + 1)) ≤ 36 * Real.exp (4 * m + 16) := by
        have h1' : m + 2 ≤ Real.exp (m + 2) := by linarith [Real.add_one_le_exp (m + 2)]
        have h2' : 1 + (m + 2) ^ 2 ≤ 2 * (m + 2) ^ 2 := by nlinarith only [hm_ge1]
        have h3' : 2 * (m + 1) + 1 ≤ 3 * (m + 2) := by linarith only [hm_ge1]
        have h4' : (m + 2) ^ 4 ≤ Real.exp (4 * m + 8) := by
          have hpow := pow_le_pow_left₀ (by linarith only [hm_ge1]) h1' 4
          have hexp : (Real.exp (m + 2)) ^ 4 = Real.exp (4 * m + 8) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rwa [hexp] at hpow
        have h8 : Real.exp (4 * m + 8) ≤ Real.exp (4 * m + 16) := Real.exp_le_exp.mpr (by linarith)
        nlinarith only [h2', h3', h4', h8, hm_ge1, Real.exp_pos (4 * m + 16)]
      have h4_eq : (4 : ℝ) ^ (N + 2) = 4 * Real.exp (m * Real.log 4) := by
        have hm_nat : N + 2 = (N + 1) + 1 := by omega
        rw [hm_nat, pow_succ', mul_comm m (Real.log 4), Real.exp_mul, Real.exp_log (by norm_num)]
        congr 1; exact (Real.rpow_natCast 4 (N + 1)).symm
      have hexp_le :
          Real.exp (t * (1 - (1 + m ^ 2) / (4 * c ^ 2))) ≤
            Real.exp t * Real.exp (-(α * m ^ 2)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have heq : t * (1 - (1 + m ^ 2) / (4 * c ^ 2)) = t - α - α * m ^ 2 := by
          dsimp only [α]; field_simp; ring
        linarith only [heq, hα_pos]
      have hcomb : (4 * m + 16) + m * Real.log 4 + t + -(α * m ^ 2) ≤ (t + 16) + -m := by
        nlinarith only [hαm, hm_ge1]
      dsimp only [fluctShellBd]
      rw [div_eq_mul_inv, hlam_inv]
      have hcast1 : ((N + 3 : ℕ) : ℝ) = m + 2 := by dsimp only [m]; push_cast; ring
      have hcast2 : ((N + 2 : ℕ) : ℝ) = m + 1 := by dsimp only [m]; push_cast; ring
      have hcast3 : ((N + 1 : ℕ) : ℝ) = m := rfl
      rw [hcast1, hcast2, hcast3]
      calc R_norm ^ 2 * ((1 + (m + 2) ^ 2) / c ^ 2) *
            ((m + 2) * (2 * (m + 1) + 1) * (3 * (4 : ℝ) ^ (N + 2)) *
              Real.exp (t * (1 - (1 + m ^ 2) / (4 * c ^ 2))))
          = (R_norm ^ 2 / c ^ 2) *
              (((1 + (m + 2) ^ 2) * ((m + 2) * (2 * (m + 1) + 1))) *
                (3 * (4 : ℝ) ^ (N + 2)) * Real.exp (t * (1 - (1 + m ^ 2) / (4 * c ^ 2)))) := by ring
        _ ≤ (R_norm ^ 2 / c ^ 2) *
              ((36 * Real.exp (4 * m + 16)) * (3 * (4 * Real.exp (m * Real.log 4))) *
                (Real.exp t * Real.exp (-(α * m ^ 2)))) := by
            rw [h4_eq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hpoly (by positivity)) hexp_le
              (Real.exp_pos _).le (by positivity)
        _ = (R_norm ^ 2 / c ^ 2) * (432 *
              Real.exp ((4 * m + 16) + m * Real.log 4 + t + -(α * m ^ 2))) := by
            rw [Real.exp_add ((4 * m + 16) + m * Real.log 4 + t),
              Real.exp_add ((4 * m + 16) + m * Real.log 4), Real.exp_add (4 * m + 16)]; ring
        _ ≤ (R_norm ^ 2 / c ^ 2) * (432 * Real.exp ((t + 16) + -m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomb) (by norm_num)) (by positivity)
        _ ≤ C₀ * (Real.exp (-1)) ^ (N + 1) := by
            have hpow : (Real.exp (-1)) ^ (N + 1) = Real.exp (-m) := by
              rw [← Real.exp_nat_mul]; congr 1; dsimp only [m]; ring
            rw [hpow, Real.exp_add]
            dsimp only [C₀]
            have hnn : 0 ≤ (R_norm ^ 2 / c ^ 2) * (Real.exp (t + 16) * Real.exp (-m)) := by
              positivity
            nlinarith only [hnn]
  · refine hgeom.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_lt_nat N₀).subset fun N hN ↦ ?_
    by_contra hge
    have hnot : ¬ N < N₀ := hge
    exact hN (by simp [hnot])

private noncomputable def thetaFluctTrueTrTerm (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ)
    (S : ω.GNS →L[ℂ] ω.GNS) (a : A) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
      ⟪S ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
        ω.gnsStarAlgHom a (S ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ

private theorem thetaFluctTrueNormSq_summable {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {M R_M : ω.GNS →L[ℂ] ω.GNS} {t : ℝ}
    (hRM_eq : R_M = (thetaResolvent hK).comp M) (hRM_sa : IsSelfAdjoint R_M) (ht_pos : 0 < t) :
    let S_M := cfc (Real.sqrt ∘ heatFn t) R_M
    Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) := by
  intro S_M
  let c : ℝ := max 1 ‖M‖
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcM : ‖M‖ ≤ c := le_max_right _ _
  let H_M : ω.GNS →L[ℂ] ω.GNS := cfc (heatFn t) R_M
  have hS_sa : IsSelfAdjoint S_M := cfc_predicate (Real.sqrt ∘ heatFn t) R_M
  have hcont := heatFn_continuous ht_pos
  have hS_sq : S_M * S_M = H_M := by
    dsimp only [S_M, H_M]
    rw [← cfc_mul (Real.sqrt ∘ heatFn t) (Real.sqrt ∘ heatFn t) R_M
      (Real.continuous_sqrt.comp hcont).continuousOn
      (Real.continuous_sqrt.comp hcont).continuousOn]
    exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (heatFn_nonneg t x)
  have hbd_summ := fluctShellBd_summable (R_norm := ‖R_M‖) ht_pos hc1
  let B_tot : ℝ := ∑' N : ℕ, fluctShellBd t c ‖R_M‖ N
  have hshell_le : ∀ (N K : ℕ),
      ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
              cfc (fluctShell t c N) R_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re ≤
        fluctShellBd t c ‖R_M‖ N := by
    intro N K
    cases N with
    | zero =>
      have h := thetaFluct_support_trace_bound hK hRM_eq hRM_sa hc1 hcM (heatFn_nonneg t ‖R_M‖) 1
        (fluctShell_continuous ht_pos c 0) (fluctShell_nonneg hc1 t 0)
        (fun x hx ↦ by
          dsimp only [fluctShell]
          have hx_le : |x| ≤ |‖R_M‖| := by
            rw [abs_of_nonneg (norm_nonneg R_M)]
            simpa only [Real.norm_eq_abs] using
              IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) R_M hx hRM_sa
          calc heatFn t x * fluctRamp c 0 x ≤ heatFn t x * 1 :=
                mul_le_mul_of_nonneg_left (fluctRamp_le_one c 0 x) (heatFn_nonneg t x)
            _ = heatFn t x := mul_one _
            _ ≤ heatFn t ‖R_M‖ := heatFn_mono ht_pos hx_le)
        (fun x hx ↦ by dsimp only [fluctShell]; rw [fluctRamp_eq_zero hc1 0 hx, mul_zero]) K
      simpa only [fluctShellBd, Nat.cast_one] using h
    | succ N =>
      let B_N : ℝ := Real.exp (t * (1 - (1 + ((N + 1 : ℕ) : ℝ) ^ 2) / (4 * c ^ 2)))
      have hB_nn : 0 ≤ B_N := (Real.exp_pos _).le
      have h := thetaFluct_support_trace_bound hK hRM_eq hRM_sa hc1 hcM (B_φ := B_N) hB_nn (N + 2)
        (fluctShell_continuous ht_pos c (N + 1)) (fluctShell_nonneg hc1 t (N + 1))
        (fun x _ ↦ by
          dsimp only [fluctShell]
          by_cases hbig : 4 * fluctLam c N ≤ x ^ 2
          · rw [fluctRamp_eq_one hc1 N hbig,
              fluctRamp_eq_one hc1 (N + 1) (by
                have hlt := fluctLam_strictAnti hc1 N; linarith only [hbig, hlt]),
              sub_self, mul_zero]
            exact hB_nn
          · push Not at hbig
            have hdiff_le : fluctRamp c (N + 1) x - fluctRamp c N x ≤ 1 := by
              linarith only [fluctRamp_le_one c (N + 1) x, fluctRamp_nonneg c N x]
            have h4lam_pos : 0 < 4 * fluctLam c N := mul_pos (by norm_num) (fluctLam_pos hc1 N)
            have hax : |x| ≤ |Real.sqrt (4 * fluctLam c N)| := by
              rw [abs_of_pos (Real.sqrt_pos.mpr h4lam_pos)]
              exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hbig.le)
            have hfn_eq : heatFn t (Real.sqrt (4 * fluctLam c N)) = B_N := by
              rw [heatFn_ne_zero t (Real.sqrt_pos.mpr h4lam_pos).ne',
                Real.mul_self_sqrt h4lam_pos.le]
              dsimp only [B_N, fluctLam]; congr 2; field_simp
            calc heatFn t x * (fluctRamp c (N + 1) x - fluctRamp c N x)
                ≤ heatFn t x * 1 := mul_le_mul_of_nonneg_left hdiff_le (heatFn_nonneg t x)
              _ = heatFn t x := mul_one _
              _ ≤ heatFn t (Real.sqrt (4 * fluctLam c N)) := heatFn_mono ht_pos hax
              _ = B_N := hfn_eq)
        (fun x hx ↦ by
          dsimp only [fluctShell]
          have hx1 : x ^ 2 ≤ 4 * fluctLam c (N + 1) := by
            have hlt := fluctLam_strictAnti hc1 (N + 1); linarith only [hx, hlt]
          rw [fluctRamp_eq_zero hc1 (N + 1) hx, fluctRamp_eq_zero hc1 N hx1, sub_self, mul_zero]) K
      simpa only [fluctShellBd] using h
  have hpart_conv : Filter.Tendsto
      (fun L : ℕ ↦ ∑ N ∈ Finset.range (L + 1), cfc (fluctShell t c N) R_M)
      Filter.atTop (𝓝 H_M) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hinv_tend : Filter.Tendsto (fun L : ℕ ↦ Real.exp (t * (1 - (4 * fluctLam c L)⁻¹)))
        Filter.atTop (𝓝 0) := by
      have harg : Filter.Tendsto (fun L : ℕ ↦ t * (1 - (4 * fluctLam c L)⁻¹))
          Filter.atTop Filter.atBot := by
        rw [Filter.tendsto_atBot]
        intro b
        obtain ⟨L₀, hL₀⟩ := exists_nat_gt (4 * c ^ 2 * (1 - b / t))
        refine Filter.eventually_atTop.mpr ⟨L₀, fun L hL ↦ ?_⟩
        have h1' : (4 * fluctLam c L)⁻¹ = (1 + ((L + 1 : ℕ) : ℝ) ^ 2) / (4 * c ^ 2) := by
          dsimp only [fluctLam]; field_simp
        rw [h1']
        have hL_ge : (L₀ : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hL
        have hsq : (L₀ : ℝ) ≤ 1 + ((L + 1 : ℕ) : ℝ) ^ 2 := by
          have h1'' : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
          nlinarith only [hL_ge, h1'']
        have h2' : 1 - b / t < (1 + ((L + 1 : ℕ) : ℝ) ^ 2) / (4 * c ^ 2) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith only [hL₀, hsq]
        have h3' : t * (1 - (1 + ((L + 1 : ℕ) : ℝ) ^ 2) / (4 * c ^ 2)) < t * (b / t) :=
          mul_lt_mul_of_pos_left (by linarith only [h2']) ht_pos
        rw [mul_div_cancel₀ _ ht_pos.ne'] at h3'; exact h3'.le
      exact Real.tendsto_exp_atBot.comp harg
    rcases (Metric.tendsto_atTop.mp hinv_tend) ε hε with ⟨L₀, hL₀⟩
    refine ⟨L₀, fun L hL ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hsum_cfc : ∀ L : ℕ, ∑ N ∈ Finset.range (L + 1), cfc (fluctShell t c N) R_M =
        cfc (fun x : ℝ ↦ heatFn t x * fluctRamp c L x) R_M := by
      intro L'
      induction L' with
      | zero =>
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
        exact cfc_congr fun _ _ ↦ rfl
      | succ L' ih =>
        rw [Finset.sum_range_succ, ih, ← cfc_add (a := R_M)
          (fun x ↦ heatFn t x * fluctRamp c L' x) (fluctShell t c (L' + 1))
          (hcont.mul (fluctRamp_continuous c L')).continuousOn
          (fluctShell_continuous ht_pos c (L' + 1)).continuousOn]
        exact cfc_congr fun x _ ↦ by dsimp only [fluctShell]; ring
    rw [hsum_cfc L]
    dsimp only [H_M]
    rw [← cfc_sub (a := R_M) (heatFn t) (fun x ↦ heatFn t x * fluctRamp c L x)
      hcont.continuousOn (hcont.mul (fluctRamp_continuous c L)).continuousOn]
    have h4lam_pos : 0 < 4 * fluctLam c L := mul_pos (by norm_num) (fluctLam_pos hc1 L)
    have hnorm_le : ‖cfc (fun x ↦ heatFn t x - heatFn t x * fluctRamp c L x) R_M‖ ≤
        Real.exp (t * (1 - (4 * fluctLam c L)⁻¹)) := by
      refine norm_cfc_le (Real.exp_pos _).le fun x _ ↦ ?_
      have hdiff_nn : 0 ≤ heatFn t x - heatFn t x * fluctRamp c L x := by
        have h := mul_le_mul_of_nonneg_left (fluctRamp_le_one c L x) (heatFn_nonneg t x)
        linarith only [h]
      rw [Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
      by_cases hbig : 4 * fluctLam c L ≤ x ^ 2
      · rw [fluctRamp_eq_one hc1 L hbig, mul_one, sub_self]; exact (Real.exp_pos _).le
      · push Not at hbig
        have hax : |x| ≤ |Real.sqrt (4 * fluctLam c L)| := by
          rw [abs_of_pos (Real.sqrt_pos.mpr h4lam_pos)]
          exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hbig.le)
        have hfn : heatFn t (Real.sqrt (4 * fluctLam c L)) =
            Real.exp (t * (1 - (4 * fluctLam c L)⁻¹)) := by
          rw [heatFn_ne_zero t (Real.sqrt_pos.mpr h4lam_pos).ne',
            Real.mul_self_sqrt h4lam_pos.le]
        have hprod_nn : 0 ≤ heatFn t x * fluctRamp c L x :=
          mul_nonneg (heatFn_nonneg t x) (fluctRamp_nonneg c L x)
        linarith only [hprod_nn, (heatFn_mono ht_pos hax).trans_eq hfn]
    have hlt := hL₀ L hL
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hlt
    exact lt_of_le_of_lt hnorm_le hlt
  refine summable_of_sum_range_le (c := B_tot)
    (fun n ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun K ↦ ?_
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact tsum_nonneg fun N ↦ by
      cases N with
      | zero =>
        dsimp only [fluctShellBd]
        have hlam := fluctLam_pos hc1 1
        have hfn := heatFn_nonneg t ‖R_M‖
        positivity
      | succ N =>
        dsimp only [fluctShellBd]
        have hlam := fluctLam_pos hc1 (N + 2)
        positivity
  | succ K =>
    have hpt_eq : ∀ e : ω.GNS, ‖S_M e‖ ^ 2 = (⟪e, H_M e⟫_ℂ).re := fun e ↦ by
      rw [← hS_sq]; change ‖S_M e‖ ^ 2 = (⟪e, S_M (S_M e)⟫_ℂ).re
      rw [sa_inner_right hS_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
    simp_rw [hpt_eq]
    have htsum_fin : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ),
        (∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (g i))) →
        Filter.Tendsto (fun L ↦ ∑ i ∈ s, f i L) Filter.atTop (𝓝 (∑ i ∈ s, g i)) := by
      intro ι s f g hfg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hfg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    have ht_sum : Filter.Tendsto
        (fun L : ℕ ↦ ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                (∑ N ∈ Finset.range (L + 1), cfc (fluctShell t c N) R_M)
                  ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re)
        Filter.atTop
        (𝓝 (∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                H_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re)) := by
      refine htsum_fin _ _ _ fun n _ ↦ htsum_fin _ _ _ fun k _ ↦
        htsum_fin _ _ _ fun i _ ↦ ?_
      exact Complex.reCLM.continuous.tendsto _ |>.comp
        (((innerSL ℂ _).continuous.tendsto _).comp
          (((ContinuousLinearMap.apply ℂ ω.GNS _).continuous.tendsto _).comp hpart_conv))
    refine le_of_tendsto ht_sum (Filter.Eventually.of_forall fun L ↦ ?_)
    have hswap :
        ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                (∑ N ∈ Finset.range (L + 1), cfc (fluctShell t c N) R_M)
                  ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re =
        ∑ N ∈ Finset.range (L + 1),
          ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                  cfc (fluctShell t c N) R_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re := by
      simp_rw [sum_apply, inner_sum, Complex.re_sum]
      exact thetaSum_pull K (Finset.range (L + 1)) (fun n k i N ↦
        (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
          cfc (fluctShell t c N) R_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re)
    rw [hswap]
    calc ∑ N ∈ Finset.range (L + 1),
          ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                  cfc (fluctShell t c N) R_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re
        ≤ ∑ N ∈ Finset.range (L + 1), fluctShellBd t c ‖R_M‖ N :=
          Finset.sum_le_sum fun N _ ↦ hshell_le N K
      _ ≤ B_tot := hbd_summ.sum_le_tsum (Finset.range (L + 1)) fun N _ ↦ by
          cases N with
          | zero =>
            dsimp only [fluctShellBd]
            have hlam := fluctLam_pos hc1 1
            have hfn := heatFn_nonneg t ‖R_M‖
            positivity
          | succ N =>
            dsimp only [fluctShellBd]
            have hlam := fluctLam_pos hc1 (N + 2)
            positivity

private theorem thetaBasisTrTerm_summable (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ)
    {S_M : ω.GNS →L[ℂ] ω.GNS}
    (hS_summ : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2))
    (a : A) :
    Summable (thetaFluctTrueTrTerm s₁ s₂ ω S_M a) := by
  have hpi : ‖ω.gnsStarAlgHom a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom a
  refine Summable.of_norm_bounded (hS_summ.mul_left ‖a‖) fun n ↦ ?_
  dsimp only [thetaFluctTrueTrTerm]
  calc ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ⟪S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
            ω.gnsStarAlgHom a (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ‖
      ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
            ω.gnsStarAlgHom a (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖a‖ * ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        calc ‖⟪S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
                ω.gnsStarAlgHom a (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ‖
            ≤ ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ *
                ‖ω.gnsStarAlgHom a (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))‖ :=
              norm_inner_le_norm _ _
          _ ≤ ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ *
                (‖a‖ * ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖) :=
              mul_le_mul_of_nonneg_left (((ω.gnsStarAlgHom a).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right hpi (norm_nonneg _))) (norm_nonneg _)
          _ = ‖a‖ * ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2 := by ring
    _ = ‖a‖ * ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]

private noncomputable def thetaBasisTrace (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ)
    {S_M : ω.GNS →L[ℂ] ω.GNS}
    (hS_summ : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2)) : A →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun a ↦ ∑' n : ℕ, thetaFluctTrueTrTerm s₁ s₂ ω S_M a n
      map_add' := fun a b ↦ by
        have hpt : ∀ n, thetaFluctTrueTrTerm s₁ s₂ ω S_M (a + b) n =
            thetaFluctTrueTrTerm s₁ s₂ ω S_M a n +
            thetaFluctTrueTrTerm s₁ s₂ ω S_M b n := fun n ↦ by
          dsimp only [thetaFluctTrueTrTerm]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [map_add, add_apply, inner_add_right]
        simp_rw [hpt]
        exact (thetaBasisTrTerm_summable s₁ s₂ ω hS_summ a).tsum_add
          (thetaBasisTrTerm_summable s₁ s₂ ω hS_summ b)
      map_smul' := fun c a ↦ by
        have hpt : ∀ n, thetaFluctTrueTrTerm s₁ s₂ ω S_M (c • a) n =
            c * thetaFluctTrueTrTerm s₁ s₂ ω S_M a n := fun n ↦ by
          dsimp only [thetaFluctTrueTrTerm]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_apply, inner_smul_right]
        simp_rw [hpt]; exact tsum_mul_left }
  monotone' := fun x y hxy ↦ by
    have hsub_nn : (0 : A) ≤ y - x := sub_nonneg.mpr hxy
    have hpt_sub : ∀ n,
        thetaFluctTrueTrTerm s₁ s₂ ω S_M y n - thetaFluctTrueTrTerm s₁ s₂ ω S_M x n =
        thetaFluctTrueTrTerm s₁ s₂ ω S_M (y - x) n := fun n ↦ by
      dsimp only [thetaFluctTrueTrTerm]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, sub_apply, inner_sub_right]
    change ∑' n : ℕ, thetaFluctTrueTrTerm s₁ s₂ ω S_M x n ≤
      ∑' n : ℕ, thetaFluctTrueTrTerm s₁ s₂ ω S_M y n
    rw [← sub_nonneg, ← (thetaBasisTrTerm_summable s₁ s₂ ω hS_summ y).tsum_sub
      (thetaBasisTrTerm_summable s₁ s₂ ω hS_summ x)]
    simp_rw [hpt_sub]
    have hnn : ∀ n : ℕ, (0 : ℂ) ≤ thetaFluctTrueTrTerm s₁ s₂ ω S_M (y - x) n := fun n ↦
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ gns_inner_nn ω _ hsub_nn
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [show (∑' n, thetaFluctTrueTrTerm s₁ s₂ ω S_M (y - x) n).re =
          ∑' n, (thetaFluctTrueTrTerm s₁ s₂ ω S_M (y - x) n).re from
        Complex.reCLM.map_tsum (thetaBasisTrTerm_summable s₁ s₂ ω hS_summ (y - x))]
      exact tsum_nonneg fun n ↦ (Complex.le_def.mp (hnn n)).1
    · rw [show (∑' n, thetaFluctTrueTrTerm s₁ s₂ ω S_M (y - x) n).im =
          ∑' n, (thetaFluctTrueTrTerm s₁ s₂ ω S_M (y - x) n).im from
        Complex.imCLM.map_tsum (thetaBasisTrTerm_summable s₁ s₂ ω hS_summ (y - x))]
      have hz : ∀ n, (thetaFluctTrueTrTerm s₁ s₂ ω S_M (y - x) n).im = 0 := fun n ↦
        (Complex.le_def.mp (hnn n)).2.symm
      rw [show (fun n ↦ (thetaFluctTrueTrTerm s₁ s₂ ω S_M (y - x) n).im) =
          fun _ ↦ (0 : ℝ) from funext hz]
      simp

private theorem thetaBasisTrace_props {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    {H_M S_M : ω.GNS →L[ℂ] ω.GNS}
    (hS_sa : IsSelfAdjoint S_M) (hS_sq : S_M * S_M = H_M)
    (hS_summ : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2))
    (hH_num : ∀ r : ℝ, r < ‖H_M‖ → ∃ v : ω.GNS, ‖v‖ = 1 ∧ r < (⟪v, H_M v⟫_ℂ).re) :
    let τ_true := thetaBasisTrace s₁ s₂ ω hS_summ
    ‖H_M‖ ≤ (τ_true 1).re ∧
    (∀ v : ω.GNS, (⟪v, H_M v⟫_ℂ).re ≤ (τ_true 1).re * (⟪v, v⟫_ℂ).re) ∧
    (∀ (a : A) (v : ω.GNS),
      (⟪ω.gnsStarAlgHom a v, H_M (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
        (τ_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
    (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
      (⟪ω.gnsStarAlgHom a (cycVec ω), H_M (ω.gnsStarAlgHom a (cycVec ω))⟫_ℂ +
        ⟪ω.gnsStarAlgHom b (cycVec ω), H_M (ω.gnsStarAlgHom b (cycVec ω))⟫_ℂ).re ≤
        (τ_true 1).re) := by
  intro τ_true
  have hτ1_eq : (τ_true 1).re = ∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2 := by
    have hre : (τ_true 1).re = ∑' n : ℕ, (thetaFluctTrueTrTerm s₁ s₂ ω S_M 1 n).re :=
      Complex.reCLM.map_tsum (thetaBasisTrTerm_summable s₁ s₂ ω hS_summ 1)
    rw [hre]
    congr 1; funext n; dsimp only [thetaFluctTrueTrTerm]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]; simp [sq]
  have hquad_eq : ∀ v : ω.GNS, (⟪v, H_M v⟫_ℂ).re =
      ∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2), v⟫_ℂ‖ ^ 2 := fun v ↦ by
    have h1' : (⟪v, H_M v⟫_ℂ).re = ‖S_M v‖ ^ 2 := by
      rw [← hS_sq]; change (⟪v, S_M (S_M v)⟫_ℂ).re = _
      rw [sa_inner_right hS_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [h1', ← (thetaParseval hK hgen (S_M v)).tsum_eq]
    congr 1; funext n
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sa_inner_right hS_sa]
  have hquad : ∀ v : ω.GNS, (⟪v, H_M v⟫_ℂ).re ≤ (τ_true 1).re * (⟪v, v⟫_ℂ).re := fun v ↦ by
    have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hquad_eq v, hτ1_eq, hvv, ← tsum_mul_right]
    have hsL : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2), v⟫_ℂ‖ ^ 2) := by
      have h := (thetaParseval hK hgen (S_M v)).summable
      simpa only [sa_inner_right hS_sa] using h
    refine hsL.tsum_le_tsum (fun n ↦ ?_) (hS_summ.mul_right (‖v‖ ^ 2))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)) v
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hnorm_le : ‖H_M‖ ≤ (τ_true 1).re := by
    by_contra hlt
    push Not at hlt
    rcases hH_num (τ_true 1).re hlt with ⟨v, hv1, hv_gt⟩
    have hbd := hquad v
    have hvv : (⟪v, v⟫_ℂ).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hv1]; simp
    rw [hvv, mul_one] at hbd
    linarith only [hbd, hv_gt]
  have hloc : ∀ (a : A) (v : ω.GNS),
      (⟪ω.gnsStarAlgHom a v, H_M (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
        (τ_true (a * star a)).re * (⟪v, v⟫_ℂ).re := fun a v ↦ by
    have hL : (⟪ω.gnsStarAlgHom a v, H_M (ω.gnsStarAlgHom a v)⟫_ℂ).re =
        ∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖⟪ω.gnsStarAlgHom (star a) (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)),
              v⟫_ℂ‖ ^ 2 := by
      rw [hquad_eq (ω.gnsStarAlgHom a v)]
      congr 1; funext n
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star]
    have hpt_R : ∀ n : ℕ, (thetaFluctTrueTrTerm s₁ s₂ ω S_M (a * star a) n).re =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖ω.gnsStarAlgHom (star a) (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))‖ ^ 2 := by
      intro n
      dsimp only [thetaFluctTrueTrTerm]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpt : ⟪S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2),
          ω.gnsStarAlgHom (a * star a) (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ =
          ⟪ω.gnsStarAlgHom (star a) (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)),
            ω.gnsStarAlgHom (star a) (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))⟫_ℂ := by
        rw [map_mul]
        change ⟪S_M _, ω.gnsStarAlgHom a (ω.gnsStarAlgHom (star a) (S_M _))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star]
      rw [hpt, inner_self_eq_norm_sq_to_K]; simp [sq]
    have hR_eq : (τ_true (a * star a)).re =
        ∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖ω.gnsStarAlgHom (star a) (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))‖ ^ 2 := by
      have hre : (τ_true (a * star a)).re =
          ∑' n : ℕ, (thetaFluctTrueTrTerm s₁ s₂ ω S_M (a * star a) n).re :=
        Complex.reCLM.map_tsum (thetaBasisTrTerm_summable s₁ s₂ ω hS_summ (a * star a))
      rw [hre]; congr 1; funext n; exact hpt_R n
    have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hL, hR_eq, hvv, ← tsum_mul_right]
    have hsL : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪ω.gnsStarAlgHom (star a) (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)),
            v⟫_ℂ‖ ^ 2) := by
      have h := (thetaParseval hK hgen (S_M (ω.gnsStarAlgHom a v))).summable
      refine h.congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sa_inner_right hS_sa, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    have hsR : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖ω.gnsStarAlgHom (star a) (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))‖ ^ 2) := by
      have h := (Complex.reCLM.hasSum
        (thetaBasisTrTerm_summable s₁ s₂ ω hS_summ (a * star a)).hasSum).summable
      exact h.congr fun n ↦ hpt_R n
    refine hsL.tsum_le_tsum (fun n ↦ ?_) (hsR.mul_right (‖v‖ ^ 2))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs := norm_inner_le_norm (𝕜 := ℂ)
      (ω.gnsStarAlgHom (star a) (S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2))) v
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have horth2 : ∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
      (⟪ω.gnsStarAlgHom a (cycVec ω), H_M (ω.gnsStarAlgHom a (cycVec ω))⟫_ℂ +
        ⟪ω.gnsStarAlgHom b (cycVec ω), H_M (ω.gnsStarAlgHom b (cycVec ω))⟫_ℂ).re ≤
        (τ_true 1).re := by
    intro a b ha hb hab
    let u : ω.GNS := ω.gnsStarAlgHom a (cycVec ω)
    let v : ω.GNS := ω.gnsStarAlgHom b (cycVec ω)
    have huu : ⟪u, u⟫_ℂ = 1 := by dsimp only [u]; rw [gns_inner_expect, ha]
    have hvv : ⟪v, v⟫_ℂ = 1 := by dsimp only [v]; rw [gns_inner_expect, hb]
    have huv : ⟪u, v⟫_ℂ = 0 := by dsimp only [u, v]; rw [gns_inner_expect, hab]
    have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
    have hbess2 : ∀ w : ω.GNS, ‖⟪w, u⟫_ℂ‖ ^ 2 + ‖⟪w, v⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := fun w ↦ by
      let r : ω.GNS := w - ⟪u, w⟫_ℂ • u - ⟪v, w⟫_ℂ • v
      have hr_eq : ⟪r, r⟫_ℂ = ⟪w, w⟫_ℂ - starRingEnd ℂ ⟪u, w⟫_ℂ * ⟪u, w⟫_ℂ -
          starRingEnd ℂ ⟪v, w⟫_ℂ * ⟪v, w⟫_ℂ := by
        dsimp only [r]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          huu, hvv, huv, hvu, mul_one, mul_zero, sub_zero]
        have huw : ⟪w, u⟫_ℂ = starRingEnd ℂ ⟪u, w⟫_ℂ := (inner_conj_symm w u).symm
        have hvw : ⟪w, v⟫_ℂ = starRingEnd ℂ ⟪v, w⟫_ℂ := (inner_conj_symm w v).symm
        rw [huw, hvw]; ring
      have hre := congrArg Complex.re hr_eq
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.sub_re,
        Complex.conj_mul', Complex.conj_mul'] at hre
      have h1' : ‖⟪u, w⟫_ℂ‖ = ‖⟪w, u⟫_ℂ‖ := by rw [← inner_conj_symm, Complex.norm_conj]
      have h2' : ‖⟪v, w⟫_ℂ‖ = ‖⟪w, v⟫_ℂ‖ := by rw [← inner_conj_symm, Complex.norm_conj]
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re, h1', h2'] at hre
      linarith only [sq_nonneg ‖r‖, hre]
    rw [Complex.add_re, hquad_eq u, hquad_eq v, hτ1_eq]
    have hsu : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2), u⟫_ℂ‖ ^ 2) := by
      have h := (thetaParseval hK hgen (S_M u)).summable
      simpa only [sa_inner_right hS_sa] using h
    have hsv : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖⟪S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2), v⟫_ℂ‖ ^ 2) := by
      have h := (thetaParseval hK hgen (S_M v)).summable
      simpa only [sa_inner_right hS_sa] using h
    rw [← hsu.tsum_add hsv]
    refine (hsu.add hsv).tsum_le_tsum (fun n ↦ ?_) hS_summ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ hbess2 _
  exact ⟨hnorm_le, hquad, hloc, horth2⟩

private noncomputable def fluctHiRamp (x : ℝ) : ℝ :=
  max 0 (min 1 (16 * (x ^ 2 - (7 / 8 : ℝ) ^ 2)))

private theorem fluctHiRamp_continuous : Continuous fluctHiRamp := by
  unfold fluctHiRamp
  exact continuous_const.max (continuous_const.min
    (continuous_const.mul ((continuous_pow 2).sub continuous_const)))

private theorem fluctHiRamp_nonneg (x : ℝ) : 0 ≤ fluctHiRamp x := le_max_left _ _

private theorem fluctHiRamp_le_one (x : ℝ) : fluctHiRamp x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem fluctHiRamp_eq_zero {x : ℝ} (hx : x ^ 2 ≤ (7 / 8 : ℝ) ^ 2) :
    fluctHiRamp x = 0 := by
  dsimp only [fluctHiRamp]
  have hle : 16 * (x ^ 2 - (7 / 8 : ℝ) ^ 2) ≤ 0 := by linarith only [hx]
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

private theorem fluctHiRamp_eq_one {x : ℝ} (hx : (15 / 16 : ℝ) ^ 2 ≤ x ^ 2) :
    fluctHiRamp x = 1 := by
  dsimp only [fluctHiRamp]
  have hge : 1 ≤ 16 * (x ^ 2 - (7 / 8 : ℝ) ^ 2) := by linarith only [hx]
  rw [min_eq_left hge, max_eq_right zero_le_one]

private theorem heatFn_lo_bound {t : ℝ} (ht_pos : 0 < t) (x : ℝ) :
    heatFn t x * (1 - fluctHiRamp x) ≤ Real.exp (-(t / 8)) := by
  by_cases hbig : (15 / 16 : ℝ) ^ 2 ≤ x ^ 2
  · rw [fluctHiRamp_eq_one hbig, sub_self, mul_zero]; exact (Real.exp_pos _).le
  · push Not at hbig
    have hax : |x| ≤ |(15 / 16 : ℝ)| := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16)]
      have hsq : |x| ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by simpa only [sq_abs] using hbig.le
      nlinarith only [hsq, abs_nonneg x]
    have h1' : heatFn t x * (1 - fluctHiRamp x) ≤ heatFn t (15 / 16 : ℝ) := by
      calc heatFn t x * (1 - fluctHiRamp x)
          ≤ heatFn t x * 1 := mul_le_mul_of_nonneg_left
            (by linarith only [fluctHiRamp_nonneg x]) (heatFn_nonneg t x)
        _ = heatFn t x := mul_one _
        _ ≤ heatFn t (15 / 16 : ℝ) := heatFn_mono ht_pos hax
    have h2' : heatFn t (15 / 16 : ℝ) ≤ Real.exp (-(t / 8)) := by
      rw [heatFn_ne_zero t (by norm_num : (15 / 16 : ℝ) ≠ 0)]
      exact Real.exp_le_exp.mpr (by nlinarith only [ht_pos])
    exact h1'.trans h2'

private noncomputable def fluctLoShell (t c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => heatFn t x * (1 - fluctHiRamp x) * fluctRamp c 0 x
  | N + 1, x => heatFn t x * (1 - fluctHiRamp x) * (fluctRamp c (N + 1) x - fluctRamp c N x)

private theorem fluctLoShell_continuous {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ∀ N : ℕ, Continuous (fluctLoShell t c N)
  | 0 => ((heatFn_continuous ht).mul (continuous_const.sub fluctHiRamp_continuous)).mul
      (fluctRamp_continuous c 0)
  | N + 1 => ((heatFn_continuous ht).mul (continuous_const.sub fluctHiRamp_continuous)).mul
      ((fluctRamp_continuous c (N + 1)).sub (fluctRamp_continuous c N))

private theorem fluctLoShell_nonneg {c : ℝ} (hc : 1 ≤ c) (t : ℝ) :
    ∀ (N : ℕ) (x : ℝ), 0 ≤ fluctLoShell t c N x
  | 0, x => mul_nonneg (mul_nonneg (heatFn_nonneg t x)
      (sub_nonneg.mpr (fluctHiRamp_le_one x))) (fluctRamp_nonneg c 0 x)
  | N + 1, x => mul_nonneg (mul_nonneg (heatFn_nonneg t x)
      (sub_nonneg.mpr (fluctHiRamp_le_one x)))
      (sub_nonneg.mpr (fluctRamp_mono hc N x))

private theorem thetaFluct_lo_trace_bound {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {M R_M : ω.GNS →L[ℂ] ω.GNS} {t : ℝ}
    (hRM_eq : R_M = (thetaResolvent hK).comp M) (hRM_sa : IsSelfAdjoint R_M)
    (hRM_gt1 : 1 < ‖R_M‖) (ht_ge1 : 1 ≤ t) :
    let c : ℝ := max 1 ‖M‖
    let S_lo := cfc (Real.sqrt ∘ (fun x : ℝ ↦ heatFn t x * (1 - fluctHiRamp x))) R_M
    Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_lo ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) ∧
    (∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_lo ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) ≤
      Real.exp (-((t - 1) / 8)) * (∑' N : ℕ, fluctShellBd 1 c ‖R_M‖ N) := by
  intro c S_lo
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcM : ‖M‖ ≤ c := le_max_right _ _
  let H_lo : ω.GNS →L[ℂ] ω.GNS := cfc (fun x : ℝ ↦ heatFn t x * (1 - fluctHiRamp x)) R_M
  have hlo_cont : Continuous (fun x : ℝ ↦ heatFn t x * (1 - fluctHiRamp x)) :=
    (heatFn_continuous ht_pos).mul (continuous_const.sub fluctHiRamp_continuous)
  have hlo_nn : ∀ x : ℝ, 0 ≤ heatFn t x * (1 - fluctHiRamp x) := fun x ↦
    mul_nonneg (heatFn_nonneg t x) (sub_nonneg.mpr (fluctHiRamp_le_one x))
  have hS_sa : IsSelfAdjoint S_lo := cfc_predicate _ R_M
  have hS_sq : S_lo * S_lo = H_lo := by
    dsimp only [S_lo, H_lo]
    rw [← cfc_mul (Real.sqrt ∘ (fun x : ℝ ↦ heatFn t x * (1 - fluctHiRamp x)))
      (Real.sqrt ∘ (fun x : ℝ ↦ heatFn t x * (1 - fluctHiRamp x))) R_M
      (Real.continuous_sqrt.comp hlo_cont).continuousOn
      (Real.continuous_sqrt.comp hlo_cont).continuousOn]
    exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (hlo_nn x)
  have hbd_summ := fluctShellBd_summable (t := 1) (R_norm := ‖R_M‖) zero_lt_one hc1
  let B_tot : ℝ := Real.exp (-((t - 1) / 8)) * (∑' N : ℕ, fluctShellBd 1 c ‖R_M‖ N)
  have hshell_le : ∀ (N K : ℕ),
      ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
              cfc (fluctLoShell t c N) R_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re ≤
        Real.exp (-((t - 1) / 8)) * fluctShellBd 1 c ‖R_M‖ N := by
    intro N K
    cases N with
    | zero =>
      let B₀ : ℝ := Real.exp (-((t - 1) / 8)) * heatFn 1 ‖R_M‖
      have hB₀_nn : 0 ≤ B₀ := mul_nonneg (Real.exp_pos _).le (heatFn_nonneg 1 ‖R_M‖)
      have h := thetaFluct_support_trace_bound hK hRM_eq hRM_sa hc1 hcM (B_φ := B₀) hB₀_nn 1
        (fluctLoShell_continuous ht_pos c 0) (fluctLoShell_nonneg hc1 t 0)
        (fun x _ ↦ by
          dsimp only [fluctLoShell, B₀]
          have h1' : heatFn t x * (1 - fluctHiRamp x) * fluctRamp c 0 x ≤
              heatFn t x * (1 - fluctHiRamp x) := by
            calc _ ≤ heatFn t x * (1 - fluctHiRamp x) * 1 :=
                  mul_le_mul_of_nonneg_left (fluctRamp_le_one c 0 x) (hlo_nn x)
              _ = _ := mul_one _
          have h2' : Real.exp (-(t / 8)) ≤ Real.exp (-((t - 1) / 8)) * heatFn 1 ‖R_M‖ := by
            have hgt1 : 1 ≤ heatFn 1 ‖R_M‖ := by
              rw [heatFn_ne_zero 1 (lt_trans zero_lt_one hRM_gt1).ne', one_mul]
              have hsq : 1 < ‖R_M‖ * ‖R_M‖ := by nlinarith only [hRM_gt1]
              have hinv : (‖R_M‖ * ‖R_M‖)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hsq)
              exact Real.one_le_exp (by linarith only [hinv])
            have hexp : Real.exp (-(t / 8)) ≤ Real.exp (-((t - 1) / 8)) :=
              Real.exp_le_exp.mpr (by linarith)
            nlinarith only [hgt1, hexp, Real.exp_pos (-((t - 1) / 8))]
          exact h1'.trans ((heatFn_lo_bound ht_pos x).trans h2'))
        (fun x hx ↦ by dsimp only [fluctLoShell]; rw [fluctRamp_eq_zero hc1 0 hx, mul_zero]) K
      refine h.trans_eq ?_
      dsimp only [fluctShellBd, B₀, Nat.cast_one]; ring
    | succ N =>
      let a_N : ℝ := 1 - (1 + ((N + 1 : ℕ) : ℝ) ^ 2) / (4 * c ^ 2)
      let B_N : ℝ := Real.exp (-((t - 1) / 8)) * Real.exp (1 * a_N)
      have hB_nn : 0 ≤ B_N := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have h := thetaFluct_support_trace_bound hK hRM_eq hRM_sa hc1 hcM (B_φ := B_N) hB_nn (N + 2)
        (fluctLoShell_continuous ht_pos c (N + 1)) (fluctLoShell_nonneg hc1 t (N + 1))
        (fun x _ ↦ by
          dsimp only [fluctLoShell, B_N]
          have hdiff_le : fluctRamp c (N + 1) x - fluctRamp c N x ≤ 1 := by
            linarith only [fluctRamp_le_one c (N + 1) x, fluctRamp_nonneg c N x]
          have hbd1 : heatFn t x * (1 - fluctHiRamp x) *
              (fluctRamp c (N + 1) x - fluctRamp c N x) ≤ Real.exp (-(t / 8)) := by
            calc _ ≤ heatFn t x * (1 - fluctHiRamp x) * 1 :=
                  mul_le_mul_of_nonneg_left hdiff_le (hlo_nn x)
              _ = heatFn t x * (1 - fluctHiRamp x) := mul_one _
              _ ≤ Real.exp (-(t / 8)) := heatFn_lo_bound ht_pos x
          have hbd2 : heatFn t x * (1 - fluctHiRamp x) *
              (fluctRamp c (N + 1) x - fluctRamp c N x) ≤ Real.exp (t * a_N) := by
            by_cases hbig : 4 * fluctLam c N ≤ x ^ 2
            · rw [fluctRamp_eq_one hc1 N hbig,
                fluctRamp_eq_one hc1 (N + 1) (by
                  have hlt := fluctLam_strictAnti hc1 N; linarith only [hbig, hlt]),
                sub_self, mul_zero]
              exact (Real.exp_pos _).le
            · push Not at hbig
              have h4lam_pos : 0 < 4 * fluctLam c N := mul_pos (by norm_num) (fluctLam_pos hc1 N)
              have hax : |x| ≤ |Real.sqrt (4 * fluctLam c N)| := by
                rw [abs_of_pos (Real.sqrt_pos.mpr h4lam_pos)]
                exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hbig.le)
              have hfn_eq : heatFn t (Real.sqrt (4 * fluctLam c N)) = Real.exp (t * a_N) := by
                rw [heatFn_ne_zero t (Real.sqrt_pos.mpr h4lam_pos).ne',
                  Real.mul_self_sqrt h4lam_pos.le]
                dsimp only [a_N, fluctLam]; congr 2; field_simp
              have hle_prod :
                  (1 - fluctHiRamp x) * (fluctRamp c (N + 1) x - fluctRamp c N x) ≤ 1 := by
                have h1'' : 1 - fluctHiRamp x ≤ 1 := by linarith only [fluctHiRamp_nonneg x]
                have h2'' : 0 ≤ fluctRamp c (N + 1) x - fluctRamp c N x :=
                  sub_nonneg.mpr (fluctRamp_mono hc1 N x)
                nlinarith only [h1'', h2'', hdiff_le, fluctHiRamp_le_one x]
              calc heatFn t x * (1 - fluctHiRamp x) * (fluctRamp c (N + 1) x - fluctRamp c N x)
                  = heatFn t x * ((1 - fluctHiRamp x) *
                      (fluctRamp c (N + 1) x - fluctRamp c N x)) := by ring
                _ ≤ heatFn t x * 1 := mul_le_mul_of_nonneg_left hle_prod (heatFn_nonneg t x)
                _ = heatFn t x := mul_one _
                _ ≤ heatFn t (Real.sqrt (4 * fluctLam c N)) := heatFn_mono ht_pos hax
                _ = Real.exp (t * a_N) := hfn_eq
          rw [← Real.exp_add]
          by_cases ha : a_N ≤ -(1 / 8 : ℝ)
          · exact hbd2.trans (Real.exp_le_exp.mpr (by nlinarith only [ht_ge1, ha]))
          · exact hbd1.trans (Real.exp_le_exp.mpr (by linarith)))
        (fun x hx ↦ by
          dsimp only [fluctLoShell]
          have hx1 : x ^ 2 ≤ 4 * fluctLam c (N + 1) := by
            have hlt := fluctLam_strictAnti hc1 (N + 1); linarith only [hx, hlt]
          rw [fluctRamp_eq_zero hc1 (N + 1) hx, fluctRamp_eq_zero hc1 N hx1, sub_self, mul_zero]) K
      refine h.trans_eq ?_
      dsimp only [fluctShellBd, B_N, a_N]; ring
  have hpart_conv : Filter.Tendsto
      (fun L : ℕ ↦ ∑ N ∈ Finset.range (L + 1), cfc (fluctLoShell t c N) R_M)
      Filter.atTop (𝓝 H_lo) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hinv_tend : Filter.Tendsto (fun L : ℕ ↦ Real.exp (t * (1 - (4 * fluctLam c L)⁻¹)))
        Filter.atTop (𝓝 0) := by
      have harg : Filter.Tendsto (fun L : ℕ ↦ t * (1 - (4 * fluctLam c L)⁻¹))
          Filter.atTop Filter.atBot := by
        rw [Filter.tendsto_atBot]
        intro b
        obtain ⟨L₀, hL₀⟩ := exists_nat_gt (4 * c ^ 2 * (1 - b / t))
        refine Filter.eventually_atTop.mpr ⟨L₀, fun L hL ↦ ?_⟩
        have h1' : (4 * fluctLam c L)⁻¹ = (1 + ((L + 1 : ℕ) : ℝ) ^ 2) / (4 * c ^ 2) := by
          dsimp only [fluctLam]; field_simp
        rw [h1']
        have hL_ge : (L₀ : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hL
        have hsq : (L₀ : ℝ) ≤ 1 + ((L + 1 : ℕ) : ℝ) ^ 2 := by
          have h1'' : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
          nlinarith only [hL_ge, h1'']
        have h2' : 1 - b / t < (1 + ((L + 1 : ℕ) : ℝ) ^ 2) / (4 * c ^ 2) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith only [hL₀, hsq]
        have h3' : t * (1 - (1 + ((L + 1 : ℕ) : ℝ) ^ 2) / (4 * c ^ 2)) < t * (b / t) :=
          mul_lt_mul_of_pos_left (by linarith only [h2']) ht_pos
        rw [mul_div_cancel₀ _ ht_pos.ne'] at h3'; exact h3'.le
      exact Real.tendsto_exp_atBot.comp harg
    rcases (Metric.tendsto_atTop.mp hinv_tend) ε hε with ⟨L₀, hL₀⟩
    refine ⟨L₀, fun L hL ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hsum_cfc : ∀ L : ℕ, ∑ N ∈ Finset.range (L + 1), cfc (fluctLoShell t c N) R_M =
        cfc (fun x : ℝ ↦ heatFn t x * (1 - fluctHiRamp x) * fluctRamp c L x) R_M := by
      intro L'
      induction L' with
      | zero =>
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
        exact cfc_congr fun _ _ ↦ rfl
      | succ L' ih =>
        rw [Finset.sum_range_succ, ih, ← cfc_add (a := R_M)
          (fun x ↦ heatFn t x * (1 - fluctHiRamp x) * fluctRamp c L' x) (fluctLoShell t c (L' + 1))
          (hlo_cont.mul (fluctRamp_continuous c L')).continuousOn
          (fluctLoShell_continuous ht_pos c (L' + 1)).continuousOn]
        exact cfc_congr fun x _ ↦ by dsimp only [fluctLoShell]; ring
    rw [hsum_cfc L]
    dsimp only [H_lo]
    rw [← cfc_sub (a := R_M) (fun x ↦ heatFn t x * (1 - fluctHiRamp x))
      (fun x ↦ heatFn t x * (1 - fluctHiRamp x) * fluctRamp c L x)
      hlo_cont.continuousOn (hlo_cont.mul (fluctRamp_continuous c L)).continuousOn]
    have h4lam_pos : 0 < 4 * fluctLam c L := mul_pos (by norm_num) (fluctLam_pos hc1 L)
    have hnorm_le : ‖cfc (fun x ↦ heatFn t x * (1 - fluctHiRamp x) -
        heatFn t x * (1 - fluctHiRamp x) * fluctRamp c L x) R_M‖ ≤
        Real.exp (t * (1 - (4 * fluctLam c L)⁻¹)) := by
      refine norm_cfc_le (Real.exp_pos _).le fun x _ ↦ ?_
      have hdiff_nn : 0 ≤ heatFn t x * (1 - fluctHiRamp x) -
          heatFn t x * (1 - fluctHiRamp x) * fluctRamp c L x := by
        have h := mul_le_mul_of_nonneg_left (fluctRamp_le_one c L x) (hlo_nn x)
        linarith only [h]
      rw [Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
      by_cases hbig : 4 * fluctLam c L ≤ x ^ 2
      · rw [fluctRamp_eq_one hc1 L hbig, mul_one, sub_self]; exact (Real.exp_pos _).le
      · push Not at hbig
        have hax : |x| ≤ |Real.sqrt (4 * fluctLam c L)| := by
          rw [abs_of_pos (Real.sqrt_pos.mpr h4lam_pos)]
          exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hbig.le)
        have hfn : heatFn t (Real.sqrt (4 * fluctLam c L)) =
            Real.exp (t * (1 - (4 * fluctLam c L)⁻¹)) := by
          rw [heatFn_ne_zero t (Real.sqrt_pos.mpr h4lam_pos).ne',
            Real.mul_self_sqrt h4lam_pos.le]
        have h1' : heatFn t x * (1 - fluctHiRamp x) -
            heatFn t x * (1 - fluctHiRamp x) * fluctRamp c L x ≤ heatFn t x := by
          have h2' : 0 ≤ heatFn t x * (1 - fluctHiRamp x) * fluctRamp c L x :=
            mul_nonneg (hlo_nn x) (fluctRamp_nonneg c L x)
          have h3' : heatFn t x * (1 - fluctHiRamp x) ≤ heatFn t x := by
            have := mul_le_mul_of_nonneg_left
              (show 1 - fluctHiRamp x ≤ 1 by linarith only [fluctHiRamp_nonneg x])
              (heatFn_nonneg t x)
            linarith only [this]
          linarith only [h2', h3']
        exact h1'.trans ((heatFn_mono ht_pos hax).trans_eq hfn)
    have hlt := hL₀ L hL
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hlt
    exact lt_of_le_of_lt hnorm_le hlt
  have hpart_le : ∀ K : ℕ, ∑ n ∈ Finset.range K, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_lo ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2 ≤ B_tot := by
    intro K
    cases K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      dsimp only [B_tot]
      refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun N ↦ ?_)
      cases N with
      | zero =>
        dsimp only [fluctShellBd]
        have hlam := fluctLam_pos hc1 1
        have hfn := heatFn_nonneg 1 ‖R_M‖
        positivity
      | succ N =>
        dsimp only [fluctShellBd]
        have hlam := fluctLam_pos hc1 (N + 2)
        positivity
    | succ K =>
      have hpt_eq : ∀ e : ω.GNS, ‖S_lo e‖ ^ 2 = (⟪e, H_lo e⟫_ℂ).re := fun e ↦ by
        rw [← hS_sq]; change ‖S_lo e‖ ^ 2 = (⟪e, S_lo (S_lo e)⟫_ℂ).re
        rw [sa_inner_right hS_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
      simp_rw [hpt_eq]
      have htsum_fin : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ),
          (∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (g i))) →
          Filter.Tendsto (fun L ↦ ∑ i ∈ s, f i L) Filter.atTop (𝓝 (∑ i ∈ s, g i)) := by
        intro ι s f g hfg
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hfg a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      have ht_sum : Filter.Tendsto
          (fun L : ℕ ↦ ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                  (∑ N ∈ Finset.range (L + 1), cfc (fluctLoShell t c N) R_M)
                    ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re)
          Filter.atTop
          (𝓝 (∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                  H_lo ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re)) := by
        refine htsum_fin _ _ _ fun n _ ↦ htsum_fin _ _ _ fun k _ ↦
          htsum_fin _ _ _ fun i _ ↦ ?_
        exact Complex.reCLM.continuous.tendsto _ |>.comp
          (((innerSL ℂ _).continuous.tendsto _).comp
            (((ContinuousLinearMap.apply ℂ ω.GNS _).continuous.tendsto _).comp hpart_conv))
      refine le_of_tendsto ht_sum (Filter.Eventually.of_forall fun L ↦ ?_)
      have hswap :
          ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                  (∑ N ∈ Finset.range (L + 1), cfc (fluctLoShell t c N) R_M)
                    ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re =
          ∑ N ∈ Finset.range (L + 1),
            ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
              ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                    cfc (fluctLoShell t c N) R_M
                      ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re := by
        simp_rw [sum_apply, inner_sum, Complex.re_sum]
        exact thetaSum_pull K (Finset.range (L + 1)) (fun n k i N ↦
          (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
            cfc (fluctLoShell t c N) R_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re)
      rw [hswap]
      calc ∑ N ∈ Finset.range (L + 1),
            ∑ n ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
              ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
                (⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2,
                    cfc (fluctLoShell t c N) R_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)⟫_ℂ).re
          ≤ ∑ N ∈ Finset.range (L + 1), Real.exp (-((t - 1) / 8)) * fluctShellBd 1 c ‖R_M‖ N :=
            Finset.sum_le_sum fun N _ ↦ hshell_le N K
        _ = Real.exp (-((t - 1) / 8)) * ∑ N ∈ Finset.range (L + 1), fluctShellBd 1 c ‖R_M‖ N := by
            rw [← Finset.mul_sum]
        _ ≤ B_tot := mul_le_mul_of_nonneg_left
            (hbd_summ.sum_le_tsum (Finset.range (L + 1)) fun N _ ↦ by
            cases N with
            | zero =>
              dsimp only [fluctShellBd]
              have hlam := fluctLam_pos hc1 1
              have hfn := heatFn_nonneg 1 ‖R_M‖
              positivity
            | succ N =>
              dsimp only [fluctShellBd]
              have hlam := fluctLam_pos hc1 (N + 2)
              positivity) (Real.exp_pos _).le
  have hsumm : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_lo ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) :=
    summable_of_sum_range_le
      (fun n ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hpart_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpart_le⟩

private theorem thetaFluct_hi_block_lb {ω : A →ₚ[ℂ] ℂ} {R_M : ω.GNS →L[ℂ] ω.GNS}
    (hRM_sa : IsSelfAdjoint R_M) (w : ω.GNS) :
    (7 / 8 : ℝ) * ‖cfc (Real.sqrt ∘ fluctHiRamp) R_M w‖ ≤
      ‖R_M (cfc (Real.sqrt ∘ fluctHiRamp) R_M w)‖ := by
  let P_hi : ω.GNS →L[ℂ] ω.GNS := cfc fluctHiRamp R_M
  let Q_hi : ω.GNS →L[ℂ] ω.GNS := cfc (Real.sqrt ∘ fluctHiRamp) R_M
  have hQ_sa : IsSelfAdjoint Q_hi := cfc_predicate (Real.sqrt ∘ fluctHiRamp) R_M
  have hQ_sq : Q_hi * Q_hi = P_hi := by
    dsimp only [Q_hi, P_hi]
    rw [← cfc_mul (Real.sqrt ∘ fluctHiRamp) (Real.sqrt ∘ fluctHiRamp) R_M
      (Real.continuous_sqrt.comp fluctHiRamp_continuous).continuousOn
      (Real.continuous_sqrt.comp fluctHiRamp_continuous).continuousOn]
    exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (fluctHiRamp_nonneg x)
  have hRQ_comm : R_M * Q_hi = Q_hi * R_M := by
    dsimp only [Q_hi]
    have hc1' : ContinuousOn (fun x : ℝ ↦ x) (spectrum ℝ R_M) := continuous_id.continuousOn
    have hc2' : ContinuousOn (Real.sqrt ∘ fluctHiRamp) (spectrum ℝ R_M) :=
      (Real.continuous_sqrt.comp fluctHiRamp_continuous).continuousOn
    conv_lhs => arg 1; rw [← cfc_id' ℝ R_M]
    conv_rhs => arg 2; rw [← cfc_id' ℝ R_M]
    rw [← cfc_mul _ _ R_M hc1' hc2', ← cfc_mul _ _ R_M hc2' hc1']
    exact cfc_congr fun x _ ↦ mul_comm _ _
  let g : ℝ → ℝ := fun x ↦ x * x * fluctHiRamp x - (7 / 8 : ℝ) ^ 2 * fluctHiRamp x
  have hg_cont : Continuous g :=
    ((continuous_id.mul continuous_id).mul fluctHiRamp_continuous).sub
      (continuous_const.mul fluctHiRamp_continuous)
  have hg_nn : ∀ x ∈ spectrum ℝ R_M, 0 ≤ g x := fun x _ ↦ by
    dsimp only [g]
    by_cases hx : x ^ 2 ≤ (7 / 8 : ℝ) ^ 2
    · rw [fluctHiRamp_eq_zero hx]; ring_nf; exact le_rfl
    · push Not at hx
      have hx' : (7 / 8 : ℝ) ^ 2 ≤ x * x := by simpa only [sq] using hx.le
      have hmul := mul_le_mul_of_nonneg_right hx' (fluctHiRamp_nonneg x)
      linarith only [hmul]
  have hcfc_g : cfc g R_M = R_M * R_M * P_hi - ((7 / 8 : ℝ) ^ 2 : ℝ) • P_hi := by
    dsimp only [g, P_hi]
    have hc_id : ContinuousOn (fun x : ℝ ↦ x) (spectrum ℝ R_M) := continuous_id.continuousOn
    have hc_sq : ContinuousOn (fun x : ℝ ↦ x * x) (spectrum ℝ R_M) := hc_id.mul hc_id
    have hc_r : ContinuousOn fluctHiRamp (spectrum ℝ R_M) := fluctHiRamp_continuous.continuousOn
    rw [cfc_sub (a := R_M) (fun x ↦ x * x * fluctHiRamp x)
          (fun x ↦ (7 / 8 : ℝ) ^ 2 * fluctHiRamp x)
        (hc_sq.mul hc_r) (continuousOn_const.mul hc_r),
      cfc_mul (fun x ↦ x * x) fluctHiRamp R_M hc_sq hc_r,
      cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) R_M hc_id hc_id,
      cfc_id' ℝ R_M, cfc_const_mul ((7 / 8 : ℝ) ^ 2) fluctHiRamp R_M hc_r]
  have hnn := clm_cfc_nonneg_inner_re hRM_sa hg_cont hg_nn w
  rw [hcfc_g] at hnn
  have h1' : (⟪w, (R_M * R_M * P_hi) w⟫_ℂ).re = ‖R_M (Q_hi w)‖ ^ 2 := by
    have heq : R_M * R_M * P_hi = Q_hi * (R_M * R_M) * Q_hi := by
      rw [← hQ_sq]
      calc R_M * R_M * (Q_hi * Q_hi) = R_M * (R_M * Q_hi) * Q_hi := by simp only [mul_assoc]
        _ = R_M * (Q_hi * R_M) * Q_hi := by rw [hRQ_comm]
        _ = (R_M * Q_hi) * R_M * Q_hi := by simp only [mul_assoc]
        _ = Q_hi * (R_M * R_M) * Q_hi := by rw [hRQ_comm]; simp only [mul_assoc]
    rw [heq]
    change (⟪w, Q_hi (R_M (R_M (Q_hi w)))⟫_ℂ).re = ‖R_M (Q_hi w)‖ ^ 2
    rw [sa_inner_right hQ_sa, sa_inner_right hRM_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
  have h2' : (⟪w, (((7 / 8 : ℝ) ^ 2 : ℝ) • P_hi) w⟫_ℂ).re = (7 / 8 : ℝ) ^ 2 * ‖Q_hi w‖ ^ 2 := by
    rw [smul_apply, ← Complex.coe_smul, inner_smul_right, ← hQ_sq]
    change ((((7 / 8 : ℝ) ^ 2 : ℝ) : ℂ) * ⟪w, Q_hi (Q_hi w)⟫_ℂ).re = _
    rw [sa_inner_right hQ_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [sub_apply, inner_sub_right, Complex.sub_re, h1', h2'] at hnn
  nlinarith only [hnn, norm_nonneg (Q_hi w), norm_nonneg (R_M (Q_hi w))]

private theorem gns_pyth_norm_sq {ω : A →ₚ[ℂ] ℂ} {x y : ω.GNS} (h : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h1 : ⟪x + y, x + y⟫_ℂ = ⟪x, x⟫_ℂ + ⟪y, y⟫_ℂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, h,
      show ⟪y, x⟫_ℂ = 0 by rw [← inner_conj_symm, h, map_zero], add_zero, zero_add]
  have h2 := congrArg Complex.re h1
  simp only [inner_self_eq_norm_sq_to_K, Complex.add_re, Complex.coe_algebraMap,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h2
  exact h2

private theorem thetaFluct_low_block_norm_le {ω : A →ₚ[ℂ] ℂ} {R_M : ω.GNS →L[ℂ] ω.GNS}
    (hRM_sa : IsSelfAdjoint R_M) {v' : ω.GNS} (hP_v' : cfc fluctHiRamp R_M v' = 0) :
    ‖R_M v'‖ ^ 2 ≤ (15 / 16 : ℝ) ^ 2 * ‖v'‖ ^ 2 := by
  let P_hi : ω.GNS →L[ℂ] ω.GNS := cfc fluctHiRamp R_M
  let g : ℝ → ℝ := fun x ↦ (15 / 16 : ℝ) ^ 2 - x * x * (1 - fluctHiRamp x)
  have hg_cont : Continuous g :=
    continuous_const.sub ((continuous_id.mul continuous_id).mul
      (continuous_const.sub fluctHiRamp_continuous))
  have hg_nn : ∀ x ∈ spectrum ℝ R_M, 0 ≤ g x := fun x _ ↦ by
    dsimp only [g]
    by_cases hx : (15 / 16 : ℝ) ^ 2 ≤ x ^ 2
    · rw [fluctHiRamp_eq_one hx, sub_self, mul_zero, sub_zero]; positivity
    · push Not at hx
      have h1' : x * x * (1 - fluctHiRamp x) ≤ x * x := by
        calc _ ≤ x * x * 1 := mul_le_mul_of_nonneg_left
              (by linarith only [fluctHiRamp_nonneg x]) (mul_self_nonneg x)
          _ = x * x := mul_one _
      have hx' : x * x ≤ (15 / 16 : ℝ) ^ 2 := by simpa only [sq] using hx.le
      linarith only [h1', hx']
  have hcfc_g : cfc g R_M = ((15 / 16 : ℝ) ^ 2 : ℝ) • (1 : ω.GNS →L[ℂ] ω.GNS) -
      R_M * R_M * (1 - P_hi) := by
    dsimp only [g, P_hi]
    have hc_id : ContinuousOn (fun x : ℝ ↦ x) (spectrum ℝ R_M) := continuous_id.continuousOn
    have hc_sq : ContinuousOn (fun x : ℝ ↦ x * x) (spectrum ℝ R_M) := hc_id.mul hc_id
    have hc_r : ContinuousOn fluctHiRamp (spectrum ℝ R_M) := fluctHiRamp_continuous.continuousOn
    have hc_1r : ContinuousOn (fun x : ℝ ↦ 1 - fluctHiRamp x) (spectrum ℝ R_M) :=
      continuousOn_const.sub hc_r
    rw [cfc_sub (a := R_M) (fun _ ↦ (15 / 16 : ℝ) ^ 2)
        (fun x ↦ x * x * (1 - fluctHiRamp x)) continuousOn_const (hc_sq.mul hc_1r),
      cfc_const ((15 / 16 : ℝ) ^ 2) R_M, Algebra.algebraMap_eq_smul_one,
      cfc_mul (fun x ↦ x * x) (fun x ↦ 1 - fluctHiRamp x) R_M hc_sq hc_1r,
      cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) R_M hc_id hc_id, cfc_id' ℝ R_M,
      cfc_sub (a := R_M) (fun _ ↦ (1 : ℝ)) fluctHiRamp continuousOn_const hc_r,
      cfc_const (1 : ℝ) R_M, map_one]
  have hnn := clm_cfc_nonneg_inner_re hRM_sa hg_cont hg_nn v'
  rw [hcfc_g, sub_apply, smul_apply, one_apply_eq_self, ← Complex.coe_smul] at hnn
  have h1' : (R_M * R_M * (1 - P_hi)) v' = R_M (R_M v') := by
    change R_M (R_M (v' - P_hi v')) = R_M (R_M v')
    rw [hP_v', sub_zero]
  rw [h1', inner_sub_right, inner_smul_right, sa_inner_right hRM_sa,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hnn
  simp only [Complex.sub_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hnn
  linarith only [hnn]

private theorem thetaFluct_rank1_eigenvector {ω : A →ₚ[ℂ] ℂ}
    {R_D R_M : ω.GNS →L[ℂ] ω.GNS}
    (hRD_orth : ∀ v : ω.GNS, ⟪cycVec ω, v⟫_ℂ = 0 → ‖R_D v‖ ≤ (3 / 4 : ℝ) * ‖v‖)
    (hRD_nn : ∀ v : ω.GNS, 0 ≤ (⟪v, R_D v⟫_ℂ).re)
    (hRM_sa : IsSelfAdjoint R_M) (hRM_gt1 : 1 < ‖R_M‖)
    (hRM_diff : ‖R_M - R_D‖ ≤ 1 / 16) :
    ∃ u₀ : ω.GNS, ‖u₀‖ = 1 ∧ R_M u₀ = ((‖R_M‖ : ℝ) : ℂ) • u₀ ∧
      (∀ (t : ℝ), 0 < t → ∀ w : ω.GNS,
        ‖cfc (Real.sqrt ∘ (fun x : ℝ ↦ heatFn t x * fluctHiRamp x)) R_M w‖ ^ 2 =
          ‖cfc (heatFn t) R_M‖ * ‖⟪u₀, w⟫_ℂ‖ ^ 2) := by
  let Ω := cycVec ω
  have hRM_orth : ∀ v : ω.GNS, ⟪Ω, v⟫_ℂ = 0 → ‖R_M v‖ ≤ (13 / 16 : ℝ) * ‖v‖ := fun v hv ↦ by
    have hsplit : R_M v = R_D v + (R_M - R_D) v := by rw [sub_apply]; abel
    rw [hsplit]
    have h1' := hRD_orth v hv
    have h2' : ‖(R_M - R_D) v‖ ≤ (1 / 16 : ℝ) * ‖v‖ :=
      ((R_M - R_D).le_opNorm v).trans (mul_le_mul_of_nonneg_right hRM_diff (norm_nonneg v))
    exact (norm_add_le _ _).trans (by linarith only [h1', h2'])
  let P_hi : ω.GNS →L[ℂ] ω.GNS := cfc fluctHiRamp R_M
  let Q_hi : ω.GNS →L[ℂ] ω.GNS := cfc (Real.sqrt ∘ fluctHiRamp) R_M
  have hQ_sa : IsSelfAdjoint Q_hi := cfc_predicate (Real.sqrt ∘ fluctHiRamp) R_M
  have hQ_sq : Q_hi * Q_hi = P_hi := by
    dsimp only [Q_hi, P_hi]
    rw [← cfc_mul (Real.sqrt ∘ fluctHiRamp) (Real.sqrt ∘ fluctHiRamp) R_M
      (Real.continuous_sqrt.comp fluctHiRamp_continuous).continuousOn
      (Real.continuous_sqrt.comp fluctHiRamp_continuous).continuousOn]
    exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (fluctHiRamp_nonneg x)
  have hRQ_comm : R_M * Q_hi = Q_hi * R_M := by
    dsimp only [Q_hi]
    have hc1' : ContinuousOn (fun x : ℝ ↦ x) (spectrum ℝ R_M) := continuous_id.continuousOn
    have hc2' : ContinuousOn (Real.sqrt ∘ fluctHiRamp) (spectrum ℝ R_M) :=
      (Real.continuous_sqrt.comp fluctHiRamp_continuous).continuousOn
    conv_lhs => arg 1; rw [← cfc_id' ℝ R_M]
    conv_rhs => arg 2; rw [← cfc_id' ℝ R_M]
    rw [← cfc_mul _ _ R_M hc1' hc2', ← cfc_mul _ _ R_M hc2' hc1']
    exact cfc_congr fun x _ ↦ mul_comm _ _
  have hQ_lb : ∀ w : ω.GNS, (7 / 8 : ℝ) * ‖Q_hi w‖ ≤ ‖R_M (Q_hi w)‖ :=
    thetaFluct_hi_block_lb hRM_sa
  have hQ_orth_zero : ∀ w : ω.GNS, ⟪Ω, Q_hi w⟫_ℂ = 0 → Q_hi w = 0 := fun w hw ↦ by
    have h1' := hQ_lb w
    have h2' := hRM_orth (Q_hi w) hw
    have hnorm0 : ‖Q_hi w‖ = 0 := by linarith only [h1', h2', norm_nonneg (Q_hi w)]
    exact norm_eq_zero.mp hnorm0
  have hRM_pos : 0 < ‖R_M‖ := lt_trans zero_lt_one hRM_gt1
  have : Nontrivial (ω.GNS →L[ℂ] ω.GNS) := nontrivial_of_ne R_M 0 (norm_pos_iff.mp hRM_pos)
  have hQ_ne0 : Q_hi ≠ 0 := by
    rcases (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) R_M hRM_sa).1
      with ⟨x₀, hx₀, hx₀_norm⟩
    have hx₀_abs : |x₀| = ‖R_M‖ := by simpa only [Real.norm_eq_abs] using hx₀_norm
    have hx₀_sq : (15 / 16 : ℝ) ^ 2 ≤ x₀ ^ 2 := by
      have hsq : x₀ ^ 2 = ‖R_M‖ ^ 2 := by rw [← sq_abs, hx₀_abs]
      rw [hsq]; nlinarith only [hRM_gt1]
    have hle := norm_apply_le_norm_cfc fluctHiRamp R_M hx₀
      fluctHiRamp_continuous.continuousOn hRM_sa
    rw [fluctHiRamp_eq_one hx₀_sq, Real.norm_eq_abs, abs_of_pos zero_lt_one] at hle
    change 1 ≤ ‖P_hi‖ at hle
    intro h0
    have hP0 : P_hi = 0 := by rw [← hQ_sq, h0, zero_mul]
    rw [hP0, norm_zero] at hle; linarith only [hle]
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ω.GNS, Q_hi w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hQ_ne0 (ContinuousLinearMap.ext hall)
  have hw₀_pos : 0 < ‖Q_hi w₀‖ := norm_pos_iff.mpr hw₀
  let v₀ : ω.GNS := ((‖Q_hi w₀‖⁻¹ : ℝ) : ℂ) • w₀
  let u₀ : ω.GNS := Q_hi v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀, v₀]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_pos.le),
      inv_mul_cancel₀ hw₀_pos.ne']
  have hu₀_inner1 : ⟪u₀, u₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu₀_norm]; simp
  have hΩ_u₀_ne : ⟪Ω, u₀⟫_ℂ ≠ 0 := fun h0 ↦ by
    have hu0 : u₀ = 0 := hQ_orth_zero v₀ h0
    rw [hu0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hQ_rank1 : ∀ w : ω.GNS, Q_hi w = ⟪u₀, Q_hi w⟫_ℂ • u₀ := fun w ↦ by
    let y : ω.GNS := Q_hi (⟪Ω, u₀⟫_ℂ • w - ⟪Ω, Q_hi w⟫_ℂ • v₀)
    have hy_eq : y = ⟪Ω, u₀⟫_ℂ • Q_hi w - ⟪Ω, Q_hi w⟫_ℂ • u₀ := by
      change Q_hi (⟪Ω, u₀⟫_ℂ • w - ⟪Ω, Q_hi w⟫_ℂ • v₀) = _
      rw [map_sub, map_smul, map_smul]
    have hy_orth : ⟪Ω, y⟫_ℂ = 0 := by
      rw [hy_eq, inner_sub_right, inner_smul_right, inner_smul_right]; ring
    have hy0 : y = 0 := hQ_orth_zero _ hy_orth
    rw [hy_eq, sub_eq_zero] at hy0
    have hscal : Q_hi w = ((⟪Ω, u₀⟫_ℂ)⁻¹ * ⟪Ω, Q_hi w⟫_ℂ) • u₀ := by
      have h := congrArg (fun z : ω.GNS ↦ (⟪Ω, u₀⟫_ℂ)⁻¹ • z) hy0
      simpa only [smul_smul, inv_mul_cancel₀ hΩ_u₀_ne, one_smul] using h
    have hc : ⟪u₀, Q_hi w⟫_ℂ = (⟪Ω, u₀⟫_ℂ)⁻¹ * ⟪Ω, Q_hi w⟫_ℂ := by
      conv_lhs => rw [hscal]
      rw [inner_smul_right, hu₀_inner1, mul_one]
    rw [hc]; exact hscal
  have hRM_u₀_in : R_M u₀ = Q_hi (R_M v₀) := by
    dsimp only [u₀]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v₀) hRQ_comm
    exact h
  let lam₀ : ℝ := (⟪u₀, R_M u₀⟫_ℂ).re
  have hlam₀_eq : ⟪u₀, R_M u₀⟫_ℂ = ((lam₀ : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ ⟪u₀, R_M u₀⟫_ℂ = ⟪u₀, R_M u₀⟫_ℂ := by
      rw [inner_conj_symm]; exact (sa_inner_right hRM_sa u₀ u₀).symm
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hRM_eig : R_M u₀ = ((lam₀ : ℝ) : ℂ) • u₀ := by
    have h := hQ_rank1 (R_M v₀)
    rwa [← hRM_u₀_in, hlam₀_eq] at h
  have hlam₀_abs : |lam₀| = ‖R_M‖ := by
    refine le_antisymm ?_ ?_
    · have h1' : |lam₀| = ‖R_M u₀‖ := by
        rw [hRM_eig, norm_smul, Complex.norm_real, Real.norm_eq_abs, hu₀_norm, mul_one]
      rw [h1']; exact (R_M.le_opNorm u₀).trans_eq (by rw [hu₀_norm, mul_one])
    · have hle_max : ‖R_M‖ ≤ max |lam₀| (15 / 16 : ℝ) := by
        refine (ContinuousLinearMap.opNorm_le_iff
          (le_trans (by norm_num) (le_max_right |lam₀| (15 / 16 : ℝ)))).mpr fun v ↦ ?_
        let c : ℂ := ⟪u₀, v⟫_ℂ
        let v' : ω.GNS := v - c • u₀
        have hv'_orth : ⟪u₀, v'⟫_ℂ = 0 := by
          dsimp only [v', c]; rw [inner_sub_right, inner_smul_right, hu₀_inner1, mul_one, sub_self]
        have hv_pyth : ‖v‖ ^ 2 = ‖c‖ ^ 2 + ‖v'‖ ^ 2 := by
          have h1' : v = c • u₀ + v' := by dsimp only [v']; abel
          have horth : ⟪c • u₀, v'⟫_ℂ = 0 := by rw [inner_smul_left, hv'_orth, mul_zero]
          have h2' := gns_pyth_norm_sq horth
          rw [← h1', norm_smul, hu₀_norm, mul_one] at h2'
          exact h2'
        have hQ_v' : Q_hi v' = 0 := by
          have hQu0 : Q_hi u₀ = ((Real.sqrt (fluctHiRamp lam₀) : ℝ) : ℂ) • u₀ :=
            cfc_eigenvector hRM_sa (Real.continuous_sqrt.comp fluctHiRamp_continuous) hRM_eig
          have h0 : ⟪u₀, Q_hi v'⟫_ℂ = 0 := by
            rw [sa_inner_right hQ_sa, hQu0, inner_smul_left, hv'_orth, mul_zero]
          rw [hQ_rank1 v', h0, zero_smul]
        have hP_v' : P_hi v' = 0 := by
          rw [← hQ_sq]; change Q_hi (Q_hi v') = 0; rw [hQ_v', map_zero]
        have hRM_v' : ‖R_M v'‖ ^ 2 ≤ (15 / 16 : ℝ) ^ 2 * ‖v'‖ ^ 2 :=
          thetaFluct_low_block_norm_le hRM_sa hP_v'
        have hRM_v_pyth : ‖R_M v‖ ^ 2 = |lam₀| ^ 2 * ‖c‖ ^ 2 + ‖R_M v'‖ ^ 2 := by
          have hv_split : R_M v = (c * ((lam₀ : ℝ) : ℂ)) • u₀ + R_M v' := by
            have h1' : v = c • u₀ + v' := by dsimp only [v']; abel
            conv_lhs => rw [h1', map_add, map_smul, hRM_eig, smul_smul]
          have horth : ⟪(c * ((lam₀ : ℝ) : ℂ)) • u₀, R_M v'⟫_ℂ = 0 := by
            rw [inner_smul_left, sa_inner_right hRM_sa, hRM_eig, inner_smul_left, hv'_orth,
              mul_zero, mul_zero]
          have h2' := gns_pyth_norm_sq horth
          rw [← hv_split, norm_smul, hu₀_norm, mul_one, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, mul_pow] at h2'
          linarith only [h2']
        let M_max : ℝ := max |lam₀| (15 / 16 : ℝ)
        have hM_nn : 0 ≤ M_max := le_trans (by norm_num) (le_max_right _ _)
        have hsq : ‖R_M v‖ ^ 2 ≤ (M_max * ‖v‖) ^ 2 := by
          have h1' : |lam₀| ^ 2 ≤ M_max ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
          have h2' : (15 / 16 : ℝ) ^ 2 ≤ M_max ^ 2 :=
            pow_le_pow_left₀ (by norm_num) (le_max_right _ _) 2
          rw [hRM_v_pyth, mul_pow, hv_pyth, mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right h1' (sq_nonneg _))
            (hRM_v'.trans (mul_le_mul_of_nonneg_right h2' (sq_nonneg _)))
        nlinarith only [hsq, norm_nonneg (R_M v), mul_nonneg hM_nn (norm_nonneg v)]
      rcases le_max_iff.mp hle_max with h | h
      · exact h
      · linarith only [h, hRM_gt1]
  have hlam₀_eq_norm : lam₀ = ‖R_M‖ := by
    have hlb : -(1 / 16 : ℝ) ≤ lam₀ := by
      have hsplit : lam₀ = (⟪u₀, R_D u₀⟫_ℂ).re + (⟪u₀, (R_M - R_D) u₀⟫_ℂ).re := by
        dsimp only [lam₀]
        rw [← Complex.add_re, ← inner_add_right, sub_apply, add_sub_cancel]
      have hnn := hRD_nn u₀
      have hdiff : |(⟪u₀, (R_M - R_D) u₀⟫_ℂ).re| ≤ 1 / 16 := by
        calc |(⟪u₀, (R_M - R_D) u₀⟫_ℂ).re|
            ≤ ‖⟪u₀, (R_M - R_D) u₀⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖u₀‖ * ‖(R_M - R_D) u₀‖ := norm_inner_le_norm u₀ _
          _ = ‖(R_M - R_D) u₀‖ := by rw [hu₀_norm, one_mul]
          _ ≤ ‖R_M - R_D‖ * ‖u₀‖ := (R_M - R_D).le_opNorm u₀
          _ ≤ 1 / 16 := by rw [hu₀_norm, mul_one]; exact hRM_diff
      linarith only [hsplit, hnn, (abs_le.mp hdiff).1]
    rcases abs_cases lam₀ with ⟨h1', _⟩ | ⟨h1', _⟩
    · linarith only [h1', hlam₀_abs]
    · linarith only [h1', hlam₀_abs, hlb, hRM_gt1]
  have hRM_u₀ : R_M u₀ = ((‖R_M‖ : ℝ) : ℂ) • u₀ := by rwa [hlam₀_eq_norm] at hRM_eig
  have hShi_norm : ∀ (t : ℝ), 0 < t → ∀ w : ω.GNS,
      ‖cfc (Real.sqrt ∘ (fun x : ℝ ↦ heatFn t x * fluctHiRamp x)) R_M w‖ ^ 2 =
        ‖cfc (heatFn t) R_M‖ * ‖⟪u₀, w⟫_ℂ‖ ^ 2 := by
    intro t ht_pos w
    let S_hi := cfc (Real.sqrt ∘ (fun x : ℝ ↦ heatFn t x * fluctHiRamp x)) R_M
    let S_M := cfc (Real.sqrt ∘ heatFn t) R_M
    have hcont := heatFn_continuous ht_pos
    have hShi_sa : IsSelfAdjoint S_hi := cfc_predicate _ R_M
    have hShi_fac : S_hi = Q_hi * S_M := by
      dsimp only [S_hi, Q_hi, S_M]
      rw [← cfc_mul (Real.sqrt ∘ fluctHiRamp) (Real.sqrt ∘ heatFn t) R_M
        (Real.continuous_sqrt.comp fluctHiRamp_continuous).continuousOn
        (Real.continuous_sqrt.comp hcont).continuousOn]
      refine cfc_congr fun x _ ↦ ?_
      change Real.sqrt (heatFn t x * fluctHiRamp x) =
        Real.sqrt (fluctHiRamp x) * Real.sqrt (heatFn t x)
      rw [mul_comm, Real.sqrt_mul (fluctHiRamp_nonneg x)]
    have hH_norm : ‖cfc (heatFn t) R_M‖ = heatFn t ‖R_M‖ := by
      rw [(cfc_heatFn_props (ω := ω) hRM_sa hRM_pos ht_pos).2.2.1, heatFn_ne_zero t hRM_pos.ne',
        ← Real.exp_eq_exp_ℝ]
    have hShi_u₀ : S_hi u₀ = ((Real.sqrt ‖cfc (heatFn t) R_M‖ : ℝ) : ℂ) • u₀ := by
      have h := cfc_eigenvector hRM_sa
        (Real.continuous_sqrt.comp (hcont.mul fluctHiRamp_continuous)) hRM_u₀
      have hr1 : fluctHiRamp ‖R_M‖ = 1 := fluctHiRamp_eq_one (by nlinarith only [hRM_gt1])
      simpa only [S_hi, Function.comp_apply, Pi.mul_apply, hr1, mul_one, ← hH_norm] using h
    have hShi_w : S_hi w = ((Real.sqrt ‖cfc (heatFn t) R_M‖ : ℝ) : ℂ) • (⟪u₀, w⟫_ℂ • u₀) := by
      have h1' : S_hi w = ⟪u₀, S_hi w⟫_ℂ • u₀ := by
        rw [hShi_fac]; exact hQ_rank1 (S_M w)
      rw [h1', sa_inner_right hShi_sa, hShi_u₀, inner_smul_left, Complex.conj_ofReal, smul_smul]
    rw [hShi_w, norm_smul, norm_smul, hu₀_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (norm_nonneg _)]
  exact ⟨u₀, hu₀_norm, hRM_u₀, hShi_norm⟩

private theorem thetaFluct_eigenvector_p1_gt [Nontrivial A] {ω : A →ₚ[ℂ] ℂ} {P₁ : A}
    {R_D R_M B_op : ω.GNS →L[ℂ] ω.GNS} {u₀ : ω.GNS} {μ₁ : ℝ}
    (hω1 : ω 1 = 1) (hP1_sa : IsSelfAdjoint P₁) (hP1_norm : ‖P₁‖ ≤ 1)
    (hw1_eq : ω P₁ = ((ω P₁).re : ℂ)) (hw1_norm : ‖ω P₁‖ ≤ 1)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hRD_orth : ∀ v : ω.GNS, ⟪cycVec ω, v⟫_ℂ = 0 → ‖R_D v‖ ≤ (3 / 4 : ℝ) * ‖v‖)
    (hRM_gt1 : 1 < ‖R_M‖)
    (hres_r : R_M - R_D = -((R_D.comp B_op).comp R_M))
    (hRM_diff : ‖R_M - R_D‖ ≤ 1 / 16)
    (hB_norm : ‖B_op‖ ≤ 1 / 16)
    (hu₀_norm : ‖u₀‖ = 1) (hRM_u₀ : R_M u₀ = ((‖R_M‖ : ℝ) : ℂ) • u₀)
    (hμ1_pos : 0 < μ₁)
    (hRD_vdiag :
      R_D (ω.gnsStarAlgHom (P₁ - ω P₁ • (1 : A)) (cycVec ω)) =
        ((μ₁ : ℝ) : ℂ) • ω.gnsStarAlgHom (P₁ - ω P₁ • (1 : A)) (cycVec ω))
    (hv_diag_orth :
      ⟪cycVec ω, ω.gnsStarAlgHom (P₁ - ω P₁ • (1 : A)) (cycVec ω)⟫_ℂ = 0)
    (hvdiag_norm_le :
      ‖ω.gnsStarAlgHom (P₁ - ω P₁ • (1 : A)) (cycVec ω)‖ ≤ 1)
    (hB_vdiag : 320 * ‖B_op‖ ^ 2 < μ₁ * (-(⟪ω.gnsStarAlgHom
      (P₁ - ω P₁ • (1 : A)) (cycVec ω), B_op (cycVec ω)⟫_ℂ).re)) :
    (ω P₁).re < (⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ).re := by
  let Ω := cycVec ω
  let w₁ : ℂ := ω P₁
  let D₁ : A := P₁ - w₁ • (1 : A)
  let v_diag : ω.GNS := ω.gnsStarAlgHom D₁ Ω
  have hRM_pos : 0 < ‖R_M‖ := lt_trans zero_lt_one hRM_gt1
  have hu₀_inner1 : ⟪u₀, u₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀_norm]; simp
  have hp1_gt : (ω P₁).re < (⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ).re := by
    let α : ℂ := ⟪Ω, u₀⟫_ℂ
    let u_p : ω.GNS := u₀ - α • Ω
    have hu_split : u₀ = α • Ω + u_p := by dsimp only [u_p]; abel
    have hup_orth : ⟪Ω, u_p⟫_ℂ = 0 := by
      dsimp only [u_p, α]
      rw [inner_sub_right, inner_smul_right, cycVec_inner_self ω hω1, mul_one, sub_self]
    have hpyth : ‖α‖ ^ 2 + ‖u_p‖ ^ 2 = 1 := by
      have horth : ⟪α • Ω, u_p⟫_ℂ = 0 := by rw [inner_smul_left, hup_orth, mul_zero]
      have h1' := gns_pyth_norm_sq horth
      rw [← hu_split, hu₀_norm, one_pow, norm_smul, cycVec_norm_one ω hω1, mul_one] at h1'
      linarith only [h1']
    have hRM_le2 : ‖R_M‖ ≤ 2 := by
      have h := (norm_sub_norm_le R_M R_D).trans hRM_diff
      rw [hRD_norm] at h; linarith only [h]
    have heig_eq : (((‖R_M‖ - 1 : ℝ) : ℂ) • (α • Ω)) +
        (((‖R_M‖ : ℝ) : ℂ) • u_p - R_D u_p) = -(((‖R_M‖ : ℝ) : ℂ) • R_D (B_op u₀)) := by
      have h1' := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S u₀) hres_r
      simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply, hRM_u₀, map_smul] at h1'
      conv_lhs at h1' => rw [hu_split, smul_add, map_add, map_smul, hRD_Ω]
      rw [← h1', Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      abel
    let w_orth : ω.GNS := ((‖R_M‖ : ℝ) : ℂ) • u_p - R_D u_p
    have hw_orth_perp : ⟪Ω, w_orth⟫_ℂ = 0 := by
      dsimp only [w_orth]
      rw [inner_sub_right, inner_smul_right, hup_orth, mul_zero, sa_inner_right hRD_sa, hRD_Ω,
        hup_orth, sub_zero]
    have hw_orth_le : ‖w_orth‖ ≤ 2 * ‖B_op‖ := by
      have hpyth2 : ‖(((‖R_M‖ - 1 : ℝ) : ℂ) • (α • Ω)) + w_orth‖ ^ 2 =
          ‖(((‖R_M‖ - 1 : ℝ) : ℂ) • (α • Ω))‖ ^ 2 + ‖w_orth‖ ^ 2 :=
        gns_pyth_norm_sq (by
          rw [inner_smul_left, inner_smul_left, hw_orth_perp, mul_zero, mul_zero])
      have hrhs_le : ‖-(((‖R_M‖ : ℝ) : ℂ) • R_D (B_op u₀))‖ ≤ 2 * ‖B_op‖ := by
        rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hRM_pos.le]
        calc ‖R_M‖ * ‖R_D (B_op u₀)‖
            ≤ 2 * (‖R_D‖ * (‖B_op‖ * ‖u₀‖)) := mul_le_mul hRM_le2
              ((R_D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (B_op.le_opNorm u₀)
                (norm_nonneg _))) (norm_nonneg _) (by norm_num)
          _ = 2 * ‖B_op‖ := by rw [hRD_norm, hu₀_norm, one_mul, mul_one]
      have hle_rhs : ‖w_orth‖ ≤ ‖-(((‖R_M‖ : ℝ) : ℂ) • R_D (B_op u₀))‖ := by
        rw [← heig_eq]
        nlinarith only [hpyth2, sq_nonneg ‖(((‖R_M‖ - 1 : ℝ) : ℂ) • (α • Ω))‖,
          norm_nonneg w_orth, norm_nonneg ((((‖R_M‖ - 1 : ℝ) : ℂ) • (α • Ω)) + w_orth)]
      exact hle_rhs.trans hrhs_le
    have hup_norm : ‖u_p‖ ≤ 8 * ‖B_op‖ := by
      have hRD_up := hRD_orth u_p hup_orth
      have htri : ‖((‖R_M‖ : ℝ) : ℂ) • u_p‖ - ‖R_D u_p‖ ≤ ‖w_orth‖ := norm_sub_norm_le _ _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hRM_pos.le] at htri
      nlinarith only [htri, hRD_up, hw_orth_le, hRM_gt1, norm_nonneg u_p]
    have hα_sq_ge : (3 / 4 : ℝ) ≤ ‖α‖ ^ 2 := by
      have h1' : ‖u_p‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hup_norm.trans (by linarith only [hB_norm])) 2
      linarith only [hpyth, h1']
    have hα_le1 : ‖α‖ ≤ 1 := by
      nlinarith only [hpyth, sq_nonneg ‖u_p‖, norm_nonneg α]
    have hc_pos : 0 < -(⟪v_diag, B_op Ω⟫_ℂ).re := by
      have hpos : 0 < μ₁ * (-(⟪v_diag, B_op Ω⟫_ℂ).re) :=
        lt_of_le_of_lt (by positivity) hB_vdiag
      exact pos_of_mul_pos_right hpos hμ1_pos.le
    have hvdiag_ne0 : v_diag ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_left, Complex.zero_re, neg_zero] at hc_pos; exact lt_irrefl 0 hc_pos
    have hμ1_le : μ₁ ≤ 3 / 4 := by
      have h1' := hRD_orth v_diag hv_diag_orth
      change ‖R_D v_diag‖ ≤ (3 / 4 : ℝ) * ‖v_diag‖ at h1'
      rw [hRD_vdiag, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ1_pos.le] at h1'
      have hpos : 0 < ‖v_diag‖ := norm_pos_iff.mpr hvdiag_ne0
      nlinarith only [h1', hpos]
    have hden_pos : 0 < ‖R_M‖ - μ₁ := by linarith only [hRM_gt1, hμ1_le]
    have hinner_vdiag : (((‖R_M‖ - μ₁ : ℝ) : ℂ) * ⟪v_diag, u_p⟫_ℂ) =
        -((((‖R_M‖ * μ₁ : ℝ) : ℂ)) * (α * ⟪v_diag, B_op Ω⟫_ℂ + ⟪v_diag, B_op u_p⟫_ℂ)) := by
      have h := congrArg (fun z : ω.GNS ↦ ⟪v_diag, z⟫_ℂ) heig_eq
      have hv_Ω : ⟪v_diag, Ω⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hv_diag_orth, map_zero]
      have hv_RD_up : ⟪v_diag, R_D u_p⟫_ℂ = ((μ₁ : ℝ) : ℂ) * ⟪v_diag, u_p⟫_ℂ := by
        rw [sa_inner_right hRD_sa, hRD_vdiag, inner_smul_left, Complex.conj_ofReal]
      have hv_RD_B : ⟪v_diag, R_D (B_op u₀)⟫_ℂ = ((μ₁ : ℝ) : ℂ) * ⟪v_diag, B_op u₀⟫_ℂ := by
        rw [sa_inner_right hRD_sa, hRD_vdiag, inner_smul_left, Complex.conj_ofReal]
      simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right,
        hv_Ω, mul_zero, zero_add, hv_RD_up, hv_RD_B] at h
      conv_rhs at h => rw [hu_split, map_add, map_smul, inner_add_right, inner_smul_right]
      push_cast; linear_combination h
    let q : ℝ := ‖R_M‖ * μ₁ / (‖R_M‖ - μ₁)
    have hq_gt : μ₁ < q := by
      dsimp only [q]; rw [lt_div_iff₀ hden_pos]; nlinarith only [hμ1_pos]
    have hq_lt : q < 3 := by
      dsimp only [q]; rw [div_lt_iff₀ hden_pos]; nlinarith only [hRM_gt1, hμ1_le, hμ1_pos]
    have hq_pos : 0 < q := lt_trans hμ1_pos hq_gt
    have hcross : (3 / 4 : ℝ) * μ₁ * (-(⟪v_diag, B_op Ω⟫_ℂ).re) - 24 * ‖B_op‖ ^ 2 ≤
        (starRingEnd ℂ α * ⟪v_diag, u_p⟫_ℂ).re := by
      have h1' : starRingEnd ℂ α * ⟪v_diag, u_p⟫_ℂ =
          ((q : ℝ) : ℂ) * (-(starRingEnd ℂ α * α * ⟪v_diag, B_op Ω⟫_ℂ) -
            starRingEnd ℂ α * ⟪v_diag, B_op u_p⟫_ℂ) := by
        have hmul := congrArg (fun z : ℂ ↦ (((‖R_M‖ - μ₁)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ α * z))
          hinner_vdiag
        have hinv : (((‖R_M‖ - μ₁)⁻¹ : ℝ) : ℂ) * (((‖R_M‖ - μ₁ : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hden_pos.ne', Complex.ofReal_one]
        have hq_c : (((‖R_M‖ - μ₁)⁻¹ : ℝ) : ℂ) * ((‖R_M‖ * μ₁ : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; dsimp only [q]; ring
        calc starRingEnd ℂ α * ⟪v_diag, u_p⟫_ℂ
            = ((((‖R_M‖ - μ₁)⁻¹ : ℝ) : ℂ) * ((‖R_M‖ - μ₁ : ℝ) : ℂ)) *
                (starRingEnd ℂ α * ⟪v_diag, u_p⟫_ℂ) := by rw [hinv, one_mul]
          _ = (((‖R_M‖ - μ₁)⁻¹ : ℝ) : ℂ) *
                (starRingEnd ℂ α * (((‖R_M‖ - μ₁ : ℝ) : ℂ) * ⟪v_diag, u_p⟫_ℂ)) := by ring
          _ = (((‖R_M‖ - μ₁)⁻¹ : ℝ) : ℂ) *
                (starRingEnd ℂ α * -(((‖R_M‖ * μ₁ : ℝ) : ℂ) *
                  (α * ⟪v_diag, B_op Ω⟫_ℂ + ⟪v_diag, B_op u_p⟫_ℂ))) := hmul
          _ = ((((‖R_M‖ - μ₁)⁻¹ : ℝ) : ℂ) * ((‖R_M‖ * μ₁ : ℝ) : ℂ)) *
                (-(starRingEnd ℂ α * α * ⟪v_diag, B_op Ω⟫_ℂ) -
                  starRingEnd ℂ α * ⟪v_diag, B_op u_p⟫_ℂ) := by ring
          _ = _ := by rw [hq_c]
      have hre := congrArg Complex.re h1'
      conv_rhs at hre =>
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.sub_re, Complex.neg_re, Complex.conj_mul', Complex.mul_re,
          ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hmain : (3 / 4 : ℝ) * μ₁ * (-(⟪v_diag, B_op Ω⟫_ℂ).re) ≤
          q * (-(‖α‖ ^ 2 * (⟪v_diag, B_op Ω⟫_ℂ).re)) := by
        have hstep : (3 / 4 : ℝ) * μ₁ ≤ q * ‖α‖ ^ 2 := by nlinarith only [hq_gt, hα_sq_ge, hμ1_pos]
        have hmul := mul_le_mul_of_nonneg_right hstep hc_pos.le
        linarith only [hmul]
      have herr : |q * (starRingEnd ℂ α * ⟪v_diag, B_op u_p⟫_ℂ).re| ≤ 24 * ‖B_op‖ ^ 2 := by
        rw [abs_mul, abs_of_pos hq_pos]
        have h2' : |(starRingEnd ℂ α * ⟪v_diag, B_op u_p⟫_ℂ).re| ≤ 8 * ‖B_op‖ ^ 2 := by
          calc |(starRingEnd ℂ α * ⟪v_diag, B_op u_p⟫_ℂ).re|
              ≤ ‖starRingEnd ℂ α * ⟪v_diag, B_op u_p⟫_ℂ‖ := Complex.abs_re_le_norm _
            _ = ‖α‖ * ‖⟪v_diag, B_op u_p⟫_ℂ‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ 1 * (‖v_diag‖ * (‖B_op‖ * ‖u_p‖)) := mul_le_mul hα_le1
                ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B_op.le_opNorm _)
                  (norm_nonneg _))) (norm_nonneg _) zero_le_one
            _ ≤ 1 * (1 * (‖B_op‖ * (8 * ‖B_op‖))) := mul_le_mul_of_nonneg_left
                (mul_le_mul hvdiag_norm_le (mul_le_mul_of_nonneg_left hup_norm (norm_nonneg _))
                  (by positivity) zero_le_one) zero_le_one
            _ = 8 * ‖B_op‖ ^ 2 := by ring
        nlinarith only [hq_lt, hq_pos, h2',
          abs_nonneg ((starRingEnd ℂ) α * ⟪v_diag, B_op u_p⟫_ℂ).re, sq_nonneg ‖B_op‖]
      have herr_hi := (abs_le.mp herr).2
      rw [hre, mul_sub]
      linarith only [hmain, herr_hi]
    have hD1_sa : IsSelfAdjoint D₁ := by
      change star (P₁ - w₁ • (1 : A)) = P₁ - w₁ • (1 : A)
      dsimp only [w₁]
      rw [star_sub, star_smul, star_one, hP1_sa.star_eq, hw1_eq, Complex.star_def,
        Complex.conj_ofReal]
    have hD1_norm : ‖D₁‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        rw [norm_smul, norm_one, mul_one]; linarith only [hP1_norm, hw1_norm])
    have hquad_err : |(⟪u_p, ω.gnsStarAlgHom D₁ u_p⟫_ℂ).re| ≤ 128 * ‖B_op‖ ^ 2 := by
      have hpi : ‖ω.gnsStarAlgHom D₁‖ ≤ 2 :=
        (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom D₁).trans hD1_norm
      calc |(⟪u_p, ω.gnsStarAlgHom D₁ u_p⟫_ℂ).re|
          ≤ ‖⟪u_p, ω.gnsStarAlgHom D₁ u_p⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖u_p‖ * (2 * ‖u_p‖) := (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (((ω.gnsStarAlgHom D₁).le_opNorm u_p).trans
              (mul_le_mul_of_nonneg_right hpi (norm_nonneg _))) (norm_nonneg _))
        _ = 2 * ‖u_p‖ ^ 2 := by ring
        _ ≤ 2 * (8 * ‖B_op‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hup_norm 2) (by norm_num)
        _ = 128 * ‖B_op‖ ^ 2 := by ring
    have hdiff_eq : (⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ).re - (ω P₁).re =
        2 * (starRingEnd ℂ α * ⟪v_diag, u_p⟫_ℂ).re + (⟪u_p, ω.gnsStarAlgHom D₁ u_p⟫_ℂ).re := by
      have hD1_eval : ⟪u₀, ω.gnsStarAlgHom D₁ u₀⟫_ℂ = ⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ - w₁ := by
        dsimp only [D₁]
        rw [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
          inner_smul_right, hu₀_inner1, mul_one]
      have hΩ_D1 : ⟪Ω, ω.gnsStarAlgHom D₁ Ω⟫_ℂ = 0 := by
        rw [cycVec_expect]; dsimp only [D₁, w₁]; rw [map_sub, map_smul, hω1, smul_eq_mul, mul_one,
          sub_self]
      have hcross1 : ⟪α • Ω, ω.gnsStarAlgHom D₁ u_p⟫_ℂ = starRingEnd ℂ α * ⟪v_diag, u_p⟫_ℂ := by
        rw [inner_smul_left]
        congr 1
        dsimp only [v_diag]
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, hD1_sa.star_eq]
      have hcross2 : ⟪u_p, ω.gnsStarAlgHom D₁ (α • Ω)⟫_ℂ =
          starRingEnd ℂ (starRingEnd ℂ α * ⟪v_diag, u_p⟫_ℂ) := by
        rw [← hcross1, ← inner_conj_symm]
        congr 1
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, hD1_sa.star_eq]
      have hexp : ⟪u₀, ω.gnsStarAlgHom D₁ u₀⟫_ℂ =
          starRingEnd ℂ α * ⟪v_diag, u_p⟫_ℂ +
          starRingEnd ℂ (starRingEnd ℂ α * ⟪v_diag, u_p⟫_ℂ) +
          ⟪u_p, ω.gnsStarAlgHom D₁ u_p⟫_ℂ := by
        conv_lhs => rw [hu_split]
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_smul, inner_smul_left,
          inner_smul_right, hΩ_D1, mul_zero, mul_zero, zero_add, ← map_smul, hcross1, hcross2]
        ring
      have hre := congrArg Complex.re (hD1_eval.symm.trans hexp)
      rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.conj_re] at hre
      dsimp only [w₁] at hre; linarith only [hre]
    have hB_vdiag' : 320 * ‖B_op‖ ^ 2 < μ₁ * (-(⟪v_diag, B_op Ω⟫_ℂ).re) := hB_vdiag
    rw [mul_assoc] at hcross
    linarith only [hdiff_eq, hcross, (abs_le.mp hquad_err).1, hB_vdiag', sq_nonneg ‖B_op‖]
  exact hp1_gt

private theorem thetaResolvent_orth_and_nn {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) :
    (∀ v : ω.GNS, ⟪cycVec ω, v⟫_ℂ = 0 → ‖thetaResolvent hK v‖ ≤ (3 / 4 : ℝ) * ‖v‖) ∧
    (∀ v : ω.GNS, 0 ≤ (⟪v, thetaResolvent hK v⟫_ℂ).re) := by
  refine ⟨fun v hv ↦ ?_, fun v ↦ ?_⟩
  · have hPn0 : thetaPn s₁ s₂ ω 0 v = 0 := by
      change (∑ n ∈ Finset.range 1, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, thetaQ s₁ s₂ ω n k) v = 0
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, Finset.Icc_self,
        thetaQ00_eq, hv, zero_smul]
    have htail := thetaResolvent_sq_tail_bound hK 0 hPn0
    have hsq : ‖thetaResolvent hK v‖ ^ 2 ≤ ((3 / 4 : ℝ) * ‖v‖) ^ 2 := by
      have hnum : (1 + ((0 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
      calc ‖thetaResolvent hK v‖ ^ 2
          ≤ (1 + ((0 + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ‖v‖ ^ 2 := htail
        _ ≤ (3 / 4 : ℝ) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
        _ = ((3 / 4 : ℝ) * ‖v‖) ^ 2 := (mul_pow _ _ _).symm
    nlinarith only [hsq, norm_nonneg (thetaResolvent hK v), norm_nonneg v]
  · have ht : Filter.Tendsto (fun M : ℕ ↦ (⟪v, thetaPartialR s₁ s₂ ω M v⟫_ℂ).re) Filter.atTop
        (𝓝 (⟪v, thetaResolvent hK v⟫_ℂ).re) :=
      Complex.reCLM.continuous.tendsto _ |>.comp
        (((innerSL ℂ v).continuous.tendsto _).comp
          (((ContinuousLinearMap.apply ℂ ω.GNS v).continuous.tendsto _).comp
            (thetaResolvent_tendsto hK)))
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun M ↦ ?_)
    change 0 ≤ (⟪v, (∑ n ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ((thetaMu n k : ℝ) : ℂ) • thetaQ s₁ s₂ ω n k) v⟫_ℂ).re
    simp_rw [sum_apply, smul_apply, inner_sum, inner_smul_right, Complex.re_sum]
    refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    have hQ : ⟪v, thetaQ s₁ s₂ ω n k v⟫_ℂ = ⟪thetaQ s₁ s₂ ω n k v, thetaQ s₁ s₂ ω n k v⟫_ℂ := by
      have hi := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S v) (thetaQ_idem hK n k)
      calc ⟪v, thetaQ s₁ s₂ ω n k v⟫_ℂ
          = ⟪v, thetaQ s₁ s₂ ω n k (thetaQ s₁ s₂ ω n k v)⟫_ℂ :=
            congrArg (fun w ↦ ⟪v, w⟫_ℂ) hi.symm
        _ = ⟪thetaQ s₁ s₂ ω n k v, thetaQ s₁ s₂ ω n k v⟫_ℂ :=
            sa_inner_right (thetaQ_sa s₁ s₂ ω n k) v _
    rw [hQ, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_nonneg (thetaMu_pos n k).le (sq_nonneg _)

private theorem thetaFluctTrueTrace_ir_props [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    {M R_M B_op : ω.GNS →L[ℂ] ω.GNS} {μ₁ : ℝ}
    (hRM_eq : R_M = (thetaResolvent hK).comp M) (hRM_sa : IsSelfAdjoint R_M)
    (hRM_gt1 : 1 < ‖R_M‖)
    (hres_r : R_M - thetaResolvent hK = -(((thetaResolvent hK).comp B_op).comp R_M))
    (hRM_diff : ‖R_M - thetaResolvent hK‖ ≤ 1 / 16)
    (hB_norm : ‖B_op‖ ≤ 1 / 16)
    (hμ1_pos : 0 < μ₁)
    (hRD_vdiag :
      thetaResolvent hK (ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)) =
        ((μ₁ : ℝ) : ℂ) •
          ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω))
    (hv_diag_orth :
      ⟪cycVec ω, ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)⟫_ℂ = 0)
    (hvdiag_norm_le :
      ‖ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)‖ ≤ 1)
    (hB_vdiag : 320 * ‖B_op‖ ^ 2 < μ₁ * (-(⟪ω.gnsStarAlgHom
      (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω), B_op (cycVec ω)⟫_ℂ).re)) :
    ∃ T_M : ℝ, 1 ≤ T_M ∧ ∀ {t : ℝ} (ht_pos : 0 < t), T_M ≤ t →
      (thetaBasisTrace s₁ s₂ ω (thetaFluctTrueNormSq_summable hK hRM_eq hRM_sa ht_pos) 1).re <
        ‖cfc (heatFn t) R_M‖ + 1 ∧
      (ω (s₁ * star s₁)).re *
          (thetaBasisTrace s₁ s₂ ω (thetaFluctTrueNormSq_summable hK hRM_eq hRM_sa ht_pos) 1).re <
        (thetaBasisTrace s₁ s₂ ω
          (thetaFluctTrueNormSq_summable hK hRM_eq hRM_sa ht_pos) (s₁ * star s₁)).re := by
  rcases thetaResolvent_orth_and_nn hK with ⟨hRD_orth, hRD_nn⟩
  rcases thetaFluct_rank1_eigenvector hRD_orth hRD_nn hRM_sa hRM_gt1 hRM_diff with
    ⟨u₀, hu₀_norm, hRM_u₀, hShi_norm⟩
  have hP1_sa : IsSelfAdjoint (s₁ * star s₁) := by
    change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]
  have hs1_norm : ‖s₁‖ = 1 := by
    have hsq : ‖s₁‖ * ‖s₁‖ = 1 := by rw [← CStarRing.norm_star_mul_self, hK.1, norm_one]
    nlinarith only [hsq, norm_nonneg s₁]
  have hP1_norm : ‖s₁ * star s₁‖ ≤ 1 :=
    (norm_mul_le s₁ (star s₁)).trans_eq (by rw [norm_star, hs1_norm, mul_one])
  have hw1_eq : ω (s₁ * star s₁) = ((ω (s₁ * star s₁)).re : ℂ) := posMap_mul_star_self_real ω s₁
  have hw1_norm : ‖ω (s₁ * star s₁)‖ ≤ 1 := by
    rw [hw1_eq, Complex.norm_real, Real.norm_of_nonneg hK.2.2.2.2.1.le]
    linarith only [hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1]
  have hp1_gt := thetaFluct_eigenvector_p1_gt hK.2.2.2.1 hP1_sa hP1_norm hw1_eq hw1_norm
    (thetaResolvent_sa hK) (thetaResolvent_cycVec hK) (thetaResolvent_norm hK) hRD_orth hRM_gt1
    hres_r hRM_diff hB_norm hu₀_norm hRM_u₀ hμ1_pos hRD_vdiag hv_diag_orth hvdiag_norm_le hB_vdiag
  let P₁ : A := s₁ * star s₁
  let c : ℝ := max 1 ‖M‖
  let C_lo : ℝ := ∑' N : ℕ, fluctShellBd 1 c ‖R_M‖ N
  have hc1 : 1 ≤ c := le_max_left _ _
  have hClo_nn : 0 ≤ C_lo := tsum_nonneg fun N ↦ by
    cases N with
    | zero =>
      dsimp only [fluctShellBd]
      have hlam := fluctLam_pos hc1 1
      have hfn := heatFn_nonneg 1 ‖R_M‖
      positivity
    | succ N =>
      dsimp only [fluctShellBd]
      have hlam := fluctLam_pos hc1 (N + 2)
      positivity
  let γ : ℝ := (⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ).re - (ω P₁).re
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith only [hp1_gt]
  have hgap : 0 < 1 - (‖R_M‖ * ‖R_M‖)⁻¹ := by
    have hsq : 1 < ‖R_M‖ * ‖R_M‖ := by nlinarith only [hRM_gt1]
    have hinv : (‖R_M‖ * ‖R_M‖)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hsq)
    linarith only [hinv]
  let T₁ : ℝ := 1 + 8 * Real.log (C_lo + 2)
  let T₂ : ℝ := (Real.log ((ω P₁).re / γ + 1) + 1) / (1 - (‖R_M‖ * ‖R_M‖)⁻¹)
  let T_M : ℝ := max 1 (max T₁ T₂)
  refine ⟨T_M, le_max_left _ _, fun {t} ht_pos ht_ge ↦ ?_⟩
  have ht_ge1 : 1 ≤ t := le_trans (le_max_left _ _) ht_ge
  have ht_geT1 : T₁ ≤ t := le_trans ((le_max_left _ _).trans (le_max_right _ _)) ht_ge
  have ht_geT2 : T₂ ≤ t := le_trans ((le_max_right _ _).trans (le_max_right _ _)) ht_ge
  let H_M := cfc (heatFn t) R_M
  let H_hi := cfc (fun x : ℝ ↦ heatFn t x * fluctHiRamp x) R_M
  let H_lo := cfc (fun x : ℝ ↦ heatFn t x * (1 - fluctHiRamp x)) R_M
  let S_M := cfc (Real.sqrt ∘ heatFn t) R_M
  let S_hi := cfc (Real.sqrt ∘ (fun x : ℝ ↦ heatFn t x * fluctHiRamp x)) R_M
  let S_lo := cfc (Real.sqrt ∘ (fun x : ℝ ↦ heatFn t x * (1 - fluctHiRamp x))) R_M
  have hcont := heatFn_continuous ht_pos
  have hhi_cont : Continuous (fun x : ℝ ↦ heatFn t x * fluctHiRamp x) :=
    hcont.mul fluctHiRamp_continuous
  have hlo_cont : Continuous (fun x : ℝ ↦ heatFn t x * (1 - fluctHiRamp x)) :=
    hcont.mul (continuous_const.sub fluctHiRamp_continuous)
  have hH_split : H_M = H_hi + H_lo := by
    dsimp only [H_M, H_hi, H_lo]
    rw [← cfc_add (a := R_M) (fun x ↦ heatFn t x * fluctHiRamp x)
      (fun x ↦ heatFn t x * (1 - fluctHiRamp x)) hhi_cont.continuousOn hlo_cont.continuousOn]
    exact cfc_congr fun x _ ↦ by ring
  have hS_sq : S_M * S_M = H_M := by
    dsimp only [S_M, H_M]
    rw [← cfc_mul _ _ R_M (Real.continuous_sqrt.comp hcont).continuousOn
      (Real.continuous_sqrt.comp hcont).continuousOn]
    exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (heatFn_nonneg t x)
  have hShi_sq : S_hi * S_hi = H_hi := by
    dsimp only [S_hi, H_hi]
    rw [← cfc_mul _ _ R_M (Real.continuous_sqrt.comp hhi_cont).continuousOn
      (Real.continuous_sqrt.comp hhi_cont).continuousOn]
    exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (mul_nonneg (heatFn_nonneg t x)
      (fluctHiRamp_nonneg x))
  have hSlo_sq : S_lo * S_lo = H_lo := by
    dsimp only [S_lo, H_lo]
    rw [← cfc_mul _ _ R_M (Real.continuous_sqrt.comp hlo_cont).continuousOn
      (Real.continuous_sqrt.comp hlo_cont).continuousOn]
    exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (mul_nonneg (heatFn_nonneg t x)
      (sub_nonneg.mpr (fluctHiRamp_le_one x)))
  have hS_sa : IsSelfAdjoint S_M := cfc_predicate _ R_M
  have hShi_sa : IsSelfAdjoint S_hi := cfc_predicate _ R_M
  have hSlo_sa : IsSelfAdjoint S_lo := cfc_predicate _ R_M
  have hpt_split : ∀ e : ω.GNS, ‖S_M e‖ ^ 2 = ‖S_hi e‖ ^ 2 + ‖S_lo e‖ ^ 2 := fun e ↦ by
    have h1' : (⟪e, H_M e⟫_ℂ).re = ‖S_M e‖ ^ 2 := by
      rw [← hS_sq]; change (⟪e, S_M (S_M e)⟫_ℂ).re = _
      rw [sa_inner_right hS_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
    have h2' : (⟪e, H_hi e⟫_ℂ).re = ‖S_hi e‖ ^ 2 := by
      rw [← hShi_sq]; change (⟪e, S_hi (S_hi e)⟫_ℂ).re = _
      rw [sa_inner_right hShi_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
    have h3' : (⟪e, H_lo e⟫_ℂ).re = ‖S_lo e‖ ^ 2 := by
      rw [← hSlo_sq]; change (⟪e, S_lo (S_lo e)⟫_ℂ).re = _
      rw [sa_inner_right hSlo_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [← h1', ← h2', ← h3', hH_split, add_apply, inner_add_right, Complex.add_re]
  have hS_summ := thetaFluctTrueNormSq_summable hK hRM_eq hRM_sa ht_pos
  have hτ1_eq : (thetaBasisTrace s₁ s₂ ω hS_summ 1).re =
      ∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2 := by
    have hre : (thetaBasisTrace s₁ s₂ ω hS_summ 1).re =
        ∑' n : ℕ, (thetaFluctTrueTrTerm s₁ s₂ ω S_M 1 n).re :=
      Complex.reCLM.map_tsum (thetaBasisTrTerm_summable s₁ s₂ ω hS_summ 1)
    rw [hre]
    congr 1; funext n; dsimp only [thetaFluctTrueTrTerm]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]; simp [sq]
  have hhi_summ : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_hi ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) := by
    have h := (thetaParseval hK hgen u₀).summable.mul_left ‖H_M‖
    refine h.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hShi_norm t ht_pos, ← inner_conj_symm, Complex.norm_conj]
  have hhi_tsum : (∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_hi ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) = ‖H_M‖ := by
    have hpt : ∀ n : ℕ, (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖S_hi ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) =
        ‖H_M‖ * ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
            ‖⟪(thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2, u₀⟫_ℂ‖ ^ 2 := fun n ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hShi_norm t ht_pos, ← inner_conj_symm, Complex.norm_conj]
    simp_rw [hpt]
    rw [tsum_mul_left, (thetaParseval hK hgen u₀).tsum_eq, hu₀_norm, one_pow, mul_one]
  rcases thetaFluct_lo_trace_bound hK hRM_eq hRM_sa hRM_gt1 ht_ge1 with ⟨hlo_summ, hlo_le⟩
  have hlo_lt1 : (∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_lo ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) < 1 := by
    have hexp_le : Real.exp (-((t - 1) / 8)) ≤ (C_lo + 2)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_log (show 0 < C_lo + 2 by linarith only [hClo_nn])]
      exact inv_anti₀ (Real.exp_pos _)
        (Real.exp_le_exp.mpr (by dsimp only [T₁] at ht_geT1; linarith only [ht_geT1]))
    have hmul : Real.exp (-((t - 1) / 8)) * C_lo ≤ (C_lo + 2)⁻¹ * C_lo :=
      mul_le_mul_of_nonneg_right hexp_le hClo_nn
    have hlt1 : (C_lo + 2)⁻¹ * C_lo < 1 := by
      rw [inv_mul_lt_iff₀ (by linarith only [hClo_nn])]; linarith only [hClo_nn]
    exact lt_of_le_of_lt (hlo_le.trans hmul) hlt1
  have hτ1_lt : (thetaBasisTrace s₁ s₂ ω hS_summ 1).re < ‖H_M‖ + 1 := by
    rw [hτ1_eq]
    have hsplit_sum : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
          ‖S_M ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) =
        fun n : ℕ ↦ (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              ‖S_hi ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) +
          (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
              ‖S_lo ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2) := by
      funext n
      simp_rw [hpt_split, Finset.sum_add_distrib]
    rw [hsplit_sum, hhi_summ.tsum_add hlo_summ, hhi_tsum]
    linarith only [hlo_lt1]
  have hsep : (ω P₁).re * (thetaBasisTrace s₁ s₂ ω hS_summ 1).re <
      (thetaBasisTrace s₁ s₂ ω hS_summ P₁).re := by
    have hP1_star : star P₁ = P₁ := by dsimp only [P₁]; rw [star_mul, star_star]
    have hP1_idem : P₁ * P₁ = P₁ := by
      dsimp only [P₁]
      calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * ((star s₁ * s₁) * star s₁) := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [hK.1, one_mul]
    let v₁ : ω.GNS := ω.gnsStarAlgHom P₁ u₀
    have hv₁_norm_sq : ‖v₁‖ ^ 2 = (⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ).re := by
      have h1' : ⟪v₁, v₁⟫_ℂ = ⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ := by
        dsimp only [v₁]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, hP1_star]
        change ⟪u₀, (ω.gnsStarAlgHom P₁ * ω.gnsStarAlgHom P₁) u₀⟫_ℂ = _
        rw [← map_mul, hP1_idem]
      have hre := congrArg Complex.re h1'
      rw [inner_self_eq_norm_sq_to_K] at hre; simpa [sq] using hre
    have hv₁_pos : 0 < ‖v₁‖ := by
      have hsq : 0 < ‖v₁‖ ^ 2 := by rw [hv₁_norm_sq]; exact lt_trans hK.2.2.2.2.1 hp1_gt
      nlinarith only [hsq, norm_nonneg v₁]
    let w₁_vec : ω.GNS := ((‖v₁‖⁻¹ : ℝ) : ℂ) • v₁
    have hw₁_norm : ‖w₁_vec‖ = 1 := by
      dsimp only [w₁_vec]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv₁_pos.le),
        inv_mul_cancel₀ hv₁_pos.ne']
    have hw₁_fix : ω.gnsStarAlgHom P₁ w₁_vec = w₁_vec := by
      dsimp only [w₁_vec, v₁]
      rw [map_smul]
      congr 1
      change (ω.gnsStarAlgHom P₁ * ω.gnsStarAlgHom P₁) u₀ = _
      rw [← map_mul, hP1_idem]
    have hloc := (thetaBasisTrace_props hK hgen hS_sa hS_sq hS_summ
      (cfc_heatFn_props (ω := ω) hRM_sa (lt_trans zero_lt_one hRM_gt1) ht_pos).2.2.2.2).2.2.1
      P₁ w₁_vec
    rw [hP1_star, hP1_idem, hw₁_fix, inner_self_eq_norm_sq_to_K, hw₁_norm] at hloc
    simp only [one_pow, Complex.coe_algebraMap, Complex.ofReal_one, Complex.one_re, mul_one] at hloc
    have hlo_nn_w : 0 ≤ (⟪w₁_vec, H_lo w₁_vec⟫_ℂ).re :=
      clm_cfc_nonneg_inner_re hRM_sa hlo_cont
        (fun x _ ↦ mul_nonneg (heatFn_nonneg t x) (sub_nonneg.mpr (fluctHiRamp_le_one x))) w₁_vec
    have hhi_w : (⟪w₁_vec, H_hi w₁_vec⟫_ℂ).re = ‖H_M‖ * (⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ).re := by
      have h1' : (⟪w₁_vec, H_hi w₁_vec⟫_ℂ).re = ‖S_hi w₁_vec‖ ^ 2 := by
        rw [← hShi_sq]; change (⟪w₁_vec, S_hi (S_hi w₁_vec)⟫_ℂ).re = _
        rw [sa_inner_right hShi_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [h1', hShi_norm t ht_pos]
      have hu_v1 : ⟪u₀, v₁⟫_ℂ = ((‖v₁‖ ^ 2 : ℝ) : ℂ) := by
        have h : ⟪v₁, v₁⟫_ℂ = ⟪u₀, v₁⟫_ℂ := by
          dsimp only [v₁]
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star, hP1_star]
          change ⟪u₀, (ω.gnsStarAlgHom P₁ * ω.gnsStarAlgHom P₁) u₀⟫_ℂ = _
          rw [← map_mul, hP1_idem]
        rw [← h, inner_self_eq_norm_sq_to_K]; simp [sq]
      have hnorm_w : ‖⟪u₀, w₁_vec⟫_ℂ‖ ^ 2 = ‖v₁‖ ^ 2 := by
        dsimp only [w₁_vec]
        rw [inner_smul_right, hu_v1, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hv₁_pos.le) (sq_nonneg _)),
          show ‖v₁‖⁻¹ * ‖v₁‖ ^ 2 = ‖v₁‖ by field_simp [hv₁_pos.ne']]
      rw [hnorm_w, hv₁_norm_sq]
    have hHM_lb : (ω P₁).re / γ < ‖H_M‖ := by
      have hHM_eq : ‖H_M‖ = Real.exp (t * (1 - (‖R_M‖ * ‖R_M‖)⁻¹)) := by
        rw [(cfc_heatFn_props (ω := ω) hRM_sa (lt_trans zero_lt_one hRM_gt1) ht_pos).2.2.1,
          ← Real.exp_eq_exp_ℝ]
      rw [hHM_eq]
      have hpos_arg : 0 < (ω P₁).re / γ + 1 := by
        have h := div_pos hK.2.2.2.2.1 hγ_pos; linarith only [h]
      have h1' : Real.log ((ω P₁).re / γ + 1) < t * (1 - (‖R_M‖ * ‖R_M‖)⁻¹) := by
        have h := mul_le_mul_of_nonneg_right ht_geT2 hgap.le
        dsimp only [T₂] at h
        rw [div_mul_cancel₀ _ hgap.ne'] at h
        linarith only [h]
      have h2' := Real.exp_lt_exp.mpr h1'
      rw [Real.exp_log hpos_arg] at h2'
      linarith only [h2']
    have hHM_γ : (ω P₁).re < ‖H_M‖ * γ := (div_lt_iff₀ hγ_pos).mp hHM_lb
    have hτP1_ge : ‖H_M‖ * (⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ).re ≤
        (thetaBasisTrace s₁ s₂ ω hS_summ P₁).re := by
      have hsplit_w : (⟪w₁_vec, H_M w₁_vec⟫_ℂ).re =
          (⟪w₁_vec, H_hi w₁_vec⟫_ℂ).re + (⟪w₁_vec, H_lo w₁_vec⟫_ℂ).re := by
        rw [hH_split, add_apply, inner_add_right, Complex.add_re]
      linarith only [hloc, hsplit_w, hlo_nn_w, hhi_w]
    have hmul_lt : (ω P₁).re * (thetaBasisTrace s₁ s₂ ω hS_summ 1).re <
        (ω P₁).re * (‖H_M‖ + 1) := mul_lt_mul_of_pos_left hτ1_lt hK.2.2.2.2.1
    dsimp only [γ] at hHM_γ
    have hlin : (ω P₁).re * (‖H_M‖ + 1) +
        ‖H_M‖ * ((⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ).re - (ω P₁).re) =
        (ω P₁).re + ‖H_M‖ * (⟪u₀, ω.gnsStarAlgHom P₁ u₀⟫_ℂ).re := by ring
    linarith only [hmul_lt, hHM_γ, hτP1_ge, hlin]
  exact ⟨hτ1_lt, hsep⟩

private noncomputable def thetaHeatTrace_pg (τ : A →ₚ[ℂ] ℂ) (u : A) : A →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun a ↦ τ (star u * a * u)
      map_add' := fun a b ↦ by rw [mul_add, add_mul, map_add]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul] }
  monotone' := fun x y hxy ↦ by
    rw [StarOrderedRing.le_iff] at hxy
    rcases hxy with ⟨p, hp, rfl⟩
    change τ (star u * x * u) ≤ τ (star u * (x + p) * u)
    rw [mul_add, add_mul, map_add]
    refine le_add_of_nonneg_right (τ.map_nonneg ?_)
    induction hp using AddSubmonoid.closure_induction with
    | mem _ ha =>
      rcases ha with ⟨a, rfl⟩
      have heq : star u * (star a * a) * u = star (a * u) * (a * u) := by
        rw [star_mul]; simp only [mul_assoc]
      rw [heq]; exact star_mul_self_nonneg _
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_nonneg ha hb

private theorem thetaHeatTrace_pg_quad {ω : A →ₚ[ℂ] ℂ} {u : A}
    {U H Hu : ω.GNS →L[ℂ] ω.GNS} {τ : A →ₚ[ℂ] ℂ}
    (hu_star : star u = u) (hu_sq : u * u = 1) (hU2 : U.comp (star U) = 1)
    (hHu_cov : Hu = (U.comp H).comp (star U))
    (hquad : ∀ v : ω.GNS, (⟪v, H v⟫_ℂ).re ≤ (τ 1).re * (⟪v, v⟫_ℂ).re) :
    thetaHeatTrace_pg τ u 1 = τ 1 ∧
    (∀ v : ω.GNS, (⟪v, Hu v⟫_ℂ).re ≤ (thetaHeatTrace_pg τ u 1).re * (⟪v, v⟫_ℂ).re) := by
  have h1 : thetaHeatTrace_pg τ u 1 = τ 1 := by
    change τ (star u * 1 * u) = τ 1; rw [mul_one, hu_star, hu_sq]
  refine ⟨h1, fun v ↦ ?_⟩
  rw [h1, hHu_cov]
  have heq : ⟪v, ((U.comp H).comp (star U)) v⟫_ℂ = ⟪(star U) v, H ((star U) v)⟫_ℂ := by
    change ⟪v, U (H ((star U) v))⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hv_eq : ⟪(star U) v, (star U) v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint]
    change ⟪v, (U.comp (star U)) v⟫_ℂ = ⟪v, v⟫_ℂ; rw [hU2, one_apply_eq_self]
  rw [heq, ← hv_eq]; exact hquad ((star U) v)

private theorem thetaHeatTrace_pg_loc {ω : A →ₚ[ℂ] ℂ} {u : A}
    {U H Hu : ω.GNS →L[ℂ] ω.GNS} {τ : A →ₚ[ℂ] ℂ}
    (hU_eq : U = ω.gnsStarAlgHom u) (hHu_cov : Hu = (U.comp H).comp (star U))
    (hloc : ∀ (a : A) (v : ω.GNS),
      (⟪ω.gnsStarAlgHom a v, H (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
        (τ (a * star a)).re * (⟪v, v⟫_ℂ).re) :
    ∀ (a : A) (v : ω.GNS),
      (⟪ω.gnsStarAlgHom a v, Hu (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
        (thetaHeatTrace_pg τ u (a * star a)).re * (⟪v, v⟫_ℂ).re := fun a v ↦ by
  rw [hHu_cov]
  have heq : ⟪ω.gnsStarAlgHom a v, ((U.comp H).comp (star U)) (ω.gnsStarAlgHom a v)⟫_ℂ =
      ⟪ω.gnsStarAlgHom (star u * a) v, H (ω.gnsStarAlgHom (star u * a) v)⟫_ℂ := by
    change ⟪ω.gnsStarAlgHom a v, U (H ((star U) (ω.gnsStarAlgHom a v)))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hU_eq, ← map_star]
    change ⟪(ω.gnsStarAlgHom (star u) * ω.gnsStarAlgHom a) v,
      H ((ω.gnsStarAlgHom (star u) * ω.gnsStarAlgHom a) v)⟫_ℂ = _
    rw [← map_mul]
  rw [heq]
  have hmul : (star u * a) * star (star u * a) = star u * (a * star a) * u := by
    rw [star_mul, star_star]; simp only [mul_assoc]
  change _ ≤ (τ (star u * (a * star a) * u)).re * _
  rw [← hmul]
  exact hloc (star u * a) v

private theorem thetaHeatTrace_one_gt_one {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω) {t : ℝ} (ht_pos : 0 < t) :
    1 < (thetaHeatTrace hK ht_pos 1).re := by
  have hs1_re := (Complex.reCLM.hasSum (thetaTrTerm_summable hK ht_pos 1).hasSum).summable
  have htsum : (thetaHeatTrace hK ht_pos 1).re = ∑' n : ℕ, (thetaTrTerm s₁ s₂ ω t 1 n).re :=
    Complex.reCLM.map_tsum (thetaTrTerm_summable hK ht_pos 1)
  rw [htsum]
  have h01 : (thetaTrTerm s₁ s₂ ω t 1 0).re + (thetaTrTerm s₁ s₂ ω t 1 1).re ≤
      ∑' n : ℕ, (thetaTrTerm s₁ s₂ ω t 1 n).re := by
    have h := hs1_re.sum_le_tsum ({0, 1} : Finset ℕ) fun n _ ↦
      (Complex.le_def.mp (thetaTrTerm_nonneg s₁ s₂ ω t zero_le_one n)).1
    rwa [Finset.sum_pair (by decide)] at h
  have h0 : (thetaTrTerm s₁ s₂ ω t 1 0).re = 1 := by
    dsimp only [thetaTrTerm]
    have h0' : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by decide
    rw [h0', Finset.sum_singleton]
    have hh0 : thetaHeatWt t 0 0 = 1 := by simp [thetaHeatWt]
    rw [hh0, Complex.ofReal_one, one_mul]
    have hlist : thetaSliceBasis s₁ s₂ ω 0 0 = [cycVec ω] := by
      have h1' : thetaEHat s₁ s₂ ω [] [] = cycVec ω := by
        dsimp only [thetaEHat, mUnit, sWord, wordWt]
        simp only [List.foldr_nil, star_one, mul_one, Real.sqrt_one, inv_one, Complex.ofReal_one,
          one_smul, map_one, one_apply_eq_self]
      simp [thetaSliceBasis, pairList, pLen, qLen, wordsOfLen, h1']
    have hlen : (thetaSliceBasis s₁ s₂ ω 0 0).length = 1 := by rw [hlist]; rfl
    have hu : (Finset.univ : Finset (Fin (thetaSliceBasis s₁ s₂ ω 0 0).length)) =
        {⟨0, by omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
    rw [hu, Finset.sum_singleton]
    have h0'' : (thetaSliceBasis s₁ s₂ ω 0 0)[0]'(by omega) = cycVec ω := by simp [hlist]
    rw [h0'', cycVec_expect, hK.2.2.2.1, Complex.one_re]
  have h1_pos : 0 < (thetaTrTerm s₁ s₂ ω t 1 1).re := by
    dsimp only [thetaTrTerm]; rw [Nat.cast_one, Complex.re_sum]
    have hmem : (0 : ℤ) ∈ Finset.Icc (-(1 : ℤ)) 1 := by decide
    have hle := Finset.single_le_sum (s := Finset.Icc (-(1 : ℤ)) 1)
      (f := fun k ↦ (((thetaHeatWt t 1 k : ℝ) : ℂ) *
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω 1 k).length,
          ⟪(thetaSliceBasis s₁ s₂ ω 1 k)[i.1]'i.2,
            ω.gnsStarAlgHom 1 ((thetaSliceBasis s₁ s₂ ω 1 k)[i.1]'i.2)⟫_ℂ).re)
      (fun k _ ↦ by
        have hsum_i : ∑ i : Fin (thetaSliceBasis s₁ s₂ ω 1 k).length,
            ⟪(thetaSliceBasis s₁ s₂ ω 1 k)[i.1]'i.2,
              ω.gnsStarAlgHom 1 ((thetaSliceBasis s₁ s₂ ω 1 k)[i.1]'i.2)⟫_ℂ =
            ((thetaSliceBasis s₁ s₂ ω 1 k).length : ℂ) := by
          simp only [map_one, one_apply_eq_self]
          rw [Finset.sum_congr rfl fun i _ ↦ (thetaSliceBasis_onb hK 1 k).1 i]; simp
        rw [hsum_i, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) hmem
    have h0val : (((thetaHeatWt t 1 0 : ℝ) : ℂ) *
        ∑ i : Fin (thetaSliceBasis s₁ s₂ ω 1 0).length,
          ⟪(thetaSliceBasis s₁ s₂ ω 1 0)[i.1]'i.2,
            ω.gnsStarAlgHom 1 ((thetaSliceBasis s₁ s₂ ω 1 0)[i.1]'i.2)⟫_ℂ).re =
        thetaHeatWt t 1 0 * ((thetaSliceBasis s₁ s₂ ω 1 0).length : ℝ) := by
      have hsum_i : ∑ i : Fin (thetaSliceBasis s₁ s₂ ω 1 0).length,
          ⟪(thetaSliceBasis s₁ s₂ ω 1 0)[i.1]'i.2,
            ω.gnsStarAlgHom 1 ((thetaSliceBasis s₁ s₂ ω 1 0)[i.1]'i.2)⟫_ℂ =
          ((thetaSliceBasis s₁ s₂ ω 1 0).length : ℂ) := by
        simp only [map_one, one_apply_eq_self]
        rw [Finset.sum_congr rfl fun i _ ↦ (thetaSliceBasis_onb hK 1 0).1 i]; simp
      rw [hsum_i, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hlen10 : 0 < (thetaSliceBasis s₁ s₂ ω 1 0).length := by
      dsimp only [thetaSliceBasis]
      rw [ite_eq_left (by decide), thetaFlat3_len, pairList_length]; positivity
    have hpos : 0 < thetaHeatWt t 1 0 * ((thetaSliceBasis s₁ s₂ ω 1 0).length : ℝ) :=
      mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr hlen10)
    linarith only [hle, h0val, hpos]
  linarith only [h01, h0, h1_pos]

private theorem thetaHeatActionResponse_ir {s₁ : A} {ω : A →ₚ[ℂ] ℂ}
    {R_A R_tot H_A H_tot : ω.GNS →L[ℂ] ω.GNS}
    {τ_t τ_A τ_tot τ_A_true τ_tot_true : A →ₚ[ℂ] ℂ} {t δ : ℝ}
    (ht_ge1 : 1 ≤ t) (hRA_gap : 0 < 1 - (‖R_A‖ * ‖R_A‖)⁻¹)
    (hRtot_gap : 0 < 1 - (‖R_tot‖ * ‖R_tot‖)⁻¹)
    (hδ1 : δ ≤ ‖R_A (cycVec ω)‖ ^ 2 - 1) (hδ2 : δ ≤ ‖R_tot (cycVec ω)‖ ^ 2 - 1)
    (hδ3 : δ ≤ Real.exp (1 - (‖R_A‖ * ‖R_A‖)⁻¹) - 1)
    (hδ4 : δ ≤ Real.exp (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹) - 1)
    (hτ_lt : (τ_t 1).re < 1 + δ)
    (hτA1 : ‖R_A (cycVec ω)‖ ^ 2 ≤ (τ_A 1).re)
    (hτtot1 : ‖R_tot (cycVec ω)‖ ^ 2 ≤ (τ_tot 1).re)
    (hHA_norm : ‖H_A‖ = NormedSpace.exp (t * (1 - (‖R_A‖ * ‖R_A‖)⁻¹)))
    (hHtot_norm : ‖H_tot‖ = NormedSpace.exp (t * (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹)))
    (hHA_num : ∀ r : ℝ, r < ‖H_A‖ → ∃ v : ω.GNS, ‖v‖ = 1 ∧ r < (⟪v, H_A v⟫_ℂ).re)
    (hHtot_num : ∀ r : ℝ, r < ‖H_tot‖ → ∃ v : ω.GNS, ‖v‖ = 1 ∧ r < (⟪v, H_tot v⟫_ℂ).re)
    (hτA_true_lb : ‖H_A‖ ≤ (τ_A_true 1).re)
    (hτtot_true_lb : ‖H_tot‖ ≤ (τ_tot_true 1).re)
    (hτA_ub : (τ_A_true 1).re < ‖H_A‖ + 1)
    (hτtot_ub : (τ_tot_true 1).re < ‖H_tot‖ + 1)
    (hτA_sep : (ω (s₁ * star s₁)).re * (τ_A_true 1).re < (τ_A_true (s₁ * star s₁)).re)
    (hτtot_sep : (ω (s₁ * star s₁)).re * (τ_tot_true 1).re < (τ_tot_true (s₁ * star s₁)).re) :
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
    (∀ τ' : A →ₚ[ℂ] ℂ,
      (∀ v : ω.GNS, (⟪v, H_A v⟫_ℂ).re ≤ (τ' 1).re * (⟪v, v⟫_ℂ).re) →
      (τ_t 1).re < (τ' 1).re) ∧
    (∀ τ' : A →ₚ[ℂ] ℂ,
      (∀ v : ω.GNS, (⟪v, H_tot v⟫_ℂ).re ≤ (τ' 1).re * (⟪v, v⟫_ℂ).re) →
      (τ_t 1).re < (τ' 1).re) := by
  have hτ_lt_A : (τ_t 1).re < (τ_A 1).re := by linarith only [hτ_lt, hδ1, hτA1]
  have hτ_lt_tot : (τ_t 1).re < (τ_tot 1).re := by linarith only [hτ_lt, hδ2, hτtot1]
  have hτ_lt_HA : (τ_t 1).re < ‖H_A‖ := by
    have hexp_le : Real.exp (1 - (‖R_A‖ * ‖R_A‖)⁻¹) ≤ ‖H_A‖ := by
      rw [hHA_norm, ← Real.exp_eq_exp_ℝ]
      exact Real.exp_le_exp.mpr (by nlinarith only [ht_ge1, hRA_gap])
    linarith only [hτ_lt, hδ3, hexp_le]
  have hτ_lt_Htot : (τ_t 1).re < ‖H_tot‖ := by
    have hexp_le : Real.exp (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹) ≤ ‖H_tot‖ := by
      rw [hHtot_norm, ← Real.exp_eq_exp_ℝ]
      exact Real.exp_le_exp.mpr (by nlinarith only [ht_ge1, hRtot_gap])
    linarith only [hτ_lt, hδ4, hexp_le]
  have hτ_lt_anyA : ∀ τ' : A →ₚ[ℂ] ℂ,
      (∀ v : ω.GNS, (⟪v, H_A v⟫_ℂ).re ≤ (τ' 1).re * (⟪v, v⟫_ℂ).re) → (τ_t 1).re < (τ' 1).re := by
    intro τ' hbd
    rcases hHA_num (τ_t 1).re hτ_lt_HA with ⟨v, hv1, hlt⟩
    have hv := hbd v
    have hvv : (⟪v, v⟫_ℂ).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hv1]; simp
    rw [hvv, mul_one] at hv; exact lt_of_lt_of_le hlt hv
  have hτ_lt_anyTot : ∀ τ' : A →ₚ[ℂ] ℂ,
      (∀ v : ω.GNS, (⟪v, H_tot v⟫_ℂ).re ≤ (τ' 1).re * (⟪v, v⟫_ℂ).re) → (τ_t 1).re < (τ' 1).re := by
    intro τ' hbd
    rcases hHtot_num (τ_t 1).re hτ_lt_Htot with ⟨v, hv1, hlt⟩
    have hv := hbd v
    have hvv : (⟪v, v⟫_ℂ).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hv1]; simp
    rw [hvv, mul_one] at hv; exact lt_of_lt_of_le hlt hv
  exact ⟨hτ_lt_A, hτ_lt_tot, hτ_lt_HA, hτ_lt_Htot,
    lt_of_lt_of_le hτ_lt_HA hτA_true_lb, lt_of_lt_of_le hτ_lt_Htot hτtot_true_lb,
    hτA_ub, hτtot_ub, hτA_sep, hτtot_sep, hτ_lt_anyA, hτ_lt_anyTot⟩

private theorem thetaHeatActionResponse_ops {ω : A →ₚ[ℂ] ℂ}
    {R_D U R_A R_tot R_pg R_Au R_totu : ω.GNS →L[ℂ] ω.GNS} {t : ℝ}
    (ht_pos : 0 < t) (hRD_sa : IsSelfAdjoint R_D) (hRD_norm : ‖R_D‖ = 1)
    (hU1 : (star U).comp U = 1) (hU2 : U.comp (star U) = 1)
    (hRpg_eq : R_pg = (U.comp R_D).comp (star U))
    (hRA_sa : IsSelfAdjoint R_A) (hRD_lt_RA : 1 < ‖R_A‖)
    (hRtot_sa : IsSelfAdjoint R_tot) (hRD_lt_Rtot : 1 < ‖R_tot‖)
    (hRAu_eq : R_Au = (U.comp R_A).comp (star U))
    (hRtotu_eq : R_totu = (U.comp R_tot).comp (star U)) :
    let H_t := cfc (heatFn t) R_D
    let H_pg := cfc (heatFn t) R_pg
    let H_A := cfc (heatFn t) R_A
    let H_tot := cfc (heatFn t) R_tot
    let H_Au := cfc (heatFn t) R_Au
    let H_totu := cfc (heatFn t) R_totu
    IsSelfAdjoint H_t ∧ IsSelfAdjoint H_pg ∧ IsSelfAdjoint H_A ∧ IsSelfAdjoint H_tot ∧
    (∀ v : ω.GNS, 0 ≤ (⟪v, H_t v⟫_ℂ).re) ∧
    (∀ v : ω.GNS, 0 ≤ (⟪v, H_pg v⟫_ℂ).re) ∧
    (∀ v : ω.GNS, 0 ≤ (⟪v, H_A v⟫_ℂ).re) ∧
    (∀ v : ω.GNS, 0 ≤ (⟪v, H_tot v⟫_ℂ).re) ∧
    H_pg = (U.comp H_t).comp (star U) ∧
    ‖H_pg‖ = ‖H_t‖ ∧ ‖H_t‖ = 1 ∧
    ‖H_A‖ = NormedSpace.exp (t * (1 - (‖R_A‖ * ‖R_A‖)⁻¹)) ∧
    ‖H_t‖ < ‖H_A‖ ∧
    ‖H_tot‖ = NormedSpace.exp (t * (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹)) ∧
    ‖H_t‖ < ‖H_tot‖ ∧
    H_Au = (U.comp H_A).comp (star U) ∧
    H_totu = (U.comp H_tot).comp (star U) ∧
    (∀ r : ℝ, r < ‖H_A‖ → ∃ v : ω.GNS, ‖v‖ = 1 ∧ r < (⟪v, H_A v⟫_ℂ).re) ∧
    (∀ r : ℝ, r < ‖H_tot‖ → ∃ v : ω.GNS, ‖v‖ = 1 ∧ r < (⟪v, H_tot v⟫_ℂ).re) := by
  intro H_t H_pg H_A H_tot H_Au H_totu
  have hRA_gap : 0 < 1 - (‖R_A‖ * ‖R_A‖)⁻¹ := by
    have hsq : 1 < ‖R_A‖ * ‖R_A‖ := by nlinarith only [hRD_lt_RA]
    have hinv : (‖R_A‖ * ‖R_A‖)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hsq)
    linarith only [hinv]
  have hRtot_gap : 0 < 1 - (‖R_tot‖ * ‖R_tot‖)⁻¹ := by
    have hsq : 1 < ‖R_tot‖ * ‖R_tot‖ := by nlinarith only [hRD_lt_Rtot]
    have hinv : (‖R_tot‖ * ‖R_tot‖)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hsq)
    linarith only [hinv]
  rcases cfc_heatFn_props (ω := ω) hRD_sa (by rw [hRD_norm]; exact zero_lt_one) ht_pos with
    ⟨hHt_sa, hHt_nn, hHt_norm', hHt_cov, _⟩
  rcases cfc_heatFn_props (ω := ω) hRA_sa (lt_trans zero_lt_one hRD_lt_RA) ht_pos with
    ⟨hHA_sa, hHA_nn, hHA_norm, hHA_cov, hHA_num⟩
  rcases cfc_heatFn_props (ω := ω) hRtot_sa (lt_trans zero_lt_one hRD_lt_Rtot) ht_pos with
    ⟨hHtot_sa, hHtot_nn, hHtot_norm, hHtot_cov, hHtot_num⟩
  have hHt_norm : ‖H_t‖ = 1 := by
    change ‖cfc (heatFn t) R_D‖ = 1
    rw [hHt_norm', hRD_norm, mul_one, inv_one, sub_self, mul_zero, ← Real.exp_eq_exp_ℝ,
      Real.exp_zero]
  have hHpg_eq : H_pg = (U.comp H_t).comp (star U) := by
    change cfc (heatFn t) R_pg = _; rw [hRpg_eq]; exact hHt_cov U hU1 hU2
  have hHpg_sa : IsSelfAdjoint H_pg := by
    have hHt_sa' : IsSelfAdjoint H_t := hHt_sa
    rw [hHpg_eq]
    change star (U * H_t * star U) = U * H_t * star U
    rw [star_mul, star_mul, star_star, hHt_sa'.star_eq]; simp only [mul_assoc]
  have hHpg_nn : ∀ v : ω.GNS, 0 ≤ (⟪v, H_pg v⟫_ℂ).re := fun v ↦ by
    rw [hHpg_eq]
    have heq : ⟪v, ((U.comp H_t).comp (star U)) v⟫_ℂ = ⟪(star U) v, H_t ((star U) v)⟫_ℂ := by
      change ⟪v, U (H_t ((star U) v))⟫_ℂ = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [heq]; exact hHt_nn _
  have hHpg_norm : ‖H_pg‖ = ‖H_t‖ := by
    rw [hHpg_eq]; exact clm_unitary_conj_norm hU1 hU2 H_t
  have hHt_lt_HA : ‖H_t‖ < ‖H_A‖ := by
    rw [hHt_norm, show ‖H_A‖ = NormedSpace.exp (t * (1 - (‖R_A‖ * ‖R_A‖)⁻¹)) from hHA_norm,
      ← Real.exp_eq_exp_ℝ]
    exact Real.one_lt_exp_iff.mpr (mul_pos ht_pos hRA_gap)
  have hHt_lt_Htot : ‖H_t‖ < ‖H_tot‖ := by
    rw [hHt_norm,
      show ‖H_tot‖ = NormedSpace.exp (t * (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹)) from hHtot_norm,
      ← Real.exp_eq_exp_ℝ]
    exact Real.one_lt_exp_iff.mpr (mul_pos ht_pos hRtot_gap)
  have hHAu_cov : H_Au = (U.comp H_A).comp (star U) := by
    change cfc (heatFn t) R_Au = _; rw [hRAu_eq]; exact hHA_cov U hU1 hU2
  have hHtotu_cov : H_totu = (U.comp H_tot).comp (star U) := by
    change cfc (heatFn t) R_totu = _; rw [hRtotu_eq]; exact hHtot_cov U hU1 hU2
  exact ⟨hHt_sa, hHpg_sa, hHA_sa, hHtot_sa, hHt_nn, hHpg_nn, hHA_nn, hHtot_nn,
    hHpg_eq, hHpg_norm, hHt_norm, hHA_norm, hHt_lt_HA, hHtot_norm, hHt_lt_Htot,
    hHAu_cov, hHtotu_cov, hHA_num, hHtot_num⟩

private theorem thetaHeatActionResponse_traces [Nontrivial A] {s₁ s₂ u : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    {U M R_A M_tot R_tot H_t H_pg H_A H_tot H_Au H_totu S_A S_tot : ω.GNS →L[ℂ] ω.GNS}
    {t δ : ℝ} {P_ir : Prop}
    (ht_pos : 0 < t)
    (hu_star : star u = u) (hu_sq : u * u = 1) (hU_eq : U = ω.gnsStarAlgHom u)
    (hU2 : U.comp (star U) = 1)
    (hRA_comp : R_A = (thetaResolvent hK).comp M) (hRA_sa : IsSelfAdjoint R_A)
    (hRAΩ_gt1 : 1 < ‖R_A (cycVec ω)‖)
    (hRtot_comp : R_tot = (thetaResolvent hK).comp M_tot) (hRtot_sa : IsSelfAdjoint R_tot)
    (hRtotΩ_gt1 : 1 < ‖R_tot (cycVec ω)‖)
    (hRA_gap : 0 < 1 - (‖R_A‖ * ‖R_A‖)⁻¹) (hRtot_gap : 0 < 1 - (‖R_tot‖ * ‖R_tot‖)⁻¹)
    (hδ1 : δ ≤ ‖R_A (cycVec ω)‖ ^ 2 - 1) (hδ2 : δ ≤ ‖R_tot (cycVec ω)‖ ^ 2 - 1)
    (hδ3 : δ ≤ Real.exp (1 - (‖R_A‖ * ‖R_A‖)⁻¹) - 1)
    (hδ4 : δ ≤ Real.exp (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹) - 1)
    (hHt_tsum : H_t = ∑' n : ℕ, thetaHeatTerm s₁ s₂ ω t n)
    (hHt_norm : ‖H_t‖ = 1)
    (hHpg_eq : H_pg = (U.comp H_t).comp (star U))
    (hHA_norm : ‖H_A‖ = NormedSpace.exp (t * (1 - (‖R_A‖ * ‖R_A‖)⁻¹)))
    (hHt_lt_HA : ‖H_t‖ < ‖H_A‖)
    (hHtot_norm : ‖H_tot‖ = NormedSpace.exp (t * (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹)))
    (hHt_lt_Htot : ‖H_t‖ < ‖H_tot‖)
    (hHAu_cov : H_Au = (U.comp H_A).comp (star U))
    (hHtotu_cov : H_totu = (U.comp H_tot).comp (star U))
    (hSA_sa : IsSelfAdjoint S_A) (hSA_sq : S_A * S_A = H_A)
    (hSA_summ : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_A ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2))
    (hHA_num : ∀ r : ℝ, r < ‖H_A‖ → ∃ v : ω.GNS, ‖v‖ = 1 ∧ r < (⟪v, H_A v⟫_ℂ).re)
    (hStot_sa : IsSelfAdjoint S_tot) (hStot_sq : S_tot * S_tot = H_tot)
    (hStot_summ : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ i : Fin (thetaSliceBasis s₁ s₂ ω n k).length,
        ‖S_tot ((thetaSliceBasis s₁ s₂ ω n k)[i.1]'i.2)‖ ^ 2))
    (hHtot_num : ∀ r : ℝ, r < ‖H_tot‖ → ∃ v : ω.GNS, ‖v‖ = 1 ∧ r < (⟪v, H_tot v⟫_ℂ).re)
    (hIR : P_ir →
      1 ≤ t ∧
      (thetaHeatTrace hK ht_pos 1).re < 1 + δ ∧
      (thetaBasisTrace s₁ s₂ ω hSA_summ 1).re < ‖H_A‖ + 1 ∧
      (thetaBasisTrace s₁ s₂ ω hStot_summ 1).re < ‖H_tot‖ + 1 ∧
      (ω (s₁ * star s₁)).re * (thetaBasisTrace s₁ s₂ ω hSA_summ 1).re <
        (thetaBasisTrace s₁ s₂ ω hSA_summ (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re * (thetaBasisTrace s₁ s₂ ω hStot_summ 1).re <
        (thetaBasisTrace s₁ s₂ ω hStot_summ (s₁ * star s₁)).re) :
    ∃ τ_t τ_pg τ_A τ_tot τ_A_true τ_Au_true τ_tot_true τ_totu_true : A →ₚ[ℂ] ℂ,
      (∀ a : A, τ_pg a = τ_t (star u * a * u)) ∧
      τ_pg 1 = τ_t 1 ∧
      1 < (τ_t 1).re ∧
      (∀ a : A, 0 ≤ a → (ω a).re ≤ (τ_t a).re) ∧
      (∀ v : ω.GNS, (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re * (⟪v, v⟫_ℂ).re) ∧
      (∀ v : ω.GNS, (⟪v, H_pg v⟫_ℂ).re ≤ (τ_pg 1).re * (⟪v, v⟫_ℂ).re) ∧
      1 < (τ_A 1).re ∧ 1 < (τ_tot 1).re ∧
      (∀ a : A, 0 ≤ a → ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom a (R_A (cycVec ω))⟫_ℂ).re ≤ (τ_A a).re) ∧
      (∀ a : A, 0 ≤ a → ((⟪R_tot (cycVec ω), R_tot (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_tot (cycVec ω), ω.gnsStarAlgHom a (R_tot (cycVec ω))⟫_ℂ).re ≤ (τ_tot a).re) ∧
      (∀ v : ω.GNS, 0 ≤ (⟪v, ((star M).comp (H_t.comp M)) v⟫_ℂ).re ∧
        (⟪v, ((star M).comp (H_t.comp M)) v⟫_ℂ).re ≤ (τ_A 1).re * (⟪v, v⟫_ℂ).re) ∧
      (∀ v : ω.GNS, 0 ≤ (⟪v, ((star M_tot).comp (H_t.comp M_tot)) v⟫_ℂ).re ∧
        (⟪v, ((star M_tot).comp (H_t.comp M_tot)) v⟫_ℂ).re ≤ (τ_tot 1).re * (⟪v, v⟫_ℂ).re) ∧
      (1 < (τ_A_true 1).re ∧ 1 < (τ_tot_true 1).re ∧
        ‖H_A‖ ≤ (τ_A_true 1).re ∧ ‖H_tot‖ ≤ (τ_tot_true 1).re ∧
        (∀ a : A, τ_Au_true a = τ_A_true (star u * a * u)) ∧
        τ_Au_true 1 = τ_A_true 1 ∧
        (∀ a : A, τ_totu_true a = τ_tot_true (star u * a * u)) ∧
        τ_totu_true 1 = τ_tot_true 1 ∧
        (∀ v : ω.GNS, (⟪v, H_A v⟫_ℂ).re ≤ (τ_A_true 1).re * (⟪v, v⟫_ℂ).re) ∧
        (∀ v : ω.GNS, (⟪v, H_Au v⟫_ℂ).re ≤ (τ_Au_true 1).re * (⟪v, v⟫_ℂ).re) ∧
        (∀ v : ω.GNS, (⟪v, H_tot v⟫_ℂ).re ≤ (τ_tot_true 1).re * (⟪v, v⟫_ℂ).re) ∧
        (∀ v : ω.GNS, (⟪v, H_totu v⟫_ℂ).re ≤ (τ_totu_true 1).re * (⟪v, v⟫_ℂ).re) ∧
        (∀ (a : A) (v : ω.GNS),
          (⟪ω.gnsStarAlgHom a v, H_A (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
            (τ_A_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
        (∀ (a : A) (v : ω.GNS),
          (⟪ω.gnsStarAlgHom a v, H_Au (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
            (τ_Au_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
        (∀ (a : A) (v : ω.GNS),
          (⟪ω.gnsStarAlgHom a v, H_tot (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
            (τ_tot_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
        (∀ (a : A) (v : ω.GNS),
          (⟪ω.gnsStarAlgHom a v, H_totu (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
            (τ_totu_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
        (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
          (⟪ω.gnsStarAlgHom a (cycVec ω), H_A (ω.gnsStarAlgHom a (cycVec ω))⟫_ℂ +
            ⟪ω.gnsStarAlgHom b (cycVec ω), H_A (ω.gnsStarAlgHom b (cycVec ω))⟫_ℂ).re ≤
            (τ_A_true 1).re) ∧
        (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
          (⟪ω.gnsStarAlgHom a (cycVec ω), H_tot (ω.gnsStarAlgHom a (cycVec ω))⟫_ℂ +
            ⟪ω.gnsStarAlgHom b (cycVec ω), H_tot (ω.gnsStarAlgHom b (cycVec ω))⟫_ℂ).re ≤
            (τ_tot_true 1).re)) ∧
      (P_ir →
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
        (∀ τ' : A →ₚ[ℂ] ℂ,
          (∀ v : ω.GNS, (⟪v, H_A v⟫_ℂ).re ≤ (τ' 1).re * (⟪v, v⟫_ℂ).re) →
          (τ_t 1).re < (τ' 1).re) ∧
        (∀ τ' : A →ₚ[ℂ] ℂ,
          (∀ v : ω.GNS, (⟪v, H_tot v⟫_ℂ).re ≤ (τ' 1).re * (⟪v, v⟫_ℂ).re) →
          (τ_t 1).re < (τ' 1).re)) := by
  let τ_t := thetaHeatTrace hK ht_pos
  let τ_pg := thetaHeatTrace_pg τ_t u
  let τ_A := thetaDressedTrace hK M ht_pos
  let τ_tot := thetaDressedTrace hK M_tot ht_pos
  let τ_A_true := thetaBasisTrace s₁ s₂ ω hSA_summ
  let τ_Au_true := thetaHeatTrace_pg τ_A_true u
  let τ_tot_true := thetaBasisTrace s₁ s₂ ω hStot_summ
  let τ_totu_true := thetaHeatTrace_pg τ_tot_true u
  have hRD_sa := thetaResolvent_sa hK
  have hτ1_eq : thetaDressedTrace hK (1 : ω.GNS →L[ℂ] ω.GNS) ht_pos = τ_t := by
    ext a
    change ∑' n : ℕ, thetaDressedTrTerm s₁ s₂ ω 1 t a n = ∑' n : ℕ, thetaTrTerm s₁ s₂ ω t a n
    congr 1; funext n; simp [thetaDressedTrTerm, thetaTrTerm]
  have hτ_base := thetaDressedTrace_props hK ht_pos (M := 1) (R_M := thetaResolvent hK)
    (by ext ξ; simp) hRD_sa (by rw [thetaResolvent_cycVec hK, cycVec_norm_one ω hK.2.2.2.1])
  rw [hτ1_eq, ← hHt_tsum] at hτ_base
  have hτ_dom_ω : ∀ a : A, 0 ≤ a → (ω a).re ≤ (τ_t a).re := fun a ha ↦ by
    have h := hτ_base.2.1 a ha
    rwa [thetaResolvent_cycVec hK, cycVec_inner_self ω hK.2.2.2.1, inv_one, one_mul,
      cycVec_expect] at h
  have hHt_quad : ∀ v : ω.GNS, (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re * (⟪v, v⟫_ℂ).re := fun v ↦ by
    have h := (hτ_base.2.2 v).2
    simpa only [star_one, ContinuousLinearMap.comp_apply, one_apply_eq_self] using h
  have hτ1_gt1 : 1 < (τ_t 1).re := thetaHeatTrace_one_gt_one hK ht_pos
  rcases thetaHeatTrace_pg_quad hu_star hu_sq hU2 hHpg_eq hHt_quad with ⟨hτpg_1, hHpg_quad⟩
  have hτA := thetaDressedTrace_props hK ht_pos hRA_comp hRA_sa hRAΩ_gt1.le
  rw [← hHt_tsum] at hτA
  have hτtot := thetaDressedTrace_props hK ht_pos hRtot_comp hRtot_sa hRtotΩ_gt1.le
  rw [← hHt_tsum] at hτtot
  have hτA_gt1 : 1 < (τ_A 1).re := lt_of_lt_of_le (by nlinarith only [hRAΩ_gt1]) hτA.1
  have hτtot_gt1 : 1 < (τ_tot 1).re := lt_of_lt_of_le (by nlinarith only [hRtotΩ_gt1]) hτtot.1
  have hτA_true := thetaBasisTrace_props hK hgen hSA_sa hSA_sq hSA_summ hHA_num
  have hτtot_true := thetaBasisTrace_props hK hgen hStot_sa hStot_sq hStot_summ hHtot_num
  have hτA_true_gt1 : 1 < (τ_A_true 1).re :=
    lt_of_lt_of_le (by rwa [← hHt_norm]) hτA_true.1
  have hτtot_true_gt1 : 1 < (τ_tot_true 1).re :=
    lt_of_lt_of_le (by rwa [← hHt_norm]) hτtot_true.1
  rcases thetaHeatTrace_pg_quad hu_star hu_sq hU2 hHAu_cov hτA_true.2.1 with
    ⟨hτAu_true_1, hHAu_quad⟩
  rcases thetaHeatTrace_pg_quad hu_star hu_sq hU2 hHtotu_cov hτtot_true.2.1 with
    ⟨hτtotu_true_1, hHtotu_quad⟩
  have hHAu_loc := thetaHeatTrace_pg_loc hU_eq hHAu_cov hτA_true.2.2.1
  have hHtotu_loc := thetaHeatTrace_pg_loc hU_eq hHtotu_cov hτtot_true.2.2.1
  refine ⟨τ_t, τ_pg, τ_A, τ_tot, τ_A_true, τ_Au_true, τ_tot_true, τ_totu_true,
    fun _ ↦ rfl, hτpg_1, hτ1_gt1, hτ_dom_ω, hHt_quad, hHpg_quad,
    hτA_gt1, hτtot_gt1, hτA.2.1, hτtot.2.1, hτA.2.2, hτtot.2.2,
    ⟨hτA_true_gt1, hτtot_true_gt1, hτA_true.1, hτtot_true.1,
      fun _ ↦ rfl, hτAu_true_1, fun _ ↦ rfl, hτtotu_true_1,
      hτA_true.2.1, hHAu_quad, hτtot_true.2.1, hHtotu_quad,
      hτA_true.2.2.1, hHAu_loc, hτtot_true.2.2.1, hHtotu_loc,
      hτA_true.2.2.2, hτtot_true.2.2.2⟩, fun hir ↦ ?_⟩
  rcases hIR hir with ⟨ht_ge1, hτ_lt, hτA_ub, hτtot_ub, hτA_sep, hτtot_sep⟩
  exact thetaHeatActionResponse_ir ht_ge1 hRA_gap hRtot_gap hδ1 hδ2 hδ3 hδ4
    hτ_lt hτA.1 hτtot.1 hHA_norm hHtot_norm hHA_num hHtot_num
    hτA_true.1 hτtot_true.1 hτA_ub hτtot_ub hτA_sep hτtot_sep

private theorem cfc_sqrt_heatFn_sq {ω : A →ₚ[ℂ] ℂ} {R_M : ω.GNS →L[ℂ] ω.GNS} {t : ℝ}
    (ht_pos : 0 < t) :
    cfc (Real.sqrt ∘ heatFn t) R_M * cfc (Real.sqrt ∘ heatFn t) R_M = cfc (heatFn t) R_M := by
  have hcont := heatFn_continuous ht_pos
  rw [← cfc_mul (Real.sqrt ∘ heatFn t) (Real.sqrt ∘ heatFn t) R_M
    (Real.continuous_sqrt.comp hcont).continuousOn
    (Real.continuous_sqrt.comp hcont).continuousOn]
  exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (heatFn_nonneg t x)

private theorem thetaHeatActionResponse_at [Nontrivial A] {s₁ s₂ u : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    {R_D U M R_A M_tot R_tot R_pg R_Au R_totu A' B_tot : ω.GNS →L[ℂ] ω.GNS} {μ₁ : ℝ}
    (hRD_eq : R_D = thetaResolvent hK)
    (hu_star : star u = u) (hu_sq : u * u = 1) (hU_eq : U = ω.gnsStarAlgHom u)
    (hU1 : (star U).comp U = 1) (hU2 : U.comp (star U) = 1)
    (hRpg_eq : R_pg = (U.comp R_D).comp (star U))
    (hRA_comp : R_A = R_D.comp M) (hRA_sa : IsSelfAdjoint R_A)
    (hRAΩ_gt1 : 1 < ‖R_A (cycVec ω)‖) (hRD_lt_RA : 1 < ‖R_A‖)
    (hresA_r : R_A - R_D = -((R_D.comp A').comp R_A))
    (hRA_diff : ‖R_A - R_D‖ ≤ 1 / 16) (hA'_norm : ‖A'‖ ≤ 1 / 16)
    (hRtot_comp : R_tot = R_D.comp M_tot) (hRtot_sa : IsSelfAdjoint R_tot)
    (hRtotΩ_gt1 : 1 < ‖R_tot (cycVec ω)‖) (hRD_lt_Rtot : 1 < ‖R_tot‖)
    (hresTot_r : R_tot - R_D = -((R_D.comp B_tot).comp R_tot))
    (hRtot_diff : ‖R_tot - R_D‖ ≤ 1 / 16) (hBtot_norm : ‖B_tot‖ ≤ 1 / 16)
    (hμ1_pos : 0 < μ₁)
    (hRD_vdiag :
      R_D (ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)) =
        ((μ₁ : ℝ) : ℂ) •
          ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω))
    (hv_diag_orth :
      ⟪cycVec ω, ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)⟫_ℂ = 0)
    (hvdiag_norm_le :
      ‖ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)‖ ≤ 1)
    (hA'_vdiag : 320 * ‖A'‖ ^ 2 < μ₁ * (-(⟪ω.gnsStarAlgHom
      (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω), A' (cycVec ω)⟫_ℂ).re))
    (hBtot_vdiag : 320 * ‖B_tot‖ ^ 2 < μ₁ * (-(⟪ω.gnsStarAlgHom
      (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω), B_tot (cycVec ω)⟫_ℂ).re))
    (hRAu_eq : R_Au = (U.comp R_A).comp (star U))
    (hRtotu_eq : R_totu = (U.comp R_tot).comp (star U)) :
    ∃ s₀ : A, s₀ ≠ 0 ∧
      ∀ s : A, s ≠ 0 →
        let H_t := cfc (heatFn ‖s‖) R_D
        let H_pg := cfc (heatFn ‖s‖) R_pg
        let H_A := cfc (heatFn ‖s‖) R_A
        let H_tot := cfc (heatFn ‖s‖) R_tot
        let H_Au := cfc (heatFn ‖s‖) R_Au
        let H_totu := cfc (heatFn ‖s‖) R_totu
        ∃ τ_t τ_pg τ_A τ_tot τ_A_true τ_Au_true τ_tot_true τ_totu_true : A →ₚ[ℂ] ℂ,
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
          (∀ a : A, τ_pg a = τ_t (star u * a * u)) ∧
          τ_pg 1 = τ_t 1 ∧
          1 < (τ_t 1).re ∧
          (∀ a : A, 0 ≤ a → (ω a).re ≤ (τ_t a).re) ∧
          (∀ v : ω.GNS, (⟪v, H_t v⟫_ℂ).re ≤ (τ_t 1).re * (⟪v, v⟫_ℂ).re) ∧
          (∀ v : ω.GNS, (⟪v, H_pg v⟫_ℂ).re ≤ (τ_pg 1).re * (⟪v, v⟫_ℂ).re) ∧
          1 < (τ_A 1).re ∧ 1 < (τ_tot 1).re ∧
          (∀ a : A, 0 ≤ a → ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
            ⟪R_A (cycVec ω), ω.gnsStarAlgHom a (R_A (cycVec ω))⟫_ℂ).re ≤ (τ_A a).re) ∧
          (∀ a : A, 0 ≤ a → ((⟪R_tot (cycVec ω), R_tot (cycVec ω)⟫_ℂ)⁻¹ *
            ⟪R_tot (cycVec ω), ω.gnsStarAlgHom a (R_tot (cycVec ω))⟫_ℂ).re ≤ (τ_tot a).re) ∧
          (∀ v : ω.GNS, 0 ≤ (⟪v, ((star M).comp (H_t.comp M)) v⟫_ℂ).re ∧
            (⟪v, ((star M).comp (H_t.comp M)) v⟫_ℂ).re ≤ (τ_A 1).re * (⟪v, v⟫_ℂ).re) ∧
          (∀ v : ω.GNS, 0 ≤ (⟪v, ((star M_tot).comp (H_t.comp M_tot)) v⟫_ℂ).re ∧
            (⟪v, ((star M_tot).comp (H_t.comp M_tot)) v⟫_ℂ).re ≤ (τ_tot 1).re * (⟪v, v⟫_ℂ).re) ∧
          (1 < (τ_A_true 1).re ∧ 1 < (τ_tot_true 1).re ∧
            ‖H_A‖ ≤ (τ_A_true 1).re ∧ ‖H_tot‖ ≤ (τ_tot_true 1).re ∧
            (∀ a : A, τ_Au_true a = τ_A_true (star u * a * u)) ∧
            τ_Au_true 1 = τ_A_true 1 ∧
            (∀ a : A, τ_totu_true a = τ_tot_true (star u * a * u)) ∧
            τ_totu_true 1 = τ_tot_true 1 ∧
            (∀ v : ω.GNS, (⟪v, H_A v⟫_ℂ).re ≤ (τ_A_true 1).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, (⟪v, H_Au v⟫_ℂ).re ≤ (τ_Au_true 1).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, (⟪v, H_tot v⟫_ℂ).re ≤ (τ_tot_true 1).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ v : ω.GNS, (⟪v, H_totu v⟫_ℂ).re ≤ (τ_totu_true 1).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ (a : A) (v : ω.GNS),
              (⟪ω.gnsStarAlgHom a v, H_A (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
                (τ_A_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ (a : A) (v : ω.GNS),
              (⟪ω.gnsStarAlgHom a v, H_Au (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
                (τ_Au_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ (a : A) (v : ω.GNS),
              (⟪ω.gnsStarAlgHom a v, H_tot (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
                (τ_tot_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ (a : A) (v : ω.GNS),
              (⟪ω.gnsStarAlgHom a v, H_totu (ω.gnsStarAlgHom a v)⟫_ℂ).re ≤
                (τ_totu_true (a * star a)).re * (⟪v, v⟫_ℂ).re) ∧
            (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
              (⟪ω.gnsStarAlgHom a (cycVec ω), H_A (ω.gnsStarAlgHom a (cycVec ω))⟫_ℂ +
                ⟪ω.gnsStarAlgHom b (cycVec ω), H_A (ω.gnsStarAlgHom b (cycVec ω))⟫_ℂ).re ≤
                (τ_A_true 1).re) ∧
            (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
              (⟪ω.gnsStarAlgHom a (cycVec ω), H_tot (ω.gnsStarAlgHom a (cycVec ω))⟫_ℂ +
                ⟪ω.gnsStarAlgHom b (cycVec ω), H_tot (ω.gnsStarAlgHom b (cycVec ω))⟫_ℂ).re ≤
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
            (∀ τ' : A →ₚ[ℂ] ℂ,
              (∀ v : ω.GNS, (⟪v, H_A v⟫_ℂ).re ≤ (τ' 1).re * (⟪v, v⟫_ℂ).re) →
              (τ_t 1).re < (τ' 1).re) ∧
            (∀ τ' : A →ₚ[ℂ] ℂ,
              (∀ v : ω.GNS, (⟪v, H_tot v⟫_ℂ).re ≤ (τ' 1).re * (⟪v, v⟫_ℂ).re) →
              (τ_t 1).re < (τ' 1).re)) := by
  subst hRD_eq
  have hRD_sa := thetaResolvent_sa hK
  have hRD_norm := thetaResolvent_norm hK
  have hRA_gap : 0 < 1 - (‖R_A‖ * ‖R_A‖)⁻¹ := by
    have hsq : 1 < ‖R_A‖ * ‖R_A‖ := by nlinarith only [hRD_lt_RA]
    have hinv : (‖R_A‖ * ‖R_A‖)⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hsq))
    linarith only [hinv]
  have hRtot_gap : 0 < 1 - (‖R_tot‖ * ‖R_tot‖)⁻¹ := by
    have hsq : 1 < ‖R_tot‖ * ‖R_tot‖ := by nlinarith only [hRD_lt_Rtot]
    have hinv : (‖R_tot‖ * ‖R_tot‖)⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hsq))
    linarith only [hinv]
  let δ : ℝ := min (min (‖R_A (cycVec ω)‖ ^ 2 - 1) (‖R_tot (cycVec ω)‖ ^ 2 - 1))
    (min (Real.exp (1 - (‖R_A‖ * ‖R_A‖)⁻¹) - 1) (Real.exp (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹) - 1))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    refine lt_min (lt_min (by nlinarith only [hRAΩ_gt1]) (by nlinarith only [hRtotΩ_gt1]))
      (lt_min (by linarith only [Real.one_lt_exp_iff.mpr hRA_gap])
        (by linarith only [Real.one_lt_exp_iff.mpr hRtot_gap]))
  refine (thetaHeatTrace_ir_bound hK hδ_pos).elim fun T₁ hT₁_pair ↦
    (thetaFluctTrueTrace_ir_props hK hgen hRA_comp hRA_sa hRD_lt_RA hresA_r hRA_diff hA'_norm
      hμ1_pos hRD_vdiag hv_diag_orth hvdiag_norm_le hA'_vdiag).elim fun T_A hT_A_pair ↦
    (thetaFluctTrueTrace_ir_props hK hgen hRtot_comp hRtot_sa hRD_lt_Rtot hresTot_r hRtot_diff
      hBtot_norm hμ1_pos hRD_vdiag hv_diag_orth hvdiag_norm_le hBtot_vdiag).elim
      fun T_tot hT_tot_pair ↦ ?_
  let T₀ : ℝ := max (max 1 T₁) (max T_A T_tot)
  have hT₀_ge1 : 1 ≤ T₀ := (le_max_left 1 T₁).trans (le_max_left _ _)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one hT₀_ge1
  let s₀ : A := ((T₀ : ℝ) : ℂ) • (1 : A)
  have hs₀_norm : ‖s₀‖ = T₀ := by
    dsimp only [s₀]
    rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hT₀_pos.le]
  have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ hT₀_pos.ne' (by rw [← hs₀_norm, h0, norm_zero])
  refine ⟨s₀, hs₀_ne, fun s hs ↦ ?_⟩
  dsimp only
  have ht_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hops := thetaHeatActionResponse_ops ht_pos hRD_sa hRD_norm hU1 hU2 hRpg_eq hRA_sa hRD_lt_RA
    hRtot_sa hRD_lt_Rtot hRAu_eq hRtotu_eq
  have hSA_summ := thetaFluctTrueNormSq_summable hK hRA_comp hRA_sa ht_pos
  have hStot_summ := thetaFluctTrueNormSq_summable hK hRtot_comp hRtot_sa ht_pos
  have hIR : ‖s₀‖ ≤ ‖s‖ →
      1 ≤ ‖s‖ ∧
      (thetaHeatTrace hK ht_pos 1).re < 1 + δ ∧
      (thetaBasisTrace s₁ s₂ ω hSA_summ 1).re < ‖cfc (heatFn ‖s‖) R_A‖ + 1 ∧
      (thetaBasisTrace s₁ s₂ ω hStot_summ 1).re < ‖cfc (heatFn ‖s‖) R_tot‖ + 1 ∧
      (ω (s₁ * star s₁)).re * (thetaBasisTrace s₁ s₂ ω hSA_summ 1).re <
        (thetaBasisTrace s₁ s₂ ω hSA_summ (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re * (thetaBasisTrace s₁ s₂ ω hStot_summ 1).re <
        (thetaBasisTrace s₁ s₂ ω hStot_summ (s₁ * star s₁)).re := fun hge ↦ by
    rw [hs₀_norm] at hge
    have ht_ge1 : 1 ≤ ‖s‖ := le_trans ((le_max_left 1 T₁).trans (le_max_left _ _)) hge
    have ht_geT1 : T₁ ≤ ‖s‖ := le_trans ((le_max_right 1 T₁).trans (le_max_left _ _)) hge
    have ht_geTA : T_A ≤ ‖s‖ := le_trans ((le_max_left T_A T_tot).trans (le_max_right _ _)) hge
    have ht_geTtot : T_tot ≤ ‖s‖ :=
      le_trans ((le_max_right T_A T_tot).trans (le_max_right _ _)) hge
    have hA := hT_A_pair.2 ht_pos ht_geTA
    have hTot := hT_tot_pair.2 ht_pos ht_geTtot
    exact ⟨ht_ge1, hT₁_pair.2 ‖s‖ ht_pos ht_geT1, hA.1, hTot.1, hA.2, hTot.2⟩
  have htr_ex := thetaHeatActionResponse_traces hK hgen (P_ir := ‖s₀‖ ≤ ‖s‖) ht_pos hu_star hu_sq
    hU_eq hU2 hRA_comp hRA_sa hRAΩ_gt1 hRtot_comp hRtot_sa hRtotΩ_gt1 hRA_gap hRtot_gap
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    (cfc_heatFn_thetaResolvent hK hgen ht_pos)
    hops.2.2.2.2.2.2.2.2.2.2.1 hops.2.2.2.2.2.2.2.2.1 hops.2.2.2.2.2.2.2.2.2.2.2.1
    hops.2.2.2.2.2.2.2.2.2.2.2.2.1 hops.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (cfc_predicate (Real.sqrt ∘ heatFn ‖s‖) R_A) (cfc_sqrt_heatFn_sq ht_pos) hSA_summ
    hops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (cfc_predicate (Real.sqrt ∘ heatFn ‖s‖) R_tot) (cfc_sqrt_heatFn_sq ht_pos) hStot_summ
    hops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hIR
  exact htr_ex.elim fun τ_t h ↦ h.elim fun τ_pg h ↦ h.elim fun τ_A h ↦ h.elim fun τ_tot h ↦
    h.elim fun τ_A_true h ↦ h.elim fun τ_Au_true h ↦ h.elim fun τ_tot_true h ↦
    h.elim fun τ_totu_true htr ↦
    ⟨τ_t, τ_pg, τ_A, τ_tot, τ_A_true, τ_Au_true, τ_tot_true, τ_totu_true,
      hops.1, hops.2.1, hops.2.2.1, hops.2.2.2.1,
      hops.2.2.2.2.1, hops.2.2.2.2.2.1, hops.2.2.2.2.2.2.1, hops.2.2.2.2.2.2.2.1,
      hops.2.2.2.2.2.2.2.2.1, hops.2.2.2.2.2.2.2.2.2.1, hops.2.2.2.2.2.2.2.2.2.2.1,
      hops.2.2.2.2.2.2.2.2.2.2.2.1, hops.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hops.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htr⟩

private theorem thetaGrading_even_depth2 {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {R_D C_Y Γ : ω.GNS →L[ℂ] ω.GNS}
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hΓ_RD : Γ.comp R_D = R_D.comp Γ)
    (hΓ_sgen : ∀ b : Bool, Γ.comp (ω.gnsStarAlgHom (sgen s₁ s₂ b)) =
      -((ω.gnsStarAlgHom (sgen s₁ s₂ b)).comp Γ))
    (hΓ_star_sgen : ∀ b : Bool, Γ.comp (ω.gnsStarAlgHom (star (sgen s₁ s₂ b))) =
      -((ω.gnsStarAlgHom (star (sgen s₁ s₂ b))).comp Γ))
    (hC_Y : (R_D.comp C_Y).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (Complex.I • (s₁ * s₁ * star s₂ * star s₁ -
          s₁ * s₂ * star s₁ * star s₁))) -
        (ω.gnsStarAlgHom (Complex.I • (s₁ * s₁ * star s₂ * star s₁ -
          s₁ * s₂ * star s₁ * star s₁))).comp R_D)) :
    let X : A := s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁
    let A₀ : ω.GNS →L[ℂ] ω.GNS :=
      Complex.I • ((ω.gnsStarAlgHom X).comp C_Y + C_Y.comp (ω.gnsStarAlgHom X))
    Γ.comp A₀ = A₀.comp Γ := by
  intro X A₀
  have hodd_mul : ∀ {a b : A},
      Γ.comp (ω.gnsStarAlgHom a) = -((ω.gnsStarAlgHom a).comp Γ) →
      Γ.comp (ω.gnsStarAlgHom b) = -((ω.gnsStarAlgHom b).comp Γ) →
      Γ.comp (ω.gnsStarAlgHom (a * b)) = (ω.gnsStarAlgHom (a * b)).comp Γ := by
    intro a b ha hb
    have ha' : Γ * ω.gnsStarAlgHom a = -(ω.gnsStarAlgHom a * Γ) := ha
    have hb' : Γ * ω.gnsStarAlgHom b = -(ω.gnsStarAlgHom b * Γ) := hb
    change Γ * (ω.gnsStarAlgHom (a * b)) = ω.gnsStarAlgHom (a * b) * Γ
    rw [map_mul, ← mul_assoc, ha', neg_mul, mul_assoc, hb', mul_neg, neg_neg, mul_assoc]
  have heven_mul : ∀ {a b : A},
      Γ.comp (ω.gnsStarAlgHom a) = (ω.gnsStarAlgHom a).comp Γ →
      Γ.comp (ω.gnsStarAlgHom b) = (ω.gnsStarAlgHom b).comp Γ →
      Γ.comp (ω.gnsStarAlgHom (a * b)) = (ω.gnsStarAlgHom (a * b)).comp Γ := by
    intro a b ha hb
    have ha' : Γ * ω.gnsStarAlgHom a = ω.gnsStarAlgHom a * Γ := ha
    have hb' : Γ * ω.gnsStarAlgHom b = ω.gnsStarAlgHom b * Γ := hb
    change Γ * (ω.gnsStarAlgHom (a * b)) = ω.gnsStarAlgHom (a * b) * Γ
    rw [map_mul, ← mul_assoc, ha', mul_assoc, hb', mul_assoc]
  have hs1 := hΓ_sgen false
  have hs2 := hΓ_sgen true
  have hs1s := hΓ_star_sgen false
  have hs2s := hΓ_star_sgen true
  have heR : Γ.comp (ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁)) =
      (ω.gnsStarAlgHom (s₁ * s₁ * star s₂ * star s₁)).comp Γ := by
    rw [show s₁ * s₁ * star s₂ * star s₁ = (s₁ * s₁) * (star s₂ * star s₁) by simp only [mul_assoc]]
    exact heven_mul (hodd_mul hs1 hs1) (hodd_mul hs2s hs1s)
  have heRs : Γ.comp (ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁)) =
      (ω.gnsStarAlgHom (s₁ * s₂ * star s₁ * star s₁)).comp Γ := by
    rw [show s₁ * s₂ * star s₁ * star s₁ = (s₁ * s₂) * (star s₁ * star s₁) by simp only [mul_assoc]]
    exact heven_mul (hodd_mul hs1 hs2) (hodd_mul hs1s hs1s)
  have hΓ_X : Γ.comp (ω.gnsStarAlgHom X) = (ω.gnsStarAlgHom X).comp Γ := by
    dsimp only [X]
    rw [map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, heR, heRs]
  have hΓ_Y : Γ.comp (ω.gnsStarAlgHom
      (Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁))) =
      (ω.gnsStarAlgHom
        (Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁))).comp Γ := by
    rw [map_smul, map_sub, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, heR, heRs]
  have hΓ_CY : Γ.comp C_Y = C_Y.comp Γ := by
    have h := thetaGrading_rcomm hRD_sa hRD_inj hΓ_RD hC_Y (σ := 1) (by rw [one_smul]; exact hΓ_Y)
    rwa [one_smul] at h
  dsimp only [A₀]
  have hX' : Γ * ω.gnsStarAlgHom X = ω.gnsStarAlgHom X * Γ := hΓ_X
  have hCY' : Γ * C_Y = C_Y * Γ := hΓ_CY
  change Γ * (Complex.I • (ω.gnsStarAlgHom X * C_Y + C_Y * ω.gnsStarAlgHom X)) =
    Complex.I • (ω.gnsStarAlgHom X * C_Y + C_Y * ω.gnsStarAlgHom X) * Γ
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← mul_assoc, hX', mul_assoc, hCY',
    ← mul_assoc, ← mul_assoc Γ, hCY', mul_assoc C_Y, hX', ← mul_assoc C_Y]

private theorem thetaDepth2Setup [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (hK : ThetaKMS s₁ s₂ ω)
    {C_s₁ C_s₂ Γ : ω.GNS →L[ℂ] ω.GNS}
    (hRD_inj : Function.Injective (thetaResolvent hK))
    (hΓ_RD : Γ.comp (thetaResolvent hK) = (thetaResolvent hK).comp Γ)
    (hΓ_sgen : ∀ b : Bool, Γ.comp (ω.gnsStarAlgHom (sgen s₁ s₂ b)) =
      -((ω.gnsStarAlgHom (sgen s₁ s₂ b)).comp Γ))
    (hΓ_star_sgen : ∀ b : Bool, Γ.comp (ω.gnsStarAlgHom (star (sgen s₁ s₂ b))) =
      -((ω.gnsStarAlgHom (star (sgen s₁ s₂ b))).comp Γ))
    (hCs₁_id : ((thetaResolvent hK).comp C_s₁).comp (thetaResolvent hK) =
      -((thetaResolvent hK).comp (ω.gnsStarAlgHom s₁) -
        (ω.gnsStarAlgHom s₁).comp (thetaResolvent hK)))
    (hCs₂_id : ((thetaResolvent hK).comp C_s₂).comp (thetaResolvent hK) =
      -((thetaResolvent hK).comp (ω.gnsStarAlgHom s₂) -
        (ω.gnsStarAlgHom s₂).comp (thetaResolvent hK))) :
    let R_D := thetaResolvent hK
    let X : A := s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁
    let Y : A := Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁)
    let v_diag : ω.GNS := ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)
    let D₂ : A := s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)
    ∃ (C_X C_Y A₀ : ω.GNS →L[ℂ] ω.GNS) (μ₁ μ₂ : ℝ),
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      (R_D.comp C_X).comp R_D = -(R_D.comp (ω.gnsStarAlgHom X) - (ω.gnsStarAlgHom X).comp R_D) ∧
      (R_D.comp C_Y).comp R_D = -(R_D.comp (ω.gnsStarAlgHom Y) - (ω.gnsStarAlgHom Y).comp R_D) ∧
      IsSelfAdjoint A₀ ∧ Γ.comp A₀ = A₀.comp Γ ∧
      0 < -(⟪cycVec ω, A₀ (cycVec ω)⟫_ℂ).re ∧
      0 < -(⟪v_diag, A₀ (cycVec ω)⟫_ℂ).re ∧
      0 < μ₁ ∧ R_D v_diag = ((μ₁ : ℝ) : ℂ) • v_diag ∧
      ⟪cycVec ω, v_diag⟫_ℂ = 0 ∧ ‖v_diag‖ ≤ 1 ∧
      0 < (⟪ω.gnsStarAlgHom D₂ (cycVec ω), A₀ (cycVec ω)⟫_ℂ).re ∧
      0 < μ₂ ∧
      R_D (ω.gnsStarAlgHom D₂ (cycVec ω)) = ((μ₂ : ℝ) : ℂ) • ω.gnsStarAlgHom D₂ (cycVec ω) ∧
      ⟪cycVec ω, ω.gnsStarAlgHom D₂ (cycVec ω)⟫_ℂ = 0 ∧ ‖ω.gnsStarAlgHom D₂ (cycVec ω)‖ ≤ 1 := by
  intro R_D X Y v_diag D₂
  have h1 := hK.1
  have h2 := hK.2.1
  have hsum := hK.2.2.1
  have hω1 := hK.2.2.2.1
  have hw1_pos := hK.2.2.2.2.1
  have hw1_lt_w2 := hK.2.2.2.2.2.1
  have hωc11 := hK.2.2.2.2.2.2.2.1
  have hRD_sa := thetaResolvent_sa hK
  have hRD_Ω := thetaResolvent_cycVec hK
  have hCs₁Star_id := gns_rcomm_star ω hRD_sa hCs₁_id
  have hCs₂Star_id := gns_rcomm_star ω hRD_sa hCs₂_id
  have hnorm2 : ‖s₁ + s₂‖ * ‖s₁ + s₂‖ = 2 := cuntz_norm_sum_sq h1 h2 hsum
  have hmu10_sq : thetaMu 1 0 * thetaMu 1 0 = (2 : ℝ)⁻¹ := by
    dsimp only [thetaMu, thetaLam]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hmu20_sq : thetaMu 2 0 * thetaMu 2 0 = (5 : ℝ)⁻¹ := by
    dsimp only [thetaMu, thetaLam]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hQ00_spec : ∀ ξ : ω.GNS,
      ⟪cycVec ω, thetaQ s₁ s₂ ω 0 0 ξ⟫_ℂ = ⟪cycVec ω, ξ⟫_ℂ ∧
      ⟪thetaQ s₁ s₂ ω 0 0 ξ, thetaQ s₁ s₂ ω 0 0 ξ⟫_ℂ =
        star ⟪cycVec ω, ξ⟫_ℂ * ⟪cycVec ω, ξ⟫_ℂ := fun ξ ↦ by
    have hΩ1 := cycVec_inner_self ω hω1
    exact ⟨by rw [thetaQ00_eq, inner_smul_right, hΩ1, mul_one],
      by rw [thetaQ00_eq, inner_smul_left, inner_smul_right, hΩ1, mul_one, Complex.star_def]⟩
  have hRD_Q10_quad : ∀ ξ : ω.GNS, ⟪ξ, R_D (thetaQ s₁ s₂ ω 1 0 ξ)⟫_ℂ =
      ((‖R_D.comp (thetaQ s₁ s₂ ω 1 0)‖ : ℝ) : ℂ) * ⟪ξ, thetaQ s₁ s₂ ω 1 0 ξ⟫_ℂ := fun ξ ↦ by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ)
      (thetaResolvent_comp_Q hK (n := 1) (k := 0) (by decide))
    rw [ContinuousLinearMap.comp_apply, smul_apply] at h
    rw [h, inner_smul_right, thetaResolvent_Q_norm hK (n := 1) (k := 0) (by decide)]
  have hRD_Q20_quad : ∀ ξ : ω.GNS, ⟪ξ, R_D (thetaQ s₁ s₂ ω 2 0 ξ)⟫_ℂ =
      ((‖R_D.comp (thetaQ s₁ s₂ ω 2 0)‖ : ℝ) : ℂ) * ⟪ξ, thetaQ s₁ s₂ ω 2 0 ξ⟫_ℂ := fun ξ ↦ by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ)
      (thetaResolvent_comp_Q hK (n := 2) (k := 0) (by decide))
    rw [ContinuousLinearMap.comp_apply, smul_apply] at h
    rw [h, inner_smul_right, thetaResolvent_Q_norm hK (n := 2) (k := 0) (by decide)]
  have hμ2_pos : 0 < ‖R_D.comp (thetaQ s₁ s₂ ω 2 0)‖ := by
    rw [thetaResolvent_Q_norm hK (n := 2) (k := 0) (by decide)]; exact thetaMu_pos 2 0
  have hμ2_lt_μ1sq :
      ‖R_D.comp (thetaQ s₁ s₂ ω 2 0)‖ <
        ‖R_D.comp (thetaQ s₁ s₂ ω 1 0)‖ * ‖R_D.comp (thetaQ s₁ s₂ ω 1 0)‖ := by
    rw [thetaResolvent_Q_norm hK (n := 2) (k := 0) (by decide),
      thetaResolvent_Q_norm hK (n := 1) (k := 0) (by decide), hmu10_sq]
    have hsq : thetaMu 2 0 * thetaMu 2 0 < (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by rw [hmu20_sq]; norm_num
    nlinarith only [hsq, thetaMu_pos 2 0]
  have hμ1sq_eq :
      ‖R_D.comp (thetaQ s₁ s₂ ω 1 0)‖ * ‖R_D.comp (thetaQ s₁ s₂ ω 1 0)‖ =
        (‖s₁ + s₂‖ * ‖s₁ + s₂‖)⁻¹ := by
    rw [thetaResolvent_Q_norm hK (n := 1) (k := 0) (by decide), hmu10_sq, hnorm2]
  rcases fluctDepth2Alg h1 h2 hsum hωc11 with
    ⟨heR_star, hX_sa, hY_sa, hXY, hYX, hP1_X, hY_P1, hω_diff⟩
  rcases fluctDepth2Comm hRD_sa hRD_inj heR_star hY_sa hCs₁_id hCs₁Star_id hCs₂Star_id with
    ⟨C_X, C_Y, hC_X, hC_Y, hCY_star⟩
  rcases fluctVDiagProps h1 h2 hsum hω1 (thetaQ_idem hK 1 0) (thetaQ_idem hK 2 0) hRD_inj hRD_Ω
      hRD_Q10_quad hRD_Q20_quad hμ2_pos hμ2_lt_μ1sq hμ1sq_eq hQ00_spec (thetaP1_Q01 hK)
      (thetaQ20_eR hK) (thetaQ20_eRstar hK) hY_P1 hC_Y with
    ⟨hμ1_pos, hμ1_gt_half, hμ2_lt_half, hRD_vdiag, hv_diag_orth, hvdiag_norm_le, hCY_Ω, hCY_vdiag⟩
  rcases fluctCurvedFormBounds hsum hω1 hw1_pos hw1_lt_w2 hX_sa hY_sa hCY_star hXY hYX hP1_X
      hω_diff hμ1_gt_half hμ2_pos hμ2_lt_half hCY_Ω hCY_vdiag with
    ⟨hA₀_sa, hc₀_pos, hc₁_pos⟩
  have hΓ_A₀ := thetaGrading_even_depth2 hRD_sa hRD_inj hΓ_RD hΓ_sgen hΓ_star_sgen hC_Y
  rcases thetaQ20_D2 hK with ⟨hQ20_D2, hD2_norm⟩
  have hRD_Q20_all : ∀ ξ : ω.GNS, R_D (thetaQ s₁ s₂ ω 2 0 ξ) =
      ((‖R_D.comp (thetaQ s₁ s₂ ω 2 0)‖ : ℝ) : ℂ) • thetaQ s₁ s₂ ω 2 0 ξ := fun ξ ↦ by
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S ξ)
      (thetaResolvent_comp_Q hK (n := 2) (k := 0) (by decide))
    rw [ContinuousLinearMap.comp_apply, smul_apply] at h
    rw [h, thetaResolvent_Q_norm hK (n := 2) (k := 0) (by decide)]
  have hQ20_X : thetaQ s₁ s₂ ω 2 0 (ω.gnsStarAlgHom X (cycVec ω)) =
      ω.gnsStarAlgHom X (cycVec ω) := by
    dsimp only [X]; rw [map_add, add_apply, map_add, thetaQ20_eR hK, thetaQ20_eRstar hK]
  rcases fluctDepth2Defect_inner h1 h2 hsum hω1 hw1_pos hw1_lt_w2 hωc11 hRD_sa hQ20_D2 hQ20_X
      hRD_Q20_all hμ2_pos (by linarith only [hμ2_lt_half]) hC_Y hCY_Ω hXY with
    ⟨hc₂_pos, hD2_orth⟩
  have hRD_D2 : R_D (ω.gnsStarAlgHom D₂ (cycVec ω)) =
      ((‖R_D.comp (thetaQ s₁ s₂ ω 2 0)‖ : ℝ) : ℂ) • ω.gnsStarAlgHom D₂ (cycVec ω) := by
    have h := hRD_Q20_all (ω.gnsStarAlgHom D₂ (cycVec ω)); rwa [hQ20_D2] at h
  exact ⟨C_X, C_Y, _, ‖R_D.comp (thetaQ s₁ s₂ ω 1 0)‖, ‖R_D.comp (thetaQ s₁ s₂ ω 2 0)‖,
    hX_sa, hY_sa, hC_X, hC_Y, hA₀_sa, hΓ_A₀, hc₀_pos, hc₁_pos, hμ1_pos, hRD_vdiag, hv_diag_orth,
    hvdiag_norm_le, hc₂_pos, hμ2_pos, hRD_D2, hD2_orth, hD2_norm⟩

private theorem thetaHiggsGaugeStep [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {Q₁₁ Q₁m₁ R_D Γ U C_u A₀ : ω.GNS →L[ℂ] ω.GNS} {μ₁ μ₂ η : ℝ}
    (h1 : star s₁ * s₁ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hw2_lt1 : (ω (s₂ * star s₂)).re < 1)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hΓ_sa : IsSelfAdjoint Γ) (hΓ_sq : Γ.comp Γ = 1) (hΓ_RD : Γ.comp R_D = R_D.comp Γ)
    (hΓ_Ω : Γ (cycVec ω) = cycVec ω)
    (hΓ_Q11 : Γ.comp Q₁₁ = -Q₁₁) (hΓ_Q1m1 : Γ.comp Q₁m₁ = -Q₁m₁)
    (hΓ_O : Γ.comp (ω.gnsStarAlgHom (s₁ + star s₁)) =
      -((ω.gnsStarAlgHom (s₁ + star s₁)).comp Γ))
    (hQ11_sa : IsSelfAdjoint Q₁₁) (hQ1m1_sa : IsSelfAdjoint Q₁m₁)
    (hU1 : (star U).comp U = 1) (hU2 : U.comp (star U) = 1)
    (hCu_leib : C_u.comp (star U) + U.comp C_u = 0)
    (hCu_comm : (R_D.comp C_u).comp R_D = U.comp R_D - R_D.comp U)
    (hCuStar_comm : (R_D.comp C_u).comp R_D = (star U).comp R_D - R_D.comp (star U))
    (hA₀_sa : IsSelfAdjoint A₀) (hΓ_A₀ : Γ.comp A₀ = A₀.comp Γ)
    (hc₀_pos : 0 < -(⟪cycVec ω, A₀ (cycVec ω)⟫_ℂ).re)
    (hc₁_pos : 0 < -(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
      A₀ (cycVec ω)⟫_ℂ).re)
    (hμ1_pos : 0 < μ₁)
    (hRD_vdiag : R_D (ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)) =
      ((μ₁ : ℝ) : ℂ) • ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω))
    (hv_diag_orth : ⟪cycVec ω,
      ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)⟫_ℂ = 0)
    (hvdiag_norm_le :
      ‖ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)‖ ≤ 1)
    (hc₂_pos : 0 < (⟪ω.gnsStarAlgHom
        (s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω),
      A₀ (cycVec ω)⟫_ℂ).re)
    (hμ2_pos : 0 < μ₂)
    (hRD_D2 : R_D (ω.gnsStarAlgHom
        (s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω)) =
      ((μ₂ : ℝ) : ℂ) • ω.gnsStarAlgHom
        (s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω))
    (hD2_orth : ⟪cycVec ω, ω.gnsStarAlgHom
        (s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω)⟫_ℂ = 0)
    (hD2_norm : ‖ω.gnsStarAlgHom
        (s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω)‖ ≤ 1)
    (hη_pos : 0 < η)
    (hη_vdiag : 640 * η * (‖A₀‖ + 1) <
      μ₁ * (-(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
        A₀ (cycVec ω)⟫_ℂ).re)) :
    let Ω : ω.GNS := cycVec ω
    let ip : ω.GNS → ω.GNS → ℂ := fun x y ↦ ⟪x, y⟫_ℂ
    let ev : ω.GNS → A → ℂ := fun v a ↦ (ip v v)⁻¹ * ip v (ω.gnsStarAlgHom a v)
    let fl : (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) :=
      fun R B ↦ R.comp (Ring.inverse (1 + B.comp R))
    ∃ (A' M R_A : ω.GNS →L[ℂ] ω.GNS),
      IsSelfAdjoint A' ∧ Γ.comp A' = A'.comp Γ ∧
      M.comp (1 + A'.comp R_D) = 1 ∧ (1 + A'.comp R_D).comp M = 1 ∧
      R_A = fl R_D A' ∧ R_A = R_D.comp M ∧ 1 < ‖R_A Ω‖ ∧ ‖R_A‖ ≤ 2 ∧
      ‖R_A - R_D‖ ≤ η ∧ ‖R_A Ω - Ω‖ ≤ η ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A').comp R_A) ∧ R_A - R_D = -((R_A.comp A').comp R_D) ∧
      (ip Ω (A' Ω)).re < 0 ∧ ‖R_D‖ < ‖R_A‖ ∧
      fl R_D ((U.comp A').comp (star U) + U.comp C_u) = (U.comp R_A).comp (star U) ∧
      ‖fl R_D ((U.comp A').comp (star U) + U.comp C_u)‖ = ‖R_A‖ ∧
      Γ.comp R_A = R_A.comp Γ ∧ Q₁₁ (R_A Ω) = 0 ∧ Q₁m₁ (R_A Ω) = 0 ∧
      ip Ω (ω.gnsStarAlgHom (s₁ + star s₁) Ω) = 0 ∧
      ip (R_A Ω) (ω.gnsStarAlgHom (s₁ + star s₁) (R_A Ω)) = 0 ∧
      ω (s₁ + star s₁) = 0 ∧ ev (R_A Ω) (s₁ + star s₁) = 0 ∧ ev (R_A Ω) 1 = 1 ∧
      (ω (s₁ * star s₁)).re < (ev (R_A Ω) (s₁ * star s₁)).re ∧
      (ev (R_A Ω) (s₁ * star s₁)).re < (ev (R_A Ω) (s₂ * star s₂)).re ∧
      (ev (R_A Ω) (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
      0 < (ev (R_A Ω) (s₁ * (s₁ * star s₁) * star s₁)).re ∧
      (ev (R_A Ω) (s₁ * (s₁ * star s₁) * star s₁)).re <
        (ω (s₁ * star s₁)).re * (ev (R_A Ω) (s₁ * star s₁)).re ∧
      ‖A'‖ ≤ η / 2 ∧
      1280 * ‖A'‖ ^ 2 < μ₁ * (-(ip (ω.gnsStarAlgHom
        (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) Ω) (A' Ω)).re) := by
  rcases fluctGaugePerturbWithDefect h1 hsum hω1 hw1_pos hw1_lt_w2 hw2_lt1 hωc11 hRD_sa hRD_inj
      hRD_Ω hRD_norm hA₀_sa hc₀_pos hc₁_pos hμ1_pos hRD_vdiag hv_diag_orth hvdiag_norm_le
      hc₂_pos hμ2_pos hRD_D2 hD2_orth hD2_norm hη_pos with
    ⟨ε, A', M, R_A, hε_pos, hε_η, hA'_eq, hA_sa, hML, hMR, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l,
      hAvac, hRAΩ_gt1, hRD_lt_RA, hRA_le2, hRA_close, hvA_close, hψA1, hψA_p1_gt, hψA_p1_lt_p2,
      hψA_p2_lt, hψA_P11_pos, hψA_P11_lt⟩
  have hA'_norm_K : ‖A'‖ ≤ ε * (‖A₀‖ + 1) := by
    rw [hA'_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    exact mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
  have hA'_le_eta : ‖A'‖ ≤ η / 2 := by linarith only [hA'_norm_K, hε_η]
  have hA'_vdiag : 1280 * ‖A'‖ ^ 2 < μ₁ * (-(⟪ω.gnsStarAlgHom
      (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω), A' (cycVec ω)⟫_ℂ).re) := by
    have hre : -(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
        A' (cycVec ω)⟫_ℂ).re = ε * (-(⟪ω.gnsStarAlgHom
          (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω), A₀ (cycVec ω)⟫_ℂ).re) := by
      rw [hA'_eq, smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; ring
    have hsq : 1280 * ‖A'‖ ^ 2 ≤ ε * (640 * η * (‖A₀‖ + 1)) := by
      have h1' : ‖A'‖ ^ 2 ≤ (ε * (‖A₀‖ + 1)) * (η / 2) := by
        rw [sq]; exact mul_le_mul hA'_norm_K hA'_le_eta (norm_nonneg _)
          (mul_nonneg hε_pos.le (by linarith [norm_nonneg A₀]))
      linarith only [h1']
    have hlt := mul_lt_mul_of_pos_left hη_vdiag hε_pos
    rw [hre]; linarith only [hsq, hlt]
  have hΓ_A' : Γ.comp A' = A'.comp Γ := by
    rw [hA'_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hΓ_A₀]
  rcases thetaGrading_even_odd_props hΓ_sa hΓ_sq hΓ_RD hΓ_A' hML hMR hΓ_Ω with
    ⟨hΓ_RA, _, hQ_kill, hodd_kill⟩
  rw [← hRA_eq] at hΓ_RA hQ_kill hodd_kill
  have hQ11_vA : Q₁₁ (R_A (cycVec ω)) = 0 := hQ_kill Q₁₁ hQ11_sa hΓ_Q11
  have hQ1m1_vA : Q₁m₁ (R_A (cycVec ω)) = 0 := hQ_kill Q₁m₁ hQ1m1_sa hΓ_Q1m1
  have hodd_vA : ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ + star s₁) (R_A (cycVec ω))⟫_ℂ = 0 :=
    hodd_kill (s₁ + star s₁) hΓ_O
  have hψA_odd0 : (⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
      ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ + star s₁) (R_A (cycVec ω))⟫_ℂ = 0 := by
    rw [hodd_vA, mul_zero]
  have hω_odd_inner : ⟪cycVec ω, ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω)⟫_ℂ = 0 := by
    have h1' : ⟪cycVec ω, ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω)⟫_ℂ =
        -⟪cycVec ω, ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω)⟫_ℂ := by
      calc ⟪cycVec ω, ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω)⟫_ℂ
          = ⟪Γ (cycVec ω), ω.gnsStarAlgHom (s₁ + star s₁) (Γ (cycVec ω))⟫_ℂ := by rw [hΓ_Ω]
        _ = ⟪cycVec ω, (Γ.comp (ω.gnsStarAlgHom (s₁ + star s₁))).comp Γ (cycVec ω)⟫_ℂ := by
              change ⟪Γ (cycVec ω), _⟫_ℂ = ⟪cycVec ω, Γ _⟫_ℂ
              exact (sa_inner_right hΓ_sa (cycVec ω) _).symm
        _ = -⟪cycVec ω, ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω)⟫_ℂ := by
              rw [hΓ_O, ContinuousLinearMap.neg_comp, neg_apply, inner_neg_right]
              change -⟪cycVec ω, (ω.gnsStarAlgHom (s₁ + star s₁)) (Γ (Γ (cycVec ω)))⟫_ℂ = _
              have hsq : Γ (Γ (cycVec ω)) = cycVec ω := by
                have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (cycVec ω)) hΓ_sq
                simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using h
              rw [hsq]
    have h2 := sub_eq_zero.mpr h1'
    rw [sub_neg_eq_add, ← two_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hω_odd0 : ω (s₁ + star s₁) = 0 := by
    rw [← cycVec_expect ω (s₁ + star s₁)]; exact hω_odd_inner
  have hgaugeA := clm_fluct_gauge_cov hML hMR hU1 hU2 hCu_leib hCu_comm hCuStar_comm
  rw [← hRA_eq] at hgaugeA
  have hRA_comp : R_A = R_D.comp M := by rw [hRA_eq]; exact clm_fluct_eq_comp hML hMR
  exact ⟨A', M, R_A, hA_sa, hΓ_A', hML, hMR, hRA_eq, hRA_comp, hRAΩ_gt1, hRA_le2, hRA_close,
    hvA_close, hRA_sa, hRA_inj, hres_r, hres_l, hAvac, hRD_lt_RA, hgaugeA.1, hgaugeA.2, hΓ_RA,
    hQ11_vA, hQ1m1_vA, hω_odd_inner, hodd_vA, hω_odd0, hψA_odd0, hψA1, hψA_p1_gt, hψA_p1_lt_p2,
    hψA_p2_lt, hψA_P11_pos, hψA_P11_lt, hA'_le_eta, hA'_vdiag⟩

private theorem thetaHiggsSSBStep [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {Q₀₀ Q₁₁ Q₁m₁ R_D Γ U C_u Φ₀ A' M R_A : ω.GNS →L[ℂ] ω.GNS} {μ₁₁ : ℝ}
    (h1 : star s₁ * s₁ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (hω1 : ω 1 = 1)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hΓ_sa : IsSelfAdjoint Γ) (hΓ_sq : Γ.comp Γ = 1) (hΓ_RD : Γ.comp R_D = R_D.comp Γ)
    (hΓ_Ω : Γ (cycVec ω) = cycVec ω)
    (hΓ_O : Γ.comp (ω.gnsStarAlgHom (s₁ + star s₁)) =
      -((ω.gnsStarAlgHom (s₁ + star s₁)).comp Γ))
    (hQ11_norm : ‖Q₁₁‖ ≤ 1) (hQ1m1_norm : ‖Q₁m₁‖ ≤ 1) (hQ11_Ω : Q₁₁ (cycVec ω) = 0)
    (hQ00_spec : ∀ ξ : ω.GNS, ⟪cycVec ω, Q₀₀ ξ⟫_ℂ = ⟪cycVec ω, ξ⟫_ℂ)
    (hU1 : (star U).comp U = 1) (hU2 : U.comp (star U) = 1)
    (hCu_leib : C_u.comp (star U) + U.comp C_u = 0)
    (hCu_comm : (R_D.comp C_u).comp R_D = U.comp R_D - R_D.comp U)
    (hCuStar_comm : (R_D.comp C_u).comp R_D = (star U).comp R_D - R_D.comp (star U))
    (hΦ₀_sa : IsSelfAdjoint Φ₀) (hΓ_Φ₀ : Γ.comp Φ₀ = -(Φ₀.comp Γ))
    (hQ00_Φ₀ : Q₀₀ (Φ₀ (cycVec ω)) = 0)
    (hΦ₀_split : Φ₀ (cycVec ω) = Q₁₁ (Φ₀ (cycVec ω)) + Q₁m₁ (Φ₀ (cycVec ω)))
    (hRD_Φ₀ : R_D (Φ₀ (cycVec ω)) = ((μ₁₁ : ℝ) : ℂ) • Φ₀ (cycVec ω))
    (hQ11_Φ₀_ne : Q₁₁ (Φ₀ (cycVec ω)) ≠ 0) (hQ1m1_Φ₀_ne : Q₁m₁ (Φ₀ (cycVec ω)) ≠ 0)
    (hmu11_pos : 0 < μ₁₁)
    (hvev_pos : 0 < (⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re)
    (hA_sa : IsSelfAdjoint A') (hΓ_A' : Γ.comp A' = A'.comp Γ)
    (hA'_pos : 0 < ‖A'‖)
    (hML : M.comp (1 + A'.comp R_D) = 1) (hMR : (1 + A'.comp R_D).comp M = 1)
    (hRA_eq : R_A = R_D.comp (Ring.inverse (1 + A'.comp R_D)))
    (hRA_sa : IsSelfAdjoint R_A) (hRA_inj : Function.Injective R_A)
    (hRA_le2 : ‖R_A‖ ≤ 2) (hRAΩ_gt1 : 1 < ‖R_A (cycVec ω)‖)
    (hRA_close : ‖R_A - R_D‖ ≤
      min (μ₁₁ * min ‖Q₁₁ (Φ₀ (cycVec ω))‖ ‖Q₁m₁ (Φ₀ (cycVec ω))‖ / (6 * (‖Φ₀‖ + 1)))
        ((⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re /
          (28 * (‖Φ₀‖ + 1))))
    (hvA_close : ‖R_A (cycVec ω) - cycVec ω‖ ≤
      min (μ₁₁ * min ‖Q₁₁ (Φ₀ (cycVec ω))‖ ‖Q₁m₁ (Φ₀ (cycVec ω))‖ / (6 * (‖Φ₀‖ + 1)))
        ((⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re /
          (28 * (‖Φ₀‖ + 1))))
    (hQ11_vA : Q₁₁ (R_A (cycVec ω)) = 0) (hQ1m1_vA : Q₁m₁ (R_A (cycVec ω)) = 0)
    (hω_odd_inner : ⟪cycVec ω, ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω)⟫_ℂ = 0)
    (hodd_vA : ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ + star s₁) (R_A (cycVec ω))⟫_ℂ = 0)
    (hψA_p1_gt : (ω (s₁ * star s₁)).re <
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re)
    (hψA_p1_lt_p2 :
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re <
      ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
        ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₂ * star s₂) (R_A (cycVec ω))⟫_ℂ).re) :
    let Ω : ω.GNS := cycVec ω
    let ip : ω.GNS → ω.GNS → ℂ := fun x y ↦ ⟪x, y⟫_ℂ
    let ev : ω.GNS → A → ℂ := fun v a ↦ (ip v v)⁻¹ * ip v (ω.gnsStarAlgHom a v)
    let fl : (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) :=
      fun R B ↦ R.comp (Ring.inverse (1 + B.comp R))
    ∃ (s_v : A) (Φ M_tot R_tot : ω.GNS →L[ℂ] ω.GNS)
      (M_higgs_pos M_higgs_neg R_higgs_pos R_higgs_neg R_tot_neg : ω.GNS →L[ℂ] ω.GNS),
      (IsSelfAdjoint Φ ∧ Γ.comp Φ = -(Φ.comp Γ) ∧
        Q₀₀ (Φ Ω) = 0 ∧ Φ Ω = Q₁₁ (Φ Ω) + Q₁m₁ (Φ Ω) ∧ Q₁₁ (Φ Ω) ≠ 0 ∧ Q₁m₁ (Φ Ω) ≠ 0 ∧
        M_tot.comp (1 + (A' + Φ).comp R_D) = 1 ∧ (1 + (A' + Φ).comp R_D).comp M_tot = 1 ∧
        R_tot = fl R_D (A' + Φ) ∧ R_tot = R_D.comp M_tot ∧ 1 < ‖R_tot Ω‖ ∧
        IsSelfAdjoint R_tot ∧ Function.Injective R_tot ∧
        R_tot - R_D = -((R_D.comp (A' + Φ)).comp R_tot) ∧
        R_tot - R_D = -((R_tot.comp (A' + Φ)).comp R_D) ∧
        R_tot - R_A = -((R_A.comp Φ).comp R_tot) ∧
        R_tot - R_A = -((R_tot.comp Φ).comp R_A) ∧
        fl R_D ((U.comp (A' + Φ)).comp (star U) + U.comp C_u) = (U.comp R_tot).comp (star U) ∧
        ‖fl R_D ((U.comp (A' + Φ)).comp (star U) + U.comp C_u)‖ = ‖R_tot‖ ∧
        Q₁₁ (R_tot Ω) ≠ 0 ∧ Q₁m₁ (R_tot Ω) ≠ 0 ∧ R_tot ≠ R_A ∧ R_tot ≠ R_D ∧ ‖R_D‖ < ‖R_tot‖ ∧
        ev (R_tot Ω) 1 = 1 ∧
        (ω (s₁ * star s₁)).re < (ev (R_tot Ω) (s₁ * star s₁)).re ∧
        (ev (R_tot Ω) (s₁ * star s₁)).re < (ev (R_tot Ω) (s₂ * star s₂)).re ∧
        (ev (R_tot Ω) (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
        0 < (ev (R_tot Ω) (s₁ + star s₁)).re ∧
        ‖Φ‖ ≤ 1 / 256 ∧ ‖Φ‖ ≤ ‖A'‖ ∧ ‖R_tot - R_A‖ ≤ 1 / 32) ∧
      (s_v ≠ 0 ∧
        M_higgs_pos.comp (1 + Φ.comp R_D) = 1 ∧ (1 + Φ.comp R_D).comp M_higgs_pos = 1 ∧
        M_higgs_neg.comp (1 + (-Φ).comp R_D) = 1 ∧ (1 + (-Φ).comp R_D).comp M_higgs_neg = 1 ∧
        R_higgs_pos = fl R_D Φ ∧ R_higgs_neg = fl R_D (-Φ) ∧
        IsSelfAdjoint R_higgs_pos ∧ Function.Injective R_higgs_pos ∧
        IsSelfAdjoint R_higgs_neg ∧ Function.Injective R_higgs_neg ∧
        (Γ.comp R_higgs_pos).comp Γ = R_higgs_neg ∧
        ‖R_higgs_pos Ω‖ * ‖R_higgs_pos Ω‖ = 1 + ‖s_v‖ ∧
        ‖R_higgs_neg Ω‖ * ‖R_higgs_neg Ω‖ = 1 + ‖s_v‖ ∧
        ev (R_higgs_pos Ω) 1 = 1 ∧ ev (R_higgs_neg Ω) 1 = 1 ∧
        ev (R_higgs_pos Ω) (s₁ + star s₁) = -ev (R_higgs_neg Ω) (s₁ + star s₁) ∧
        0 < (ev (R_higgs_pos Ω) (s₁ + star s₁)).re ∧
        (ev (R_higgs_neg Ω) (s₁ + star s₁)).re < 0 ∧
        R_tot_neg = fl R_D (A' - Φ) ∧
        (Γ.comp R_tot).comp Γ = R_tot_neg ∧
        ev (R_tot Ω) (s₁ + star s₁) = -ev (R_tot_neg Ω) (s₁ + star s₁) ∧
        (∀ c : A, ‖c‖ ≤ 1 →
          let Φ_c := (ω.gnsStarAlgHom (((‖c‖ : ℝ) : ℂ) • (1 : A))).comp Φ
          ∃ M_p M_m : ω.GNS →L[ℂ] ω.GNS,
            Γ.comp Φ_c = -(Φ_c.comp Γ) ∧
            M_p.comp (1 + Φ_c.comp R_D) = 1 ∧ (1 + Φ_c.comp R_D).comp M_p = 1 ∧
            M_m.comp (1 + (-Φ_c).comp R_D) = 1 ∧ (1 + (-Φ_c).comp R_D).comp M_m = 1 ∧
            (Γ.comp (fl R_D Φ_c)).comp Γ = fl R_D (-Φ_c) ∧
            ‖fl R_D (-Φ_c) Ω‖ = ‖fl R_D Φ_c Ω‖ ∧
            ev (fl R_D Φ_c Ω) (s₁ + star s₁) = -ev (fl R_D (-Φ_c) Ω) (s₁ + star s₁)) ∧
        (∀ s_v' : A, s_v' ≠ 0 → ‖s_v'‖ ≤ ‖s_v‖ →
          ∃ Φ_v M_p M_m : ω.GNS →L[ℂ] ω.GNS,
            IsSelfAdjoint Φ_v ∧ Γ.comp Φ_v = -(Φ_v.comp Γ) ∧
            Q₀₀ (Φ_v Ω) = 0 ∧ Φ_v Ω = Q₁₁ (Φ_v Ω) + Q₁m₁ (Φ_v Ω) ∧
            Q₁₁ (Φ_v Ω) ≠ 0 ∧ Q₁m₁ (Φ_v Ω) ≠ 0 ∧
            M_p.comp (1 + Φ_v.comp R_D) = 1 ∧ (1 + Φ_v.comp R_D).comp M_p = 1 ∧
            M_m.comp (1 + (-Φ_v).comp R_D) = 1 ∧ (1 + (-Φ_v).comp R_D).comp M_m = 1 ∧
            (Γ.comp (fl R_D Φ_v)).comp Γ = fl R_D (-Φ_v) ∧
            ‖fl R_D Φ_v Ω‖ * ‖fl R_D Φ_v Ω‖ = 1 + ‖s_v'‖ ∧
            ‖fl R_D (-Φ_v) Ω‖ * ‖fl R_D (-Φ_v) Ω‖ = 1 + ‖s_v'‖ ∧
            ev (fl R_D Φ_v Ω) (s₁ + star s₁) = -ev (fl R_D (-Φ_v) Ω) (s₁ + star s₁) ∧
            0 < (ev (fl R_D Φ_v Ω) (s₁ + star s₁)).re ∧
            (ev (fl R_D (-Φ_v) Ω) (s₁ + star s₁)).re < 0)) := by
  have hΦ₀Ω_ne : Φ₀ (cycVec ω) ≠ 0 := fun h0 ↦ hQ11_Φ₀_ne (by rw [h0, map_zero])
  refine (fluctAddHiggs_bound hA'_pos hRAΩ_gt1 hψA_p1_gt hψA_p1_lt_p2 hQ11_Φ₀_ne hQ1m1_Φ₀_ne
      hmu11_pos hvev_pos).elim fun δ_cap hcap ↦ ?_
  have hδcap_pos := hcap.1
  have hδcap_K256 := hcap.2.1
  have hδcap_A' := hcap.2.2.1
  have hδcap_norm1 := hcap.2.2.2.1
  have hδcap_Q := hcap.2.2.2.2.1
  have hδcap_vev := hcap.2.2.2.2.2.1
  have hδcap_gap := hcap.2.2.2.2.2.2
  refine (fluctPureHiggs_ssb_family h1 hω1 hRD_sa hRD_inj hRD_Ω hRD_norm hQ00_spec hΓ_sa hΓ_sq
      hΓ_RD hΓ_Ω hΓ_O hω_odd_inner hΦ₀_sa hΓ_Φ₀ hQ00_Φ₀ hΦ₀_split hRD_Φ₀ hQ11_Φ₀_ne hQ1m1_Φ₀_ne
      hΦ₀Ω_ne hmu11_pos hvev_pos hδcap_pos).elim fun s_v hs ↦ ?_
  have hsv_ne := hs.1
  have hssb_fam := hs.2
  refine (hssb_fam s_v hsv_ne le_rfl).elim fun δ hp ↦
    hp.elim fun M_higgs_pos hp ↦ hp.elim fun M_higgs_neg hp ↦ ?_
  have hδ_pos := hp.1
  have hδ_le_cap := hp.2.1
  have hp := hp.2.2
  have hΦ_sa := hp.1
  have hΓ_Φ := hp.2.1
  have hQ00_Φ := hp.2.2.1
  have hΦ_split := hp.2.2.2.1
  have hQ11_Φ_ne := hp.2.2.2.2.1
  have hQ1m1_Φ_ne := hp.2.2.2.2.2.1
  have hp := hp.2.2.2.2.2.2
  have hMhp_L := hp.1
  have hMhp_R := hp.2.1
  have hMhn_L := hp.2.2.1
  have hMhn_R := hp.2.2.2.1
  have hRhp_sa := hp.2.2.2.2.1
  have hRhp_inj := hp.2.2.2.2.2.1
  have hRhn_sa := hp.2.2.2.2.2.2.1
  have hRhn_inj := hp.2.2.2.2.2.2.2.1
  have hp := hp.2.2.2.2.2.2.2.2
  have hRhp_conj := hp.1
  have hRhp_sq := hp.2.1
  have hRhn_sq := hp.2.2.1
  have hRhp_1 := hp.2.2.2.1
  have hRhn_1 := hp.2.2.2.2.1
  have hRhp_vev_symm := hp.2.2.2.2.2.1
  have hRhp_vev_p := hp.2.2.2.2.2.2.1
  have hRhn_vev_n := hp.2.2.2.2.2.2.2
  have hKΦ_pos : 0 < ‖Φ₀‖ + 1 := by linarith [norm_nonneg Φ₀]
  have hδ_K256 : δ * (‖Φ₀‖ + 1) ≤ 1 / 256 :=
    (mul_le_mul_of_nonneg_right hδ_le_cap hKΦ_pos.le).trans hδcap_K256
  have hδ_A' : δ * (‖Φ₀‖ + 1) ≤ ‖A'‖ :=
    (mul_le_mul_of_nonneg_right hδ_le_cap hKΦ_pos.le).trans hδcap_A'
  have hδ_K : δ * (‖Φ₀‖ + 1) ≤ 1 / 4 := by linarith only [hδ_K256]
  have hδ_norm1 : 8 * δ * (‖Φ₀‖ + 1) < ‖R_A (cycVec ω)‖ - 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ_le_cap (by norm_num)) hKΦ_pos.le) hδcap_norm1
  have hδ_Q : 16 * δ * (‖Φ₀‖ + 1) ^ 2 <
      μ₁₁ * min ‖Q₁₁ (Φ₀ (cycVec ω))‖ ‖Q₁m₁ (Φ₀ (cycVec ω))‖ / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ_le_cap (by norm_num)) (by positivity)) hδcap_Q
  have hδ_vev : 256 * δ * (‖Φ₀‖ + 1) ^ 2 <
      (⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ_le_cap (by norm_num)) (by positivity)) hδcap_vev
  have hδ_gap : 384 * δ * (‖Φ₀‖ + 1) <
      min (((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re -
          (ω (s₁ * star s₁)).re)
        ((((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
            ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₂ * star s₂) (R_A (cycVec ω))⟫_ℂ).re -
          ((⟪R_A (cycVec ω), R_A (cycVec ω)⟫_ℂ)⁻¹ *
            ⟪R_A (cycVec ω), ω.gnsStarAlgHom (s₁ * star s₁) (R_A (cycVec ω))⟫_ℂ).re) / 2) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ_le_cap (by norm_num)) hKΦ_pos.le) hδcap_gap
  let Φ : ω.GNS →L[ℂ] ω.GNS := ((δ : ℝ) : ℂ) • Φ₀
  refine (fluctAddHiggs h1 hsum hω1 hRD_sa hRD_Ω hRD_norm hA_sa hML hMR hRA_eq hRA_sa hRA_inj
      hRA_le2 hRAΩ_gt1 hQ11_norm hQ1m1_norm hQ11_Ω hQ11_vA hQ1m1_vA
      hodd_vA hΦ₀_sa hΓ_Φ₀ hRD_Φ₀ hmu11_pos hRA_close hvA_close
      hδ_pos hδ_K hδ_norm1 hδ_Q hδ_vev hδ_gap).elim fun M_tot ht ↦ ht.elim fun R_tot ht ↦ ?_
  have ht := ht.2.2
  have hMtot_L := ht.1
  have hMtot_R := ht.2.1
  have hRtot_eq := ht.2.2.1
  have hRtot_sa := ht.2.2.2.1
  have hRtot_inj := ht.2.2.2.2.1
  have hresD_r := ht.2.2.2.2.2.1
  have hresD_l := ht.2.2.2.2.2.2.1
  have hresA_r := ht.2.2.2.2.2.2.2.1
  have hresA_l := ht.2.2.2.2.2.2.2.2.1
  have ht := ht.2.2.2.2.2.2.2.2.2
  have hQ11_tot_ne := ht.1
  have hQ1m1_tot_ne := ht.2.1
  have hRtot_ne_RA := ht.2.2.1
  have hRtot_ne_RD := ht.2.2.2.1
  have hRtotΩ_gt1 := ht.2.2.2.2.1
  have hRD_lt_Rtot := ht.2.2.2.2.2.1
  have hψtot1 := ht.2.2.2.2.2.2.1
  have hψtot_p1_gt := ht.2.2.2.2.2.2.2.1
  have hψtot_p1_lt_p2 := ht.2.2.2.2.2.2.2.2.1
  have hψtot_p2_lt := ht.2.2.2.2.2.2.2.2.2.1
  have hvev_tot_pos := ht.2.2.2.2.2.2.2.2.2.2.1
  have hRtot_le4 := ht.2.2.2.2.2.2.2.2.2.2.2
  have hΦ_norm_K : ‖Φ‖ ≤ δ * (‖Φ₀‖ + 1) := by
    dsimp only [Φ]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
  have hΦ_le256 : ‖Φ‖ ≤ 1 / 256 := hΦ_norm_K.trans hδ_K256
  have hΦ_le_A' : ‖Φ‖ ≤ ‖A'‖ := hΦ_norm_K.trans hδ_A'
  have hRtot_diff_RA : ‖R_tot - R_A‖ ≤ 1 / 32 := by
    rw [hresA_l, norm_neg]
    calc ‖(R_tot.comp Φ).comp R_A‖ ≤ (‖R_tot‖ * ‖Φ‖) * ‖R_A‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (4 * (1 / 256)) * 2 := mul_le_mul
          (mul_le_mul hRtot_le4 hΦ_le256 (norm_nonneg _) (by norm_num)) hRA_le2
          (norm_nonneg _) (by norm_num)
      _ = 1 / 32 := by ring
  have hgaugeTot := clm_fluct_gauge_cov hMtot_L hMtot_R hU1 hU2 hCu_leib hCu_comm hCuStar_comm
  rw [← hRtot_eq] at hgaugeTot
  have hRtot_comp : R_tot = R_D.comp M_tot := by
    rw [hRtot_eq]; exact clm_fluct_eq_comp hMtot_L hMtot_R
  have hRtot_conj := (clm_fluct_even_odd_conj hΓ_sq hΓ_RD hΓ_A' hΓ_Φ hMtot_L hMtot_R).2.2
  rw [← hRtot_eq] at hRtot_conj
  let R_tot_neg := R_D.comp (Ring.inverse (1 + (A' - Φ).comp R_D))
  have hRtot_vev_neg := (clm_fluct_odd_vev_neg hΓ_sa hΓ_sq hΓ_Ω hRtot_conj hΓ_O).2.2.2
  have hray : ∀ c : A, ‖c‖ ≤ 1 →
      let Φ_c := (ω.gnsStarAlgHom (((‖c‖ : ℝ) : ℂ) • (1 : A))).comp Φ
      ∃ M_p M_m : ω.GNS →L[ℂ] ω.GNS,
        Γ.comp Φ_c = -(Φ_c.comp Γ) ∧
        M_p.comp (1 + Φ_c.comp R_D) = 1 ∧ (1 + Φ_c.comp R_D).comp M_p = 1 ∧
        M_m.comp (1 + (-Φ_c).comp R_D) = 1 ∧ (1 + (-Φ_c).comp R_D).comp M_m = 1 ∧
        (Γ.comp (R_D.comp (Ring.inverse (1 + Φ_c.comp R_D)))).comp Γ =
          R_D.comp (Ring.inverse (1 + (-Φ_c).comp R_D)) ∧
        ‖(R_D.comp (Ring.inverse (1 + (-Φ_c).comp R_D))) (cycVec ω)‖ =
          ‖(R_D.comp (Ring.inverse (1 + Φ_c.comp R_D))) (cycVec ω)‖ ∧
        ((⟪(R_D.comp (Ring.inverse (1 + Φ_c.comp R_D))) (cycVec ω),
            (R_D.comp (Ring.inverse (1 + Φ_c.comp R_D))) (cycVec ω)⟫_ℂ)⁻¹ *
          ⟪(R_D.comp (Ring.inverse (1 + Φ_c.comp R_D))) (cycVec ω),
            ω.gnsStarAlgHom (s₁ + star s₁)
              ((R_D.comp (Ring.inverse (1 + Φ_c.comp R_D))) (cycVec ω))⟫_ℂ) =
          -((⟪(R_D.comp (Ring.inverse (1 + (-Φ_c).comp R_D))) (cycVec ω),
              (R_D.comp (Ring.inverse (1 + (-Φ_c).comp R_D))) (cycVec ω)⟫_ℂ)⁻¹ *
            ⟪(R_D.comp (Ring.inverse (1 + (-Φ_c).comp R_D))) (cycVec ω),
              ω.gnsStarAlgHom (s₁ + star s₁)
                ((R_D.comp (Ring.inverse (1 + (-Φ_c).comp R_D))) (cycVec ω))⟫_ℂ) := by
    intro c hc Φ_c
    have hΦc_eq : Φ_c = ((‖c‖ : ℝ) : ℂ) • Φ := by
      dsimp only [Φ_c]
      rw [map_smul, map_one, ContinuousLinearMap.smul_comp]
      change ((‖c‖ : ℝ) : ℂ) • ((1 : ω.GNS →L[ℂ] ω.GNS) * Φ) = _
      rw [one_mul]
    have hΓ_Φc : Γ.comp Φ_c = -(Φ_c.comp Γ) := by
      rw [hΦc_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hΓ_Φ, smul_neg]
    have hnorm_c : ‖Φ_c.comp R_D‖ ≤ 1 / 2 := by
      rw [hΦc_eq]
      calc ‖(((‖c‖ : ℝ) : ℂ) • Φ).comp R_D‖
          ≤ ‖((‖c‖ : ℝ) : ℂ) • Φ‖ * ‖R_D‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖c‖ * (δ * ‖Φ₀‖) := by
            dsimp only [Φ]
            rw [hRD_norm, mul_one, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (norm_nonneg c), Real.norm_of_nonneg hδ_pos.le]
        _ ≤ 1 * (δ * (‖Φ₀‖ + 1)) :=
            mul_le_mul hc (mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le) (by positivity)
              zero_le_one
        _ ≤ 1 / 2 := by linarith only [hδ_K]
    rcases clm_neumann_inv_of_norm_le_half hnorm_c with ⟨M_p, _, hMpL, hMpR⟩
    rcases clm_fluct_odd_conj hΓ_sq hΓ_RD hΓ_Φc hMpL hMpR with ⟨hMmL, hMmR, hRconj⟩
    rcases clm_fluct_odd_vev_neg hΓ_sa hΓ_sq hΓ_Ω hRconj hΓ_O with ⟨_, hnorm_eq, _, hvev_eq⟩
    exact ⟨M_p, (Γ.comp M_p).comp Γ, hΓ_Φc, hMpL, hMpR, hMmL, hMmR, hRconj, hnorm_eq,
      by rw [hvev_eq, neg_neg]⟩
  refine ⟨s_v, Φ, M_tot, R_tot, M_higgs_pos, M_higgs_neg,
    R_D.comp (Ring.inverse (1 + Φ.comp R_D)),
    R_D.comp (Ring.inverse (1 + (-Φ).comp R_D)), R_tot_neg,
    ⟨hΦ_sa, hΓ_Φ, hQ00_Φ, hΦ_split, hQ11_Φ_ne, hQ1m1_Φ_ne,
      hMtot_L, hMtot_R, hRtot_eq, hRtot_comp, hRtotΩ_gt1, hRtot_sa, hRtot_inj,
      hresD_r, hresD_l, hresA_r, hresA_l, hgaugeTot.1, hgaugeTot.2,
      hQ11_tot_ne, hQ1m1_tot_ne, hRtot_ne_RA, hRtot_ne_RD, hRD_lt_Rtot,
      hψtot1, hψtot_p1_gt, hψtot_p1_lt_p2, hψtot_p2_lt, hvev_tot_pos,
      hΦ_le256, hΦ_le_A', hRtot_diff_RA⟩,
    ⟨hsv_ne, hMhp_L, hMhp_R, hMhn_L, hMhn_R, rfl, rfl, hRhp_sa, hRhp_inj, hRhn_sa, hRhn_inj,
      hRhp_conj, hRhp_sq, hRhn_sq, hRhp_1, hRhn_1, hRhp_vev_symm, hRhp_vev_p, hRhn_vev_n,
      rfl, hRtot_conj, by dsimp only [R_tot_neg, Φ]; rw [hRtot_vev_neg, neg_neg], hray,
      fun s_v' hne' hle' ↦ ?_⟩⟩
  refine (hssb_fam s_v' hne' hle').elim fun δ' hq ↦
    hq.elim fun M_p hq ↦ hq.elim fun M_m hq ↦ ?_
  have hq := hq.2.2
  have hq2 := hq.2.2.2.2.2.2
  have hq3 := hq2.2.2.2.2.2.2.2.2
  exact ⟨((δ' : ℝ) : ℂ) • Φ₀, M_p, M_m,
    hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
    hq2.1, hq2.2.1, hq2.2.2.1, hq2.2.2.2.1,
    hq3.1, hq3.2.1, hq3.2.2.1, hq3.2.2.2.2.2.1, hq3.2.2.2.2.2.2.1, hq3.2.2.2.2.2.2.2⟩

private theorem thetaHiggsPerturbations [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    {Q₀₀ Q₁₁ Q₁m₁ R_D Γ U C_u Φ₀ A₀ : ω.GNS →L[ℂ] ω.GNS} {μ₁ μ₂ μ₁₁ : ℝ}
    (h1 : star s₁ * s₁ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hw2_lt1 : (ω (s₂ * star s₂)).re < 1)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hRD_sa : IsSelfAdjoint R_D) (hRD_inj : Function.Injective R_D)
    (hRD_Ω : R_D (cycVec ω) = cycVec ω) (hRD_norm : ‖R_D‖ = 1)
    (hΓ_sa : IsSelfAdjoint Γ) (hΓ_sq : Γ.comp Γ = 1) (hΓ_RD : Γ.comp R_D = R_D.comp Γ)
    (hΓ_Ω : Γ (cycVec ω) = cycVec ω)
    (hΓ_Q11 : Γ.comp Q₁₁ = -Q₁₁) (hΓ_Q1m1 : Γ.comp Q₁m₁ = -Q₁m₁)
    (hΓ_O : Γ.comp (ω.gnsStarAlgHom (s₁ + star s₁)) =
      -((ω.gnsStarAlgHom (s₁ + star s₁)).comp Γ))
    (hQ11_sa : IsSelfAdjoint Q₁₁) (hQ1m1_sa : IsSelfAdjoint Q₁m₁)
    (hQ11_norm : ‖Q₁₁‖ ≤ 1) (hQ1m1_norm : ‖Q₁m₁‖ ≤ 1) (hQ11_Ω : Q₁₁ (cycVec ω) = 0)
    (hQ00_spec : ∀ ξ : ω.GNS, ⟪cycVec ω, Q₀₀ ξ⟫_ℂ = ⟪cycVec ω, ξ⟫_ℂ)
    (hU1 : (star U).comp U = 1) (hU2 : U.comp (star U) = 1)
    (hCu_leib : C_u.comp (star U) + U.comp C_u = 0)
    (hCu_comm : (R_D.comp C_u).comp R_D = U.comp R_D - R_D.comp U)
    (hCuStar_comm : (R_D.comp C_u).comp R_D = (star U).comp R_D - R_D.comp (star U))
    (hΦ₀_sa : IsSelfAdjoint Φ₀) (hΓ_Φ₀ : Γ.comp Φ₀ = -(Φ₀.comp Γ))
    (hQ00_Φ₀ : Q₀₀ (Φ₀ (cycVec ω)) = 0)
    (hΦ₀_split : Φ₀ (cycVec ω) = Q₁₁ (Φ₀ (cycVec ω)) + Q₁m₁ (Φ₀ (cycVec ω)))
    (hRD_Φ₀ : R_D (Φ₀ (cycVec ω)) = ((μ₁₁ : ℝ) : ℂ) • Φ₀ (cycVec ω))
    (hQ11_Φ₀_ne : Q₁₁ (Φ₀ (cycVec ω)) ≠ 0) (hQ1m1_Φ₀_ne : Q₁m₁ (Φ₀ (cycVec ω)) ≠ 0)
    (hmu11_pos : 0 < μ₁₁)
    (hvev_pos : 0 < (⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re)
    (hA₀_sa : IsSelfAdjoint A₀) (hΓ_A₀ : Γ.comp A₀ = A₀.comp Γ)
    (hc₀_pos : 0 < -(⟪cycVec ω, A₀ (cycVec ω)⟫_ℂ).re)
    (hc₁_pos : 0 < -(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
      A₀ (cycVec ω)⟫_ℂ).re)
    (hμ1_pos : 0 < μ₁)
    (hRD_vdiag : R_D (ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)) =
      ((μ₁ : ℝ) : ℂ) • ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω))
    (hv_diag_orth : ⟪cycVec ω,
      ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)⟫_ℂ = 0)
    (hvdiag_norm_le :
      ‖ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)‖ ≤ 1)
    (hc₂_pos : 0 < (⟪ω.gnsStarAlgHom
        (s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω),
      A₀ (cycVec ω)⟫_ℂ).re)
    (hμ2_pos : 0 < μ₂)
    (hRD_D2 : R_D (ω.gnsStarAlgHom
        (s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω)) =
      ((μ₂ : ℝ) : ℂ) • ω.gnsStarAlgHom
        (s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω))
    (hD2_orth : ⟪cycVec ω, ω.gnsStarAlgHom
        (s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω)⟫_ℂ = 0)
    (hD2_norm : ‖ω.gnsStarAlgHom
        (s₁ * (s₁ * star s₁) * star s₁ - ω (s₁ * star s₁) • (s₁ * star s₁)) (cycVec ω)‖ ≤ 1) :
    let Ω : ω.GNS := cycVec ω
    let ip : ω.GNS → ω.GNS → ℂ := fun x y ↦ ⟪x, y⟫_ℂ
    let ev : ω.GNS → A → ℂ := fun v a ↦ (ip v v)⁻¹ * ip v (ω.gnsStarAlgHom a v)
    let fl : (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) :=
      fun R B ↦ R.comp (Ring.inverse (1 + B.comp R))
    ∃ (s_v : A) (A' M R_A Φ M_tot R_tot : ω.GNS →L[ℂ] ω.GNS)
      (M_higgs_pos M_higgs_neg R_higgs_pos R_higgs_neg R_tot_neg : ω.GNS →L[ℂ] ω.GNS),
      IsSelfAdjoint A' ∧ Γ.comp A' = A'.comp Γ ∧
      M.comp (1 + A'.comp R_D) = 1 ∧ (1 + A'.comp R_D).comp M = 1 ∧
      R_A = fl R_D A' ∧
      R_A = R_D.comp M ∧ 1 < ‖R_A Ω‖ ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A').comp R_A) ∧ R_A - R_D = -((R_A.comp A').comp R_D) ∧
      (ip Ω (A' Ω)).re < 0 ∧ ‖R_D‖ < ‖R_A‖ ∧
      fl R_D ((U.comp A').comp (star U) + U.comp C_u) = (U.comp R_A).comp (star U) ∧
      ‖fl R_D ((U.comp A').comp (star U) + U.comp C_u)‖ = ‖R_A‖ ∧
      Γ.comp R_A = R_A.comp Γ ∧ Q₁₁ (R_A Ω) = 0 ∧ Q₁m₁ (R_A Ω) = 0 ∧
      ω (s₁ + star s₁) = 0 ∧
      ev (R_A Ω) (s₁ + star s₁) = 0 ∧
      ev (R_A Ω) 1 = 1 ∧
      (ω (s₁ * star s₁)).re < (ev (R_A Ω) (s₁ * star s₁)).re ∧
      (ev (R_A Ω) (s₁ * star s₁)).re < (ev (R_A Ω) (s₂ * star s₂)).re ∧
      (ev (R_A Ω) (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
      0 < (ev (R_A Ω) (s₁ * (s₁ * star s₁) * star s₁)).re ∧
      (ev (R_A Ω) (s₁ * (s₁ * star s₁) * star s₁)).re <
        (ω (s₁ * star s₁)).re * (ev (R_A Ω) (s₁ * star s₁)).re ∧
      IsSelfAdjoint Φ ∧ Γ.comp Φ = -(Φ.comp Γ) ∧
      Q₀₀ (Φ Ω) = 0 ∧ Φ Ω = Q₁₁ (Φ Ω) + Q₁m₁ (Φ Ω) ∧ Q₁₁ (Φ Ω) ≠ 0 ∧ Q₁m₁ (Φ Ω) ≠ 0 ∧
      M_tot.comp (1 + (A' + Φ).comp R_D) = 1 ∧ (1 + (A' + Φ).comp R_D).comp M_tot = 1 ∧
      R_tot = fl R_D (A' + Φ) ∧
      R_tot = R_D.comp M_tot ∧ 1 < ‖R_tot Ω‖ ∧
      IsSelfAdjoint R_tot ∧ Function.Injective R_tot ∧
      R_tot - R_D = -((R_D.comp (A' + Φ)).comp R_tot) ∧
      R_tot - R_D = -((R_tot.comp (A' + Φ)).comp R_D) ∧
      R_tot - R_A = -((R_A.comp Φ).comp R_tot) ∧
      R_tot - R_A = -((R_tot.comp Φ).comp R_A) ∧
      fl R_D ((U.comp (A' + Φ)).comp (star U) + U.comp C_u) = (U.comp R_tot).comp (star U) ∧
      ‖fl R_D ((U.comp (A' + Φ)).comp (star U) + U.comp C_u)‖ = ‖R_tot‖ ∧
      Q₁₁ (R_tot Ω) ≠ 0 ∧ Q₁m₁ (R_tot Ω) ≠ 0 ∧ R_tot ≠ R_A ∧ R_tot ≠ R_D ∧ ‖R_D‖ < ‖R_tot‖ ∧
      ev (R_tot Ω) 1 = 1 ∧
      (ω (s₁ * star s₁)).re < (ev (R_tot Ω) (s₁ * star s₁)).re ∧
      (ev (R_tot Ω) (s₁ * star s₁)).re < (ev (R_tot Ω) (s₂ * star s₂)).re ∧
      (ev (R_tot Ω) (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
      0 < (ev (R_tot Ω) (s₁ + star s₁)).re ∧
      (‖R_A - R_D‖ ≤ 1 / 16 ∧ ‖A'‖ ≤ 1 / 16 ∧
        ‖R_tot - R_D‖ ≤ 1 / 16 ∧ ‖A' + Φ‖ ≤ 1 / 16 ∧
        320 * ‖A'‖ ^ 2 < μ₁ * (-(ip (ω.gnsStarAlgHom
          (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) Ω) (A' Ω)).re) ∧
        320 * ‖A' + Φ‖ ^ 2 < μ₁ * (-(ip (ω.gnsStarAlgHom
          (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) Ω) (A' Ω)).re)) ∧
      (s_v ≠ 0 ∧
        M_higgs_pos.comp (1 + Φ.comp R_D) = 1 ∧ (1 + Φ.comp R_D).comp M_higgs_pos = 1 ∧
        M_higgs_neg.comp (1 + (-Φ).comp R_D) = 1 ∧ (1 + (-Φ).comp R_D).comp M_higgs_neg = 1 ∧
        R_higgs_pos = fl R_D Φ ∧ R_higgs_neg = fl R_D (-Φ) ∧
        IsSelfAdjoint R_higgs_pos ∧ Function.Injective R_higgs_pos ∧
        IsSelfAdjoint R_higgs_neg ∧ Function.Injective R_higgs_neg ∧
        (Γ.comp R_higgs_pos).comp Γ = R_higgs_neg ∧
        ‖R_higgs_pos Ω‖ * ‖R_higgs_pos Ω‖ = 1 + ‖s_v‖ ∧
        ‖R_higgs_neg Ω‖ * ‖R_higgs_neg Ω‖ = 1 + ‖s_v‖ ∧
        ev (R_higgs_pos Ω) 1 = 1 ∧ ev (R_higgs_neg Ω) 1 = 1 ∧
        ev (R_higgs_pos Ω) (s₁ + star s₁) = -ev (R_higgs_neg Ω) (s₁ + star s₁) ∧
        0 < (ev (R_higgs_pos Ω) (s₁ + star s₁)).re ∧
        (ev (R_higgs_neg Ω) (s₁ + star s₁)).re < 0 ∧
        R_tot_neg = fl R_D (A' - Φ) ∧
        (Γ.comp R_tot).comp Γ = R_tot_neg ∧
        ev (R_tot Ω) (s₁ + star s₁) = -ev (R_tot_neg Ω) (s₁ + star s₁) ∧
        (∀ c : A, ‖c‖ ≤ 1 →
          let Φ_c := (ω.gnsStarAlgHom (((‖c‖ : ℝ) : ℂ) • (1 : A))).comp Φ
          ∃ M_p M_m : ω.GNS →L[ℂ] ω.GNS,
            Γ.comp Φ_c = -(Φ_c.comp Γ) ∧
            M_p.comp (1 + Φ_c.comp R_D) = 1 ∧ (1 + Φ_c.comp R_D).comp M_p = 1 ∧
            M_m.comp (1 + (-Φ_c).comp R_D) = 1 ∧ (1 + (-Φ_c).comp R_D).comp M_m = 1 ∧
            (Γ.comp (fl R_D Φ_c)).comp Γ = fl R_D (-Φ_c) ∧
            ‖fl R_D (-Φ_c) Ω‖ = ‖fl R_D Φ_c Ω‖ ∧
            ev (fl R_D Φ_c Ω) (s₁ + star s₁) = -ev (fl R_D (-Φ_c) Ω) (s₁ + star s₁)) ∧
        (∀ s_v' : A, s_v' ≠ 0 → ‖s_v'‖ ≤ ‖s_v‖ →
          ∃ Φ_v M_p M_m : ω.GNS →L[ℂ] ω.GNS,
            IsSelfAdjoint Φ_v ∧ Γ.comp Φ_v = -(Φ_v.comp Γ) ∧
            Q₀₀ (Φ_v Ω) = 0 ∧ Φ_v Ω = Q₁₁ (Φ_v Ω) + Q₁m₁ (Φ_v Ω) ∧
            Q₁₁ (Φ_v Ω) ≠ 0 ∧ Q₁m₁ (Φ_v Ω) ≠ 0 ∧
            M_p.comp (1 + Φ_v.comp R_D) = 1 ∧ (1 + Φ_v.comp R_D).comp M_p = 1 ∧
            M_m.comp (1 + (-Φ_v).comp R_D) = 1 ∧ (1 + (-Φ_v).comp R_D).comp M_m = 1 ∧
            (Γ.comp (fl R_D Φ_v)).comp Γ = fl R_D (-Φ_v) ∧
            ‖fl R_D Φ_v Ω‖ * ‖fl R_D Φ_v Ω‖ = 1 + ‖s_v'‖ ∧
            ‖fl R_D (-Φ_v) Ω‖ * ‖fl R_D (-Φ_v) Ω‖ = 1 + ‖s_v'‖ ∧
            ev (fl R_D Φ_v Ω) (s₁ + star s₁) = -ev (fl R_D (-Φ_v) Ω) (s₁ + star s₁) ∧
            0 < (ev (fl R_D Φ_v Ω) (s₁ + star s₁)).re ∧
            (ev (fl R_D (-Φ_v) Ω) (s₁ + star s₁)).re < 0)) := by
  let η₁ : ℝ :=
    min (μ₁₁ * min ‖Q₁₁ (Φ₀ (cycVec ω))‖ ‖Q₁m₁ (Φ₀ (cycVec ω))‖ / (6 * (‖Φ₀‖ + 1)))
      ((⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re /
        (28 * (‖Φ₀‖ + 1)))
  let η : ℝ :=
    min η₁ (min (1 / 32)
      (μ₁ * (-(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
        A₀ (cycVec ω)⟫_ℂ).re) / (1280 * (‖A₀‖ + 1))))
  have hKA_pos : 0 < ‖A₀‖ + 1 := by linarith [norm_nonneg A₀]
  have hη_pos : 0 < η := by
    dsimp only [η, η₁]
    have h1' : 0 < min ‖Q₁₁ (Φ₀ (cycVec ω))‖ ‖Q₁m₁ (Φ₀ (cycVec ω))‖ :=
      lt_min (norm_pos_iff.mpr hQ11_Φ₀_ne) (norm_pos_iff.mpr hQ1m1_Φ₀_ne)
    have h2' : 0 < ‖Φ₀‖ + 1 := by linarith [norm_nonneg Φ₀]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by norm_num) (by positivity))
  have hη_le1 : η ≤ η₁ := min_le_left _ _
  have hη_le32 : η ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_vdiag : 640 * η * (‖A₀‖ + 1) <
      μ₁ * (-(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
        A₀ (cycVec ω)⟫_ℂ).re) := by
    have hle : η ≤ μ₁ * (-(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
        A₀ (cycVec ω)⟫_ℂ).re) / (1280 * (‖A₀‖ + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ 640 * (‖A₀‖ + 1) by positivity)
    have heq : μ₁ * (-(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
        A₀ (cycVec ω)⟫_ℂ).re) / (1280 * (‖A₀‖ + 1)) * (640 * (‖A₀‖ + 1)) =
        μ₁ * (-(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
          A₀ (cycVec ω)⟫_ℂ).re) / 2 := by field_simp [hKA_pos.ne']; ring
    have hpos : 0 < μ₁ * (-(⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
        A₀ (cycVec ω)⟫_ℂ).re) := mul_pos hμ1_pos hc₁_pos
    linarith only [hmul, heq, hpos]
  refine (thetaHiggsGaugeStep h1 hsum hω1 hw1_pos hw1_lt_w2 hw2_lt1 hωc11 hRD_sa hRD_inj hRD_Ω
      hRD_norm hΓ_sa hΓ_sq hΓ_RD hΓ_Ω hΓ_Q11 hΓ_Q1m1 hΓ_O hQ11_sa hQ1m1_sa hU1 hU2 hCu_leib
      hCu_comm hCuStar_comm hA₀_sa hΓ_A₀ hc₀_pos hc₁_pos hμ1_pos hRD_vdiag hv_diag_orth
      hvdiag_norm_le hc₂_pos hμ2_pos hRD_D2 hD2_orth hD2_norm hη_pos hη_vdiag).elim fun A' hg ↦
    hg.elim fun M hg ↦ hg.elim fun R_A hg ↦ ?_
  have hA_sa := hg.1
  have hΓ_A' := hg.2.1
  have hML := hg.2.2.1
  have hMR := hg.2.2.2.1
  have hRA_eq := hg.2.2.2.2.1
  have hRA_comp := hg.2.2.2.2.2.1
  have hRAΩ_gt1 := hg.2.2.2.2.2.2.1
  have hRA_le2 := hg.2.2.2.2.2.2.2.1
  have hRA_close := hg.2.2.2.2.2.2.2.2.1
  have hvA_close := hg.2.2.2.2.2.2.2.2.2.1
  have hg := hg.2.2.2.2.2.2.2.2.2.2
  have hRA_sa := hg.1
  have hRA_inj := hg.2.1
  have hres_r := hg.2.2.1
  have hres_l := hg.2.2.2.1
  have hAvac := hg.2.2.2.2.1
  have hRD_lt_RA := hg.2.2.2.2.2.1
  have hgaugeA1 := hg.2.2.2.2.2.2.1
  have hgaugeA2 := hg.2.2.2.2.2.2.2.1
  have hΓ_RA := hg.2.2.2.2.2.2.2.2.1
  have hQ11_vA := hg.2.2.2.2.2.2.2.2.2.1
  have hQ1m1_vA := hg.2.2.2.2.2.2.2.2.2.2.1
  have hg := hg.2.2.2.2.2.2.2.2.2.2.2
  have hω_odd_inner := hg.1
  have hodd_vA := hg.2.1
  have hω_odd0 := hg.2.2.1
  have hψA_odd0 := hg.2.2.2.1
  have hψA1 := hg.2.2.2.2.1
  have hψA_p1_gt := hg.2.2.2.2.2.1
  have hψA_p1_lt_p2 := hg.2.2.2.2.2.2.1
  have hψA_p2_lt := hg.2.2.2.2.2.2.2.1
  have hψA_P11_pos := hg.2.2.2.2.2.2.2.2.1
  have hψA_P11_lt := hg.2.2.2.2.2.2.2.2.2.1
  have hA'_le_eta := hg.2.2.2.2.2.2.2.2.2.2.1
  have hA'_vdiag1280 := hg.2.2.2.2.2.2.2.2.2.2.2
  have hA'_pos : 0 < ‖A'‖ := norm_pos_iff.mpr fun h0 ↦ by
    dsimp only at hAvac
    rw [h0, zero_apply, inner_zero_right, Complex.zero_re] at hAvac; exact lt_irrefl 0 hAvac
  refine (thetaHiggsSSBStep h1 hsum hω1 hRD_sa hRD_inj hRD_Ω hRD_norm hΓ_sa hΓ_sq hΓ_RD hΓ_Ω hΓ_O
      hQ11_norm hQ1m1_norm hQ11_Ω hQ00_spec hU1 hU2 hCu_leib hCu_comm hCuStar_comm hΦ₀_sa hΓ_Φ₀
      hQ00_Φ₀ hΦ₀_split hRD_Φ₀ hQ11_Φ₀_ne hQ1m1_Φ₀_ne hmu11_pos hvev_pos hA_sa hΓ_A' hA'_pos hML
      hMR hRA_eq hRA_sa hRA_inj hRA_le2 hRAΩ_gt1 (hRA_close.trans hη_le1) (hvA_close.trans hη_le1)
      hQ11_vA hQ1m1_vA hω_odd_inner hodd_vA hψA_p1_gt hψA_p1_lt_p2).elim fun s_v hs ↦
    hs.elim fun Φ hs ↦ hs.elim fun M_tot hs ↦
    hs.elim fun R_tot hs ↦ hs.elim fun M_higgs_pos hs ↦ hs.elim fun M_higgs_neg hs ↦
    hs.elim fun R_higgs_pos hs ↦ hs.elim fun R_higgs_neg hs ↦ hs.elim fun R_tot_neg hs ↦ ?_
  have ht := hs.1
  have hssb := hs.2
  have hΦ_sa := ht.1
  have hΓ_Φ := ht.2.1
  have hQ00_Φ := ht.2.2.1
  have hΦ_split := ht.2.2.2.1
  have hQ11_Φ_ne := ht.2.2.2.2.1
  have hQ1m1_Φ_ne := ht.2.2.2.2.2.1
  have ht := ht.2.2.2.2.2.2
  have hMtot_L := ht.1
  have hMtot_R := ht.2.1
  have hRtot_eq := ht.2.2.1
  have hRtot_comp := ht.2.2.2.1
  have hRtotΩ_gt1 := ht.2.2.2.2.1
  have hRtot_sa := ht.2.2.2.2.2.1
  have hRtot_inj := ht.2.2.2.2.2.2.1
  have hresD_r := ht.2.2.2.2.2.2.2.1
  have hresD_l := ht.2.2.2.2.2.2.2.2.1
  have hresA_r := ht.2.2.2.2.2.2.2.2.2.1
  have hresA_l := ht.2.2.2.2.2.2.2.2.2.2.1
  have ht := ht.2.2.2.2.2.2.2.2.2.2.2
  have hgaugeTot1 := ht.1
  have hgaugeTot2 := ht.2.1
  have hQ11_tot_ne := ht.2.2.1
  have hQ1m1_tot_ne := ht.2.2.2.1
  have hRtot_ne_RA := ht.2.2.2.2.1
  have hRtot_ne_RD := ht.2.2.2.2.2.1
  have hRD_lt_Rtot := ht.2.2.2.2.2.2.1
  have hψtot1 := ht.2.2.2.2.2.2.2.1
  have hψtot_p1_gt := ht.2.2.2.2.2.2.2.2.1
  have hψtot_p1_lt_p2 := ht.2.2.2.2.2.2.2.2.2.1
  have hψtot_p2_lt := ht.2.2.2.2.2.2.2.2.2.2.1
  have hvev_tot_pos := ht.2.2.2.2.2.2.2.2.2.2.2.1
  have hΦ_le256 := ht.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΦ_le_A' := ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRtot_diff_RA := ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hRA_diff16 : ‖R_A - R_D‖ ≤ 1 / 16 := by linarith only [hRA_close, hη_le32]
  have hA'_le16 : ‖A'‖ ≤ 1 / 16 := by linarith only [hA'_le_eta, hη_le32]
  have hRtot_diff16 : ‖R_tot - R_D‖ ≤ 1 / 16 := by
    have hsplit : R_tot - R_D = (R_tot - R_A) + (R_A - R_D) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith only [hRtot_diff_RA, hRA_close, hη_le32])
  have hAF_le2A' : ‖A' + Φ‖ ≤ 2 * ‖A'‖ := (norm_add_le A' Φ).trans (by linarith only [hΦ_le_A'])
  have hAF_le16 : ‖A' + Φ‖ ≤ 1 / 16 := by linarith only [hAF_le2A', hA'_le_eta, hη_le32]
  have hA'_vdiag320 : 320 * ‖A'‖ ^ 2 < μ₁ * (-(⟪ω.gnsStarAlgHom
      (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω), A' (cycVec ω)⟫_ℂ).re) := by
    nlinarith only [hA'_vdiag1280, sq_nonneg ‖A'‖]
  have hAF_vdiag320 : 320 * ‖A' + Φ‖ ^ 2 < μ₁ * (-(⟪ω.gnsStarAlgHom
      (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω), A' (cycVec ω)⟫_ℂ).re) := by
    have hsq : ‖A' + Φ‖ ^ 2 ≤ (2 * ‖A'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAF_le2A' 2
    nlinarith only [hsq, hA'_vdiag1280]
  exact ⟨s_v, A', M, R_A, Φ, M_tot, R_tot,
    M_higgs_pos, M_higgs_neg, R_higgs_pos, R_higgs_neg, R_tot_neg,
    hA_sa, hΓ_A', hML, hMR, hRA_eq, hRA_comp, hRAΩ_gt1, hRA_sa, hRA_inj, hres_r, hres_l,
    hAvac, hRD_lt_RA, hgaugeA1, hgaugeA2, hΓ_RA, hQ11_vA, hQ1m1_vA, hω_odd0, hψA_odd0,
    hψA1, hψA_p1_gt, hψA_p1_lt_p2, hψA_p2_lt, hψA_P11_pos, hψA_P11_lt,
    hΦ_sa, hΓ_Φ, hQ00_Φ, hΦ_split, hQ11_Φ_ne, hQ1m1_Φ_ne,
    hMtot_L, hMtot_R, hRtot_eq, hRtot_comp, hRtotΩ_gt1, hRtot_sa, hRtot_inj,
    hresD_r, hresD_l, hresA_r, hresA_l, hgaugeTot1, hgaugeTot2,
    hQ11_tot_ne, hQ1m1_tot_ne, hRtot_ne_RA, hRtot_ne_RD, hRD_lt_Rtot,
    hψtot1, hψtot_p1_gt, hψtot_p1_lt_p2, hψtot_p2_lt, hvev_tot_pos,
    ⟨hRA_diff16, hA'_le16, hRtot_diff16, hAF_le16, hA'_vdiag320, hAF_vdiag320⟩, hssb⟩

private def FullGNSHiggsHeatProp (s₁ s₂ : A) (ω : A →ₚ[ℂ] ℂ) : Prop :=
  let Ω : ω.GNS := (ω.toPreGNS (1 : A) : ω.GNS)
  let ip : ω.GNS → ω.GNS → ℂ := fun x y ↦ ⟪x, y⟫_ℂ
  let ev : ω.GNS → A → ℂ := fun v a ↦ (ip v v)⁻¹ * ip v (ω.gnsStarAlgHom a v)
  let fl : (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) :=
    fun R B ↦ R.comp (Ring.inverse (1 + B.comp R))
  let hk : A → (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) :=
    fun s R ↦ cfc (fun x : ℝ ↦ (x * x⁻¹) * NormedSpace.exp (‖s‖ * (1 - (x * x)⁻¹))) R
  ∃ (u X Y s_v : A)
    (Q₀₀ Q₁₁ Q₁m₁ R_D Γ U : ω.GNS →L[ℂ] ω.GNS)
    (C_s₁ C_s₂ C_s₁Star C_s₂Star C_u C_X C_Y : ω.GNS →L[ℂ] ω.GNS)
    (A' M R_A Φ M_tot R_tot : ω.GNS →L[ℂ] ω.GNS)
    (M_higgs_pos M_higgs_neg R_higgs_pos R_higgs_neg R_tot_neg : ω.GNS →L[ℂ] ω.GNS),
    IsSelfAdjoint R_D ∧ Function.Injective R_D ∧ ¬ Function.Surjective R_D ∧
    R_D Ω = Ω ∧ ‖R_D‖ = 1 ∧
    IsSelfAdjoint Γ ∧ Γ.comp Γ = 1 ∧ Γ.comp R_D = R_D.comp Γ ∧ Γ Ω = Ω ∧
    Γ.comp Q₁₁ = -Q₁₁ ∧ Γ.comp Q₁m₁ = -Q₁m₁ ∧
    Γ.comp (ω.gnsStarAlgHom (s₁ + star s₁)) = -((ω.gnsStarAlgHom (s₁ + star s₁)).comp Γ) ∧
    (R_D.comp C_s₁).comp R_D = -(R_D.comp (ω.gnsStarAlgHom s₁) - (ω.gnsStarAlgHom s₁).comp R_D) ∧
    (R_D.comp C_s₂).comp R_D = -(R_D.comp (ω.gnsStarAlgHom s₂) - (ω.gnsStarAlgHom s₂).comp R_D) ∧
    (R_D.comp C_s₁Star).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star s₁)) - (ω.gnsStarAlgHom (star s₁)).comp R_D) ∧
    (R_D.comp C_s₂Star).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star s₂)) - (ω.gnsStarAlgHom (star s₂)).comp R_D) ∧
    C_s₁Star = -star C_s₁ ∧ C_s₂Star = -star C_s₂ ∧
    u = s₁ * star s₂ + s₂ * star s₁ ∧ star u = u ∧ u * u = 1 ∧
    U = ω.gnsStarAlgHom u ∧ (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
    (R_D.comp C_u).comp R_D = -(R_D.comp U - U.comp R_D) ∧
    fl R_D (U.comp C_u) = (U.comp R_D).comp (star U) ∧
    ‖fl R_D (U.comp C_u)‖ = ‖R_D‖ ∧
    X = s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁ ∧
    Y = Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁) ∧
    IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
    (R_D.comp C_X).comp R_D = -(R_D.comp (ω.gnsStarAlgHom X) - (ω.gnsStarAlgHom X).comp R_D) ∧
    (R_D.comp C_Y).comp R_D = -(R_D.comp (ω.gnsStarAlgHom Y) - (ω.gnsStarAlgHom Y).comp R_D) ∧
    IsSelfAdjoint A' ∧ Γ.comp A' = A'.comp Γ ∧
    M.comp (1 + A'.comp R_D) = 1 ∧ (1 + A'.comp R_D).comp M = 1 ∧
    R_A = fl R_D A' ∧
    IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
    R_A - R_D = -((R_D.comp A').comp R_A) ∧ R_A - R_D = -((R_A.comp A').comp R_D) ∧
    (ip Ω (A' Ω)).re < 0 ∧ ‖R_D‖ < ‖R_A‖ ∧
    fl R_D ((U.comp A').comp (star U) + U.comp C_u) = (U.comp R_A).comp (star U) ∧
    ‖fl R_D ((U.comp A').comp (star U) + U.comp C_u)‖ = ‖R_A‖ ∧
    Γ.comp R_A = R_A.comp Γ ∧ Q₁₁ (R_A Ω) = 0 ∧ Q₁m₁ (R_A Ω) = 0 ∧
    ω (s₁ + star s₁) = 0 ∧
    ev (R_A Ω) (s₁ + star s₁) = 0 ∧
    ev (R_A Ω) 1 = 1 ∧
    (ω (s₁ * star s₁)).re < (ev (R_A Ω) (s₁ * star s₁)).re ∧
    (ev (R_A Ω) (s₁ * star s₁)).re < (ev (R_A Ω) (s₂ * star s₂)).re ∧
    (ev (R_A Ω) (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
    0 < (ev (R_A Ω) (s₁ * (s₁ * star s₁) * star s₁)).re ∧
    (ev (R_A Ω) (s₁ * (s₁ * star s₁) * star s₁)).re <
      (ω (s₁ * star s₁)).re * (ev (R_A Ω) (s₁ * star s₁)).re ∧
    IsSelfAdjoint Φ ∧ Γ.comp Φ = -(Φ.comp Γ) ∧
    Q₀₀ (Φ Ω) = 0 ∧ Φ Ω = Q₁₁ (Φ Ω) + Q₁m₁ (Φ Ω) ∧ Q₁₁ (Φ Ω) ≠ 0 ∧ Q₁m₁ (Φ Ω) ≠ 0 ∧
    M_tot.comp (1 + (A' + Φ).comp R_D) = 1 ∧ (1 + (A' + Φ).comp R_D).comp M_tot = 1 ∧
    R_tot = fl R_D (A' + Φ) ∧
    IsSelfAdjoint R_tot ∧ Function.Injective R_tot ∧
    R_tot - R_D = -((R_D.comp (A' + Φ)).comp R_tot) ∧
    R_tot - R_D = -((R_tot.comp (A' + Φ)).comp R_D) ∧
    R_tot - R_A = -((R_A.comp Φ).comp R_tot) ∧
    R_tot - R_A = -((R_tot.comp Φ).comp R_A) ∧
    fl R_D ((U.comp (A' + Φ)).comp (star U) + U.comp C_u) = (U.comp R_tot).comp (star U) ∧
    ‖fl R_D ((U.comp (A' + Φ)).comp (star U) + U.comp C_u)‖ = ‖R_tot‖ ∧
    Q₁₁ (R_tot Ω) ≠ 0 ∧ Q₁m₁ (R_tot Ω) ≠ 0 ∧ R_tot ≠ R_A ∧ R_tot ≠ R_D ∧ ‖R_D‖ < ‖R_tot‖ ∧
    ev (R_tot Ω) 1 = 1 ∧
    (ω (s₁ * star s₁)).re < (ev (R_tot Ω) (s₁ * star s₁)).re ∧
    (ev (R_tot Ω) (s₁ * star s₁)).re < (ev (R_tot Ω) (s₂ * star s₂)).re ∧
    (ev (R_tot Ω) (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
    0 < (ev (R_tot Ω) (s₁ + star s₁)).re ∧
    ((star R_A).comp R_A = ((star M).comp (R_D.comp R_D)).comp M ∧
      (∀ v : ω.GNS, (ip v (((star R_A).comp R_A) v)).re ≤
        (‖M‖ * ‖M‖) * (ip v ((R_D.comp R_D) v)).re) ∧
      (star R_tot).comp R_tot = ((star M_tot).comp (R_D.comp R_D)).comp M_tot ∧
      (∀ v : ω.GNS, (ip v (((star R_tot).comp R_tot) v)).re ≤
        (‖M_tot‖ * ‖M_tot‖) * (ip v ((R_D.comp R_D) v)).re)) ∧
    (s_v ≠ 0 ∧
      M_higgs_pos.comp (1 + Φ.comp R_D) = 1 ∧ (1 + Φ.comp R_D).comp M_higgs_pos = 1 ∧
      M_higgs_neg.comp (1 + (-Φ).comp R_D) = 1 ∧ (1 + (-Φ).comp R_D).comp M_higgs_neg = 1 ∧
      R_higgs_pos = fl R_D Φ ∧ R_higgs_neg = fl R_D (-Φ) ∧
      IsSelfAdjoint R_higgs_pos ∧ Function.Injective R_higgs_pos ∧
      IsSelfAdjoint R_higgs_neg ∧ Function.Injective R_higgs_neg ∧
      (Γ.comp R_higgs_pos).comp Γ = R_higgs_neg ∧
      ‖R_higgs_pos Ω‖ * ‖R_higgs_pos Ω‖ = 1 + ‖s_v‖ ∧
      ‖R_higgs_neg Ω‖ * ‖R_higgs_neg Ω‖ = 1 + ‖s_v‖ ∧
      ev (R_higgs_pos Ω) 1 = 1 ∧ ev (R_higgs_neg Ω) 1 = 1 ∧
      ev (R_higgs_pos Ω) (s₁ + star s₁) = -ev (R_higgs_neg Ω) (s₁ + star s₁) ∧
      0 < (ev (R_higgs_pos Ω) (s₁ + star s₁)).re ∧
      (ev (R_higgs_neg Ω) (s₁ + star s₁)).re < 0 ∧
      R_tot_neg = fl R_D (A' - Φ) ∧
      (Γ.comp R_tot).comp Γ = R_tot_neg ∧
      ev (R_tot Ω) (s₁ + star s₁) = -ev (R_tot_neg Ω) (s₁ + star s₁) ∧
      (∀ c : A, ‖c‖ ≤ 1 →
        let Φ_c := (ω.gnsStarAlgHom (((‖c‖ : ℝ) : ℂ) • (1 : A))).comp Φ
        ∃ M_p M_m : ω.GNS →L[ℂ] ω.GNS,
          Γ.comp Φ_c = -(Φ_c.comp Γ) ∧
          M_p.comp (1 + Φ_c.comp R_D) = 1 ∧ (1 + Φ_c.comp R_D).comp M_p = 1 ∧
          M_m.comp (1 + (-Φ_c).comp R_D) = 1 ∧ (1 + (-Φ_c).comp R_D).comp M_m = 1 ∧
          (Γ.comp (fl R_D Φ_c)).comp Γ = fl R_D (-Φ_c) ∧
          ‖fl R_D (-Φ_c) Ω‖ = ‖fl R_D Φ_c Ω‖ ∧
          ev (fl R_D Φ_c Ω) (s₁ + star s₁) = -ev (fl R_D (-Φ_c) Ω) (s₁ + star s₁)) ∧
      (∀ s_v' : A, s_v' ≠ 0 → ‖s_v'‖ ≤ ‖s_v‖ →
        ∃ Φ_v M_p M_m : ω.GNS →L[ℂ] ω.GNS,
          IsSelfAdjoint Φ_v ∧ Γ.comp Φ_v = -(Φ_v.comp Γ) ∧
          Q₀₀ (Φ_v Ω) = 0 ∧ Φ_v Ω = Q₁₁ (Φ_v Ω) + Q₁m₁ (Φ_v Ω) ∧
          Q₁₁ (Φ_v Ω) ≠ 0 ∧ Q₁m₁ (Φ_v Ω) ≠ 0 ∧
          M_p.comp (1 + Φ_v.comp R_D) = 1 ∧ (1 + Φ_v.comp R_D).comp M_p = 1 ∧
          M_m.comp (1 + (-Φ_v).comp R_D) = 1 ∧ (1 + (-Φ_v).comp R_D).comp M_m = 1 ∧
          (Γ.comp (fl R_D Φ_v)).comp Γ = fl R_D (-Φ_v) ∧
          ‖fl R_D Φ_v Ω‖ * ‖fl R_D Φ_v Ω‖ = 1 + ‖s_v'‖ ∧
          ‖fl R_D (-Φ_v) Ω‖ * ‖fl R_D (-Φ_v) Ω‖ = 1 + ‖s_v'‖ ∧
          ev (fl R_D Φ_v Ω) (s₁ + star s₁) = -ev (fl R_D (-Φ_v) Ω) (s₁ + star s₁) ∧
          0 < (ev (fl R_D Φ_v Ω) (s₁ + star s₁)).re ∧
          (ev (fl R_D (-Φ_v) Ω) (s₁ + star s₁)).re < 0)) ∧
    (∃ s₀ : A, s₀ ≠ 0 ∧
      ∀ s : A, s ≠ 0 →
        let H_t := hk s R_D
        let H_pg := hk s (fl R_D (U.comp C_u))
        let H_A := hk s R_A
        let H_tot := hk s R_tot
        let H_Au := hk s (fl R_D ((U.comp A').comp (star U) + U.comp C_u))
        let H_totu := hk s (fl R_D ((U.comp (A' + Φ)).comp (star U) + U.comp C_u))
        ∃ τ_t τ_pg τ_A τ_tot τ_A_true τ_Au_true τ_tot_true τ_totu_true : A →ₚ[ℂ] ℂ,
          IsSelfAdjoint H_t ∧ IsSelfAdjoint H_pg ∧ IsSelfAdjoint H_A ∧ IsSelfAdjoint H_tot ∧
          (∀ v : ω.GNS, 0 ≤ (ip v (H_t v)).re) ∧
          (∀ v : ω.GNS, 0 ≤ (ip v (H_pg v)).re) ∧
          (∀ v : ω.GNS, 0 ≤ (ip v (H_A v)).re) ∧
          (∀ v : ω.GNS, 0 ≤ (ip v (H_tot v)).re) ∧
          H_pg = (U.comp H_t).comp (star U) ∧
          ‖H_pg‖ = ‖H_t‖ ∧ ‖H_t‖ = 1 ∧
          ‖H_A‖ = NormedSpace.exp (‖s‖ * (1 - (‖R_A‖ * ‖R_A‖)⁻¹)) ∧
          ‖H_t‖ < ‖H_A‖ ∧
          ‖H_tot‖ = NormedSpace.exp (‖s‖ * (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹)) ∧
          ‖H_t‖ < ‖H_tot‖ ∧
          H_Au = (U.comp H_A).comp (star U) ∧
          H_totu = (U.comp H_tot).comp (star U) ∧
          (∀ a : A, τ_pg a = τ_t (star u * a * u)) ∧
          τ_pg 1 = τ_t 1 ∧
          1 < (τ_t 1).re ∧
          (∀ a : A, 0 ≤ a → (ω a).re ≤ (τ_t a).re) ∧
          (∀ v : ω.GNS, (ip v (H_t v)).re ≤ (τ_t 1).re * (ip v v).re) ∧
          (∀ v : ω.GNS, (ip v (H_pg v)).re ≤ (τ_pg 1).re * (ip v v).re) ∧
          1 < (τ_A 1).re ∧ 1 < (τ_tot 1).re ∧
          (∀ a : A, 0 ≤ a → (ev (R_A Ω) a).re ≤ (τ_A a).re) ∧
          (∀ a : A, 0 ≤ a → (ev (R_tot Ω) a).re ≤ (τ_tot a).re) ∧
          (∀ v : ω.GNS, 0 ≤ (ip v (((star M).comp (H_t.comp M)) v)).re ∧
            (ip v (((star M).comp (H_t.comp M)) v)).re ≤ (τ_A 1).re * (ip v v).re) ∧
          (∀ v : ω.GNS, 0 ≤ (ip v (((star M_tot).comp (H_t.comp M_tot)) v)).re ∧
            (ip v (((star M_tot).comp (H_t.comp M_tot)) v)).re ≤ (τ_tot 1).re * (ip v v).re) ∧
          (1 < (τ_A_true 1).re ∧ 1 < (τ_tot_true 1).re ∧
            ‖H_A‖ ≤ (τ_A_true 1).re ∧ ‖H_tot‖ ≤ (τ_tot_true 1).re ∧
            (∀ a : A, τ_Au_true a = τ_A_true (star u * a * u)) ∧
            τ_Au_true 1 = τ_A_true 1 ∧
            (∀ a : A, τ_totu_true a = τ_tot_true (star u * a * u)) ∧
            τ_totu_true 1 = τ_tot_true 1 ∧
            (∀ v : ω.GNS, (ip v (H_A v)).re ≤ (τ_A_true 1).re * (ip v v).re) ∧
            (∀ v : ω.GNS, (ip v (H_Au v)).re ≤ (τ_Au_true 1).re * (ip v v).re) ∧
            (∀ v : ω.GNS, (ip v (H_tot v)).re ≤ (τ_tot_true 1).re * (ip v v).re) ∧
            (∀ v : ω.GNS, (ip v (H_totu v)).re ≤ (τ_totu_true 1).re * (ip v v).re) ∧
            (∀ (a : A) (v : ω.GNS),
              (ip (ω.gnsStarAlgHom a v) (H_A (ω.gnsStarAlgHom a v))).re ≤
                (τ_A_true (a * star a)).re * (ip v v).re) ∧
            (∀ (a : A) (v : ω.GNS),
              (ip (ω.gnsStarAlgHom a v) (H_Au (ω.gnsStarAlgHom a v))).re ≤
                (τ_Au_true (a * star a)).re * (ip v v).re) ∧
            (∀ (a : A) (v : ω.GNS),
              (ip (ω.gnsStarAlgHom a v) (H_tot (ω.gnsStarAlgHom a v))).re ≤
                (τ_tot_true (a * star a)).re * (ip v v).re) ∧
            (∀ (a : A) (v : ω.GNS),
              (ip (ω.gnsStarAlgHom a v) (H_totu (ω.gnsStarAlgHom a v))).re ≤
                (τ_totu_true (a * star a)).re * (ip v v).re) ∧
            (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
              (ip (ω.gnsStarAlgHom a Ω) (H_A (ω.gnsStarAlgHom a Ω)) +
                ip (ω.gnsStarAlgHom b Ω) (H_A (ω.gnsStarAlgHom b Ω))).re ≤ (τ_A_true 1).re) ∧
            (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
              (ip (ω.gnsStarAlgHom a Ω) (H_tot (ω.gnsStarAlgHom a Ω)) +
                ip (ω.gnsStarAlgHom b Ω) (H_tot (ω.gnsStarAlgHom b Ω))).re ≤ (τ_tot_true 1).re)) ∧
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
            (∀ τ' : A →ₚ[ℂ] ℂ,
              (∀ v : ω.GNS, (ip v (H_A v)).re ≤ (τ' 1).re * (ip v v).re) →
              (τ_t 1).re < (τ' 1).re) ∧
            (∀ τ' : A →ₚ[ℂ] ℂ,
              (∀ v : ω.GNS, (ip v (H_tot v)).re ≤ (τ' 1).re * (ip v v).re) →
              (τ_t 1).re < (τ' 1).re)))

private theorem thetaVDiag_inner_odd_zero {s₁ : A} {ω : A →ₚ[ℂ] ℂ}
    {Γ Φ : ω.GNS →L[ℂ] ω.GNS}
    (hΓ_sa : IsSelfAdjoint Γ) (hΓ_sq : Γ.comp Γ = 1) (hΓ_Ω : Γ (cycVec ω) = cycVec ω)
    (hΓ_s1 : Γ.comp (ω.gnsStarAlgHom s₁) = -((ω.gnsStarAlgHom s₁).comp Γ))
    (hΓ_s1s : Γ.comp (ω.gnsStarAlgHom (star s₁)) = -((ω.gnsStarAlgHom (star s₁)).comp Γ))
    (hΓ_Φ : Γ.comp Φ = -(Φ.comp Γ)) :
    ⟪ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω),
      Φ (cycVec ω)⟫_ℂ = 0 := by
  have hP1_comm : Γ.comp (ω.gnsStarAlgHom (s₁ * star s₁)) =
      (ω.gnsStarAlgHom (s₁ * star s₁)).comp Γ := by
    change Γ * ω.gnsStarAlgHom (s₁ * star s₁) = ω.gnsStarAlgHom (s₁ * star s₁) * Γ
    change Γ * ω.gnsStarAlgHom s₁ = -(ω.gnsStarAlgHom s₁ * Γ) at hΓ_s1
    change Γ * ω.gnsStarAlgHom (star s₁) = -(ω.gnsStarAlgHom (star s₁) * Γ) at hΓ_s1s
    rw [map_mul, ← mul_assoc, hΓ_s1, neg_mul, mul_assoc, hΓ_s1s, mul_neg, neg_neg, mul_assoc]
  have hΓ_vdiag :
      Γ (ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)) =
        ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω) := by
    have hD1_comm : Γ.comp (ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A))) =
        (ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A))).comp Γ := by
      rw [map_sub, map_smul, map_one, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hP1_comm]
      ext ξ; simp
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (cycVec ω)) hD1_comm
    simpa only [ContinuousLinearMap.comp_apply, hΓ_Ω] using h
  let v_diag := ω.gnsStarAlgHom (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω)
  have h1' : ⟪v_diag, Φ (cycVec ω)⟫_ℂ = -⟪v_diag, Φ (cycVec ω)⟫_ℂ := by
    calc ⟪v_diag, Φ (cycVec ω)⟫_ℂ = ⟪Γ v_diag, Φ (Γ (cycVec ω))⟫_ℂ := by rw [hΓ_vdiag, hΓ_Ω]
      _ = ⟪v_diag, (Γ.comp Φ).comp Γ (cycVec ω)⟫_ℂ := by
            change ⟪Γ v_diag, _⟫_ℂ = ⟪v_diag, Γ _⟫_ℂ
            exact (sa_inner_right hΓ_sa v_diag _).symm
      _ = -⟪v_diag, Φ (cycVec ω)⟫_ℂ := by
            rw [hΓ_Φ, ContinuousLinearMap.neg_comp, neg_apply, inner_neg_right]
            change -⟪v_diag, Φ (Γ (Γ (cycVec ω)))⟫_ℂ = _
            have hsq : Γ (Γ (cycVec ω)) = cycVec ω := by
              have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (cycVec ω)) hΓ_sq
              simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using h
            rw [hsq]
  have h2' := sub_eq_zero.mpr h1'
  rw [sub_neg_eq_add, ← two_mul] at h2'
  exact (mul_eq_zero.mp h2').resolve_left two_ne_zero

private theorem fullGNSHiggsHeatProp_holds [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hw2_lt1 : (ω (s₂ * star s₂)).re < 1)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (hωc12 : ∀ y : A, ω (s₁ * y * star s₂) = 0)
    (hωc21 : ∀ y : A, ω (s₂ * y * star s₁) = 0)
    (hωL1 : ∀ y : A, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁))
    (hωL2 : ∀ y : A, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂)) :
    FullGNSHiggsHeatProp s₁ s₂ ω := by
  have hK : ThetaKMS s₁ s₂ ω :=
    ⟨h1, h2, hsum, hω1, hw1_pos, hw1_lt_w2, hw2_lt1, hωc11, hωc22, hωc12, hωc21, hωL1, hωL2⟩
  obtain ⟨Q₀₀, hQ00_eq⟩ : ∃ Q : ω.GNS →L[ℂ] ω.GNS, Q = thetaQ s₁ s₂ ω 0 0 := ⟨_, rfl⟩
  obtain ⟨Q₁₁, hQ11_eq⟩ : ∃ Q : ω.GNS →L[ℂ] ω.GNS, Q = thetaQ s₁ s₂ ω 1 1 := ⟨_, rfl⟩
  obtain ⟨Q₁m₁, hQ1m1_eq⟩ : ∃ Q : ω.GNS →L[ℂ] ω.GNS, Q = thetaQ s₁ s₂ ω 1 (-1) := ⟨_, rfl⟩
  obtain ⟨R_D, hRD_eq⟩ : ∃ R : ω.GNS →L[ℂ] ω.GNS, R = thetaResolvent hK := ⟨_, rfl⟩
  have hRD_sa : IsSelfAdjoint R_D := by rw [hRD_eq]; exact thetaResolvent_sa hK
  have hRD_inj : Function.Injective R_D := by rw [hRD_eq]; exact thetaResolvent_inj hK hgen
  have hRD_not_surj : ¬ Function.Surjective R_D := by rw [hRD_eq]; exact thetaResolvent_not_surj hK
  have hRD_Ω : R_D (cycVec ω) = cycVec ω := by rw [hRD_eq]; exact thetaResolvent_cycVec hK
  have hRD_norm : ‖R_D‖ = 1 := by rw [hRD_eq]; exact thetaResolvent_norm hK
  rcases thetaDiracComm_sgen_exists hK hgen false with ⟨C_s₁, hCs₁_id, _⟩
  rcases thetaDiracComm_sgen_exists hK hgen true with ⟨C_s₂, hCs₂_id, _⟩
  rw [← hRD_eq] at hCs₁_id hCs₂_id
  change (R_D.comp C_s₁).comp R_D = -(R_D.comp (ω.gnsStarAlgHom s₁) - (ω.gnsStarAlgHom s₁).comp R_D)
    at hCs₁_id
  change (R_D.comp C_s₂).comp R_D = -(R_D.comp (ω.gnsStarAlgHom s₂) - (ω.gnsStarAlgHom s₂).comp R_D)
    at hCs₂_id
  obtain ⟨C_s₁Star, hCs1s_eq⟩ : ∃ C : ω.GNS →L[ℂ] ω.GNS, C = -star C_s₁ := ⟨_, rfl⟩
  obtain ⟨C_s₂Star, hCs2s_eq⟩ : ∃ C : ω.GNS →L[ℂ] ω.GNS, C = -star C_s₂ := ⟨_, rfl⟩
  have hCs₁Star_id : (R_D.comp C_s₁Star).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star s₁)) - (ω.gnsStarAlgHom (star s₁)).comp R_D) := by
    rw [hCs1s_eq]; exact gns_rcomm_star ω hRD_sa hCs₁_id
  have hCs₂Star_id : (R_D.comp C_s₂Star).comp R_D =
      -(R_D.comp (ω.gnsStarAlgHom (star s₂)) - (ω.gnsStarAlgHom (star s₂)).comp R_D) := by
    rw [hCs2s_eq]; exact gns_rcomm_star ω hRD_sa hCs₂_id
  rcases thetaGrading_exists hK hgen with
    ⟨Γ, hΓ_sa, hΓ_sq, hΓ_RD, hΓ_Ω, hΓ_Q, hΓ_sgen, hΓ_star_sgen⟩
  rw [← hRD_eq] at hΓ_RD
  have hΓ_Q11 : Γ.comp Q₁₁ = -Q₁₁ := by
    rw [hQ11_eq]; have h := hΓ_Q 1 1 (by decide)
    have hs : thetaGradeSign 1 = -1 := by
      dsimp only [thetaGradeSign]; exact ite_eq_right (by decide)
    rwa [hs, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
  have hΓ_Q1m1 : Γ.comp Q₁m₁ = -Q₁m₁ := by
    rw [hQ1m1_eq]; have h := hΓ_Q 1 (-1) (by decide)
    have hs : thetaGradeSign (-1) = -1 := by
      dsimp only [thetaGradeSign]; exact ite_eq_right (by decide)
    rwa [hs, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
  have hΓ_O : Γ.comp (ω.gnsStarAlgHom (s₁ + star s₁)) =
      -((ω.gnsStarAlgHom (s₁ + star s₁)).comp Γ) := by
    have hs1 : Γ.comp (ω.gnsStarAlgHom s₁) = -((ω.gnsStarAlgHom s₁).comp Γ) := hΓ_sgen false
    have hs1s : Γ.comp (ω.gnsStarAlgHom (star s₁)) = -((ω.gnsStarAlgHom (star s₁)).comp Γ) :=
      hΓ_star_sgen false
    rw [map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hs1, hs1s, neg_add]
  rcases thetaHiggsForm_props hK (by rwa [← hRD_eq]) (by rwa [← hRD_eq]) hΓ_sgen hΓ_star_sgen
      (by rwa [← hRD_eq]) (by rwa [← hRD_eq]) with
    ⟨hΦ₀_sa, hΓ_Φ₀, hQ00_Φ₀, _, _, hΦ₀_split, hRD_Φ₀, hQ11_Φ₀_ne, hQ1m1_Φ₀_ne, hvev_eq⟩
  obtain ⟨Φ₀, hΦ₀_eq⟩ : ∃ Φ₀ : ω.GNS →L[ℂ] ω.GNS, Φ₀ = (C_s₁Star - C_s₁) + (C_s₂Star - C_s₂) :=
    ⟨_, rfl⟩
  simp only [← hCs1s_eq, ← hCs2s_eq, ← hΦ₀_eq] at hΦ₀_sa hΓ_Φ₀ hQ00_Φ₀ hΦ₀_split hRD_Φ₀
  simp only [← hCs1s_eq, ← hCs2s_eq, ← hΦ₀_eq] at hQ11_Φ₀_ne hQ1m1_Φ₀_ne hvev_eq
  simp only [← hRD_eq, ← hQ00_eq, ← hQ11_eq, ← hQ1m1_eq] at hQ00_Φ₀ hΦ₀_split hRD_Φ₀
  simp only [← hRD_eq, ← hQ11_eq, ← hQ1m1_eq] at hQ11_Φ₀_ne hQ1m1_Φ₀_ne hvev_eq
  have hmu11_pos : 0 < thetaMu 1 1 := thetaMu_pos 1 1
  have hmu11_lt1 : thetaMu 1 1 < 1 := by
    have hsq : thetaMu 1 1 * thetaMu 1 1 = (3 : ℝ)⁻¹ := by
      dsimp only [thetaMu, thetaLam]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, hmu11_pos]
  have hvev_pos :
      0 < (⟪ω.gnsStarAlgHom (s₁ + star s₁) (cycVec ω), -(R_D (Φ₀ (cycVec ω)))⟫_ℂ).re := by
    rw [hvev_eq]; exact mul_pos (by linarith only [hmu11_lt1]) (lt_trans hw1_pos hw1_lt_w2)
  rcases fluctPureGauge h1 h2 hsum hRD_sa hRD_inj hCs₁_id hCs₂_id hCs₁Star_id hCs₂Star_id with
    ⟨C_u, hu_star, hu_sq, hU1, hU2, hCu_leib, hCu_id, hCu_comm, hCuStar_comm, hpg1, hpg2⟩
  rcases thetaDepth2Setup hK (by rwa [← hRD_eq]) (by rwa [← hRD_eq]) hΓ_sgen hΓ_star_sgen
      (by rwa [← hRD_eq]) (by rwa [← hRD_eq]) with
    ⟨C_X, C_Y, A₀, μ₁, μ₂, hX_sa, hY_sa, hC_X, hC_Y, hA₀_sa, hΓ_A₀, hc₀_pos, hc₁_pos, hμ1_pos,
      hRD_vdiag, hv_diag_orth, hvdiag_norm_le, hc₂_pos, hμ2_pos, hRD_D2, hD2_orth, hD2_norm⟩
  rw [← hRD_eq] at hC_X hC_Y hRD_vdiag hRD_D2
  have hQ11_sa : IsSelfAdjoint Q₁₁ := by rw [hQ11_eq]; exact thetaQ_sa s₁ s₂ ω 1 1
  have hQ1m1_sa : IsSelfAdjoint Q₁m₁ := by rw [hQ1m1_eq]; exact thetaQ_sa s₁ s₂ ω 1 (-1)
  have hQ11_norm : ‖Q₁₁‖ ≤ 1 := by
    rw [hQ11_eq]; exact (thetaQ_norm hK (n := 1) (k := 1) (by decide)).le
  have hQ1m1_norm : ‖Q₁m₁‖ ≤ 1 := by
    rw [hQ1m1_eq]; exact (thetaQ_norm hK (n := 1) (k := -1) (by decide)).le
  have hQ11_Ω : Q₁₁ (cycVec ω) = 0 := by
    rw [hQ11_eq]
    have h0 : thetaQ s₁ s₂ ω 0 0 (cycVec ω) = cycVec ω := by
      rw [thetaQ00_eq, cycVec_inner_self ω hω1, one_smul]
    rw [← h0]
    have h := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ S (cycVec ω))
      (thetaQ_orth hK (n := 1) (k := 1) (n' := 0) (k' := 0) (by decide))
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using h
  have hQ00_spec : ∀ ξ : ω.GNS, ⟪cycVec ω, Q₀₀ ξ⟫_ℂ = ⟪cycVec ω, ξ⟫_ℂ := fun ξ ↦ by
    rw [hQ00_eq, thetaQ00_eq, inner_smul_right, cycVec_inner_self ω hω1, mul_one]
  rcases thetaHiggsPerturbations h1 hsum hω1 hw1_pos hw1_lt_w2 hw2_lt1 hωc11 hRD_sa hRD_inj hRD_Ω
      hRD_norm hΓ_sa hΓ_sq hΓ_RD hΓ_Ω hΓ_Q11 hΓ_Q1m1 hΓ_O hQ11_sa hQ1m1_sa hQ11_norm hQ1m1_norm
      hQ11_Ω hQ00_spec hU1 hU2 hCu_leib hCu_comm hCuStar_comm hΦ₀_sa hΓ_Φ₀ hQ00_Φ₀ hΦ₀_split hRD_Φ₀
      hQ11_Φ₀_ne hQ1m1_Φ₀_ne hmu11_pos hvev_pos hA₀_sa hΓ_A₀ hc₀_pos hc₁_pos hμ1_pos
      hRD_vdiag hv_diag_orth hvdiag_norm_le hc₂_pos hμ2_pos hRD_D2 hD2_orth hD2_norm with
    ⟨s_v, A', M, R_A, Φ, M_tot, R_tot, M_higgs_pos, M_higgs_neg, R_higgs_pos, R_higgs_neg,
      R_tot_neg, hp⟩
  rcases hp with ⟨hA_sa, hΓ_A', hML, hMR, hRA_eq, hRA_comp, hRAΩ_gt1, hRA_sa, hRA_inj,
    hres_r, hres_l, hp⟩
  rcases hp with ⟨hAvac, hRD_lt_RA, hgaugeA1, hgaugeA2, hΓ_RA, hQ11_vA, hQ1m1_vA, hω_odd0,
    hψA_odd0, hp⟩
  rcases hp with ⟨hψA1, hψA_p1_gt, hψA_p1_lt_p2, hψA_p2_lt, hψA_P11_pos, hψA_P11_lt, hp⟩
  rcases hp with ⟨hΦ_sa, hΓ_Φ, hQ00_Φ, hΦ_split, hQ11_Φ_ne, hQ1m1_Φ_ne, hp⟩
  rcases hp with ⟨hMtot_L, hMtot_R, hRtot_eq, hRtot_comp, hRtotΩ_gt1, hRtot_sa, hRtot_inj,
    hresD_r, hresD_l, hresA_r, hresA_l, hp⟩
  rcases hp with ⟨hgaugeTot1, hgaugeTot2, hQ11_tot_ne, hQ1m1_tot_ne, hRtot_ne_RA, hRtot_ne_RD,
    hRD_lt_Rtot, hψtot1, hψtot_p1_gt, hψtot_p1_lt_p2, hψtot_p2_lt, hvev_tot_pos, hpert_bds, hssb⟩
  rcases hpert_bds with ⟨hRA_diff16, hA'_le16, hRtot_diff16, hAF_le16, hA'_vdiag320, hAF_vdiag320'⟩
  have hvdiag_Φ := thetaVDiag_inner_odd_zero hΓ_sa hΓ_sq hΓ_Ω
    (by simpa [sgen] using hΓ_sgen false) (by simpa [sgen] using hΓ_star_sgen false) hΓ_Φ
  have hAF_vdiag320 : 320 * ‖A' + Φ‖ ^ 2 < μ₁ * (-(⟪ω.gnsStarAlgHom
      (s₁ * star s₁ - ω (s₁ * star s₁) • (1 : A)) (cycVec ω), (A' + Φ) (cycVec ω)⟫_ℂ).re) := by
    rw [add_apply, inner_add_right, hvdiag_Φ, add_zero]; exact hAF_vdiag320'
  have hsqA := fluct_sq_op_le hRD_sa hRA_comp hRA_sa
  have hsqTot := fluct_sq_op_le hRD_sa hRtot_comp hRtot_sa
  have hheat := thetaHeatActionResponse_at hK hgen hRD_eq hu_star hu_sq rfl hU1 hU2
    hpg1 hRA_comp hRA_sa hRAΩ_gt1 (by rwa [hRD_norm] at hRD_lt_RA) hres_r hRA_diff16 hA'_le16
    hRtot_comp hRtot_sa hRtotΩ_gt1 (by rwa [hRD_norm] at hRD_lt_Rtot) hresD_r hRtot_diff16
    hAF_le16 hμ1_pos hRD_vdiag hv_diag_orth hvdiag_norm_le hA'_vdiag320 hAF_vdiag320
    hgaugeA1 hgaugeTot1
  exact ⟨s₁ * star s₂ + s₂ * star s₁,
    s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁,
    Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁), s_v,
    Q₀₀, Q₁₁, Q₁m₁, R_D, Γ, ω.gnsStarAlgHom (s₁ * star s₂ + s₂ * star s₁),
    C_s₁, C_s₂, C_s₁Star, C_s₂Star, C_u, C_X, C_Y, A', M, R_A, Φ, M_tot, R_tot,
    M_higgs_pos, M_higgs_neg, R_higgs_pos, R_higgs_neg, R_tot_neg,
    hRD_sa, hRD_inj, hRD_not_surj, hRD_Ω, hRD_norm,
    hΓ_sa, hΓ_sq, hΓ_RD, hΓ_Ω, hΓ_Q11, hΓ_Q1m1, hΓ_O,
    hCs₁_id, hCs₂_id, hCs₁Star_id, hCs₂Star_id, hCs1s_eq, hCs2s_eq,
    rfl, hu_star, hu_sq, rfl, hU1, hU2, hCu_id, hpg1, hpg2,
    rfl, rfl, hX_sa, hY_sa, hC_X, hC_Y,
    hA_sa, hΓ_A', hML, hMR, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hAvac, hRD_lt_RA,
    hgaugeA1, hgaugeA2, hΓ_RA, hQ11_vA, hQ1m1_vA, hω_odd0, hψA_odd0,
    hψA1, hψA_p1_gt, hψA_p1_lt_p2, hψA_p2_lt, hψA_P11_pos, hψA_P11_lt,
    hΦ_sa, hΓ_Φ, hQ00_Φ, hΦ_split, hQ11_Φ_ne, hQ1m1_Φ_ne,
    hMtot_L, hMtot_R, hRtot_eq, hRtot_sa, hRtot_inj, hresD_r, hresD_l, hresA_r, hresA_l,
    hgaugeTot1, hgaugeTot2, hQ11_tot_ne, hQ1m1_tot_ne, hRtot_ne_RA, hRtot_ne_RD, hRD_lt_Rtot,
    hψtot1, hψtot_p1_gt, hψtot_p1_lt_p2, hψtot_p2_lt, hvev_tot_pos,
    ⟨hsqA.1, hsqA.2.2, hsqTot.1, hsqTot.2.2⟩, hssb, hheat⟩

/-- Unified `k = 0` gauge and `k = ±1` charged Higgs inner fluctuations, `ℤ₂`-invariant Higgs
spontaneous symmetry breaking, depth-2 non-equilibrium defect, and direct trace-class fluctuated
heat-kernel spectral-action response on the full-GNS `θ`-summable `(N, G)` spectral triple. -/
theorem exists_full_gns_higgs_and_heat_response [Nontrivial A] {s₁ s₂ : A} {ω : A →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set A)) = ⊤)
    (hω1 : ω 1 = 1)
    (hw1_pos : 0 < (ω (s₁ * star s₁)).re)
    (hw1_lt_w2 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re)
    (hw2_lt1 : (ω (s₂ * star s₂)).re < 1)
    (hωc11 : ∀ y : A, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y)
    (hωc22 : ∀ y : A, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y)
    (hωc12 : ∀ y : A, ω (s₁ * y * star s₂) = 0)
    (hωc21 : ∀ y : A, ω (s₂ * y * star s₁) = 0)
    (hωL1 : ∀ y : A, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁))
    (hωL2 : ∀ y : A, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂)) :
    let Ω : ω.GNS := (ω.toPreGNS (1 : A) : ω.GNS)
    let ip : ω.GNS → ω.GNS → ℂ := fun x y ↦ ⟪x, y⟫_ℂ
    let ev : ω.GNS → A → ℂ := fun v a ↦ (ip v v)⁻¹ * ip v (ω.gnsStarAlgHom a v)
    let fl : (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) :=
      fun R B ↦ R.comp (Ring.inverse (1 + B.comp R))
    let hk : A → (ω.GNS →L[ℂ] ω.GNS) → (ω.GNS →L[ℂ] ω.GNS) :=
      fun s R ↦ cfc (fun x : ℝ ↦ (x * x⁻¹) * NormedSpace.exp (‖s‖ * (1 - (x * x)⁻¹))) R
    ∃ (u X Y s_v : A)
      (Q₀₀ Q₁₁ Q₁m₁ R_D Γ U : ω.GNS →L[ℂ] ω.GNS)
      (C_s₁ C_s₂ C_s₁Star C_s₂Star C_u C_X C_Y : ω.GNS →L[ℂ] ω.GNS)
      (A' M R_A Φ M_tot R_tot : ω.GNS →L[ℂ] ω.GNS)
      (M_higgs_pos M_higgs_neg R_higgs_pos R_higgs_neg R_tot_neg : ω.GNS →L[ℂ] ω.GNS),
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧ ¬ Function.Surjective R_D ∧
      R_D Ω = Ω ∧ ‖R_D‖ = 1 ∧
      IsSelfAdjoint Γ ∧ Γ.comp Γ = 1 ∧ Γ.comp R_D = R_D.comp Γ ∧ Γ Ω = Ω ∧
      Γ.comp Q₁₁ = -Q₁₁ ∧ Γ.comp Q₁m₁ = -Q₁m₁ ∧
      Γ.comp (ω.gnsStarAlgHom (s₁ + star s₁)) = -((ω.gnsStarAlgHom (s₁ + star s₁)).comp Γ) ∧
      (R_D.comp C_s₁).comp R_D = -(R_D.comp (ω.gnsStarAlgHom s₁) - (ω.gnsStarAlgHom s₁).comp R_D) ∧
      (R_D.comp C_s₂).comp R_D = -(R_D.comp (ω.gnsStarAlgHom s₂) - (ω.gnsStarAlgHom s₂).comp R_D) ∧
      (R_D.comp C_s₁Star).comp R_D =
        -(R_D.comp (ω.gnsStarAlgHom (star s₁)) - (ω.gnsStarAlgHom (star s₁)).comp R_D) ∧
      (R_D.comp C_s₂Star).comp R_D =
        -(R_D.comp (ω.gnsStarAlgHom (star s₂)) - (ω.gnsStarAlgHom (star s₂)).comp R_D) ∧
      C_s₁Star = -star C_s₁ ∧ C_s₂Star = -star C_s₂ ∧
      u = s₁ * star s₂ + s₂ * star s₁ ∧ star u = u ∧ u * u = 1 ∧
      U = ω.gnsStarAlgHom u ∧ (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      (R_D.comp C_u).comp R_D = -(R_D.comp U - U.comp R_D) ∧
      fl R_D (U.comp C_u) = (U.comp R_D).comp (star U) ∧
      ‖fl R_D (U.comp C_u)‖ = ‖R_D‖ ∧
      X = s₁ * s₁ * star s₂ * star s₁ + s₁ * s₂ * star s₁ * star s₁ ∧
      Y = Complex.I • (s₁ * s₁ * star s₂ * star s₁ - s₁ * s₂ * star s₁ * star s₁) ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      (R_D.comp C_X).comp R_D = -(R_D.comp (ω.gnsStarAlgHom X) - (ω.gnsStarAlgHom X).comp R_D) ∧
      (R_D.comp C_Y).comp R_D = -(R_D.comp (ω.gnsStarAlgHom Y) - (ω.gnsStarAlgHom Y).comp R_D) ∧
      IsSelfAdjoint A' ∧ Γ.comp A' = A'.comp Γ ∧
      M.comp (1 + A'.comp R_D) = 1 ∧ (1 + A'.comp R_D).comp M = 1 ∧
      R_A = fl R_D A' ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A').comp R_A) ∧ R_A - R_D = -((R_A.comp A').comp R_D) ∧
      (ip Ω (A' Ω)).re < 0 ∧ ‖R_D‖ < ‖R_A‖ ∧
      fl R_D ((U.comp A').comp (star U) + U.comp C_u) = (U.comp R_A).comp (star U) ∧
      ‖fl R_D ((U.comp A').comp (star U) + U.comp C_u)‖ = ‖R_A‖ ∧
      Γ.comp R_A = R_A.comp Γ ∧ Q₁₁ (R_A Ω) = 0 ∧ Q₁m₁ (R_A Ω) = 0 ∧
      ω (s₁ + star s₁) = 0 ∧
      ev (R_A Ω) (s₁ + star s₁) = 0 ∧
      ev (R_A Ω) 1 = 1 ∧
      (ω (s₁ * star s₁)).re < (ev (R_A Ω) (s₁ * star s₁)).re ∧
      (ev (R_A Ω) (s₁ * star s₁)).re < (ev (R_A Ω) (s₂ * star s₂)).re ∧
      (ev (R_A Ω) (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
      0 < (ev (R_A Ω) (s₁ * (s₁ * star s₁) * star s₁)).re ∧
      (ev (R_A Ω) (s₁ * (s₁ * star s₁) * star s₁)).re <
        (ω (s₁ * star s₁)).re * (ev (R_A Ω) (s₁ * star s₁)).re ∧
      IsSelfAdjoint Φ ∧ Γ.comp Φ = -(Φ.comp Γ) ∧
      Q₀₀ (Φ Ω) = 0 ∧ Φ Ω = Q₁₁ (Φ Ω) + Q₁m₁ (Φ Ω) ∧ Q₁₁ (Φ Ω) ≠ 0 ∧ Q₁m₁ (Φ Ω) ≠ 0 ∧
      M_tot.comp (1 + (A' + Φ).comp R_D) = 1 ∧ (1 + (A' + Φ).comp R_D).comp M_tot = 1 ∧
      R_tot = fl R_D (A' + Φ) ∧
      IsSelfAdjoint R_tot ∧ Function.Injective R_tot ∧
      R_tot - R_D = -((R_D.comp (A' + Φ)).comp R_tot) ∧
      R_tot - R_D = -((R_tot.comp (A' + Φ)).comp R_D) ∧
      R_tot - R_A = -((R_A.comp Φ).comp R_tot) ∧
      R_tot - R_A = -((R_tot.comp Φ).comp R_A) ∧
      fl R_D ((U.comp (A' + Φ)).comp (star U) + U.comp C_u) = (U.comp R_tot).comp (star U) ∧
      ‖fl R_D ((U.comp (A' + Φ)).comp (star U) + U.comp C_u)‖ = ‖R_tot‖ ∧
      Q₁₁ (R_tot Ω) ≠ 0 ∧ Q₁m₁ (R_tot Ω) ≠ 0 ∧ R_tot ≠ R_A ∧ R_tot ≠ R_D ∧ ‖R_D‖ < ‖R_tot‖ ∧
      ev (R_tot Ω) 1 = 1 ∧
      (ω (s₁ * star s₁)).re < (ev (R_tot Ω) (s₁ * star s₁)).re ∧
      (ev (R_tot Ω) (s₁ * star s₁)).re < (ev (R_tot Ω) (s₂ * star s₂)).re ∧
      (ev (R_tot Ω) (s₂ * star s₂)).re < (ω (s₂ * star s₂)).re ∧
      0 < (ev (R_tot Ω) (s₁ + star s₁)).re ∧
      ((star R_A).comp R_A = ((star M).comp (R_D.comp R_D)).comp M ∧
        (∀ v : ω.GNS, (ip v (((star R_A).comp R_A) v)).re ≤
          (‖M‖ * ‖M‖) * (ip v ((R_D.comp R_D) v)).re) ∧
        (star R_tot).comp R_tot = ((star M_tot).comp (R_D.comp R_D)).comp M_tot ∧
        (∀ v : ω.GNS, (ip v (((star R_tot).comp R_tot) v)).re ≤
          (‖M_tot‖ * ‖M_tot‖) * (ip v ((R_D.comp R_D) v)).re)) ∧
      (s_v ≠ 0 ∧
        M_higgs_pos.comp (1 + Φ.comp R_D) = 1 ∧ (1 + Φ.comp R_D).comp M_higgs_pos = 1 ∧
        M_higgs_neg.comp (1 + (-Φ).comp R_D) = 1 ∧ (1 + (-Φ).comp R_D).comp M_higgs_neg = 1 ∧
        R_higgs_pos = fl R_D Φ ∧ R_higgs_neg = fl R_D (-Φ) ∧
        IsSelfAdjoint R_higgs_pos ∧ Function.Injective R_higgs_pos ∧
        IsSelfAdjoint R_higgs_neg ∧ Function.Injective R_higgs_neg ∧
        (Γ.comp R_higgs_pos).comp Γ = R_higgs_neg ∧
        ‖R_higgs_pos Ω‖ * ‖R_higgs_pos Ω‖ = 1 + ‖s_v‖ ∧
        ‖R_higgs_neg Ω‖ * ‖R_higgs_neg Ω‖ = 1 + ‖s_v‖ ∧
        ev (R_higgs_pos Ω) 1 = 1 ∧ ev (R_higgs_neg Ω) 1 = 1 ∧
        ev (R_higgs_pos Ω) (s₁ + star s₁) = -ev (R_higgs_neg Ω) (s₁ + star s₁) ∧
        0 < (ev (R_higgs_pos Ω) (s₁ + star s₁)).re ∧
        (ev (R_higgs_neg Ω) (s₁ + star s₁)).re < 0 ∧
        R_tot_neg = fl R_D (A' - Φ) ∧
        (Γ.comp R_tot).comp Γ = R_tot_neg ∧
        ev (R_tot Ω) (s₁ + star s₁) = -ev (R_tot_neg Ω) (s₁ + star s₁) ∧
        (∀ c : A, ‖c‖ ≤ 1 →
          let Φ_c := (ω.gnsStarAlgHom (((‖c‖ : ℝ) : ℂ) • (1 : A))).comp Φ
          ∃ M_p M_m : ω.GNS →L[ℂ] ω.GNS,
            Γ.comp Φ_c = -(Φ_c.comp Γ) ∧
            M_p.comp (1 + Φ_c.comp R_D) = 1 ∧ (1 + Φ_c.comp R_D).comp M_p = 1 ∧
            M_m.comp (1 + (-Φ_c).comp R_D) = 1 ∧ (1 + (-Φ_c).comp R_D).comp M_m = 1 ∧
            (Γ.comp (fl R_D Φ_c)).comp Γ = fl R_D (-Φ_c) ∧
            ‖fl R_D (-Φ_c) Ω‖ = ‖fl R_D Φ_c Ω‖ ∧
            ev (fl R_D Φ_c Ω) (s₁ + star s₁) = -ev (fl R_D (-Φ_c) Ω) (s₁ + star s₁)) ∧
        (∀ s_v' : A, s_v' ≠ 0 → ‖s_v'‖ ≤ ‖s_v‖ →
          ∃ Φ_v M_p M_m : ω.GNS →L[ℂ] ω.GNS,
            IsSelfAdjoint Φ_v ∧ Γ.comp Φ_v = -(Φ_v.comp Γ) ∧
            Q₀₀ (Φ_v Ω) = 0 ∧ Φ_v Ω = Q₁₁ (Φ_v Ω) + Q₁m₁ (Φ_v Ω) ∧
            Q₁₁ (Φ_v Ω) ≠ 0 ∧ Q₁m₁ (Φ_v Ω) ≠ 0 ∧
            M_p.comp (1 + Φ_v.comp R_D) = 1 ∧ (1 + Φ_v.comp R_D).comp M_p = 1 ∧
            M_m.comp (1 + (-Φ_v).comp R_D) = 1 ∧ (1 + (-Φ_v).comp R_D).comp M_m = 1 ∧
            (Γ.comp (fl R_D Φ_v)).comp Γ = fl R_D (-Φ_v) ∧
            ‖fl R_D Φ_v Ω‖ * ‖fl R_D Φ_v Ω‖ = 1 + ‖s_v'‖ ∧
            ‖fl R_D (-Φ_v) Ω‖ * ‖fl R_D (-Φ_v) Ω‖ = 1 + ‖s_v'‖ ∧
            ev (fl R_D Φ_v Ω) (s₁ + star s₁) = -ev (fl R_D (-Φ_v) Ω) (s₁ + star s₁) ∧
            0 < (ev (fl R_D Φ_v Ω) (s₁ + star s₁)).re ∧
            (ev (fl R_D (-Φ_v) Ω) (s₁ + star s₁)).re < 0)) ∧
      (∃ s₀ : A, s₀ ≠ 0 ∧
        ∀ s : A, s ≠ 0 →
          let H_t := hk s R_D
          let H_pg := hk s (fl R_D (U.comp C_u))
          let H_A := hk s R_A
          let H_tot := hk s R_tot
          let H_Au := hk s (fl R_D ((U.comp A').comp (star U) + U.comp C_u))
          let H_totu := hk s (fl R_D ((U.comp (A' + Φ)).comp (star U) + U.comp C_u))
          ∃ τ_t τ_pg τ_A τ_tot τ_A_true τ_Au_true τ_tot_true τ_totu_true : A →ₚ[ℂ] ℂ,
            IsSelfAdjoint H_t ∧ IsSelfAdjoint H_pg ∧ IsSelfAdjoint H_A ∧ IsSelfAdjoint H_tot ∧
            (∀ v : ω.GNS, 0 ≤ (ip v (H_t v)).re) ∧
            (∀ v : ω.GNS, 0 ≤ (ip v (H_pg v)).re) ∧
            (∀ v : ω.GNS, 0 ≤ (ip v (H_A v)).re) ∧
            (∀ v : ω.GNS, 0 ≤ (ip v (H_tot v)).re) ∧
            H_pg = (U.comp H_t).comp (star U) ∧
            ‖H_pg‖ = ‖H_t‖ ∧ ‖H_t‖ = 1 ∧
            ‖H_A‖ = NormedSpace.exp (‖s‖ * (1 - (‖R_A‖ * ‖R_A‖)⁻¹)) ∧
            ‖H_t‖ < ‖H_A‖ ∧
            ‖H_tot‖ = NormedSpace.exp (‖s‖ * (1 - (‖R_tot‖ * ‖R_tot‖)⁻¹)) ∧
            ‖H_t‖ < ‖H_tot‖ ∧
            H_Au = (U.comp H_A).comp (star U) ∧
            H_totu = (U.comp H_tot).comp (star U) ∧
            (∀ a : A, τ_pg a = τ_t (star u * a * u)) ∧
            τ_pg 1 = τ_t 1 ∧
            1 < (τ_t 1).re ∧
            (∀ a : A, 0 ≤ a → (ω a).re ≤ (τ_t a).re) ∧
            (∀ v : ω.GNS, (ip v (H_t v)).re ≤ (τ_t 1).re * (ip v v).re) ∧
            (∀ v : ω.GNS, (ip v (H_pg v)).re ≤ (τ_pg 1).re * (ip v v).re) ∧
            1 < (τ_A 1).re ∧ 1 < (τ_tot 1).re ∧
            (∀ a : A, 0 ≤ a → (ev (R_A Ω) a).re ≤ (τ_A a).re) ∧
            (∀ a : A, 0 ≤ a → (ev (R_tot Ω) a).re ≤ (τ_tot a).re) ∧
            (∀ v : ω.GNS, 0 ≤ (ip v (((star M).comp (H_t.comp M)) v)).re ∧
              (ip v (((star M).comp (H_t.comp M)) v)).re ≤ (τ_A 1).re * (ip v v).re) ∧
            (∀ v : ω.GNS, 0 ≤ (ip v (((star M_tot).comp (H_t.comp M_tot)) v)).re ∧
              (ip v (((star M_tot).comp (H_t.comp M_tot)) v)).re ≤ (τ_tot 1).re * (ip v v).re) ∧
            (1 < (τ_A_true 1).re ∧ 1 < (τ_tot_true 1).re ∧
              ‖H_A‖ ≤ (τ_A_true 1).re ∧ ‖H_tot‖ ≤ (τ_tot_true 1).re ∧
              (∀ a : A, τ_Au_true a = τ_A_true (star u * a * u)) ∧
              τ_Au_true 1 = τ_A_true 1 ∧
              (∀ a : A, τ_totu_true a = τ_tot_true (star u * a * u)) ∧
              τ_totu_true 1 = τ_tot_true 1 ∧
              (∀ v : ω.GNS, (ip v (H_A v)).re ≤ (τ_A_true 1).re * (ip v v).re) ∧
              (∀ v : ω.GNS, (ip v (H_Au v)).re ≤ (τ_Au_true 1).re * (ip v v).re) ∧
              (∀ v : ω.GNS, (ip v (H_tot v)).re ≤ (τ_tot_true 1).re * (ip v v).re) ∧
              (∀ v : ω.GNS, (ip v (H_totu v)).re ≤ (τ_totu_true 1).re * (ip v v).re) ∧
              (∀ (a : A) (v : ω.GNS),
                (ip (ω.gnsStarAlgHom a v) (H_A (ω.gnsStarAlgHom a v))).re ≤
                  (τ_A_true (a * star a)).re * (ip v v).re) ∧
              (∀ (a : A) (v : ω.GNS),
                (ip (ω.gnsStarAlgHom a v) (H_Au (ω.gnsStarAlgHom a v))).re ≤
                  (τ_Au_true (a * star a)).re * (ip v v).re) ∧
              (∀ (a : A) (v : ω.GNS),
                (ip (ω.gnsStarAlgHom a v) (H_tot (ω.gnsStarAlgHom a v))).re ≤
                  (τ_tot_true (a * star a)).re * (ip v v).re) ∧
              (∀ (a : A) (v : ω.GNS),
                (ip (ω.gnsStarAlgHom a v) (H_totu (ω.gnsStarAlgHom a v))).re ≤
                  (τ_totu_true (a * star a)).re * (ip v v).re) ∧
              (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
                (ip (ω.gnsStarAlgHom a Ω) (H_A (ω.gnsStarAlgHom a Ω)) +
                  ip (ω.gnsStarAlgHom b Ω) (H_A (ω.gnsStarAlgHom b Ω))).re ≤ (τ_A_true 1).re) ∧
              (∀ a b : A, ω (star a * a) = 1 → ω (star b * b) = 1 → ω (star a * b) = 0 →
                (ip (ω.gnsStarAlgHom a Ω) (H_tot (ω.gnsStarAlgHom a Ω)) +
                  ip (ω.gnsStarAlgHom b Ω) (H_tot (ω.gnsStarAlgHom b Ω))).re ≤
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
              (∀ τ' : A →ₚ[ℂ] ℂ,
                (∀ v : ω.GNS, (ip v (H_A v)).re ≤ (τ' 1).re * (ip v v).re) →
                (τ_t 1).re < (τ' 1).re) ∧
              (∀ τ' : A →ₚ[ℂ] ℂ,
                (∀ v : ω.GNS, (ip v (H_tot v)).re ≤ (τ' 1).re * (ip v v).re) →
                (τ_t 1).re < (τ' 1).re))) :=
  fullGNSHiggsHeatProp_holds h1 h2 hsum hgen hω1 hw1_pos hw1_lt_w2 hw2_lt1
    hωc11 hωc22 hωc12 hωc21 hωL1 hωL2

end FullGNSHiggsAndHeatActionEngine
