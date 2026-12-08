module

public import BoundedSystem.GNS
public import BoundedSystem.Projections
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
This module develops C⋆-algebraic state theory and derives faithful invariant states for any
`BoundedSystem`:

- Inner automorphisms `innerStarAlgEquiv`, continuity and hermiticity of positive linear functionals
  `ω : B.Alg →ₚ[ℂ] ℂ`, their closed centralizer `stateCentralizer ω`, positive square roots inside
  `stateCentralizer ω`, and Krylov–Bogoliubov invariant states.
- Existence and uniqueness of a Klein-4-invariant faithful normalized state `ω` with centralizer
  matrix units (`exists_symmetric_splitting_witness`), scale-covariant `M₂` factor
  (`exists_faithful_scale_covariant_matrix_factor`), nested and independent centralizer projections,
  and `exists_state`.
-/

@[expose] public section

open scoped ComplexOrder Topology InnerProductSpace
open Filter

universe u

section GeneralCStar

variable {B : BoundedSystem.{u}}

/-- Inner `*-automorphism` `a ↦ U * a * star U` induced by a unitary `U : B.Alg`. -/
def innerStarAlgEquiv {U : B.Alg} (hL : star U * U = 1) (hR : U * star U = 1) :
    B.Alg ≃⋆ₐ[ℂ] B.Alg where
  toFun a := U * a * star U
  invFun a := star U * a * U
  left_inv a := by
    calc star U * (U * a * star U) * U
        = (star U * U) * a * (star U * U) := by simp only [mul_assoc]
      _ = a := by rw [hL, one_mul, mul_one]
  right_inv a := by
    calc U * (star U * a * U) * star U
        = (U * star U) * a * (U * star U) := by simp only [mul_assoc]
      _ = a := by rw [hR, one_mul, mul_one]
  map_mul' a b := by
    calc U * (a * b) * star U
        = U * a * (star U * U) * b * star U := by rw [hL, mul_one]; simp only [mul_assoc]
      _ = (U * a * star U) * (U * b * star U) := by simp only [mul_assoc]
  map_add' a b := by rw [mul_add, add_mul]
  map_smul' c a := by simp only [mul_smul_comm, smul_mul_assoc]
  map_star' a := by simp only [star_mul, star_star, mul_assoc]

end GeneralCStar

section GeneralStates

variable {B : BoundedSystem.{u}}

/-- Nonnegativity of a positive linear functional on positive elements. -/
theorem posMap_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) {x : B.Alg} (hx : (0 : B.Alg) ≤ x) : (0 : ℂ) ≤ ω x := by
  simpa using ω.monotone' hx

/-- Every positive linear functional on a unital C⋆-algebra is hermitian. -/
theorem posMap_star (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : ω (star x) = star (ω x) := by
  have h1 := gns_expectation ω (star x)
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, gns_expectation] at h1
  exact h1.symm

/-- Continuous dual functional attached to any positive linear functional `ω : B.Alg →ₚ[ℂ] ℂ`. -/
noncomputable def posMapCLM (ω : B.Alg →ₚ[ℂ] ℂ) : StrongDual ℂ B.Alg :=
  LinearMap.mkContinuous ω.toLinearMap (ω 1).re fun x ↦ by
    change ‖ω x‖ ≤ (ω 1).re * ‖x‖
    rw [← gns_expectation ω x]
    calc
      ‖⟪gnsCyclicVector ω, ω.gnsStarAlgHom x (gnsCyclicVector ω)⟫_ℂ‖
        ≤ ‖gnsCyclicVector ω‖ * ‖ω.gnsStarAlgHom x (gnsCyclicVector ω)‖ := norm_inner_le_norm _ _
      _ ≤ ‖gnsCyclicVector ω‖ * (‖ω.gnsStarAlgHom x‖ * ‖gnsCyclicVector ω‖) :=
          mul_le_mul_of_nonneg_left ((ω.gnsStarAlgHom x).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖gnsCyclicVector ω‖ * (‖x‖ * ‖gnsCyclicVector ω‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom x)
              (norm_nonneg _))
            (norm_nonneg _)
      _ = (‖gnsCyclicVector ω‖ * ‖gnsCyclicVector ω‖) * ‖x‖ := by ring
      _ = (ω 1).re * ‖x‖ := by
          rw [gns_cyclicVector_norm, Real.mul_self_sqrt
            (Complex.le_def.mp (posMap_nonneg ω (by simp))).1]

@[simp]
theorem posMapCLM_apply (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : posMapCLM ω x = ω x :=
  rfl

theorem posMap_continuous (ω : B.Alg →ₚ[ℂ] ℂ) : Continuous ω :=
  (posMapCLM ω).continuous

private noncomputable def posMapOfCLM {φ : StrongDual ℂ B.Alg} (h1 : φ 1 = 1) (hnorm : ‖φ‖ ≤ 1) :
    B.Alg →ₚ[ℂ] ℂ where
  toLinearMap := φ.toLinearMap
  monotone' := by
    have h1ne : (1 : B.Alg) ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have : Nontrivial B.Alg := ⟨⟨1, 0, h1ne⟩⟩
    have hnorm_eq : ‖φ‖ = 1 := le_antisymm hnorm (by
      have h := φ.le_opNorm 1
      rw [h1, norm_one, norm_one, mul_one] at h
      exact h)
    exact ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
      (by rw [hnorm_eq, h1, Complex.ofReal_one])

/-- Any element odd under a `ω`-preserving `*-algebra` automorphism has zero expectation. -/
theorem posMap_eq_zero_of_aut_odd {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : pullbackPosMap Φ.toStarAlgHom ω = ω) {x : B.Alg} (hx : Φ x = -x) :
    ω x = 0 := by
  have h : ω (Φ x) = ω x := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hinv
  rw [hx, map_neg] at h
  have h2 : (2 : ℂ) * ω x = 0 := by
    rw [two_mul]
    calc
      ω x + ω x = -ω x + ω x := by rw [h]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The centralizer `*-subalgebra` `{ a : A | ∀ y : A, ω (a * y) = ω (y * a) }` of `ω`. -/
def stateCentralizer (ω : B.Alg →ₚ[ℂ] ℂ) : StarSubalgebra ℂ B.Alg where
  carrier := { a : B.Alg | ∀ y : B.Alg, ω (a * y) = ω (y * a) }
  mul_mem' := fun {u v} hu hv z ↦ by
    calc
      ω ((u * v) * z) = ω (u * (v * z)) := by rw [mul_assoc]
      _ = ω ((v * z) * u) := hu (v * z)
      _ = ω (v * (z * u)) := by rw [mul_assoc]
      _ = ω ((z * u) * v) := hv (z * u)
      _ = ω (z * (u * v)) := by rw [mul_assoc]
  one_mem' := fun z ↦ by rw [one_mul, mul_one]
  add_mem' := fun {u v} hu hv z ↦ by rw [add_mul, mul_add, map_add, map_add, hu z, hv z]
  zero_mem' := fun z ↦ by rw [zero_mul, mul_zero]
  algebraMap_mem' := fun c z ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  star_mem' := fun {u} hu z ↦ by
    have h := congrArg star (hu (star z))
    rw [← posMap_star ω, ← posMap_star ω, star_mul, star_mul, star_star] at h
    exact h.symm

theorem mem_stateCentralizer_iff {ω : B.Alg →ₚ[ℂ] ℂ} {a : B.Alg} :
    a ∈ stateCentralizer ω ↔ (posMapCLM ω).comp (adOp a) = 0 := by
  constructor
  · intro ha
    ext y
    change ω (a * y - y * a) = 0
    rw [map_sub, ha y, sub_self]
  · intro h y
    have hy := congrArg (fun f : StrongDual ℂ B.Alg ↦ f y) h
    change ω (a * y - y * a) = 0 at hy
    rw [map_sub] at hy
    exact sub_eq_zero.mp hy

/-- `stateCentralizer ω` is norm-closed inside `A`. -/
theorem stateCentralizer_closed (ω : B.Alg →ₚ[ℂ] ℂ) : IsClosed (stateCentralizer ω : Set B.Alg) :=
    by
  have heq : (stateCentralizer ω : Set B.Alg) =
      ⋂ z : B.Alg, { u : B.Alg | posMapCLM ω (u * z) = posMapCLM ω (z * u) } := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, posMapCLM_apply]
    rfl
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_eq
    ((posMapCLM ω).continuous.comp (continuous_id.mul continuous_const))
    ((posMapCLM ω).continuous.comp (continuous_const.mul continuous_id))

/-- The functional-calculus square root of a positive element of `stateCentralizer ω` is
self-adjoint, lies in `stateCentralizer ω`, and squares to `ρ`. -/
theorem exists_sqrt_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : (0 : B.Alg) ≤ ρ) :
    cfc Real.sqrt ρ ∈ stateCentralizer ω ∧ IsSelfAdjoint (cfc Real.sqrt ρ) ∧
      star (cfc Real.sqrt ρ) * cfc Real.sqrt ρ = ρ := by
  have : IsClosed (stateCentralizer ω : Set B.Alg) := stateCentralizer_closed ω
  have : IsSelfAdjoint ρ := IsSelfAdjoint.of_nonneg hρ
  refine ⟨cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) Real.sqrt hρ_cent, cfc_predicate Real.sqrt ρ, ?_⟩
  rw [(cfc_predicate Real.sqrt ρ).star_eq]
  rw [← cfc_mul Real.sqrt Real.sqrt ρ Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) ρ = cfc (id : ℝ → ℝ) ρ :=
    cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hρ hx)
  rw [hcongr, cfc_id ℝ ρ]

/-- Density-dressed positive linear functional `x ↦ ω (ρ * x)` for a positive centralizer
element `ρ ∈ stateCentralizer ω`. -/
noncomputable def densityState (ω : B.Alg →ₚ[ℂ] ℂ) {ρ : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : (0 : B.Alg) ≤ ρ) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun x ↦ ω (ρ * x)
      map_add' := fun x y ↦ by simp only [mul_add, map_add]
      map_smul' := fun c x ↦ by simp only [RingHom.id_apply, mul_smul_comm, map_smul] }
  monotone' := fun a b hab ↦ by
    have hsub : (0 : B.Alg) ≤ b - a := sub_nonneg.mpr hab
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hsub
    rcases hsub with ⟨s, hs⟩
    have hnn : (0 : ℂ) ≤ ω (ρ * (star s * s)) := by
      rcases exists_sqrt_mem_stateCentralizer hρ_cent hρ with ⟨hr_cent, hr_sa, hr_sq⟩
      set r := cfc Real.sqrt ρ
      have hcomm : ω (ρ * (star s * s)) = ω (star (s * r) * (s * r)) := by
        calc ω (ρ * (star s * s)) = ω ((r * r) * (star s * s)) := by rw [← hr_sq, hr_sa.star_eq]
          _ = ω (r * (r * (star s * s))) := by rw [mul_assoc]
          _ = ω ((r * (star s * s)) * r) := hr_cent _
          _ = ω (star r * (star s * s) * r) := by rw [hr_sa.star_eq, mul_assoc]
          _ = ω (star (s * r) * (s * r)) := by rw [star_mul]; simp only [mul_assoc]
      rw [hcomm]
      exact posMap_nonneg ω (star_mul_self_nonneg (s * r))
    have hdiff : ω (ρ * b) - ω (ρ * a) = ω (ρ * (star s * s)) := by
      rw [← hs, mul_sub, map_sub]
    exact sub_nonneg.mp (by rw [hdiff]; exact hnn)

/-- Krylov–Bogoliubov existence of a `Φ`-invariant normalized state for any unital contractive
positive linear map `Φ : B.Alg →ₚ[ℂ] B.Alg` represented by a contraction `M : B.Alg →L[ℂ] B.Alg`. -/
theorem exists_posMap_invariant_state {Φ : B.Alg →ₚ[ℂ] B.Alg} {M : B.Alg →L[ℂ] B.Alg}
    (hM_eq : M.toLinearMap = Φ.toLinearMap) (hΦ1 : Φ 1 = 1) (hM_le : ‖M‖ ≤ 1) :
    ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧ (posMapCLM ω).comp M = posMapCLM ω := by
  have hM_apply : ∀ x : B.Alg, M x = Φ x := fun x ↦
    congrArg (fun f : B.Alg →ₗ[ℂ] B.Alg ↦ f x) hM_eq
  have hM_one : M 1 = 1 := (hM_apply 1).trans hΦ1
  have hM_norm : ∀ x : B.Alg, ‖M x‖ ≤ ‖x‖ := fun x ↦
    (M.le_opNorm x).trans (by nlinarith [norm_nonneg x])
  have hM_pow : ∀ n : ℕ, ∀ x : B.Alg, ‖(M ^ n) x‖ ≤ ‖x‖ := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ']; exact (hM_norm _).trans (ih x)
  obtain ⟨g, hg_norm, hg_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hg1 : g 1 = 1 := by simpa using hg_one
  let cesaro : ℕ → StrongDual ℂ B.Alg := fun n ↦
    (((n + 1 : ℕ) : ℂ)⁻¹) • ∑ j ∈ Finset.range (n + 1), g.comp (M ^ j)
  have hcesaro_norm : ∀ n : ℕ, ‖cesaro n‖ ≤ ‖g‖ := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ ?_
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    simp only [cesaro, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum' : ‖∑ j ∈ Finset.range (n + 1), g ((M ^ j) x)‖ ≤
        ((n + 1 : ℕ) : ℝ) * (‖g‖ * ‖x‖) := by
      calc
        ‖∑ j ∈ Finset.range (n + 1), g ((M ^ j) x)‖
          ≤ ∑ j ∈ Finset.range (n + 1), ‖g ((M ^ j) x)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (n + 1), ‖g‖ * ‖x‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact (g.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hM_pow j x) (norm_nonneg g))
        _ = ((n + 1 : ℕ) : ℝ) * (‖g‖ * ‖x‖) := by simp
    calc
      ((n + 1 : ℕ) : ℝ)⁻¹ * ‖∑ j ∈ Finset.range (n + 1), g ((M ^ j) x)‖
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * (‖g‖ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left hsum' (inv_nonneg.mpr hn_pos.le)
      _ = ‖g‖ * ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hcesaro_diff : ∀ (n : ℕ) (x : B.Alg),
      ‖cesaro n (M x) - cesaro n x‖ ≤
        (2 * ‖g‖ * ‖x‖) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    intro n x
    have htele :
        (∑ j ∈ Finset.range (n + 1), g ((M ^ (j + 1)) x)) -
          (∑ j ∈ Finset.range (n + 1), g ((M ^ j) x)) =
        g ((M ^ (n + 1)) x) - g x := by
      simpa using Finset.sum_range_sub (fun j ↦ g ((M ^ j) x)) (n + 1)
    have hcomp : ∀ j : ℕ, (M ^ j) (M x) =
        (M ^ (j + 1)) x := fun j ↦ by rw [pow_succ]; rfl
    have heq : cesaro n (M x) - cesaro n x =
        (((n + 1 : ℕ) : ℂ)⁻¹) * (g ((M ^ (n + 1)) x) - g x) := by
      simp only [cesaro, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, hcomp, ← mul_sub, htele]
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
    have h1' : ‖g ((M ^ (n + 1)) x)‖ ≤ ‖g‖ * ‖x‖ :=
      (g.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hM_pow _ x) (norm_nonneg g))
    have hsub : ‖g ((M ^ (n + 1)) x) - g x‖ ≤ 2 * ‖g‖ * ‖x‖ := by
      calc
        ‖g ((M ^ (n + 1)) x) - g x‖
          ≤ ‖g ((M ^ (n + 1)) x)‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ ‖g‖ * ‖x‖ + ‖g‖ * ‖x‖ := add_le_add h1' (g.le_opNorm x)
        _ = 2 * ‖g‖ * ‖x‖ := by ring
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr (Nat.cast_nonneg _))
  let seq : ℕ → WeakDual ℂ B.Alg := fun n ↦ WeakDual.toStrongDual.symm (cesaro n)
  have hmem_ball : ∀ n : ℕ,
      seq n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ B.Alg) ‖g‖ := fun n ↦ by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, seq,
      LinearEquiv.apply_symm_apply]
    exact hcesaro_norm n
  have hcomp_ball :
      IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ B.Alg) ‖g‖) :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℂ B.Alg) ‖g‖
  obtain ⟨φ₀, hφ₀_ball, hcp⟩ :=
    hcomp_ball.exists_mapClusterPt (f := atTop)
      (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hmem_ball))
  let φ : StrongDual ℂ B.Alg := WeakDual.toStrongDual φ₀
  have hφ_norm : ‖φ‖ ≤ 1 := by
    have hle : ‖φ‖ ≤ ‖g‖ := by simpa [Metric.mem_closedBall, dist_zero_right, φ] using hφ₀_ball
    exact hle.trans hg_norm.le
  have hcluster_eval : ∀ (y : B.Alg) (c :
    ℂ), Tendsto (fun n ↦ cesaro n y) atTop (𝓝 c) → φ y = c := by
    intro y c htend
    have hcont : Continuous (fun ψ : WeakDual ℂ B.Alg ↦ ψ y) :=
      WeakBilin.eval_continuous (topDualPairing ℂ B.Alg) y
    have hcp_y : ClusterPt (φ y) (Filter.map (fun n ↦ cesaro n y) atTop) :=
      hcp.map hcont.continuousAt Filter.tendsto_map
    exact eq_of_nhds_neBot (hcp_y.neBot.mono (inf_le_inf_left _ htend))
  have hφ_coarse : ∀ x : B.Alg, φ (M x) = φ x := by
    intro x
    have h0 : φ (M x - x) = 0 := by
      refine hcluster_eval (M x - x) 0 ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [map_sub] using hcesaro_diff n x) ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
      simpa using hinv.const_mul (2 * ‖g‖ * ‖x‖)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hφ1 : φ 1 = 1 := by
    have hpow : ∀ j : ℕ, (M ^ j) 1 = 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ']
        change M ((M ^ j) 1) = 1
        rw [ih, hM_one]
    have hconst : ∀ n : ℕ, cesaro n 1 = 1 := by
      intro n
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simp only [cesaro, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, hpow, hg1, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, smul_eq_mul, mul_one, inv_mul_cancel₀ hn]
    exact hcluster_eval 1 1 (by simp_rw [hconst]; exact tendsto_const_nhds)
  refine ⟨posMapOfCLM hφ1 hφ_norm, hφ1, ?_⟩
  ext x
  exact hφ_coarse x

/-- Continuous linear map induced by a unital `*-endomorphism` `α : B.Alg →⋆ₐ[ℂ] B.Alg`. -/
noncomputable def starAlgHomCLM (α : B.Alg →⋆ₐ[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  LinearMap.mkContinuous α.toLinearMap 1 fun x ↦ by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le α.toNonUnitalStarAlgHom x

@[simp]
theorem starAlgHomCLM_apply (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) :
    starAlgHomCLM α x = α x := rfl

/-- Pullback of a positive linear functional `ω` along a positive linear map
`E : B.Alg →ₚ[ℂ] B.Alg`. -/
noncomputable def posMapComp (E : B.Alg →ₚ[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap := ω.toLinearMap.comp E.toLinearMap
  monotone' := fun _ _ h ↦ ω.monotone (E.monotone h)

/-- Composition of two positive linear maps on `B.Alg`. -/
noncomputable def posMapEndComp (E F : B.Alg →ₚ[ℂ] B.Alg) : B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap := E.toLinearMap.comp F.toLinearMap
  monotone' := fun _ _ h ↦ E.monotone (F.monotone h)

/-- A unital `*-endomorphism` `α : B.Alg →⋆ₐ[ℂ] B.Alg` viewed as a positive linear map. -/
noncomputable def starAlgHomPosMap (α : B.Alg →⋆ₐ[ℂ] B.Alg) : B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap := α.toLinearMap
  monotone' := starAlgHom_monotone α

end GeneralStates

namespace BoundedSystem

variable (B : BoundedSystem.{u})

set_option maxHeartbeats 1200000 in
-- Combines the faithful two-fold KMS state, directed Klein-4 splitting, and scale-covariant factor,
-- so, we need to bump up the maxHeartbeats or we'll timeout.
/-- `B` admits a faithful Klein-4-invariant normalized state `ω`, a directed subspace `D`, a
non-surjective `ω`-preserving `*-endomorphism` `α` preserving `stateCentralizer ω`, commuting
involutive automorphisms `flipAut` and `signAut`, and a nonzero directed centralizer partial
isometry `e ∈ D ∩ stateCentralizer ω` whose projections `P = e * star e` and `Q = star e * e`
commute with `α` and factorize under `ω`. -/
theorem exists_faithful_scale_covariant_matrix_factor :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (D : Submodule ℂ B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg)
      (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg) (e : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ B.IsDirectedSubspace D ∧
      flipAut.symm = flipAut ∧ signAut.symm = signAut ∧
      flipAut.trans signAut = signAut.trans flipAut ∧
      star '' (flipAut '' (D : Set B.Alg)) = (D : Set B.Alg) ∧
      signAut '' (D : Set B.Alg) = (D : Set B.Alg) ∧
      pullbackPosMap flipAut.toStarAlgHom ω = ω ∧
      pullbackPosMap signAut.toStarAlgHom ω = ω ∧
      pullbackPosMap α ω = ω ∧ ¬ Function.Surjective α ∧
      α '' (stateCentralizer ω : Set B.Alg) ⊆ (stateCentralizer ω : Set B.Alg) ∧
      stateCentralizer ω ≠ ⊤ ∧
      IsProjection (e * star e) ∧ IsProjection (star e * e) ∧
      e * star e + star e * e = 1 ∧
      flipAut (e * star e) = star e * e ∧ signAut (e * star e) = e * star e ∧
      e ∈ D ∧ e ≠ 0 ∧
      e * star e ∈ stateCentralizer ω ∧ star e * e ∈ stateCentralizer ω ∧
      e ∈ stateCentralizer ω ∧
      ω (e * star e) = ω (star e * e) ∧ 0 < (ω (e * star e)).re ∧ (ω (e * star e)).re < 1 ∧
      ω e = 0 ∧
      (adOp (e * star e)).comp (starAlgHomCLM α) = 0 ∧
      (adOp (star e * e)).comp (starAlgHomCLM α) = 0 ∧
      (adOp e).comp (starAlgHomCLM α) = 0 ∧
      (posMapCLM ω).comp ((leftMulCLM (e * star e)).comp (starAlgHomCLM α)) =
        ω (e * star e) • posMapCLM ω ∧
      (posMapCLM ω).comp ((leftMulCLM (star e * e)).comp (starAlgHomCLM α)) =
        ω (star e * e) • posMapCLM ω ∧
      (posMapCLM ω).comp ((leftMulCLM e).comp (starAlgHomCLM α)) = 0 := by
  have pair_star_orth {s₁ s₂ : B.Alg}
      (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
      star s₁ * s₂ = 0 ∧ star s₂ * s₁ = 0 := by
    have h12 : star s₁ * s₂ = 0 := by
      have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hsum
      rw [mul_one, mul_add, add_mul] at h
      have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
        rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
      have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
        rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
      rw [ha, hb] at h; exact add_eq_left.mp h
    exact ⟨h12, by have h := congrArg star h12; simpa [star_mul] using h⟩
  have exists_weighted_pair_state {s₁ s₂ : B.Alg}
      (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
      {ω₀ : B.Alg →ₚ[ℂ] ℂ} (hω₀1 : ω₀ 1 = 1) :
      ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧
        ω (s₁ * star s₁) = ω₀ (s₁ * star s₁) ∧
        ω (s₂ * star s₂) = ω₀ (s₂ * star s₂) ∧
        ∀ x : B.Alg,
          ω (s₁ * star s₁) * ω (star s₁ * x * s₁) +
            ω (s₂ * star s₂) * ω (star s₂ * x * s₂) = ω x := by
    let w₁ : ℂ := ω₀ (s₁ * star s₁)
    let w₂ : ℂ := ω₀ (s₂ * star s₂)
    have hnn_p : ∀ t : B.Alg, (0 : ℂ) ≤ ω₀ (t * star t) := fun t ↦ by
      have h0 : (0 : B.Alg) ≤ star (star t) * (star t) := star_mul_self_nonneg (star t)
      rw [star_star] at h0
      have hle : ω₀ 0 ≤ ω₀ (t * star t) := ω₀.monotone h0
      rwa [map_zero] at hle
    have hw₁_ge : (0 : ℂ) ≤ w₁ := hnn_p s₁
    have hw₂_ge : (0 : ℂ) ≤ w₂ := hnn_p s₂
    have hw₁_re : 0 ≤ w₁.re := (Complex.le_def.mp hw₁_ge).1
    have hw₂_re : 0 ≤ w₂.re := (Complex.le_def.mp hw₂_ge).1
    have hw₁_eq : w₁ = (w₁.re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp hw₁_ge).2.symm])
    have hw₂_eq : w₂ = (w₂.re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp hw₂_ge).2.symm])
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]; rw [← map_add, hsum, hω₀1]
    have hw_re_sum : w₁.re + w₂.re = 1 := by
      have h := congrArg Complex.re hw_sum
      simpa only [Complex.add_re, Complex.one_re] using h
    let Φ : B.Alg →ₚ[ℂ] B.Alg :=
      { toLinearMap :=
          { toFun := fun x ↦ w₁ • (star s₁ * x * s₁) + w₂ • (star s₂ * x * s₂)
            map_add' := fun x y ↦ by
              simp only [mul_add, add_mul, smul_add]; abel
            map_smul' := fun c x ↦ by
              simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul,
                mul_comm c] }
        monotone' := by
          intro x y hxy
          rw [StarOrderedRing.le_iff] at hxy
          rcases hxy with ⟨p, hp, rfl⟩
          have hconj : ∀ (w : ℂ), (0 : ℂ) ≤ w → ∀ (t : B.Alg),
              ∀ q ∈ AddSubmonoid.closure (Set.range fun a : B.Alg ↦ star a * a),
              (0 : B.Alg) ≤ w • (star t * q * t) := by
            intro w hw t q hq
            have hw_re : 0 ≤ w.re := (Complex.le_def.mp hw).1
            have hw_eq : w = (w.re : ℂ) :=
              Complex.ext rfl (by simp [(Complex.le_def.mp hw).2.symm])
            induction hq using AddSubmonoid.closure_induction with
            | mem _ ha =>
              rcases ha with ⟨a, rfl⟩
              let c : ℂ := (Real.sqrt w.re : ℝ)
              have hcc : star c * c = w := by
                dsimp only [c]
                rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                  Real.mul_self_sqrt hw_re, ← hw_eq]
              have heq : w • (star t * (star a * a) * t) =
                  star (c • (a * t)) * (c • (a * t)) := by
                rw [star_smul, smul_mul_smul_comm, hcc]
                simp only [star_mul, mul_assoc]
              rw [heq]; exact star_mul_self_nonneg _
            | zero => simp
            | add a b _ _ ha hb =>
              rw [mul_add, add_mul, smul_add]; exact add_nonneg ha hb
          change w₁ • (star s₁ * x * s₁) + w₂ • (star s₂ * x * s₂) ≤
            w₁ • (star s₁ * (x + p) * s₁) + w₂ • (star s₂ * (x + p) * s₂)
          have hsplit : w₁ • (star s₁ * (x + p) * s₁) + w₂ • (star s₂ * (x + p) * s₂) =
              (w₁ • (star s₁ * x * s₁) + w₂ • (star s₂ * x * s₂)) +
                (w₁ • (star s₁ * p * s₁) + w₂ • (star s₂ * p * s₂)) := by
            simp only [mul_add, add_mul, smul_add]; abel
          rw [hsplit]
          exact le_add_of_nonneg_right
            (add_nonneg (hconj w₁ hw₁_ge s₁ p hp) (hconj w₂ hw₂_ge s₂ p hp)) }
    have hΦ1 : Φ 1 = 1 := by
      change w₁ • (star s₁ * 1 * s₁) + w₂ • (star s₂ * 1 * s₂) = 1
      rw [mul_one, mul_one, h1, h2, ← add_smul, hw_sum, one_smul]
    have hΦ_norm : ∀ x : B.Alg, ‖Φ x‖ ≤ ‖x‖ := fun x ↦ by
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
      change ‖w₁ • (star s₁ * x * s₁) + w₂ • (star s₂ * x * s₂)‖ ≤ ‖x‖
      calc ‖w₁ • (star s₁ * x * s₁) + w₂ • (star s₂ * x * s₂)‖
          ≤ ‖w₁ • (star s₁ * x * s₁)‖ + ‖w₂ • (star s₂ * x * s₂)‖ := norm_add_le _ _
        _ = w₁.re * ‖star s₁ * x * s₁‖ + w₂.re * ‖star s₂ * x * s₂‖ := by
              rw [norm_smul, norm_smul, hnw1, hnw2]
        _ ≤ w₁.re * ‖x‖ + w₂.re * ‖x‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (hnorm s₁ h1) hw₁_re)
                (mul_le_mul_of_nonneg_left (hnorm s₂ h2) hw₂_re)
        _ = ‖x‖ := by rw [← add_mul, hw_re_sum, one_mul]
    let MΦ : B.Alg →L[ℂ] B.Alg :=
      Φ.toLinearMap.mkContinuous 1 (fun x ↦ by rw [one_mul]; exact hΦ_norm x)
    have hMΦ_le : ‖MΦ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; exact hΦ_norm x
    rcases exists_posMap_invariant_state (M := MΦ) rfl hΦ1 hMΦ_le with ⟨ω, hω1, hωinv_clm⟩
    have hωinv : ∀ x : B.Alg, ω (Φ x) = ω x := fun x ↦
      congrArg (fun f : StrongDual ℂ B.Alg ↦ f x) hωinv_clm
    rcases pair_star_orth h1 h2 hsum with ⟨h12, h21⟩
    have hωs1 : ω (s₁ * star s₁) = w₁ := by
      have hc := hωinv (s₁ * star s₁)
      change ω (w₁ • (star s₁ * (s₁ * star s₁) * s₁) + w₂ • (star s₂ * (s₁ * star s₁) * s₂)) =
        ω (s₁ * star s₁) at hc
      have ha : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
        calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = 1 := by rw [h1, mul_one]
      have hb : star s₂ * (s₁ * star s₁) * s₂ = 0 := by
        calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul]
      rw [ha, hb, smul_zero, add_zero, map_smul, hω1, smul_eq_mul, mul_one] at hc
      exact hc.symm
    have hωs2 : ω (s₂ * star s₂) = w₂ := by
      have hc := hωinv (s₂ * star s₂)
      change ω (w₁ • (star s₁ * (s₂ * star s₂) * s₁) + w₂ • (star s₂ * (s₂ * star s₂) * s₂)) =
        ω (s₂ * star s₂) at hc
      have ha : star s₁ * (s₂ * star s₂) * s₁ = 0 := by
        calc star s₁ * (s₂ * star s₂) * s₁ = (star s₁ * s₂) * (star s₂ * s₁) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul]
      have hb : star s₂ * (s₂ * star s₂) * s₂ = 1 := by
        calc star s₂ * (s₂ * star s₂) * s₂ = (star s₂ * s₂) * (star s₂ * s₂) := by
              simp only [mul_assoc]
          _ = 1 := by rw [h2, mul_one]
      rw [ha, hb, smul_zero, zero_add, map_smul, hω1, smul_eq_mul, mul_one] at hc
      exact hc.symm
    refine ⟨ω, hω1, hωs1, hωs2, fun x ↦ ?_⟩
    rw [hωs1, hωs2]
    have hc := hωinv x
    change ω (w₁ • (star s₁ * x * s₁) + w₂ • (star s₂ * x * s₂)) = ω x at hc
    rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hc
  have exists_pair_state {s₁ s₂ : B.Alg} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
      (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
      (hΦ : Φ s₁ = s₂) :
      ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧ ω (s₁ * star s₁) = ω (s₂ * star s₂) ∧
        ∀ x : B.Alg,
          ω (s₁ * star s₁) * ω (star s₁ * x * s₁) +
            ω (s₂ * star s₂) * ω (star s₂ * x * s₂) = ω x := by
    let Ψ : B.Alg →ₚ[ℂ] B.Alg :=
      { toLinearMap := Φ.toStarAlgHom.toLinearMap
        monotone' := by
          intro x y hxy
          rw [StarOrderedRing.le_iff] at hxy
          rcases hxy with ⟨p, hp, rfl⟩
          change Φ x ≤ Φ (x + p)
          rw [map_add]
          refine le_add_of_nonneg_right ?_
          induction hp using AddSubmonoid.closure_induction with
          | mem _ ha =>
            rcases ha with ⟨a, rfl⟩
            rw [map_mul, map_star]; exact star_mul_self_nonneg (Φ a)
          | zero => simp
          | add a b _ _ ha hb => rw [map_add]; exact add_nonneg ha hb }
    have hΨ1 : Ψ 1 = 1 := map_one Φ
    have hΨ_norm : ∀ x : B.Alg, ‖Ψ x‖ ≤ ‖x‖ := fun x ↦ (StarAlgEquiv.norm_map Φ x).le
    let MΨ : B.Alg →L[ℂ] B.Alg :=
      Ψ.toLinearMap.mkContinuous 1 (fun x ↦ by rw [one_mul]; exact hΨ_norm x)
    have hMΨ_le : ‖MΨ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; exact hΨ_norm x
    rcases exists_posMap_invariant_state (M := MΨ) rfl hΨ1 hMΨ_le with ⟨ω₀, hω₀1, hω₀inv_clm⟩
    have hω₀inv : ∀ x : B.Alg, ω₀ (Ψ x) = ω₀ x := fun x ↦
      congrArg (fun f : StrongDual ℂ B.Alg ↦ f x) hω₀inv_clm
    have hω₀eq : ω₀ (s₁ * star s₁) = ω₀ (s₂ * star s₂) := by
      calc ω₀ (s₁ * star s₁) = ω₀ (Φ (s₁ * star s₁)) := (hω₀inv _).symm
        _ = ω₀ (s₂ * star s₂) := by rw [map_mul, map_star, hΦ]
    rcases exists_weighted_pair_state h1 h2 hsum hω₀1 with ⟨ω, hω1, hωs1, hωs2, hωinv⟩
    exact ⟨ω, hω1, hωs1.trans (hω₀eq.trans hωs2.symm), hωinv⟩
  have pair_kms {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
      (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
      (hω : ∀ x : B.Alg,
        ω (s₁ * star s₁) * ω (star s₁ * x * s₁) +
          ω (s₂ * star s₂) * ω (star s₂ * x * s₂) = ω x) :
      (∀ y : B.Alg, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y) ∧
      (∀ y : B.Alg, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y) ∧
      (∀ y : B.Alg, ω (s₁ * y * star s₂) = 0) ∧
      (∀ y : B.Alg, ω (s₂ * y * star s₁) = 0) ∧
      (∀ y : B.Alg, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁)) ∧
      (∀ y : B.Alg, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂)) ∧
      (∀ y : B.Alg, ω (s₁ * star s₁) * ω (star s₁ * y) = ω (y * star s₁)) ∧
      (∀ y : B.Alg, ω (s₂ * star s₂) * ω (star s₂ * y) = ω (y * star s₂)) := by
    rcases pair_star_orth h1 h2 hsum with ⟨h12, h21⟩
    have hc11 : ∀ y : B.Alg, ω (s₁ * y * star s₁) = ω (s₁ * star s₁) * ω y := fun y ↦ by
      have hx := (hω (s₁ * y * star s₁)).symm
      have ha : star s₁ * (s₁ * y * star s₁) * s₁ = y := by
        calc star s₁ * (s₁ * y * star s₁) * s₁ = (star s₁ * s₁) * y * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = y := by rw [h1, one_mul, mul_one]
      have hb : star s₂ * (s₁ * y * star s₁) * s₂ = 0 := by
        calc star s₂ * (s₁ * y * star s₁) * s₂ = (star s₂ * s₁) * y * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      rwa [ha, hb, map_zero, mul_zero, add_zero] at hx
    have hc22 : ∀ y : B.Alg, ω (s₂ * y * star s₂) = ω (s₂ * star s₂) * ω y := fun y ↦ by
      have hx := (hω (s₂ * y * star s₂)).symm
      have ha : star s₁ * (s₂ * y * star s₂) * s₁ = 0 := by
        calc star s₁ * (s₂ * y * star s₂) * s₁ = (star s₁ * s₂) * y * (star s₂ * s₁) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul, zero_mul]
      have hb : star s₂ * (s₂ * y * star s₂) * s₂ = y := by
        calc star s₂ * (s₂ * y * star s₂) * s₂ = (star s₂ * s₂) * y * (star s₂ * s₂) := by
              simp only [mul_assoc]
          _ = y := by rw [h2, one_mul, mul_one]
      rwa [ha, hb, map_zero, mul_zero, zero_add] at hx
    have hc12 : ∀ y : B.Alg, ω (s₁ * y * star s₂) = 0 := fun y ↦ by
      have hx := (hω (s₁ * y * star s₂)).symm
      have ha : star s₁ * (s₁ * y * star s₂) * s₁ = 0 := by
        calc star s₁ * (s₁ * y * star s₂) * s₁ = (star s₁ * s₁) * y * (star s₂ * s₁) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero]
      have hb : star s₂ * (s₁ * y * star s₂) * s₂ = 0 := by
        calc star s₂ * (s₁ * y * star s₂) * s₂ = (star s₂ * s₁) * y * (star s₂ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      rwa [ha, hb, map_zero, mul_zero, mul_zero, add_zero] at hx
    have hc21 : ∀ y : B.Alg, ω (s₂ * y * star s₁) = 0 := fun y ↦ by
      have hx := (hω (s₂ * y * star s₁)).symm
      have ha : star s₁ * (s₂ * y * star s₁) * s₁ = 0 := by
        calc star s₁ * (s₂ * y * star s₁) * s₁ = (star s₁ * s₂) * y * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul, zero_mul]
      have hb : star s₂ * (s₂ * y * star s₁) * s₂ = 0 := by
        calc star s₂ * (s₂ * y * star s₁) * s₂ = (star s₂ * s₂) * y * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero]
      rwa [ha, hb, map_zero, mul_zero, mul_zero, add_zero] at hx
    have hL1 : ∀ y : B.Alg, ω (s₁ * y) = ω (s₁ * star s₁) * ω (y * s₁) := fun y ↦ by
      have hd : s₁ * y = s₁ * (y * s₁) * star s₁ + s₁ * (y * s₂) * star s₂ := by
        calc s₁ * y = s₁ * y * (s₁ * star s₁ + s₂ * star s₂) := by rw [hsum, mul_one]
          _ = s₁ * (y * s₁) * star s₁ + s₁ * (y * s₂) * star s₂ := by simp only [mul_add, mul_assoc]
      rw [hd, map_add, hc11, hc12, add_zero]
    have hL2 : ∀ y : B.Alg, ω (s₂ * y) = ω (s₂ * star s₂) * ω (y * s₂) := fun y ↦ by
      have hd : s₂ * y = s₂ * (y * s₁) * star s₁ + s₂ * (y * s₂) * star s₂ := by
        calc s₂ * y = s₂ * y * (s₁ * star s₁ + s₂ * star s₂) := by rw [hsum, mul_one]
          _ = s₂ * (y * s₁) * star s₁ + s₂ * (y * s₂) * star s₂ := by simp only [mul_add, mul_assoc]
      rw [hd, map_add, hc21, hc22, zero_add]
    have hR1 : ∀ y : B.Alg, ω (s₁ * star s₁) * ω (star s₁ * y) = ω (y * star s₁) := fun y ↦ by
      have hd : y * star s₁ = s₁ * (star s₁ * y) * star s₁ + s₂ * (star s₂ * y) * star s₁ := by
        calc y * star s₁ = (s₁ * star s₁ + s₂ * star s₂) * y * star s₁ := by rw [hsum, one_mul]
          _ = s₁ * (star s₁ * y) * star s₁ + s₂ * (star s₂ * y) * star s₁ := by
              simp only [add_mul, mul_assoc]
      have hv : ω (y * star s₁) = ω (s₁ * star s₁) * ω (star s₁ * y) := by
        rw [hd, map_add, hc11, hc21, add_zero]
      exact hv.symm
    have hR2 : ∀ y : B.Alg, ω (s₂ * star s₂) * ω (star s₂ * y) = ω (y * star s₂) := fun y ↦ by
      have hd : y * star s₂ = s₁ * (star s₁ * y) * star s₂ + s₂ * (star s₂ * y) * star s₂ := by
        calc y * star s₂ = (s₁ * star s₁ + s₂ * star s₂) * y * star s₂ := by rw [hsum, one_mul]
          _ = s₁ * (star s₁ * y) * star s₂ + s₂ * (star s₂ * y) * star s₂ := by
              simp only [add_mul, mul_assoc]
      have hv : ω (y * star s₂) = ω (s₂ * star s₂) * ω (star s₂ * y) := by
        rw [hd, map_add, hc12, hc22, zero_add]
      exact hv.symm
    exact ⟨hc11, hc22, hc12, hc21, hL1, hL2, hR1, hR2⟩
  have pair_state_unique {s₁ s₂ : B.Alg}
      (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
      (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
      {φ₁ φ₂ : B.Alg →ₚ[ℂ] ℂ} (hφ₁1 : φ₁ 1 = 1) (hφ₂1 : φ₂ 1 = 1)
      (heq₁ : φ₁ (s₁ * star s₁) = φ₁ (s₂ * star s₂))
      (heq₂ : φ₂ (s₁ * star s₁) = φ₂ (s₂ * star s₂))
      (hφ₁ : ∀ x : B.Alg,
        φ₁ (s₁ * star s₁) * φ₁ (star s₁ * x * s₁) +
          φ₁ (s₂ * star s₂) * φ₁ (star s₂ * x * s₂) = φ₁ x)
      (hφ₂ : ∀ x : B.Alg,
        φ₂ (s₁ * star s₁) * φ₂ (star s₁ * x * s₁) +
          φ₂ (s₂ * star s₂) * φ₂ (star s₂ * x * s₂) = φ₂ x) :
      φ₁ = φ₂ := by
    let pairWord (a b : B.Alg) (l : List Bool) : B.Alg :=
      List.foldr (fun (c : Bool) acc ↦ (if c then b else a) * acc) 1 l
    let pairStarWord (a b : B.Alg) (l : List Bool) : B.Alg :=
      List.foldr (fun (c : Bool) acc ↦ (if c then star b else star a) * acc) 1 l
    have pairWord_append : ∀ l₁ l₂ : List Bool,
        pairWord s₁ s₂ (l₁ ++ l₂) = pairWord s₁ s₂ l₁ * pairWord s₁ s₂ l₂ := by
      intro l₁ l₂; induction l₁ with
      | nil => simp [pairWord]
      | cons b l₁ ih =>
        dsimp only [pairWord] at ih ⊢
        rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, mul_assoc]
    have pairStarWord_append : ∀ l₁ l₂ : List Bool,
        pairStarWord s₁ s₂ (l₁ ++ l₂) = pairStarWord s₁ s₂ l₁ * pairStarWord s₁ s₂ l₂ := by
      intro l₁ l₂; induction l₁ with
      | nil => simp [pairStarWord]
      | cons b l₁ ih =>
        dsimp only [pairStarWord] at ih ⊢
        rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, mul_assoc]
    have star_pairWord : ∀ l : List Bool,
        star (pairWord s₁ s₂ l) = pairStarWord s₁ s₂ l.reverse := by
      intro l; induction l with
      | nil => simp [pairWord, pairStarWord]
      | cons b l ih =>
        have hstep : pairWord s₁ s₂ (b :: l) = (if b then s₂ else s₁) * pairWord s₁ s₂ l := rfl
        have hsing : pairStarWord s₁ s₂ [b] = star (if b then s₂ else s₁) := by
          cases b <;> simp [pairStarWord]
        rw [hstep, star_mul, ih, List.reverse_cons, pairStarWord_append, hsing]
    rcases pair_star_orth h1 h2 hsum with ⟨h12, h21⟩
    have heval : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), φ 1 = 1 → φ (s₁ * star s₁) = φ (s₂ * star s₂) →
        (∀ x : B.Alg,
          φ (s₁ * star s₁) * φ (star s₁ * x * s₁) +
            φ (s₂ * star s₂) * φ (star s₂ * x * s₂) = φ x) →
        ∀ l₁ l₂ : List Bool,
          φ (pairWord s₁ s₂ l₁ * star (pairWord s₁ s₂ l₂)) =
            if l₁ = l₂ then ((2 : ℂ)⁻¹) ^ l₁.length else 0 := by
      intro φ hφ1 heq hφc
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      have hφs1 : φ (s₁ * star s₁) = (2 : ℂ)⁻¹ := by
        have hs : φ (s₁ * star s₁) + φ (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hφ1]
        rw [← heq] at hs
        have h2w : (2 : ℂ) * φ (s₁ * star s₁) = 1 := by rw [two_mul]; exact hs
        have h := congrArg ((2 : ℂ)⁻¹ * ·) h2w
        rwa [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul, mul_one] at h
      have hφs2 : φ (s₂ * star s₂) = (2 : ℂ)⁻¹ := heq.symm.trans hφs1
      rcases pair_kms h1 h2 hsum hφc with ⟨hc11', hc22', hc12, hc21, hL1', hL2', hR1', hR2'⟩
      have hc11 : ∀ y : B.Alg, φ (s₁ * y * star s₁) = (2 : ℂ)⁻¹ * φ y := fun y ↦ by
        rw [hc11' y, hφs1]
      have hc22 : ∀ y : B.Alg, φ (s₂ * y * star s₂) = (2 : ℂ)⁻¹ * φ y := fun y ↦ by
        rw [hc22' y, hφs2]
      have hL1 : ∀ y : B.Alg, φ (s₁ * y) = (2 : ℂ)⁻¹ * φ (y * s₁) := fun y ↦ by
        rw [hL1' y, hφs1]
      have hL2 : ∀ y : B.Alg, φ (s₂ * y) = (2 : ℂ)⁻¹ * φ (y * s₂) := fun y ↦ by
        rw [hL2' y, hφs2]
      have hR1 : ∀ y : B.Alg, φ (star s₁ * y) = (2 : ℂ) * φ (y * star s₁) := fun y ↦ by
        have h := congrArg ((2 : ℂ) * ·) (hR1' y)
        rwa [hφs1, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul] at h
      have hR2 : ∀ y : B.Alg, φ (star s₂ * y) = (2 : ℂ) * φ (y * star s₂) := fun y ↦ by
        have h := congrArg ((2 : ℂ) * ·) (hR2' y)
        rwa [hφs2, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul] at h
      let g : Bool → B.Alg := fun b ↦ if b then s₂ else s₁
      have hconj : ∀ a b : Bool, ∀ y : B.Alg,
          φ (g a * y * star (g b)) = if a = b then (2 : ℂ)⁻¹ * φ y else 0 := fun a b y ↦ by
        cases a <;> cases b <;> simp [g, hc11, hc22, hc12, hc21]
      have hkmsL : ∀ b : Bool, ∀ y : B.Alg, φ (g b * y) = (2 : ℂ)⁻¹ * φ (y * g b) := fun b y ↦ by
        cases b <;> simp [g, hL1, hL2]
      have hkmsR : ∀ b : Bool, ∀ y : B.Alg, φ (star (g b) * y) = 2 * φ (y * star (g b)) :=
        fun b y ↦ by cases b <;> simp [g, hR1, hR2]
      have hpw_cons : ∀ b l, pairWord s₁ s₂ (b :: l) = g b * pairWord s₁ s₂ l := fun b l ↦ by
        cases b <;> rfl
      have hpsw_cons : ∀ b l, pairStarWord s₁ s₂ (b :: l) = star (g b) * pairStarWord s₁ s₂ l :=
        fun b l ↦ by cases b <;> rfl
      have hrot_pos : ∀ l₁ l₂ : List Bool,
          φ (pairWord s₁ s₂ (l₁ ++ l₂)) =
            ((2 : ℂ)⁻¹) ^ l₁.length * φ (pairWord s₁ s₂ (l₂ ++ l₁)) := by
        intro l₁
        induction l₁ with
        | nil => intro l₂; simp
        | cons b l₁ ih =>
          intro l₂
          calc
            φ (pairWord s₁ s₂ ((b :: l₁) ++ l₂))
              = φ (g b * pairWord s₁ s₂ (l₁ ++ l₂)) := by rw [List.cons_append, hpw_cons]
            _ = (2 : ℂ)⁻¹ * φ (pairWord s₁ s₂ (l₁ ++ l₂) * g b) := hkmsL b _
            _ = (2 : ℂ)⁻¹ * φ (pairWord s₁ s₂ (l₁ ++ (l₂ ++ [b]))) := by
                rw [pairWord_append, pairWord_append, pairWord_append, mul_assoc]
                cases b <;> simp [pairWord, g]
            _ = (2 : ℂ)⁻¹ * (((2 : ℂ)⁻¹) ^ l₁.length * φ (pairWord s₁ s₂ ((l₂ ++ [b]) ++ l₁))) :=
                  by rw [ih (l₂ ++ [b])]
            _ = ((2 : ℂ)⁻¹) ^ (b :: l₁).length * φ (pairWord s₁ s₂ (l₂ ++ (b :: l₁))) := by
                rw [List.length_cons, pow_succ', mul_assoc, List.append_assoc,
                  List.singleton_append]
      have hrot_neg : ∀ l₁ l₂ : List Bool,
          φ (pairStarWord s₁ s₂ (l₁ ++ l₂)) =
            (2 : ℂ) ^ l₁.length * φ (pairStarWord s₁ s₂ (l₂ ++ l₁)) := by
        intro l₁
        induction l₁ with
        | nil => intro l₂; simp
        | cons b l₁ ih =>
          intro l₂
          calc
            φ (pairStarWord s₁ s₂ ((b :: l₁) ++ l₂))
              = φ (star (g b) * pairStarWord s₁ s₂ (l₁ ++ l₂)) := by
                rw [List.cons_append, hpsw_cons]
            _ = 2 * φ (pairStarWord s₁ s₂ (l₁ ++ l₂) * star (g b)) := hkmsR b _
            _ = 2 * φ (pairStarWord s₁ s₂ (l₁ ++ (l₂ ++ [b]))) := by
                rw [pairStarWord_append, pairStarWord_append, pairStarWord_append, mul_assoc]
                cases b <;> simp [pairStarWord, g]
            _ = 2 * ((2 : ℂ) ^ l₁.length * φ (pairStarWord s₁ s₂ ((l₂ ++ [b]) ++ l₁))) := by
                  rw [ih (l₂ ++ [b])]
            _ = (2 : ℂ) ^ (b :: l₁).length * φ (pairStarWord s₁ s₂ (l₂ ++ (b :: l₁))) := by
                rw [List.length_cons, pow_succ', mul_assoc, List.append_assoc,
                  List.singleton_append]
      have hpos_zero : ∀ l : List Bool, l ≠ [] → φ (pairWord s₁ s₂ l) = 0 := by
        intro l hne
        have hfix : φ (pairWord s₁ s₂ l) = ((2 : ℂ)⁻¹) ^ l.length * φ (pairWord s₁ s₂ l) := by
          simpa using hrot_pos l []
        have hlen : 0 < l.length := List.length_pos_iff.mpr hne
        have hc_ne : ((2 : ℂ)⁻¹) ^ l.length ≠ 1 := by
          intro heq
          have hn := congrArg norm heq
          rw [norm_pow, norm_inv, Complex.norm_ofNat, norm_one] at hn
          have hlt : (2 : ℝ)⁻¹ ^ l.length < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hlen.ne'
          linarith
        have hmul : (1 - ((2 : ℂ)⁻¹) ^ l.length) * φ (pairWord s₁ s₂ l) = 0 := by
          linear_combination hfix
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hc_ne))
      have hneg_zero : ∀ l : List Bool, l ≠ [] → φ (star (pairWord s₁ s₂ l)) = 0 := by
        intro l hne
        rw [star_pairWord]
        have hne' : l.reverse ≠ [] := by simpa using hne
        have hlen : 0 < l.reverse.length := List.length_pos_iff.mpr hne'
        have hfix : φ (pairStarWord s₁ s₂ l.reverse) =
            (2 : ℂ) ^ l.reverse.length * φ (pairStarWord s₁ s₂ l.reverse) := by
          simpa using hrot_neg l.reverse []
        have hc_ne : (2 : ℂ) ^ l.reverse.length ≠ 1 := by
          intro heq
          have hn := congrArg norm heq
          rw [norm_pow, Complex.norm_ofNat, norm_one] at hn
          have hgt : (1 : ℝ) < (2 : ℝ) ^ l.reverse.length := one_lt_pow₀ (by norm_num) hlen.ne'
          linarith
        have hmul : (1 - (2 : ℂ) ^ l.reverse.length) * φ (pairStarWord s₁ s₂ l.reverse) = 0 := by
          linear_combination hfix
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hc_ne))
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂
        cases l₂ with
        | nil => simp [pairWord, hφ1]
        | cons b l₂ =>
          simp only [pairWord, List.foldr_nil, one_mul, reduceCtorEq, ↓reduceIte]
          exact hneg_zero (b :: l₂) (List.cons_ne_nil b l₂)
      | cons a l₁ ih =>
        intro l₂
        cases l₂ with
        | nil =>
          simp only [pairWord, List.foldr_nil, star_one, mul_one, reduceCtorEq, ↓reduceIte]
          exact hpos_zero (a :: l₁) (List.cons_ne_nil a l₁)
        | cons b l₂ =>
          have hmul : pairWord s₁ s₂ (a :: l₁) * star (pairWord s₁ s₂ (b :: l₂)) =
              g a * (pairWord s₁ s₂ l₁ * star (pairWord s₁ s₂ l₂)) * star (g b) := by
            rw [hpw_cons, hpw_cons, star_mul]; simp only [mul_assoc]
          rw [hmul, hconj a b]
          by_cases hab : a = b
          · subst hab
            rw [ite_eq_left rfl, ih l₂]
            by_cases hll : l₁ = l₂
            · subst hll; simp [List.length_cons, pow_succ']
            · have hne : (a :: l₁) ≠ (a :: l₂) := fun h ↦ hll (List.cons.inj h).2
              rw [ite_eq_right hll, ite_eq_right hne, mul_zero]
          · have hne : (a :: l₁) ≠ (b :: l₂) := fun h ↦ hab (List.cons.inj h).1
            rw [ite_eq_right hab, ite_eq_right hne]
    have hstar_mul : ∀ l₁ l₂ : List Bool,
        star (pairWord s₁ s₂ l₁) * pairWord s₁ s₂ l₂ = 0 ∨
        (∃ p, star (pairWord s₁ s₂ l₁) * pairWord s₁ s₂ l₂ = pairWord s₁ s₂ p) ∨
        (∃ q, star (pairWord s₁ s₂ l₁) * pairWord s₁ s₂ l₂ = star (pairWord s₁ s₂ q)) := by
      intro l₁
      induction l₁ with
      | nil => intro l₂; right; left; exact ⟨l₂, by simp [pairWord]⟩
      | cons a l₁ ih =>
        intro l₂
        cases l₂ with
        | nil => right; right; exact ⟨a :: l₁, by simp [pairWord]⟩
        | cons b l₂ =>
          cases a <;> cases b
          · have hm : star (pairWord s₁ s₂ (false :: l₁)) * pairWord s₁ s₂ (false :: l₂) =
                star (pairWord s₁ s₂ l₁) * (star s₁ * s₁) * pairWord s₁ s₂ l₂ := by
              simp only [pairWord, List.foldr_cons, Bool.false_eq_true, ↓reduceIte,
                star_mul, mul_assoc]
            rw [hm, h1, mul_one]; exact ih l₂
          · left
            have hm : star (pairWord s₁ s₂ (false :: l₁)) * pairWord s₁ s₂ (true :: l₂) =
                star (pairWord s₁ s₂ l₁) * (star s₁ * s₂) * pairWord s₁ s₂ l₂ := by
              simp only [pairWord, List.foldr_cons, Bool.false_eq_true, ↓reduceIte,
                star_mul, mul_assoc]
            rw [hm, h12, mul_zero, zero_mul]
          · left
            have hm : star (pairWord s₁ s₂ (true :: l₁)) * pairWord s₁ s₂ (false :: l₂) =
                star (pairWord s₁ s₂ l₁) * (star s₂ * s₁) * pairWord s₁ s₂ l₂ := by
              simp only [pairWord, List.foldr_cons, Bool.false_eq_true, ↓reduceIte,
                star_mul, mul_assoc]
            rw [hm, h21, mul_zero, zero_mul]
          · have hm : star (pairWord s₁ s₂ (true :: l₁)) * pairWord s₁ s₂ (true :: l₂) =
                star (pairWord s₁ s₂ l₁) * (star s₂ * s₂) * pairWord s₁ s₂ l₂ := by
              simp only [pairWord, List.foldr_cons, ↓reduceIte, star_mul, mul_assoc]
            rw [hm, h2, mul_one]; exact ih l₂
    let W : Submodule ℂ B.Alg :=
      Submodule.span ℂ
        { x : B.Alg | ∃ l₁ l₂ : List Bool, x = pairWord s₁ s₂ l₁ * star (pairWord s₁ s₂ l₂) }
    have hW_mul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
      intro x hx
      refine Submodule.span_induction (p := fun u _ ↦ ∀ y ∈ W, u * y ∈ W)
        ?_ (fun _ _ ↦ by rw [zero_mul]; exact W.zero_mem)
        (fun u v _ _ hu hv y hy ↦ by rw [add_mul]; exact W.add_mem (hu y hy) (hv y hy))
        (fun c u _ hu y hy ↦ by rw [smul_mul_assoc]; exact W.smul_mem c (hu y hy)) hx
      rintro u ⟨l₁, r₁, rfl⟩ y hy
      refine Submodule.span_induction
        (p := fun v _ ↦ (pairWord s₁ s₂ l₁ * star (pairWord s₁ s₂ r₁)) * v ∈ W)
        ?_ (by rw [mul_zero]; exact W.zero_mem)
        (fun a b _ _ ha hb ↦ by rw [mul_add]; exact W.add_mem ha hb)
        (fun c a _ ha ↦ by rw [mul_smul_comm]; exact W.smul_mem c ha) hy
      rintro v ⟨l₂, r₂, rfl⟩
      have hassoc :
          (pairWord s₁ s₂ l₁ * star (pairWord s₁ s₂ r₁)) *
            (pairWord s₁ s₂ l₂ * star (pairWord s₁ s₂ r₂)) =
          pairWord s₁ s₂ l₁ * (star (pairWord s₁ s₂ r₁) * pairWord s₁ s₂ l₂) *
            star (pairWord s₁ s₂ r₂) := by simp only [mul_assoc]
      rw [hassoc]
      rcases hstar_mul r₁ l₂ with h0 | ⟨p, heq⟩ | ⟨q, heq⟩
      · rw [h0, mul_zero, zero_mul]; exact W.zero_mem
      · rw [heq, ← pairWord_append]; exact Submodule.subset_span ⟨l₁ ++ p, r₂, rfl⟩
      · rw [heq, mul_assoc, ← star_mul, ← pairWord_append]
        exact Submodule.subset_span ⟨l₁, r₂ ++ q, rfl⟩
    have hW_star : ∀ x ∈ W, star x ∈ W := by
      intro x hx
      refine Submodule.span_induction (p := fun u _ ↦ star u ∈ W)
        ?_ (by rw [star_zero]; exact W.zero_mem)
        (fun u v _ _ hu hv ↦ by rw [star_add]; exact W.add_mem hu hv)
        (fun c u _ hu ↦ by rw [star_smul]; exact W.smul_mem (star c) hu) hx
      rintro u ⟨l₁, l₂, rfl⟩
      rw [star_mul, star_star]; exact Submodule.subset_span ⟨l₂, l₁, rfl⟩
    let Wsa : StarSubalgebra ℂ B.Alg :=
      { carrier := (W : Set B.Alg)
        mul_mem' := fun hx hy ↦ hW_mul _ hx _ hy
        one_mem' := Submodule.subset_span ⟨[], [], by simp [pairWord]⟩
        add_mem' := fun hx hy ↦ W.add_mem hx hy
        zero_mem' := W.zero_mem
        algebraMap_mem' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact W.smul_mem c (Submodule.subset_span ⟨[], [], by simp [pairWord]⟩)
        star_mem' := fun hx ↦ hW_star _ hx }
    have hgen_le : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ Wsa := by
      rw [StarAlgebra.adjoin_le_iff]
      rintro x (rfl | rfl)
      · exact Submodule.subset_span ⟨[false], [], by simp [pairWord]⟩
      · exact Submodule.subset_span ⟨[true], [], by simp [pairWord]⟩
    have hEq_closed : IsClosed { x : B.Alg | φ₁ x = φ₂ x } :=
      isClosed_eq (posMap_continuous φ₁) (posMap_continuous φ₂)
    have hW_sub : (W : Set B.Alg) ⊆ { x : B.Alg | φ₁ x = φ₂ x } := by
      intro x hx
      refine Submodule.span_induction (p := fun u _ ↦ φ₁ u = φ₂ u)
        ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simp [map_add, hu, hv])
        (fun c _ _ hu ↦ by simp [map_smul, hu]) hx
      rintro u ⟨l₁, l₂, rfl⟩
      rw [heval φ₁ hφ₁1 heq₁ hφ₁ l₁ l₂, heval φ₂ hφ₂1 heq₂ hφ₂ l₁ l₂]
    have hcl : (StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) :
        Set B.Alg) ⊆ { x : B.Alg | φ₁ x = φ₂ x } :=
      closure_minimal (fun x hx ↦ hW_sub (hgen_le hx)) hEq_closed
    ext x
    exact hcl (by rw [hgen]; trivial)
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, hgen⟩
  have hgen' : ∀ S : StarSubalgebra ℂ B.Alg, IsClosed (S : Set B.Alg) →
      s₁ ∈ S → s₂ ∈ S → ∀ x : B.Alg, x ∈ S := by
    intro S hS hs1 hs2 x
    have hadj : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ S := by
      rw [StarAlgebra.adjoin_le_iff]; rintro y (rfl | rfl) <;> assumption
    have hcl := StarSubalgebra.topologicalClosure_minimal hadj hS
    rw [hgen] at hcl; exact hcl trivial
  obtain ⟨flipAut, signAut, hflip, hflip2, hflip_inv, hsign1, hsign2, hsign_inv, hcomm⟩ :=
    exists_cuntz_klein4_auts h1 h2 hsum hgen'
  rcases pair_star_orth h1 h2 hsum with ⟨h12, h21⟩
  rcases exists_pair_state h1 h2 hsum hflip with ⟨ω, hω1, hωeq, hω2⟩
  rcases pair_kms h1 h2 hsum hω2 with ⟨hc11, hc22, hc12, _, hL1, hL2, hR1, hR2⟩
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hωs1 : ω (s₁ * star s₁) = (2 : ℂ)⁻¹ := by
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    rw [← hωeq] at hs
    have h2w : (2 : ℂ) * ω (s₁ * star s₁) = 1 := by rw [two_mul]; exact hs
    have h := congrArg ((2 : ℂ)⁻¹ * ·) h2w
    rwa [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul, mul_one] at h
  have hfaith : IsFaithful ω := by
    intro x hx
    have h0 := isFaithful_of_two_fold_kms h1 h2 hsum hgen' ω hω1 hωeq hω2 (star x * x)
      (star_mul_self_nonneg x) hx
    have hsq : ‖x‖ * ‖x‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
  have hωs1_pos : 0 < (ω (s₁ * star s₁)).re := by rw [hωs1]; norm_num
  have hωs1_lt1 : (ω (s₁ * star s₁)).re < 1 := by rw [hωs1]; norm_num
  have huniq : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → φ (s₁ * star s₁) = φ (s₂ * star s₂) →
      (∀ x : B.Alg,
        φ (s₁ * star s₁) * φ (star s₁ * x * s₁) +
          φ (s₂ * star s₂) * φ (star s₂ * x * s₂) = φ x) →
      φ = ω :=
    fun φ hφ1 hφeq hφ2 ↦ pair_state_unique h1 h2 hsum hgen hφ1 hω1 hφeq hωeq hφ2 hω2
  have hsym_part :
      ∃ D : Submodule ℂ B.Alg,
        B.IsDirectedSubspace D ∧
        (∀ x : B.Alg, x ∈ D ↔ star (flipAut x) ∈ D) ∧
        (∀ x : B.Alg, x ∈ D ↔ signAut x ∈ D) ∧
        (∀ x : B.Alg, ω (flipAut x) = ω x) ∧
        (∀ x : B.Alg, ω (signAut x) = ω x) ∧
        s₁ * star s₂ ∈ D ∧ s₁ * star s₂ ≠ 0 ∧
        s₁ * star s₁ ∈ stateCentralizer ω ∧ s₂ * star s₂ ∈ stateCentralizer ω ∧
        s₁ * star s₂ ∈ stateCentralizer ω := by
    have hω_flip : ∀ x : B.Alg, ω (flipAut x) = ω x := by
      have heq : pullbackPosMap flipAut.toStarAlgHom ω = ω := by
        refine huniq _ (by change ω (flipAut 1) = 1; rw [map_one, hω1])
          (by
            change ω (flipAut (s₁ * star s₁)) = ω (flipAut (s₂ * star s₂))
            simp only [map_mul, map_star, hflip, hflip2]
            exact hωeq.symm)
          fun x ↦ ?_
        change ω (flipAut (s₁ * star s₁)) * ω (flipAut (star s₁ * x * s₁)) +
          ω (flipAut (s₂ * star s₂)) * ω (flipAut (star s₂ * x * s₂)) = ω (flipAut x)
        simp only [map_mul, map_star, hflip, hflip2]
        rw [add_comm]
        exact hω2 (flipAut x)
      exact fun x ↦ congrArg (fun ψ : B.Alg →ₚ[ℂ] ℂ ↦ ψ x) heq
    have hω_sign : ∀ x : B.Alg, ω (signAut x) = ω x := by
      have heq : pullbackPosMap signAut.toStarAlgHom ω = ω := by
        refine huniq _ (by change ω (signAut 1) = 1; rw [map_one, hω1])
          (by
            change ω (signAut (s₁ * star s₁)) = ω (signAut (s₂ * star s₂))
            simp only [map_mul, map_star, hsign1, hsign2, star_neg, neg_mul, mul_neg, neg_neg]
            exact hωeq)
          fun x ↦ ?_
        change ω (signAut (s₁ * star s₁)) * ω (signAut (star s₁ * x * s₁)) +
          ω (signAut (s₂ * star s₂)) * ω (signAut (star s₂ * x * s₂)) = ω (signAut x)
        simp only [map_mul, map_star, hsign1, hsign2, star_neg, neg_mul, mul_neg, neg_neg]
        exact hω2 (signAut x)
      exact fun x ↦ congrArg (fun ψ : B.Alg →ₚ[ℂ] ℂ ↦ ψ x) heq
    have hcent : ∀ a b : B.Alg,
        ω (a * star a) = ω (b * star b) →
        (∀ y, ω (a * y) = ω (a * star a) * ω (y * a)) →
        (∀ y, ω (b * star b) * ω (star b * y) = ω (y * star b)) →
        a * star b ∈ stateCentralizer ω := fun a b hωab hLa hRb y ↦ by
      calc ω ((a * star b) * y) = ω (a * (star b * y)) := by rw [mul_assoc]
        _ = ω (a * star a) * ω (star b * (y * a)) := by rw [hLa, mul_assoc]
        _ = ω (b * star b) * ω (star b * (y * a)) := by rw [hωab]
        _ = ω (y * (a * star b)) := by rw [hRb, mul_assoc]
    have hωs1_ne : ω (s₁ * star s₁) ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hωs1_pos; exact lt_irrefl 0 hωs1_pos
    -- Build the directed subspace D internally for this (s₁, s₂)
    let D : Submodule ℂ B.Alg :=
      { carrier := { x : B.Alg |
          ∀ S : Submodule ℂ B.Alg, IsClosed (S : Set B.Alg) →
            (∀ y ∈ S, s₁ * y * star s₁ ∈ S) →
            (∀ y ∈ S, s₂ * y * star s₂ ∈ S) →
            (∀ a : B.Alg, s₁ * a * star s₂ ∈ S) → x ∈ S }
        add_mem' := fun ha hb S hcl hL hR hC ↦ S.add_mem (ha S hcl hL hR hC) (hb S hcl hL hR hC)
        zero_mem' := fun S _ _ _ _ ↦ S.zero_mem
        smul_mem' := fun c _ ha S hcl hL hR hC ↦ S.smul_mem c (ha S hcl hL hR hC) }
    have hD_closed : IsClosed (D : Set B.Alg) := by
      have heq : (D : Set B.Alg) =
          ⋂ S ∈ { S : Submodule ℂ B.Alg |
            IsClosed (S : Set B.Alg) ∧ (∀ y ∈ S, s₁ * y * star s₁ ∈ S) ∧
            (∀ y ∈ S, s₂ * y * star s₂ ∈ S) ∧
              (∀ a : B.Alg, s₁ * a * star s₂ ∈ S) }, (S : Set B.Alg) := by
        ext x; simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_ofPred_eq, and_imp]; rfl
      rw [heq]; exact isClosed_biInter fun _ hS ↦ hS.1
    have hD_le : ∀ S : Submodule ℂ B.Alg, IsClosed (S : Set B.Alg) →
        (∀ y ∈ S, s₁ * y * star s₁ ∈ S) → (∀ y ∈ S, s₂ * y * star s₂ ∈ S) →
        (∀ a : B.Alg, s₁ * a * star s₂ ∈ S) → D ≤ S :=
      fun S hS hL hR hC _ hx ↦ hx S hS hL hR hC
    have hD_left : ∀ {x}, x ∈ D → s₁ * x * star s₁ ∈ D :=
      fun hx S hS hL hR hC ↦ hL _ (hx S hS hL hR hC)
    have hD_right : ∀ {x}, x ∈ D → s₂ * x * star s₂ ∈ D :=
      fun hx S hS hL hR hC ↦ hR _ (hx S hS hL hR hC)
    have hD_cross : ∀ a : B.Alg, s₁ * a * star s₂ ∈ D := fun a _ _ _ _ hC ↦ hC a
    have hD_blocks : ∀ y : B.Alg, star s₁ * y * s₁ ∈ D → star s₂ * y * s₂ ∈ D →
        star s₂ * y * s₁ = 0 → y ∈ D := fun y hy1 hy2 hy21 ↦ by
      have hdecomp : y = s₁ * (star s₁ * y * s₁) * star s₁ + s₂ * (star s₂ * y * s₂) * star s₂ +
          s₁ * (star s₁ * y * s₂) * star s₂ := by
        have h11 : y = (s₁ * star s₁ + s₂ * star s₂) * y * (s₁ * star s₁ + s₂ * star s₂) := by
          rw [hsum, one_mul, mul_one]
        conv_lhs => rw [h11]
        simp only [add_mul, mul_add, mul_assoc]
        have hz : s₂ * (star s₂ * (y * (s₁ * star s₁))) = 0 := by
          calc s₂ * (star s₂ * (y * (s₁ * star s₁))) = s₂ * (star s₂ * y * s₁) * star s₁ := by
                simp only [mul_assoc]
            _ = 0 := by rw [hy21, mul_zero, zero_mul]
        rw [hz, add_zero]; abel
      rw [hdecomp]
      exact D.add_mem (D.add_mem (hD_left hy1) (hD_right hy2)) (hD_cross _)
    have hD_iff : ∀ x : B.Alg, x ∈ D ↔ star s₁ * x * s₁ ∈ D ∧ star s₂ * x * s₂ ∈ D ∧
      star s₂ * x * s₁ = 0 := by
      intro x; refine ⟨fun hx ↦ ?_, fun ⟨a, b, c⟩ ↦ hD_blocks x a b c⟩
      let S : Submodule ℂ B.Alg :=
        { carrier := { y | star s₁ * y * s₁ ∈ D ∧ star s₂ * y * s₂ ∈ D ∧ star s₂ * y * s₁ = 0 }
          add_mem' := fun ha hb ↦ ⟨by rw [mul_add, add_mul]; exact D.add_mem ha.1 hb.1,
            by rw [mul_add, add_mul]; exact D.add_mem ha.2.1 hb.2.1,
            by rw [mul_add, add_mul, ha.2.2, hb.2.2, add_zero]⟩
          zero_mem' := by simp [D.zero_mem]
          smul_mem' := fun c _ ha ↦ ⟨by rw [mul_smul_comm, smul_mul_assoc]; exact D.smul_mem c ha.1,
            by rw [mul_smul_comm, smul_mul_assoc]; exact D.smul_mem c ha.2.1,
            by rw [mul_smul_comm, smul_mul_assoc, ha.2.2, smul_zero]⟩ }
      have hS_closed : IsClosed (S : Set B.Alg) :=
        (hD_closed.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter
        ((hD_closed.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter
        (isClosed_eq ((continuous_const.mul continuous_id).mul continuous_const) continuous_const))
      refine hD_le S hS_closed ?_ ?_ ?_ hx
      · intro y hy
        have hyD := hD_blocks y hy.1 hy.2.1 hy.2.2
        refine ⟨?_, ?_, ?_⟩
        · have : star s₁ * (s₁ * y * star s₁) * s₁ = y := by
            calc star s₁ * (s₁ * y * star s₁) * s₁ = (star s₁ * s₁) * y * (star s₁ * s₁) := by
                  simp only [mul_assoc]
              _ = y := by rw [h1, one_mul, mul_one]
          rwa [this]
        · have : star s₂ * (s₁ * y * star s₁) * s₂ = 0 := by
            calc star s₂ * (s₁ * y * star s₁) * s₂ = (star s₂ * s₁) * y * (star s₁ * s₂) := by
                  simp only [mul_assoc]
              _ = 0 := by rw [h21, zero_mul, zero_mul]
          rw [this]; exact D.zero_mem
        · calc star s₂ * (s₁ * y * star s₁) * s₁ = (star s₂ * s₁) * y * (star s₁ * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul, zero_mul]
      · intro y hy
        have hyD := hD_blocks y hy.1 hy.2.1 hy.2.2
        refine ⟨?_, ?_, ?_⟩
        · have : star s₁ * (s₂ * y * star s₂) * s₁ = 0 := by
            calc star s₁ * (s₂ * y * star s₂) * s₁ = (star s₁ * s₂) * y * (star s₂ * s₁) := by
                  simp only [mul_assoc]
              _ = 0 := by rw [h12, zero_mul, zero_mul]
          rw [this]; exact D.zero_mem
        · have : star s₂ * (s₂ * y * star s₂) * s₂ = y := by
            calc star s₂ * (s₂ * y * star s₂) * s₂ = (star s₂ * s₂) * y * (star s₂ * s₂) := by
                  simp only [mul_assoc]
              _ = y := by rw [h2, one_mul, mul_one]
          rwa [this]
        · calc star s₂ * (s₂ * y * star s₂) * s₁ = (star s₂ * s₂) * y * (star s₂ * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, mul_zero]
      · intro a
        refine ⟨?_, ?_, ?_⟩
        · have : star s₁ * (s₁ * a * star s₂) * s₁ = 0 := by
            calc star s₁ * (s₁ * a * star s₂) * s₁ = (star s₁ * s₁) * a * (star s₂ * s₁) := by
                  simp only [mul_assoc]
              _ = 0 := by rw [h21, mul_zero]
          rw [this]; exact D.zero_mem
        · have : star s₂ * (s₁ * a * star s₂) * s₂ = 0 := by
            calc star s₂ * (s₁ * a * star s₂) * s₂ = (star s₂ * s₁) * a * (star s₂ * s₂) := by
                  simp only [mul_assoc]
              _ = 0 := by rw [h21, zero_mul, zero_mul]
          rw [this]; exact D.zero_mem
        · calc star s₂ * (s₁ * a * star s₂) * s₁ = (star s₂ * s₁) * a * (star s₂ * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul, zero_mul]
    have hD_mul : ∀ x ∈ D, ∀ y ∈ D, x * y ∈ D := by
      let S : Submodule ℂ B.Alg :=
        { carrier := { u | ∀ v ∈ D, u * v ∈ D }
          add_mem' := fun ha hb v hv ↦ by rw [add_mul]; exact D.add_mem (ha v hv) (hb v hv)
          zero_mem' := fun v _ ↦ by rw [zero_mul]; exact D.zero_mem
          smul_mem' := fun c _ ha v hv ↦ by rw [smul_mul_assoc]; exact D.smul_mem c (ha v hv) }
      have hS_closed : IsClosed (S : Set B.Alg) := by
        have heq : (S : Set B.Alg) = ⋂ v : D, { u : B.Alg | u * (v : B.Alg) ∈ D } := by
          ext u; simp [S]
        rw [heq]; exact isClosed_iInter fun _ ↦ hD_closed.preimage (continuous_id.mul
          continuous_const)
      refine fun x hx y hy ↦ hD_le S hS_closed ?_ ?_ ?_ hx y hy
      · intro u hu v hv
        rw [hD_iff]
        refine ⟨?_, ?_, ?_⟩
        · have : star s₁ * (s₁ * u * star s₁ * v) * s₁ = u * (star s₁ * v * s₁) := by
            calc star s₁ * (s₁ * u * star s₁ * v) * s₁
                = (star s₁ * s₁) * (u * (star s₁ * v * s₁)) :=
                  by simp only [mul_assoc]
              _ = u * (star s₁ * v * s₁) := by rw [h1, one_mul]
          rw [this]; exact hu _ ((hD_iff v).mp hv).1
        · have : star s₂ * (s₁ * u * star s₁ * v) * s₂ = 0 := by
            calc star s₂ * (s₁ * u * star s₁ * v) * s₂ = (star s₂ * s₁) * (u * star s₁ * v * s₂) :=
                  by simp only [mul_assoc]
              _ = 0 := by rw [h21, zero_mul]
          rw [this]; exact D.zero_mem
        · calc star s₂ * (s₁ * u * star s₁ * v) * s₁ = (star s₂ * s₁) * (u * star s₁ * v * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul]
      · intro u hu v hv
        rw [hD_iff]
        refine ⟨?_, ?_, ?_⟩
        · have : star s₁ * (s₂ * u * star s₂ * v) * s₁ = 0 := by
            calc star s₁ * (s₂ * u * star s₂ * v) * s₁ = (star s₁ * s₂) * (u * star s₂ * v * s₁) :=
                  by simp only [mul_assoc]
              _ = 0 := by rw [h12, zero_mul]
          rw [this]; exact D.zero_mem
        · have : star s₂ * (s₂ * u * star s₂ * v) * s₂ = u * (star s₂ * v * s₂) := by
            calc star s₂ * (s₂ * u * star s₂ * v) * s₂
                = (star s₂ * s₂) * (u * (star s₂ * v * s₂)) :=
                  by simp only [mul_assoc]
              _ = u * (star s₂ * v * s₂) := by rw [h2, one_mul]
          rw [this]; exact hu _ ((hD_iff v).mp hv).2.1
        · calc star s₂ * (s₂ * u * star s₂ * v) * s₁ = (star s₂ * s₂) * u * (star s₂ * v * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [((hD_iff v).mp hv).2.2, mul_zero]
      · intro a v hv
        rw [hD_iff]
        refine ⟨?_, ?_, ?_⟩
        · have : star s₁ * (s₁ * a * star s₂ * v) * s₁ = 0 := by
            calc star s₁ * (s₁ * a * star s₂ * v) * s₁ = (star s₁ * s₁) * a * (star s₂ * v * s₁) :=
                  by simp only [mul_assoc]
              _ = 0 := by rw [((hD_iff v).mp hv).2.2, mul_zero]
          rw [this]; exact D.zero_mem
        · have : star s₂ * (s₁ * a * star s₂ * v) * s₂ = 0 := by
            calc star s₂ * (s₁ * a * star s₂ * v) * s₂ = (star s₂ * s₁) * (a * star s₂ * v * s₂) :=
                  by simp only [mul_assoc]
              _ = 0 := by rw [h21, zero_mul]
          rw [this]; exact D.zero_mem
        · calc star s₂ * (s₁ * a * star s₂ * v) * s₁ = (star s₂ * s₁) * (a * star s₂ * v * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul]
    have hD_ker : ∀ x ∈ D, ω x = 0 := by
      let K : Submodule ℂ B.Alg := LinearMap.ker ω.toLinearMap
      have hK_closed : IsClosed (K : Set B.Alg) :=
        isClosed_eq (posMap_continuous ω) continuous_const
      refine fun x hx ↦ hD_le K hK_closed ?_ ?_ ?_ hx
      · intro y hy
        change ω (s₁ * y * star s₁) = 0
        have hy0 : ω y = 0 := hy
        have hc := hω2 (s₁ * y * star s₁)
        have ha : star s₁ * (s₁ * y * star s₁) * s₁ = y := by
          calc star s₁ * (s₁ * y * star s₁) * s₁ = (star s₁ * s₁) * y * (star s₁ * s₁) := by
                simp only [mul_assoc]
            _ = y := by rw [h1, one_mul, mul_one]
        have hb : star s₂ * (s₁ * y * star s₁) * s₂ = 0 := by
          calc star s₂ * (s₁ * y * star s₁) * s₂ = (star s₂ * s₁) * y * (star s₁ * s₂) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul, zero_mul]
        rw [ha, hb, hy0, map_zero, mul_zero, mul_zero, add_zero] at hc
        exact hc.symm
      · intro y hy
        change ω (s₂ * y * star s₂) = 0
        have hy0 : ω y = 0 := hy
        have hc := hω2 (s₂ * y * star s₂)
        have ha : star s₁ * (s₂ * y * star s₂) * s₁ = 0 := by
          calc star s₁ * (s₂ * y * star s₂) * s₁ = (star s₁ * s₂) * y * (star s₂ * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h12, zero_mul, zero_mul]
        have hb : star s₂ * (s₂ * y * star s₂) * s₂ = y := by
          calc star s₂ * (s₂ * y * star s₂) * s₂ = (star s₂ * s₂) * y * (star s₂ * s₂) := by
                simp only [mul_assoc]
            _ = y := by rw [h2, one_mul, mul_one]
        rw [ha, hb, hy0, map_zero, mul_zero, mul_zero, add_zero] at hc
        exact hc.symm
      · intro a
        change ω (s₁ * a * star s₂) = 0
        exact hc12 a
    have hD_acyc : ∀ x ∈ D, (0 : B.Alg) ≤ x → x = 0 := fun x hx hpos ↦ by
      rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hpos
      rcases hpos with ⟨y, rfl⟩
      have hy0 : y = 0 := hfaith y (hD_ker _ hx)
      simp [hy0]
    have hD_gen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ (D : Set B.Alg)) = ⊤ := by
      let A : StarSubalgebra ℂ B.Alg :=
        StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ (D : Set B.Alg))
      have hdir_le : ∀ x ∈ D, x ∈ A := fun x hx ↦
        StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ (D : Set B.Alg) hx)
      have he : s₁ * star s₂ ∈ A := hdir_le _ (by simpa using hD_cross 1)
      have hes : s₂ * star s₁ ∈ A := by have h := star_mem he; simpa [star_mul, star_star] using h
      have hp2 : s₂ * star s₂ ∈ A := by
        have h : (s₂ * star s₁) * (s₁ * star s₂) = s₂ * star s₂ := by
          calc (s₂ * star s₁) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by
                simp only [mul_assoc]
            _ = s₂ * star s₂ := by rw [h1, mul_one]
        rw [← h]; exact mul_mem hes he
      have hx1 : s₁ * s₁ * star s₂ ∈ A := hdir_le _ (hD_cross s₁)
      have hx2 : s₁ * s₂ * star s₂ ∈ A := hdir_le _ (hD_cross s₂)
      have hs1 : s₁ ∈ A := by
        have heq : (s₁ * s₁ * star s₂) * (s₂ * star s₁) + (s₁ * s₂ * star s₂) * (s₂ * star s₂) =
          s₁ := by
          calc (s₁ * s₁ * star s₂) * (s₂ * star s₁) + (s₁ * s₂ * star s₂) * (s₂ * star s₂)
              = s₁ * s₁ * (star s₂ * s₂) * star s₁ + s₁ * s₂ * (star s₂ * s₂) * star s₂ := by
                simp only [mul_assoc]
            _ = s₁ * (s₁ * star s₁ + s₂ * star s₂) := by
              rw [h2, mul_one, mul_add]; simp only [mul_assoc, one_mul]
            _ = s₁ := by rw [hsum, mul_one]
        rw [← heq]; exact add_mem (mul_mem hx1 hes) (mul_mem hx2 hp2)
      have hs2 : s₂ ∈ A := by
        have heq : (s₂ * star s₁) * (s₁ * s₁ * star s₂) * (s₂ * star s₁) +
          (s₂ * star s₁) * (s₁ * s₂ * star s₂) = s₂ := by
          calc (s₂ * star s₁) * (s₁ * s₁ * star s₂) * (s₂ * star s₁) +
            (s₂ * star s₁) * (s₁ * s₂ * star s₂)
              = s₂ * (star s₁ * s₁) * s₁ * (star s₂ * s₂) * star s₁ +
                s₂ * (star s₁ * s₁) * s₂ * star s₂ := by simp only [mul_assoc]
            _ = s₂ * (s₁ * star s₁ + s₂ * star s₂) := by
              rw [h1, h2, mul_one, mul_add]; simp only [mul_assoc, mul_one]
            _ = s₂ := by rw [hsum, mul_one]
        rw [← heq]; exact add_mem (mul_mem (mul_mem hes hx1) hes) (mul_mem hes hx2)
      have hadj : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ A := by
        rw [StarAlgebra.adjoin_le_iff]; rintro x (rfl | rfl)
        · exact hs1
        · exact hs2
      have htop := StarSubalgebra.topologicalClosure_minimal hadj
        (StarSubalgebra.isClosed_topologicalClosure _)
      rw [hgen] at htop; exact top_unique htop
    have hflip_dir : ∀ x : B.Alg, x ∈ D ↔ star (flipAut x) ∈ D := by
      have himp : ∀ u ∈ D, star (flipAut u) ∈ D := by
        let S : Submodule ℂ B.Alg :=
          { carrier := { u | star (flipAut u) ∈ D }
            add_mem' := fun {a b} ha hb ↦ by
              change star (flipAut (a + b)) ∈ D
              rw [map_add, star_add]; exact D.add_mem ha hb
            zero_mem' := by
              change star (flipAut 0) ∈ D
              rw [map_zero, star_zero]; exact D.zero_mem
            smul_mem' := fun c a ha ↦ by
              change star (flipAut (c • a)) ∈ D
              rw [map_smul, star_smul]; exact D.smul_mem (star c) ha }
        have hS_closed : IsClosed (S : Set B.Alg) :=
          hD_closed.preimage (continuous_star.comp (StarAlgEquiv.isometry flipAut).continuous)
        refine fun u hu ↦ hD_le S hS_closed ?_ ?_ ?_ hu
        · intro v hv; change star (flipAut (s₁ * v * star s₁)) ∈ D
          rw [map_mul, map_mul, map_star, hflip, star_mul, star_mul, star_star,
            ← mul_assoc]; exact hD_right hv
        · intro v hv; change star (flipAut (s₂ * v * star s₂)) ∈ D
          rw [map_mul, map_mul, map_star, hflip2, star_mul, star_mul, star_star,
            ← mul_assoc]; exact hD_left hv
        · intro a; change star (flipAut (s₁ * a * star s₂)) ∈ D
          rw [map_mul, map_mul, map_star, hflip, hflip2, star_mul, star_mul, star_star,
            ← mul_assoc]; exact hD_cross _
      intro x
      refine ⟨himp x, fun h ↦ ?_⟩
      have h' := himp _ h
      rwa [map_star, hflip_inv, star_star] at h'
    have hsign_dir : ∀ x : B.Alg, x ∈ D ↔ signAut x ∈ D := by
      have himp : ∀ u ∈ D, signAut u ∈ D := by
        let S : Submodule ℂ B.Alg :=
          { carrier := { u | signAut u ∈ D }
            add_mem' :=
              fun ha hb ↦ by change signAut (_ + _) ∈ D; rw [map_add]; exact D.add_mem ha hb
            zero_mem' := by change signAut 0 ∈ D; rw [map_zero]; exact D.zero_mem
            smul_mem' := fun c _ ha ↦ by
              change signAut (c • _) ∈ D; rw [map_smul]; exact D.smul_mem c ha }
        have hS_closed : IsClosed (S : Set B.Alg) :=
          hD_closed.preimage (StarAlgEquiv.isometry signAut).continuous
        refine fun u hu ↦ hD_le S hS_closed ?_ ?_ ?_ hu
        · intro v hv; change signAut (s₁ * v * star s₁) ∈ D
          rw [map_mul, map_mul, map_star, hsign1, star_neg, neg_mul, mul_neg, neg_mul,
            neg_neg]; exact hD_left hv
        · intro v hv; change signAut (s₂ * v * star s₂) ∈ D
          rw [map_mul, map_mul, map_star, hsign2, star_neg, neg_mul, mul_neg, neg_mul,
            neg_neg]; exact hD_right hv
        · intro a; change signAut (s₁ * a * star s₂) ∈ D
          rw [map_mul, map_mul, map_star, hsign1, hsign2, star_neg, neg_mul, mul_neg, neg_mul,
            neg_neg]; exact hD_cross _
      intro x; exact ⟨himp x, fun h ↦ by have h' := himp _ h; rwa [hsign_inv] at h'⟩
    let P : B.Alg := s₁ * star s₁
    let Q : B.Alg := s₂ * star s₂
    let e : B.Alg := s₁ * star s₂
    have hP : IsProjection P :=
      ⟨by
        rw [star_mul, star_star]
        calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
       by change star (s₁ * star s₁) = _; rw [star_mul, star_star]⟩
    have hQ : IsProjection Q :=
      ⟨by
        rw [star_mul, star_star]
        calc (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by
              simp only [mul_assoc]
          _ = s₂ * star s₂ := by rw [h2, mul_one],
       by change star (s₂ * star s₂) = _; rw [star_mul, star_star]⟩
    have hPQ : P * Q = 0 := by
      calc (s₁ * star s₁) * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul]
    have hQP : Q * P = 0 := by
      calc (s₂ * star s₂) * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    have hest : e * star e = P := by
      rw [star_mul, star_star]
      calc (s₁ * star s₂) * (s₂ * star s₁) = s₁ * (star s₂ * s₂) * star s₁ := by
            simp only [mul_assoc]
        _ = P := by rw [h2, mul_one]
    have hste : star e * e = Q := by
      rw [star_mul, star_star]
      calc (s₂ * star s₁) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by
            simp only [mul_assoc]
        _ = Q := by rw [h1, mul_one]
    have he_ne : e ≠ 0 := by
      intro h0
      have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) h0
      simp only [e, mul_zero, zero_mul] at h
      have heq : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
        calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
              simp only [mul_assoc]
          _ = 1 := by rw [h1, h2, mul_one]
      rw [heq] at h; exact one_ne_zero h
    have hPe : P * e = e := by
      calc (s₁ * star s₁) * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by
            simp only [mul_assoc]
      _ = e := by rw [h1, mul_one]
    have heQ : e * Q = e := by
      calc (s₁ * star s₂) * (s₂ * star s₂) = s₁ * (star s₂ * s₂) * star s₂ := by
            simp only [mul_assoc]
      _ = e := by rw [h2, mul_one]
    exact ⟨D, ⟨hD_closed, hD_mul, hD_acyc, hD_gen⟩, hflip_dir, hsign_dir, hω_flip, hω_sign,
      by simpa [e] using hD_cross 1, he_ne,
      hcent s₁ s₁ rfl hL1 hR1, hcent s₂ s₂ rfl hL2 hR2, hcent s₁ s₂ hωeq hL1 hR2⟩
  have hmat_part :
      ∃ α : B.Alg →⋆ₐ[ℂ] B.Alg,
        (∀ x : B.Alg, ω (α x) = ω x) ∧ ¬ Function.Surjective α ∧
        (∀ x : B.Alg, x ∈ stateCentralizer ω → α x ∈ stateCentralizer ω) ∧
        s₁ ∉ stateCentralizer ω ∧
        (∀ x : B.Alg, (s₁ * star s₁) * α x = α x * (s₁ * star s₁)) ∧
        (∀ x : B.Alg, (s₂ * star s₂) * α x = α x * (s₂ * star s₂)) ∧
        (∀ x : B.Alg, (s₁ * star s₂) * α x = α x * (s₁ * star s₂)) ∧
        (∀ x : B.Alg, ω ((s₁ * star s₁) * α x) = ω (s₁ * star s₁) * ω x) ∧
        (∀ x : B.Alg, ω ((s₂ * star s₂) * α x) = ω (s₂ * star s₂) * ω x) ∧
        (∀ x : B.Alg, ω ((s₁ * star s₂) * α x) = 0) := by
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
        commutes' := fun r ↦ by
          simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
            ← smul_add, hsum]
        map_star' := fun x ↦ by
          simp only [star_add, star_mul, star_star, mul_assoc] }
    have hα_inv : ∀ x : B.Alg, ω (α x) = ω x := fun x ↦ by
      change ω (s₁ * x * star s₁ + s₂ * x * star s₂) = ω x
      rw [map_add, hc11, hc22, ← add_mul, ← map_add, hsum, hω1, one_mul]
    have hnsurj : ¬ Function.Surjective α := by
      intro hsurj
      rcases hsurj (s₁ * star s₁) with ⟨x, hx⟩
      have hleft : star s₁ * α x * s₁ = x := by
        change star s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * s₁ = x
        rw [mul_add, add_mul]
        have ha : star s₁ * (s₁ * x * star s₁) * s₁ = x := by
          calc star s₁ * (s₁ * x * star s₁) * s₁ = (star s₁ * s₁) * x * (star s₁ * s₁) := by
                simp only [mul_assoc]
            _ = x := by rw [h1, one_mul, mul_one]
        have hb : star s₁ * (s₂ * x * star s₂) * s₁ = 0 := by
          calc star s₁ * (s₂ * x * star s₂) * s₁ = (star s₁ * s₂) * x * (star s₂ * s₁) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h12, zero_mul, zero_mul]
        rw [ha, hb, add_zero]
      have hright : star s₂ * α x * s₂ = x := by
        change star s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * s₂ = x
        rw [mul_add, add_mul]
        have ha : star s₂ * (s₁ * x * star s₁) * s₂ = 0 := by
          calc star s₂ * (s₁ * x * star s₁) * s₂ = (star s₂ * s₁) * x * (star s₁ * s₂) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul, zero_mul]
        have hb : star s₂ * (s₂ * x * star s₂) * s₂ = x := by
          calc star s₂ * (s₂ * x * star s₂) * s₂ = (star s₂ * s₂) * x * (star s₂ * s₂) := by
                simp only [mul_assoc]
            _ = x := by rw [h2, one_mul, mul_one]
        rw [ha, hb, zero_add]
      rw [hx] at hleft hright
      have h1x : (1 : B.Alg) = x := by
        rw [← hleft]
        calc (1 : B.Alg) = (star s₁ * s₁) * (star s₁ * s₁) := by rw [h1, mul_one]
          _ = star s₁ * (s₁ * star s₁) * s₁ := by simp only [mul_assoc]
      have h0x : (0 : B.Alg) = x := by
        rw [← hright]
        calc (0 : B.Alg) = (star s₂ * s₁) * (star s₁ * s₂) := by rw [h21, zero_mul]
          _ = star s₂ * (s₁ * star s₁) * s₂ := by simp only [mul_assoc]
      exact one_ne_zero (h1x.trans h0x.symm)
    have hbranch_cent : ∀ a : B.Alg,
        (∀ y, ω (a * y) = ω (a * star a) * ω (y * a)) →
        (∀ y, ω (a * star a) * ω (star a * y) = ω (y * star a)) →
        ∀ x ∈ stateCentralizer ω, a * x * star a ∈ stateCentralizer ω := fun a hLa hRa x hx y ↦ by
      calc ω ((a * x * star a) * y) = ω (a * (x * star a * y)) := by simp only [mul_assoc]
        _ = ω (a * star a) * ω (x * (star a * y * a)) := by rw [hLa]; simp only [mul_assoc]
        _ = ω (a * star a) * ω ((star a * y * a) * x) := by rw [hx]
        _ = ω (a * star a) * ω (star a * (y * a * x)) := by simp only [mul_assoc]
        _ = ω (y * (a * x * star a)) := by rw [hRa]; simp only [mul_assoc]
    have hα_cent : ∀ x : B.Alg, x ∈ stateCentralizer ω → α x ∈ stateCentralizer ω := fun x hx ↦
      add_mem (hbranch_cent s₁ hL1 hR1 x hx) (hbranch_cent s₂ hL2 hR2 x hx)
    have hv : s₁ ∉ stateCentralizer ω := by
      intro hcent
      have h := congrArg Complex.re (hcent (star s₁))
      rw [h1, hω1, Complex.one_re] at h
      exact ne_of_lt hωs1_lt1 h
    let P : B.Alg := s₁ * star s₁
    let Q : B.Alg := s₂ * star s₂
    let e : B.Alg := s₁ * star s₂
    have hP : IsProjection P :=
      ⟨by dsimp only [P]; rw [star_mul, star_star, mul_assoc, ← mul_assoc (star s₁) s₁, h1,
            one_mul],
       by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
    have hQ : IsProjection Q :=
      ⟨by dsimp only [Q]; rw [star_mul, star_star, mul_assoc, ← mul_assoc (star s₂) s₂, h2,
            one_mul],
       by change star (s₂ * star s₂) = s₂ * star s₂; rw [star_mul, star_star]⟩
    have hPQ : P * Q = 0 := by
      dsimp only [P, Q]
      calc (s₁ * star s₁) * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul]
    have he_star : e * star e = P := by
      dsimp only [e, P]
      calc (s₁ * star s₂) * star (s₁ * star s₂) = s₁ * (star s₂ * s₂) * star s₁ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = s₁ * star s₁ := by rw [h2, mul_one]
    have hstar_e : star e * e = Q := by
      dsimp only [e, Q]
      calc star (s₁ * star s₂) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by
            simp only [star_mul, star_star, mul_assoc]
        _ = s₂ * star s₂ := by rw [h1, mul_one]
    have he_sq : e * e = 0 := by
      dsimp only [e]
      calc (s₁ * star s₂) * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    have hcent : ∀ a b : B.Alg,
        ω (a * star a) = ω (b * star b) →
        (∀ y, ω (a * y) = ω (a * star a) * ω (y * a)) →
        (∀ y, ω (b * star b) * ω (star b * y) = ω (y * star b)) →
        a * star b ∈ stateCentralizer ω := fun a b hωab hLa hRb y ↦ by
      calc ω ((a * star b) * y) = ω (a * (star b * y)) := by rw [mul_assoc]
        _ = ω (a * star a) * ω (star b * (y * a)) := by rw [hLa, mul_assoc]
        _ = ω (b * star b) * ω (star b * (y * a)) := by rw [hωab]
        _ = ω (y * (a * star b)) := by rw [hRb, mul_assoc]
    have hP_cent : P ∈ stateCentralizer ω := hcent s₁ s₁ rfl hL1 hR1
    have hQ_cent : Q ∈ stateCentralizer ω := hcent s₂ s₂ rfl hL2 hR2
    have he_cent : e ∈ stateCentralizer ω := hcent s₁ s₂ hωeq hL1 hR2
    have hωe : ω e = 0 := by simpa [e] using hc12 1
    have hPα_eq : ∀ x : B.Alg, P * α x = s₁ * x * star s₁ := fun x ↦ by
      change (s₁ * star s₁) * (s₁ * x * star s₁ + s₂ * x * star s₂) = s₁ * x * star s₁
      rw [mul_add]
      have ha : (s₁ * star s₁) * (s₁ * x * star s₁) = s₁ * x * star s₁ := by
        calc (s₁ * star s₁) * (s₁ * x * star s₁) = s₁ * (star s₁ * s₁) * x * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * x * star s₁ := by rw [h1, mul_one]
      have hb : (s₁ * star s₁) * (s₂ * x * star s₂) = 0 := by
        calc (s₁ * star s₁) * (s₂ * x * star s₂) = s₁ * (star s₁ * s₂) * x * star s₂ := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
      rw [ha, hb, add_zero]
    have hαP_eq : ∀ x : B.Alg, α x * P = s₁ * x * star s₁ := fun x ↦ by
      change (s₁ * x * star s₁ + s₂ * x * star s₂) * (s₁ * star s₁) = s₁ * x * star s₁
      rw [add_mul]
      have ha : (s₁ * x * star s₁) * (s₁ * star s₁) = s₁ * x * star s₁ := by
        calc (s₁ * x * star s₁) * (s₁ * star s₁) = s₁ * x * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * x * star s₁ := by rw [h1, mul_one]
      have hb : (s₂ * x * star s₂) * (s₁ * star s₁) = 0 := by
        calc (s₂ * x * star s₂) * (s₁ * star s₁) = s₂ * x * (star s₂ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero, zero_mul]
      rw [ha, hb, add_zero]
    have hQα_eq : ∀ x : B.Alg, Q * α x = s₂ * x * star s₂ := fun x ↦ by
      change (s₂ * star s₂) * (s₁ * x * star s₁ + s₂ * x * star s₂) = s₂ * x * star s₂
      rw [mul_add]
      have ha : (s₂ * star s₂) * (s₁ * x * star s₁) = 0 := by
        calc (s₂ * star s₂) * (s₁ * x * star s₁) = s₂ * (star s₂ * s₁) * x * star s₁ := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
      have hb : (s₂ * star s₂) * (s₂ * x * star s₂) = s₂ * x * star s₂ := by
        calc (s₂ * star s₂) * (s₂ * x * star s₂) = s₂ * (star s₂ * s₂) * x * star s₂ := by
              simp only [mul_assoc]
          _ = s₂ * x * star s₂ := by rw [h2, mul_one]
      rw [ha, hb, zero_add]
    have hαQ_eq : ∀ x : B.Alg, α x * Q = s₂ * x * star s₂ := fun x ↦ by
      change (s₁ * x * star s₁ + s₂ * x * star s₂) * (s₂ * star s₂) = s₂ * x * star s₂
      rw [add_mul]
      have ha : (s₁ * x * star s₁) * (s₂ * star s₂) = 0 := by
        calc (s₁ * x * star s₁) * (s₂ * star s₂) = s₁ * x * (star s₁ * s₂) * star s₂ := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero, zero_mul]
      have hb : (s₂ * x * star s₂) * (s₂ * star s₂) = s₂ * x * star s₂ := by
        calc (s₂ * x * star s₂) * (s₂ * star s₂) = s₂ * x * (star s₂ * s₂) * star s₂ := by
              simp only [mul_assoc]
          _ = s₂ * x * star s₂ := by rw [h2, mul_one]
      rw [ha, hb, zero_add]
    have heα_eq : ∀ x : B.Alg, e * α x = s₁ * x * star s₂ := fun x ↦ by
      change (s₁ * star s₂) * (s₁ * x * star s₁ + s₂ * x * star s₂) = s₁ * x * star s₂
      rw [mul_add]
      have ha : (s₁ * star s₂) * (s₁ * x * star s₁) = 0 := by
        calc (s₁ * star s₂) * (s₁ * x * star s₁) = s₁ * (star s₂ * s₁) * x * star s₁ := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
      have hb : (s₁ * star s₂) * (s₂ * x * star s₂) = s₁ * x * star s₂ := by
        calc (s₁ * star s₂) * (s₂ * x * star s₂) = s₁ * (star s₂ * s₂) * x * star s₂ := by
              simp only [mul_assoc]
          _ = s₁ * x * star s₂ := by rw [h2, mul_one]
      rw [ha, hb, zero_add]
    have hαe_eq : ∀ x : B.Alg, α x * e = s₁ * x * star s₂ := fun x ↦ by
      change (s₁ * x * star s₁ + s₂ * x * star s₂) * (s₁ * star s₂) = s₁ * x * star s₂
      rw [add_mul]
      have ha : (s₁ * x * star s₁) * (s₁ * star s₂) = s₁ * x * star s₂ := by
        calc (s₁ * x * star s₁) * (s₁ * star s₂) = s₁ * x * (star s₁ * s₁) * star s₂ := by
              simp only [mul_assoc]
          _ = s₁ * x * star s₂ := by rw [h1, mul_one]
      have hb : (s₂ * x * star s₂) * (s₁ * star s₂) = 0 := by
        calc (s₂ * x * star s₂) * (s₁ * star s₂) = s₂ * x * (star s₂ * s₁) * star s₂ := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero, zero_mul]
      rw [ha, hb, add_zero]
    have hωQ_pos : 0 < (ω Q).re := by dsimp only [Q]; rw [← hωeq]; exact hωs1_pos
    exact ⟨α, hα_inv, hnsurj, hα_cent, hv,
      fun x ↦ (hPα_eq x).trans (hαP_eq x).symm,
      fun x ↦ (hQα_eq x).trans (hαQ_eq x).symm,
      fun x ↦ (heα_eq x).trans (hαe_eq x).symm,
      fun x ↦ by rw [hPα_eq, hc11],
      fun x ↦ by rw [hQα_eq, hc22],
      fun x ↦ by rw [heα_eq, hc12]⟩
  rcases hsym_part with
    ⟨D, hD, hflip_dir, hsign_dir, hω_flip, hω_sign, heD, he_ne, hP_cent, hQ_cent, he_cent⟩
  rcases hmat_part with
    ⟨α, hα_inv, hnsurj, hα_cent, hs1_ncent, hPα, hQα, heα, hωPα, hωQα, hωeα⟩
  let e : B.Alg := s₁ * star s₂
  have hest : e * star e = s₁ * star s₁ := by
    calc (s₁ * star s₂) * star (s₁ * star s₂)
        = s₁ * (star s₂ * s₂) * star s₁ := by rw [star_mul, star_star]; simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h2, mul_one]
  have hste : star e * e = s₂ * star s₂ := by
    calc star (s₁ * star s₂) * (s₁ * star s₂)
        = s₂ * (star s₁ * s₁) * star s₂ := by rw [star_mul, star_star]; simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [h1, mul_one]
  refine ⟨ω, D, α, flipAut, signAut, e, hω1, hfaith, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnsurj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, heD, he_ne, ?_, ?_, he_cent, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; exact flipAut.symm_apply_eq.mpr (hflip_inv x).symm
  · ext x; exact signAut.symm_apply_eq.mpr (hsign_inv x).symm
  · ext x; exact (hcomm x).symm
  · ext y
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩; exact (hflip_dir x).mp hx
    · intro hy
      refine ⟨flipAut (star (flipAut y)), ⟨star (flipAut y), (hflip_dir y).mp hy, rfl⟩, ?_⟩
      rw [map_star, hflip_inv, star_star]
  · ext y
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hsign_dir x).mp hx
    · intro hy; exact ⟨signAut y, (hsign_dir y).mp hy, hsign_inv y⟩
  · ext x; exact hω_flip x
  · ext x; exact hω_sign x
  · ext x; exact hα_inv x
  · rintro _ ⟨x, hx, rfl⟩; exact hα_cent x hx
  · intro htop; exact hs1_ncent (htop ▸ trivial)
  · rw [hest]
    refine ⟨?_, by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
    rw [star_mul, star_star]
    calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
          simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  · rw [hste]
    refine ⟨?_, by change star (s₂ * star s₂) = s₂ * star s₂; rw [star_mul, star_star]⟩
    rw [star_mul, star_star]
    calc (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by
          simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [h2, mul_one]
  · rw [hest, hste]; exact hsum
  · rw [hest, hste, map_mul, map_star, hflip]
  · rw [hest, map_mul, map_star, hsign1, star_neg, neg_mul, mul_neg, neg_neg]
  · rwa [hest]
  · rwa [hste]
  · rw [hest, hste]; exact hωeq
  · rw [hest]; exact hωs1_pos
  · rw [hest]; exact hωs1_lt1
  · simpa [e] using hc12 1
  · ext x; change (e * star e) * α x - α x * (e * star e) = 0; rw [hest, hPα x, sub_self]
  · ext x; change (star e * e) * α x - α x * (star e * e) = 0; rw [hste, hQα x, sub_self]
  · ext x; change e * α x - α x * e = 0; rw [heα x, sub_self]
  · ext x; change ω ((e * star e) * α x) = ω (e * star e) * ω x; rw [hest, hωPα x]
  · ext x; change ω ((star e * e) * α x) = ω (star e * e) * ω x; rw [hste, hωQα x]
  · ext x; change ω (e * α x) = 0; exact hωeα x

/-- `B` admits a faithful Klein-4-invariant normalized state `ω` together with a directed subspace
`D` and a nonzero directed centralizer partial isometry `e ∈ D ∩ stateCentralizer ω` whose
complementary projections `e * star e` and `star e * e` are swapped by `flipAut`. -/
theorem exists_symmetric_splitting_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (D : Submodule ℂ B.Alg) (e : B.Alg)
      (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ B.IsDirectedSubspace D ∧
      flipAut.symm = flipAut ∧ signAut.symm = signAut ∧
      flipAut.trans signAut = signAut.trans flipAut ∧
      star '' (flipAut '' (D : Set B.Alg)) = (D : Set B.Alg) ∧
      signAut '' (D : Set B.Alg) = (D : Set B.Alg) ∧
      pullbackPosMap flipAut.toStarAlgHom ω = ω ∧
      pullbackPosMap signAut.toStarAlgHom ω = ω ∧
      IsProjection (e * star e) ∧ IsProjection (star e * e) ∧
      e * star e + star e * e = 1 ∧
      flipAut (e * star e) = star e * e ∧ signAut (e * star e) = e * star e ∧
      e ∈ D ∧ e ≠ 0 ∧
      e * star e ∈ stateCentralizer ω ∧ star e * e ∈ stateCentralizer ω ∧
      e ∈ stateCentralizer ω ∧
      ω (e * star e) = ω (star e * e) ∧ ω (e * star e) ≠ 0 ∧ ω e = 0 := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, D, _, flipAut, signAut, e, hω1, hfaith, hD, hflip_symm, hsign_symm, hcomm,
      hflip_dir, hsign_dir, hω_flip, hω_sign, _, _, _, _, hP, hQ, hsum,
      hflipP, hsignP, heD, he_ne, hP_cent, hQ_cent, he_cent, hωeq, hωP_pos, _, hωe, _⟩
  have hωP_ne : ω (e * star e) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
  exact ⟨ω, D, e, flipAut, signAut, hω1, hfaith, hD, hflip_symm, hsign_symm, hcomm,
    hflip_dir, hsign_dir, hω_flip, hω_sign, hP, hQ, hsum, hflipP, hsignP,
    heD, he_ne, hP_cent, hQ_cent, he_cent, hωeq, hωP_ne, hωe⟩

/-- `B` admits a faithful normalized state `ω`, a `ω`-preserving `*-endomorphism` `α`, and a
centralizer projection `P` such that `P * α P` is a smaller centralizer subprojection. -/
theorem exists_faithful_centralizer_subproj :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      IsProjection P ∧ IsProjection (P * α P) ∧
      P ∈ stateCentralizer ω ∧ P * α P ∈ stateCentralizer ω ∧
      Commute P (α P) ∧ 0 < (ω (P * α P)).re ∧
      (ω (P * α P)).re < (ω P).re ∧ (ω P).re < 1 := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, _, α, _, _, e, hω1, hfaith, _, _, _, _, _, _, _, _, hα_inv, _, hα_cent, _,
      hP, _, _, _, _, _, _, hP_cent, _, _, _, hωP_pos, hωP_lt1, _,
      hPα_ad, _, _, hωPα_clm, _⟩
  set P := e * star e
  have hα_inv' : ∀ x : B.Alg, ω (α x) = ω x := fun x ↦ congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hα_inv
  have hPα : P * α P = α P * P := sub_eq_zero.mp (congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T P) hPα_ad)
  have hωPα : ω (P * α P) = ω P * ω P := by
    have h := congrArg (fun f : StrongDual ℂ B.Alg ↦ f P) hωPα_clm
    change ω (P * α P) = ω P * ω P at h
    exact h
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hαP_proj : IsProjection (α P) :=
    ⟨by rw [← map_star, ← map_mul, hP.1],
     by change star (α P) = α P; rw [← map_star, hP.2.star_eq]⟩
  have hαPsq : α P * α P = α P := by simpa only [hαP_proj.2.star_eq] using hαP_proj.1
  have hαP_cent : α P ∈ stateCentralizer ω := hα_cent ⟨P, hP_cent, rfl⟩
  have hQ_sa : IsSelfAdjoint (P * α P) := by
    change star (P * α P) = P * α P
    rw [star_mul, hαP_proj.2.star_eq, hP.2.star_eq, hPα]
  have hQ : IsProjection (P * α P) := by
    refine ⟨?_, hQ_sa⟩
    rw [hQ_sa.star_eq]
    calc (P * α P) * (P * α P) = P * (α P * P) * α P := by simp only [mul_assoc]
      _ = (P * P) * (α P * α P) := by rw [← hPα]; simp only [mul_assoc]
      _ = P * α P := by rw [hPsq, hαPsq]
  have hPQ : P * (P * α P) = P * α P := by rw [← mul_assoc, hPsq]
  have hωP_real : ω P = ((ω P).re : ℂ) := by
    have hnn : (0 : ℂ) ≤ ω P := by
      have : P = star P * P := hP.1.symm
      rw [this]; exact posMap_nonneg ω (star_mul_self_nonneg P)
    exact Complex.ext rfl (Complex.le_def.mp hnn).2.symm
  have hωQ_re : (ω (P * α P)).re = (ω P).re * (ω P).re := by
    rw [hωPα]; conv_lhs => rw [hωP_real]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨ω, α, P, hω1, hfaith, hP, hQ, hP_cent, (stateCentralizer ω).mul_mem hP_cent hαP_cent,
    hPα, ?_, ?_, hωP_lt1⟩
  · rw [hωQ_re]; exact mul_pos hωP_pos hωP_pos
  · rw [hωQ_re]; nlinarith

/-- `B` admits a faithful normalized state `ω`, a `ω`-preserving `*-endomorphism` `α`, and a
centralizer partial isometry `e` whose projections `P = e * star e` and `α P` commute and factorize
under `ω`, while `P` fails to commute with the self-adjoint element `e + star e`. -/
theorem exists_faithful_independent_proj_pair :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (e : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      IsProjection (e * star e) ∧ IsProjection (α (e * star e)) ∧
      Commute (e * star e) (α (e * star e)) ∧
      e * star e ∈ stateCentralizer ω ∧ α (e * star e) ∈ stateCentralizer ω ∧
      IsSelfAdjoint (e + star e) ∧ ¬ Commute (e * star e) (e + star e) ∧
      0 < (ω (e * star e)).re ∧ (ω (e * star e)).re < 1 ∧
      0 < (ω (α (e * star e))).re ∧ (ω (α (e * star e))).re < 1 ∧
      ω ((e * star e) * α (e * star e)) = ω (e * star e) * ω (α (e * star e)) := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, _, α, _, _, e, hω1, hfaith, _, _, _, _, _, _, _, _, hα_inv, _, hα_cent, _,
      hP, hQ, hsum, _, _, _, he_ne, hP_cent, _, _, _, hωP_pos, hωP_lt1, _,
      hPα_ad, _, _, hωPα_clm, _⟩
  have hPsq : (e * star e) * (e * star e) = e * star e := by simpa only [hP.2.star_eq] using hP.1
  have hQsq : (star e * e) * (star e * e) = star e * e := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq_e : star e * e = 1 - e * star e := eq_sub_of_add_eq' hsum
  have hQP_e : (star e * e) * (e * star e) = 0 := by rw [hQeq_e, sub_mul, one_mul, hPsq, sub_self]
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
        _ = 0 := by rw [sub_mul, one_mul, hQsq, sub_self, zero_mul]
    have hn : ‖e * (1 - star e * e)‖ * ‖e * (1 - star e * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    have h1 : e * (1 - star e * e) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have he_sq : e * e = 0 := by
    calc e * e = (e * (star e * e)) * ((e * star e) * e) := by rw [he_Q, he_pi]
      _ = e * ((star e * e) * (e * star e)) * e := by simp only [mul_assoc]
      _ = 0 := by rw [hQP_e, mul_zero, zero_mul]
  set P := e * star e
  have hα_inv' : ∀ x : B.Alg, ω (α x) = ω x := fun x ↦ congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hα_inv
  have hPα : Commute P (α P) := sub_eq_zero.mp (congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T P) hPα_ad)
  have hωPα : ω (P * α P) = ω P * ω P :=
    congrArg (fun f : StrongDual ℂ B.Alg ↦ f P) hωPα_clm
  have hR : IsProjection (α P) :=
    ⟨by rw [← map_star, ← map_mul, hP.1],
     by change star (α P) = α P; rw [← map_star, hP.2.star_eq]⟩
  have hX_sa : IsSelfAdjoint (e + star e) := by
    change star (e + star e) = e + star e; rw [star_add, star_star, add_comm]
  have hP_ne0 : P ≠ 0 := fun h0 ↦ he_ne (by rw [← he_pi, h0, zero_mul])
  have hnc : ¬ Commute P (e + star e) := by
    intro hcomm
    have hPse : P * star e = 0 := by
      have heP : e * P = 0 := by rw [← mul_assoc, he_sq, zero_mul]
      have h := congrArg star heP; simpa [star_mul, hP.2.star_eq] using h
    have hPX : P * (e + star e) = e := by rw [mul_add, he_pi, hPse, add_zero]
    have hXP : (e + star e) * P = star e := by
      have h := congrArg star hPX; simpa [star_mul, hP.2.star_eq, hX_sa.star_eq] using h
    have heq : e = star e := hPX.symm.trans (hcomm.eq.trans hXP)
    exact hP_ne0 (by change e * star e = 0; rw [← heq, he_sq])
  have hωR : ω (α P) = ω P := hα_inv' P
  exact ⟨ω, α, e, hω1, hfaith, hP, hR, hPα, hP_cent, hα_cent ⟨P, hP_cent, rfl⟩,
    hX_sa, hnc, hωP_pos, hωP_lt1, by rw [hωR]; exact hωP_pos, by rw [hωR]; exact hωP_lt1,
    by rw [hωR]; exact hωPα⟩

/-- `B` admits a faithful normalized state `ω`. -/
theorem exists_state : ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧ IsFaithful ω := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with ⟨ω, _, _, _, _, _, hω1, hfaith, _⟩
  exact ⟨ω, hω1, hfaith⟩

/-- Every state `ω` on a `BoundedSystem` exhibits directional KMS asymmetry
`ω (x * star x) ≠ ω (star x * x)` on some element `x : B.Alg`. -/
theorem exists_kms_directional_asymmetry (ω : B.Alg →ₚ[ℂ] ℂ) (hω1 : ω 1 = 1) :
    ∃ x : B.Alg, ω (x * star x) ≠ ω (star x * x) := by
  by_contra h
  push Not at h
  have htr : ∀ a b : B.Alg, posMapCLM ω (a * b) = posMapCLM ω (b * a) := by
    intro a b
    have hpolL : (4 : ℂ) • (a * b) =
        (a + star b) * star (a + star b) - (a - star b) * star (a - star b) +
        Complex.I • ((a + Complex.I • star b) * star (a + Complex.I • star b) -
          (a - Complex.I • star b) * star (a - Complex.I • star b)) := by
      simp only [star_add, star_sub, star_smul, star_star, Complex.star_def, Complex.conj_I,
        add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_add, smul_sub, mul_neg, Complex.I_mul_I]
      module
    have hpolR : (4 : ℂ) • (b * a) =
        star (a + star b) * (a + star b) - star (a - star b) * (a - star b) +
        Complex.I • (star (a + Complex.I • star b) * (a + Complex.I • star b) -
          star (a - Complex.I • star b) * (a - Complex.I • star b)) := by
      simp only [star_add, star_sub, star_smul, star_star, Complex.star_def, Complex.conj_I,
        add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_add, smul_sub, mul_neg, Complex.I_mul_I]
      module
    have h4 : (4 : ℂ) * ω (a * b) = (4 : ℂ) * ω (b * a) := by
      have hL := congrArg (fun z : B.Alg ↦ ω z) hpolL
      have hR := congrArg (fun z : B.Alg ↦ ω z) hpolR
      simp only [map_add, map_sub, map_smul, smul_eq_mul] at hL hR
      rw [hL, hR, h (a + star b), h (a - star b), h (a + Complex.I • star b),
        h (a - Complex.I • star b)]
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
  rcases B.not_exists_tracial_linearMap (posMapCLM ω) (by rw [posMapCLM_apply]; exact hω1) with
    ⟨x, hx⟩
  apply hx
  ext y
  change posMapCLM ω (x * y - y * x) = 0
  rw [map_sub, htr x y, sub_self]

end BoundedSystem
