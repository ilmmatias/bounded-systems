module

public import BoundedSystem.GNS
public import BoundedSystem.Projections
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
This module develops C⋆-algebraic state theory and derives internal state hierarchies and
splitting-gauge no-go theorems on `BoundedSystem`:

- Inner automorphisms `innerStarAlgEquiv`, continuity and hermiticity of positive linear
  functionals `ω : A →ₚ[ℂ] ℂ`, their closed centralizer `stateCentralizer ω`, and positive square
  roots inside `stateCentralizer ω`.
- `k`-fold orthogonal isometry hierarchies (`k ≥ 1`) with normalized states `ω`, centralizer matrix
  units, equal cell weights `k⁻ᵐ`, directed strictly upper-triangular matrix units, and unbounded
  GNS rank.
- Klein-4-invariant normalized state with symmetric `2`-splitting witnesses and uniqueness under
  `2`-fold equal-weight averaging.
- No-go and gauge-shift theorems: no normalized state is simultaneously `2`-fold and `k`-fold
  equal-weight invariant (`k ≥ 3`), and a `Dir`-, `flipAut`-, and `signAut`-preserving inner
  automorphism shifts the weight of a projection under the unique `2`-fold invariant state.
-/

@[expose] public section

open scoped ComplexOrder Topology InnerProductSpace
open Filter

universe u

private theorem monotone_of_nonneg_star_mul_self {B : BoundedSystem.{u}} (f : B.Alg →ₗ[ℂ] ℂ)
    (hpos : ∀ s : B.Alg, (0 : ℂ) ≤ f (star s * s)) : Monotone f := by
  intro x y hxy
  rw [StarOrderedRing.le_iff] at hxy
  rcases hxy with ⟨p, hp, rfl⟩
  rw [map_add]
  refine le_add_of_nonneg_right ?_
  induction hp using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    exact hpos s
  | zero => rw [map_zero]
  | add u v _ _ ihu ihv =>
    rw [map_add]
    exact add_nonneg ihu ihv

section GeneralCStar

variable {B : BoundedSystem.{u}}

/-- Inner `*-algebra` automorphism `x ↦ U * x * star U` induced by a two-sided unitary `U`. -/
def innerStarAlgEquiv {U : B.Alg} (hL : star U * U = 1) (hR : U * star U = 1) :
    B.Alg ≃⋆ₐ[ℂ] B.Alg where
  toFun x := U * x * star U
  invFun x := star U * x * U
  left_inv x := by
    calc
      star U * (U * x * star U) * U = (star U * U) * x * (star U * U) := by simp only [mul_assoc]
      _ = x := by rw [hL, one_mul, mul_one]
  right_inv x := by
    calc
      U * (star U * x * U) * star U = (U * star U) * x * (U * star U) := by simp only [mul_assoc]
      _ = x := by rw [hR, one_mul, mul_one]
  map_mul' x y := by
    calc
      U * (x * y) * star U = U * x * (star U * U) * y * star U := by
        rw [hL, mul_one]; simp only [mul_assoc]
      _ = (U * x * star U) * (U * y * star U) := by simp only [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' c x := by simp
  map_star' x := by rw [star_mul, star_mul, star_star, ← mul_assoc]

@[simp]
theorem innerStarAlgEquiv_apply {U : B.Alg} (hL : star U * U = 1) (hR : U * star U = 1) (x :
    B.Alg) :
    innerStarAlgEquiv hL hR x = U * x * star U :=
  rfl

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

/-- Automatic norm bound `‖ω x‖ ≤ (ω 1).re * ‖x‖` for every positive linear functional `ω`. -/
theorem norm_posMap_le (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : ‖ω x‖ ≤ (ω 1).re * ‖x‖ := by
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
    _ = ‖gnsCyclicVector ω‖ ^ 2 * ‖x‖ := by ring
    _ = (ω 1).re * ‖x‖ := by rw [gns_cyclicVector_norm_sq]

/-- Norm bound `‖ω x‖ ≤ ‖x‖` for every normalized state (`ω 1 = 1`). -/
theorem norm_posMap_le_of_state {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (x : B.Alg) : ‖ω x‖ ≤ ‖x‖ := by
  simpa [h1] using norm_posMap_le ω x

/-- Continuous dual functional attached to any positive linear functional `ω : A →ₚ[ℂ] ℂ`. -/
noncomputable def posMapCLM (ω : B.Alg →ₚ[ℂ] ℂ) : StrongDual ℂ B.Alg :=
  LinearMap.mkContinuous ω.toLinearMap (ω 1).re (norm_posMap_le ω)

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

/-- Any observable odd under a `ω`-preserving `*-algebra` automorphism has zero expectation. -/
theorem posMap_eq_zero_of_aut_odd {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) {x : B.Alg} (hx : Φ x = -x) :
    ω x = 0 := by
  have h := hinv x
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

@[simp]
theorem mem_stateCentralizer_iff {ω : B.Alg →ₚ[ℂ] ℂ} {a : B.Alg} :
    a ∈ stateCentralizer ω ↔ ∀ y : B.Alg, ω (a * y) = ω (y * a) :=
  Iff.rfl

/-- `stateCentralizer ω` is norm-closed inside `A`. -/
theorem stateCentralizer_closed (ω : B.Alg →ₚ[ℂ] ℂ) : IsClosed (stateCentralizer ω : Set B.Alg) :=
    by
  have heq : (stateCentralizer ω : Set B.Alg) =
      ⋂ z : B.Alg, { u : B.Alg | posMapCLM ω (u * z) = posMapCLM ω (z * u) } := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, mem_stateCentralizer_iff,
      posMapCLM_apply]
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_eq
    ((posMapCLM ω).continuous.comp (continuous_id.mul continuous_const))
    ((posMapCLM ω).continuous.comp (continuous_const.mul continuous_id))

/-- Every positive element of `stateCentralizer ω` has a self-adjoint square root inside
`stateCentralizer ω`. -/
theorem exists_sqrt_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : (0 : B.Alg) ≤ ρ) :
    ∃ r : B.Alg, r ∈ stateCentralizer ω ∧ IsSelfAdjoint r ∧ r * r = ρ := by
  have : IsClosed (stateCentralizer ω : Set B.Alg) := stateCentralizer_closed ω
  have : IsSelfAdjoint ρ := IsSelfAdjoint.of_nonneg hρ
  refine ⟨cfc Real.sqrt ρ, cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) Real.sqrt hρ_cent,
    cfc_predicate Real.sqrt ρ, ?_⟩
  rw [← cfc_mul Real.sqrt Real.sqrt ρ Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) ρ = cfc (id : ℝ → ℝ) ρ :=
    cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hρ hx)
  rw [hcongr, cfc_id ℝ ρ]

/-- Positive centralizer densities induce positive functionals `x ↦ ω (ρ * x)` on `A`. -/
theorem posMap_nonneg_mul_star_mul_self_of_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {ρ : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : (0 : B.Alg) ≤ ρ) (x : B.Alg) :
    (0 : ℂ) ≤ ω (ρ * (star x * x)) := by
  rcases exists_sqrt_mem_stateCentralizer hρ_cent hρ with ⟨r, hr_cent, hr_sa, hr_sq⟩
  have heq : ω (ρ * (star x * x)) = ω (star (x * r) * (x * r)) := by
    calc
      ω (ρ * (star x * x)) = ω ((r * r) * (star x * x)) := by rw [hr_sq]
      _ = ω (r * (r * (star x * x))) := by rw [mul_assoc]
      _ = ω ((r * (star x * x)) * r) := hr_cent _
      _ = ω (star (x * r) * (x * r)) := by
          rw [star_mul, hr_sa.star_eq]
          simp only [mul_assoc]
  rw [heq]
  exact posMap_nonneg ω (star_mul_self_nonneg (x * r))

/-- Monotonicity of `x ↦ ω (ρ * x)` for every positive density `ρ ∈ stateCentralizer ω`. -/
theorem posMap_mul_le_of_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {ρ a b : B.Alg}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : (0 : B.Alg) ≤ ρ) (hab : a ≤ b) :
    ω (ρ * a) ≤ ω (ρ * b) := by
  let f : B.Alg →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ω (ρ * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add]
      map_smul' := fun c x ↦ by rw [mul_smul_comm, map_smul]; rfl }
  exact monotone_of_nonneg_star_mul_self f
    (fun s ↦ posMap_nonneg_mul_star_mul_self_of_mem_stateCentralizer hρ_cent hρ s) hab

end GeneralStates

section PrivateKFoldMachinery

variable {B : BoundedSystem.{u}}

private noncomputable def kFoldCoarseMap (k : ℕ) (t : ℕ → B.Alg) : B.Alg →L[ℂ] B.Alg :=
  ((k : ℂ)⁻¹) • ∑ i ∈ Finset.range k,
    (ContinuousLinearMap.mul ℂ B.Alg (star (t i))).comp
      ((ContinuousLinearMap.mul ℂ B.Alg).flip (t i))

private theorem kFoldCoarseMap_apply (k : ℕ) (t : ℕ → B.Alg) (x : B.Alg) :
    kFoldCoarseMap k t x = ((k : ℂ)⁻¹) • ∑ i ∈ Finset.range k, star (t i) * x * t i := by
  simp [kFoldCoarseMap, mul_assoc]

private theorem kFoldCoarseMap_one {k : ℕ} (hk : 1 ≤ k) {t : ℕ → B.Alg}
    (h1 : ∀ i < k, star (t i) * t i = 1) : kFoldCoarseMap k t 1 = 1 := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kFoldCoarseMap_apply]
  have hterm : ∀ i ∈ Finset.range k, star (t i) * (1 : B.Alg) * t i = 1 := fun i hi ↦ by
    rw [mul_one, h1 i (Finset.mem_range.mp hi)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ k (1 : B.Alg), smul_smul, inv_mul_cancel₀ hk_ne, one_smul]

private theorem norm_kFoldCoarseMap_le {k : ℕ} (hk : 1 ≤ k) {t : ℕ → B.Alg}
    (h1 : ∀ i < k, star (t i) * t i = 1) (x : B.Alg) : ‖kFoldCoarseMap k t x‖ ≤ ‖x‖ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnorm_t : ∀ i < k, ‖t i‖ ≤ 1 := fun i hi ↦ by
    have hsq : ‖t i‖ * ‖t i‖ ≤ 1 := by rw [← CStarRing.norm_star_mul_self, h1 i hi, norm_one]
    nlinarith [norm_nonneg (t i)]
  rw [kFoldCoarseMap_apply, norm_smul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ i ∈ Finset.range k, star (t i) * x * t i‖ ≤ (k : ℝ) * ‖x‖ := by
    calc
      ‖∑ i ∈ Finset.range k, star (t i) * x * t i‖
        ≤ ∑ i ∈ Finset.range k, ‖star (t i) * x * t i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range k, ‖x‖ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hle := hnorm_t i (Finset.mem_range.mp hi)
          calc
            ‖star (t i) * x * t i‖ ≤ ‖star (t i) * x‖ * ‖t i‖ := norm_mul_le _ _
            _ ≤ (‖star (t i)‖ * ‖x‖) * ‖t i‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ ≤ (1 * ‖x‖) * 1 := by
                rw [norm_star]
                exact mul_le_mul (mul_le_mul_of_nonneg_right hle (norm_nonneg x)) hle
                  (norm_nonneg _) (by positivity)
            _ = ‖x‖ := by ring
      _ = (k : ℝ) * ‖x‖ := by simp
  calc
    (k : ℝ)⁻¹ * ‖∑ i ∈ Finset.range k, star (t i) * x * t i‖
      ≤ (k : ℝ)⁻¹ * ((k : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk_pos.le)
    _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]

private theorem norm_kFoldCoarseMap_pow_le {k : ℕ} (hk : 1 ≤ k) {t : ℕ → B.Alg}
    (h1 : ∀ i < k, star (t i) * t i = 1) (n : ℕ) (x : B.Alg) :
    ‖(kFoldCoarseMap k t ^ n) x‖ ≤ ‖x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact (norm_kFoldCoarseMap_le hk h1 _).trans (ih x)

private theorem kFoldCoarseMap_conj {k : ℕ} {t : ℕ → B.Alg}
    (h1 : ∀ i < k, star (t i) * t i = 1)
    (h2 : ∀ i < k, ∀ j < k, i ≠ j → star (t i) * t j = 0)
    {i j : ℕ} (hi : i < k) (hj : j < k) (y : B.Alg) :
    kFoldCoarseMap k t (t i * y * star (t j)) = if i = j then ((k : ℂ)⁻¹) • y else 0 := by
  rw [kFoldCoarseMap_apply]
  have hsum : ∑ r ∈ Finset.range k, star (t r) * (t i * y * star (t j)) * t r =
      if i = j then y else 0 := by
    rw [Finset.sum_eq_single i]
    · calc
        star (t i) * (t i * y * star (t j)) * t i
          = (star (t i) * t i) * y * (star (t j) * t i) := by simp only [mul_assoc]
        _ = y * (star (t j) * t i) := by rw [h1 i hi, one_mul]
        _ = if i = j then y else 0 := by
            by_cases hij : i = j
            · subst hij; rw [ite_eq_left rfl, h1 i hi, mul_one]
            · rw [ite_eq_right hij, h2 j hj i hi (Ne.symm hij), mul_zero]
    · intro r hr hne
      calc
        star (t r) * (t i * y * star (t j)) * t r
          = (star (t r) * t i) * y * (star (t j) * t r) := by simp only [mul_assoc]
        _ = 0 := by rw [h2 r (Finset.mem_range.mp hr) i hi hne, zero_mul, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  rw [hsum]
  split_ifs
  · rfl
  · rw [smul_zero]

private theorem exists_kFoldCoarseMap_state
    {k : ℕ} (hk : 1 ≤ k) {t : ℕ → B.Alg} (h1 : ∀ i < k, star (t i) * t i = 1) :
    ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧ ∀ x : B.Alg, ω (kFoldCoarseMap k t x) = ω x := by
  obtain ⟨g, hg_norm, hg_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hg1 : g 1 = 1 := by simpa using hg_one
  let cesaro : ℕ → StrongDual ℂ B.Alg := fun n ↦
    (((n + 1 : ℕ) : ℂ)⁻¹) • ∑ j ∈ Finset.range (n + 1), g.comp (kFoldCoarseMap k t ^ j)
  have hcesaro_norm : ∀ n : ℕ, ‖cesaro n‖ ≤ ‖g‖ := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ ?_
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    simp only [cesaro, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ j ∈ Finset.range (n + 1), g ((kFoldCoarseMap k t ^ j) x)‖ ≤
        ((n + 1 : ℕ) : ℝ) * (‖g‖ * ‖x‖) := by
      calc
        ‖∑ j ∈ Finset.range (n + 1), g ((kFoldCoarseMap k t ^ j) x)‖
          ≤ ∑ j ∈ Finset.range (n + 1), ‖g ((kFoldCoarseMap k t ^ j) x)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (n + 1), ‖g‖ * ‖x‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact (g.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (norm_kFoldCoarseMap_pow_le hk h1 j x) (norm_nonneg g))
        _ = ((n + 1 : ℕ) : ℝ) * (‖g‖ * ‖x‖) := by simp
    calc
      ((n + 1 : ℕ) : ℝ)⁻¹ * ‖∑ j ∈ Finset.range (n + 1), g ((kFoldCoarseMap k t ^ j) x)‖
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * (‖g‖ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = ‖g‖ * ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hcesaro_diff : ∀ (n : ℕ) (x : B.Alg),
      ‖cesaro n (kFoldCoarseMap k t x) - cesaro n x‖ ≤
        (2 * ‖g‖ * ‖x‖) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    intro n x
    have htele :
        (∑ j ∈ Finset.range (n + 1), g ((kFoldCoarseMap k t ^ (j + 1)) x)) -
          (∑ j ∈ Finset.range (n + 1), g ((kFoldCoarseMap k t ^ j) x)) =
        g ((kFoldCoarseMap k t ^ (n + 1)) x) - g x := by
      simpa using Finset.sum_range_sub (fun j ↦ g ((kFoldCoarseMap k t ^ j) x)) (n + 1)
    have hcomp : ∀ j : ℕ, (kFoldCoarseMap k t ^ j) (kFoldCoarseMap k t x) =
        (kFoldCoarseMap k t ^ (j + 1)) x := fun j ↦ by rw [pow_succ]; rfl
    have heq : cesaro n (kFoldCoarseMap k t x) - cesaro n x =
        (((n + 1 : ℕ) : ℂ)⁻¹) * (g ((kFoldCoarseMap k t ^ (n + 1)) x) - g x) := by
      simp only [cesaro, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, hcomp, ← mul_sub, htele]
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
    have h1' : ‖g ((kFoldCoarseMap k t ^ (n + 1)) x)‖ ≤ ‖g‖ * ‖x‖ :=
      (g.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_kFoldCoarseMap_pow_le hk h1 _ x) (norm_nonneg g))
    have hsub : ‖g ((kFoldCoarseMap k t ^ (n + 1)) x) - g x‖ ≤ 2 * ‖g‖ * ‖x‖ := by
      calc
        ‖g ((kFoldCoarseMap k t ^ (n + 1)) x) - g x‖
          ≤ ‖g ((kFoldCoarseMap k t ^ (n + 1)) x)‖ + ‖g x‖ := norm_sub_le _ _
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
  have hφ_coarse : ∀ x : B.Alg, φ (kFoldCoarseMap k t x) = φ x := by
    intro x
    have h0 : φ (kFoldCoarseMap k t x - x) = 0 := by
      refine hcluster_eval (kFoldCoarseMap k t x - x) 0 ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [map_sub] using hcesaro_diff n x) ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
      simpa using hinv.const_mul (2 * ‖g‖ * ‖x‖)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hφ1 : φ 1 = 1 := by
    have hpow : ∀ j : ℕ, (kFoldCoarseMap k t ^ j) 1 = 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ']
        change kFoldCoarseMap k t ((kFoldCoarseMap k t ^ j) 1) = 1
        rw [ih, kFoldCoarseMap_one hk h1]
    have hconst : ∀ n : ℕ, cesaro n 1 = 1 := by
      intro n
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simp only [cesaro, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, hpow, hg1, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, smul_eq_mul, mul_one, inv_mul_cancel₀ hn]
    exact hcluster_eval 1 1 (by simp_rw [hconst]; exact tendsto_const_nhds)
  exact ⟨posMapOfCLM hφ1 hφ_norm, hφ1, hφ_coarse⟩

private def kAryIsom (k : ℕ) (t : ℕ → B.Alg) : ℕ → ℕ → B.Alg
  | 0, _ => 1
  | m + 1, i => t (i / k ^ m) * kAryIsom k t m (i % k ^ m)

private theorem kAryIsom_step (k : ℕ) (t : ℕ → B.Alg) (m d r : ℕ) (hk : 0 < k) (hr : r < k ^ m) :
    kAryIsom k t (m + 1) (d * k ^ m + r) = t d * kAryIsom k t m r := by
  have hpow : 0 < k ^ m := pow_pos hk m
  change t ((d * k ^ m + r) / k ^ m) * kAryIsom k t m ((d * k ^ m + r) % k ^ m) =
    t d * kAryIsom k t m r
  rw [mul_comm d (k ^ m), Nat.mul_add_div hpow, Nat.div_eq_of_lt hr, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr]

private theorem kAryIsom_star_mul {k : ℕ} {t : ℕ → B.Alg}
    (h1 : ∀ i < k, star (t i) * t i = 1) (m i : ℕ) (hi : i < k ^ m) :
    star (kAryIsom k t m i) * kAryIsom k t m i = 1 := by
  induction m generalizing i with
  | zero => simp [kAryIsom]
  | succ m ih =>
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, zero_pow (Nat.succ_ne_zero m)] at hi
      omega
    have hpow : 0 < k ^ m := pow_pos hk m
    have hd : i / k ^ m < k := by rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]; exact hi
    have hr : i % k ^ m < k ^ m := Nat.mod_lt i hpow
    unfold kAryIsom
    rw [star_mul]
    calc
      star (kAryIsom k t m (i % k ^ m)) * star (t (i / k ^ m)) *
          (t (i / k ^ m) * kAryIsom k t m (i % k ^ m))
        = star (kAryIsom k t m (i % k ^ m)) * (star (t (i / k ^ m)) * t (i / k ^ m)) *
            kAryIsom k t m (i % k ^ m) := by simp only [mul_assoc]
      _ = star (kAryIsom k t m (i % k ^ m)) * kAryIsom k t m (i % k ^ m) := by
            rw [h1 _ hd, mul_one]
      _ = 1 := ih (i % k ^ m) hr

private theorem kAryIsom_star_mul_of_ne {k : ℕ} {t : ℕ → B.Alg}
    (h1 : ∀ i < k, star (t i) * t i = 1)
    (h2 : ∀ i < k, ∀ j < k, i ≠ j → star (t i) * t j = 0)
    (m i j : ℕ) (hi : i < k ^ m) (hj : j < k ^ m) (hne : i ≠ j) :
    star (kAryIsom k t m i) * kAryIsom k t m j = 0 := by
  induction m generalizing i j with
  | zero => simp only [pow_zero] at hi hj; omega
  | succ m ih =>
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, zero_pow (Nat.succ_ne_zero m)] at hi
      omega
    have hpow : 0 < k ^ m := pow_pos hk m
    have hdi : i / k ^ m < k := by rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]; exact hi
    have hdj : j / k ^ m < k := by rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]; exact hj
    have hri : i % k ^ m < k ^ m := Nat.mod_lt i hpow
    have hrj : j % k ^ m < k ^ m := Nat.mod_lt j hpow
    unfold kAryIsom
    rw [star_mul]
    by_cases hdeq : i / k ^ m = j / k ^ m
    · have hrne : i % k ^ m ≠ j % k ^ m := by
        intro hreq; apply hne
        rw [← Nat.div_add_mod i (k ^ m), ← Nat.div_add_mod j (k ^ m), hdeq, hreq]
      calc
        star (kAryIsom k t m (i % k ^ m)) * star (t (i / k ^ m)) *
            (t (j / k ^ m) * kAryIsom k t m (j % k ^ m))
          = star (kAryIsom k t m (i % k ^ m)) * (star (t (i / k ^ m)) * t (i / k ^ m)) *
              kAryIsom k t m (j % k ^ m) := by rw [hdeq]; simp only [mul_assoc]
        _ = star (kAryIsom k t m (i % k ^ m)) * kAryIsom k t m (j % k ^ m) := by
              rw [h1 _ hdi, mul_one]
        _ = 0 := ih (i % k ^ m) (j % k ^ m) hri hrj hrne
    · calc
        star (kAryIsom k t m (i % k ^ m)) * star (t (i / k ^ m)) *
            (t (j / k ^ m) * kAryIsom k t m (j % k ^ m))
          = star (kAryIsom k t m (i % k ^ m)) * (star (t (i / k ^ m)) * t (j / k ^ m)) *
              kAryIsom k t m (j % k ^ m) := by simp only [mul_assoc]
        _ = 0 := by rw [h2 _ hdi _ hdj hdeq, mul_zero, zero_mul]

private theorem kAryIsom_range_sum {k : ℕ} (hk : 1 ≤ k) {t : ℕ → B.Alg}
    (hsum : ∑ i ∈ Finset.range k, t i * star (t i) = 1) (m : ℕ) :
    ∑ i ∈ Finset.range (k ^ m), kAryIsom k t m i * star (kAryIsom k t m i) = 1 := by
  induction m with
  | zero => simp [kAryIsom]
  | succ m ih =>
    have hpow_pos : 0 < k ^ m := pow_pos hk m
    have hbij : ∑ i ∈ Finset.range (k ^ (m + 1)),
          kAryIsom k t (m + 1) i * star (kAryIsom k t (m + 1) i) =
        ∑ d ∈ Finset.range k, ∑ r ∈ Finset.range (k ^ m),
          kAryIsom k t (m + 1) (d * k ^ m + r) * star (kAryIsom k t (m + 1) (d * k ^ m + r)) := by
      rw [← Finset.sum_product']
      refine (Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 * k ^ m + p.2) ?_ ?_ ?_ ?_).symm
      · rintro ⟨d, r⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hd, hr⟩
        have hd' := Finset.mem_range.mp hd
        have hr' := Finset.mem_range.mp hr
        refine Finset.mem_range.mpr ?_
        rw [pow_succ']
        have hle : d + 1 ≤ k := hd'
        calc
          d * k ^ m + r < d * k ^ m + k ^ m := Nat.add_lt_add_left hr' _
          _ = (d + 1) * k ^ m := by ring
          _ ≤ k * k ^ m := Nat.mul_le_mul_right _ hle
      · rintro ⟨d₁, r₁⟩ hp₁ ⟨d₂, r₂⟩ hp₂ heq
        have hr₁ := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
        have hr₂ := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
        have hdiv := congrArg (· / k ^ m) heq
        have hmod := congrArg (· % k ^ m) heq
        dsimp only at hdiv hmod
        rw [mul_comm d₁ (k ^ m), mul_comm d₂ (k ^ m),
          Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hr₁, add_zero,
          Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hr₂, add_zero] at hdiv
        rw [mul_comm d₁ (k ^ m), mul_comm d₂ (k ^ m),
          Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hmod
        exact Prod.ext hdiv hmod
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        have hd : i / k ^ m < k := by
          rw [Nat.div_lt_iff_lt_mul hpow_pos, mul_comm, ← pow_succ]; exact hi'
        have hr : i % k ^ m < k ^ m := Nat.mod_lt i hpow_pos
        exact ⟨⟨i / k ^ m, i % k ^ m⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd, Finset.mem_range.mpr hr⟩,
          by dsimp only; rw [mul_comm]; exact Nat.div_add_mod i (k ^ m)⟩
      · intro _ _; rfl
    rw [hbij]
    have hinner : ∀ d ∈ Finset.range k,
        ∑ r ∈ Finset.range (k ^ m),
          kAryIsom k t (m + 1) (d * k ^ m + r) * star (kAryIsom k t (m + 1) (d * k ^ m + r)) =
        t d * star (t d) := by
      intro d _
      calc
        ∑ r ∈ Finset.range (k ^ m),
            kAryIsom k t (m + 1) (d * k ^ m + r) * star (kAryIsom k t (m + 1) (d * k ^ m + r))
          = ∑ r ∈ Finset.range (k ^ m),
              t d * (kAryIsom k t m r * star (kAryIsom k t m r)) * star (t d) := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              rw [kAryIsom_step k t m d r hk (Finset.mem_range.mp hr), star_mul]
              simp only [mul_assoc]
        _ = t d * (∑ r ∈ Finset.range (k ^ m), kAryIsom k t m r * star (kAryIsom k t m r)) *
              star (t d) := by rw [Finset.mul_sum, Finset.sum_mul]
        _ = t d * star (t d) := by rw [ih, mul_one]
    rw [Finset.sum_congr rfl hinner]
    exact hsum

private theorem kAryUnit_mem_dir_of_upper {D : Submodule ℂ B.Alg} {k : ℕ} {t : ℕ → B.Alg}
    (h1 : ∀ i < k, star (t i) * t i = 1)
    (h2 : ∀ i < k, ∀ j < k, i ≠ j → star (t i) * t j = 0)
    (hdir : ∀ x : B.Alg, x ∈ D ↔
      (∀ i < k, star (t i) * x * t i ∈ D) ∧
      (∀ i < k, ∀ j < k, j < i → star (t i) * x * t j = 0))
    (m i j : ℕ) (hij : i < j) (hj : j < k ^ m) :
    kAryIsom k t m i * star (kAryIsom k t m j) ∈ D := by
  induction m generalizing i j with
  | zero => simp only [pow_zero] at hj; omega
  | succ m ih =>
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, zero_pow (Nat.succ_ne_zero m)] at hj
      omega
    have hpow : 0 < k ^ m := pow_pos hk m
    have hi : i < k ^ (m + 1) := hij.trans hj
    have hdi : i / k ^ m < k := by rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]; exact hi
    have hdj : j / k ^ m < k := by rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]; exact hj
    have hri : i % k ^ m < k ^ m := Nat.mod_lt i hpow
    have hrj : j % k ^ m < k ^ m := Nat.mod_lt j hpow
    have hdle : i / k ^ m ≤ j / k ^ m := Nat.div_le_div_right hij.le
    unfold kAryIsom
    rw [star_mul]
    have heq : t (i / k ^ m) * kAryIsom k t m (i % k ^ m) *
        (star (kAryIsom k t m (j % k ^ m)) * star (t (j / k ^ m))) =
        t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
          star (t (j / k ^ m)) := by simp only [mul_assoc]
    rw [heq, hdir]
    refine ⟨fun p hp ↦ ?_, fun p hp q hq hqp ↦ ?_⟩
    · by_cases hpi : p = i / k ^ m
      · by_cases hpj : p = j / k ^ m
        · have hdeq : i / k ^ m = j / k ^ m := hpi.symm.trans hpj
          have hrl : i % k ^ m < j % k ^ m := by
            have ha := Nat.div_add_mod i (k ^ m)
            have hb := Nat.div_add_mod j (k ^ m)
            rw [hdeq] at ha; omega
          have hred : star (t p) *
              (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                star (t (j / k ^ m))) * t p =
              kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m)) := by
            rw [← hpi, ← hpj]
            calc
              star (t p) *
                  (t p * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                    star (t p)) * t p
                = (star (t p) * t p) *
                    (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                    (star (t p) * t p) := by simp only [mul_assoc]
              _ = kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m)) := by
                    rw [h1 p hp, one_mul, mul_one]
          rw [hred]
          exact ih (i % k ^ m) (j % k ^ m) hrl hrj
        · have h0 : star (t p) *
              (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                star (t (j / k ^ m))) * t p = 0 := by
            calc
              star (t p) *
                  (t (i / k ^ m) *
                    (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                    star (t (j / k ^ m))) * t p
                = star (t p) * t (i / k ^ m) *
                    (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                    (star (t (j / k ^ m)) * t p) := by simp only [mul_assoc]
              _ = 0 := by rw [h2 _ hdj p hp (Ne.symm hpj), mul_zero]
          rw [h0]; exact D.zero_mem
      · have h0 : star (t p) *
            (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
              star (t (j / k ^ m))) * t p = 0 := by
          calc
            star (t p) *
                (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                  star (t (j / k ^ m))) * t p
              = (star (t p) * t (i / k ^ m)) *
                  (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m)) *
                    star (t (j / k ^ m)) * t p) := by simp only [mul_assoc]
            _ = 0 := by rw [h2 p hp _ hdi hpi, zero_mul]
        rw [h0]; exact D.zero_mem
    · by_cases hpi : p = i / k ^ m
      · have hqj : j / k ^ m ≠ q := by omega
        calc
          star (t p) *
              (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                star (t (j / k ^ m))) * t q
            = star (t p) * t (i / k ^ m) *
                (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                (star (t (j / k ^ m)) * t q) := by simp only [mul_assoc]
          _ = 0 := by rw [h2 _ hdj q hq hqj, mul_zero]
      · calc
          star (t p) *
              (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                star (t (j / k ^ m))) * t q
            = (star (t p) * t (i / k ^ m)) *
                (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m)) *
                  star (t (j / k ^ m)) * t q) := by simp only [mul_assoc]
          _ = 0 := by rw [h2 p hp _ hdi hpi, zero_mul]

private def refineTuple (p r : ℕ) (t u : ℕ → B.Alg) : ℕ → B.Alg := fun i ↦
  if i < p then t i
  else if i < p + r then t p * u (i - p)
  else t (i + 1 - r)

private theorem refine_upper_dir {D : Submodule ℂ B.Alg} {n r p : ℕ} {t u : ℕ → B.Alg}
    (hn1 : 1 ≤ n) (hr1 : 1 ≤ r) (hp : p < n)
    (ht1 : ∀ i < n, star (t i) * t i = 1)
    (ht2 : ∀ i < n, ∀ j < n, i ≠ j → star (t i) * t j = 0)
    (ht3 : ∑ i ∈ Finset.range n, t i * star (t i) = 1)
    (htd : ∀ x : B.Alg, x ∈ D ↔
      (∀ i < n, star (t i) * x * t i ∈ D) ∧
      (∀ i < n, ∀ j < n, j < i → star (t i) * x * t j = 0))
    (hu1 : ∀ i < r, star (u i) * u i = 1)
    (hu2 : ∀ i < r, ∀ j < r, i ≠ j → star (u i) * u j = 0)
    (hu3 : ∑ i ∈ Finset.range r, u i * star (u i) = 1)
    (hud : ∀ x : B.Alg, x ∈ D ↔
      (∀ i < r, star (u i) * x * u i ∈ D) ∧
      (∀ i < r, ∀ j < r, j < i → star (u i) * x * u j = 0)) :
    (∀ i < n + r - 1, star (refineTuple p r t u i) * refineTuple p r t u i = 1) ∧
    (∀ i < n + r - 1, ∀ j < n + r - 1, i ≠ j →
      star (refineTuple p r t u i) * refineTuple p r t u j = 0) ∧
    (∑ i ∈ Finset.range (n + r - 1), refineTuple p r t u i * star (refineTuple p r t u i) = 1) ∧
    (∀ x : B.Alg, x ∈ D ↔
      (∀ i < n + r - 1, star (refineTuple p r t u i) * x * refineTuple p r t u i ∈ D) ∧
      (∀ i < n + r - 1, ∀ j < n + r - 1, j < i →
        star (refineTuple p r t u i) * x * refineTuple p r t u j = 0)) := by
  have hlt : ∀ i, i < p → refineTuple p r t u i = t i := fun i hi ↦ by simp [refineTuple, hi]
  have hmid : ∀ i, p ≤ i → i < p + r → refineTuple p r t u i = t p * u (i - p) := fun i h1 h2 ↦ by
    have hnot : ¬ (i < p) := by omega
    simp [refineTuple, hnot, h2]
  have hgt : ∀ i, p + r ≤ i → refineTuple p r t u i = t (i + 1 - r) := fun i h1 ↦ by
    have hnot1 : ¬ (i < p) := by omega
    have hnot2 : ¬ (i < p + r) := by omega
    simp [refineTuple, hnot1, hnot2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h1 : i < p
    · rw [hlt i h1]; exact ht1 i (by omega)
    · by_cases h2 : i < p + r
      · rw [hmid i (by omega) h2, star_mul]
        calc
          star (u (i - p)) * star (t p) * (t p * u (i - p))
            = star (u (i - p)) * (star (t p) * t p) * u (i - p) := by simp only [mul_assoc]
          _ = 1 := by rw [ht1 p hp, mul_one, hu1 (i - p) (by omega)]
      · rw [hgt i (by omega)]; exact ht1 (i + 1 - r) (by omega)
  · intro i hi j hj hne
    by_cases hi1 : i < p <;> by_cases hj1 : j < p
    · rw [hlt i hi1, hlt j hj1]; exact ht2 i (by omega) j (by omega) hne
    · by_cases hj2 : j < p + r
      · rw [hlt i hi1, hmid j (by omega) hj2, ← mul_assoc,
          ht2 i (by omega) p hp (by omega), zero_mul]
      · rw [hlt i hi1, hgt j (by omega)]
        exact ht2 i (by omega) (j + 1 - r) (by omega) (by omega)
    · by_cases hi2 : i < p + r
      · rw [hmid i (by omega) hi2, hlt j hj1, star_mul, mul_assoc,
          ht2 p hp j (by omega) (by omega), mul_zero]
      · rw [hgt i (by omega), hlt j hj1]
        exact ht2 (i + 1 - r) (by omega) j (by omega) (by omega)
    · by_cases hi2 : i < p + r <;> by_cases hj2 : j < p + r
      · rw [hmid i (by omega) hi2, hmid j (by omega) hj2, star_mul]
        calc
          star (u (i - p)) * star (t p) * (t p * u (j - p))
            = star (u (i - p)) * (star (t p) * t p) * u (j - p) := by simp only [mul_assoc]
          _ = 0 := by rw [ht1 p hp, mul_one, hu2 (i - p) (by omega) (j - p) (by omega) (by omega)]
      · rw [hmid i (by omega) hi2, hgt j (by omega), star_mul, mul_assoc,
          ht2 p hp (j + 1 - r) (by omega) (by omega), mul_zero]
      · rw [hgt i (by omega), hmid j (by omega) hj2, ← mul_assoc,
          ht2 (i + 1 - r) (by omega) p hp (by omega), zero_mul]
      · rw [hgt i (by omega), hgt j (by omega)]
        exact ht2 (i + 1 - r) (by omega) (j + 1 - r) (by omega) (by omega)
  · have hsplit1 : n + r - 1 = (p + r) + (n - 1 - p) := by omega
    have hsplit2 : n = (p + 1) + (n - 1 - p) := by omega
    rw [hsplit1, Finset.sum_range_add, Finset.sum_range_add]
    have hs1 : ∑ i ∈ Finset.range p, refineTuple p r t u i * star (refineTuple p r t u i) =
        ∑ i ∈ Finset.range p, t i * star (t i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hlt i (Finset.mem_range.mp hi)]
    have hs2 : ∑ j ∈ Finset.range r,
        refineTuple p r t u (p + j) * star (refineTuple p r t u (p + j)) = t p * star (t p) := by
      calc
        ∑ j ∈ Finset.range r, refineTuple p r t u (p + j) * star (refineTuple p r t u (p + j))
          = ∑ j ∈ Finset.range r, t p * (u j * star (u j)) * star (t p) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [hmid (p + j) (by omega) (by have := Finset.mem_range.mp hj; omega),
                Nat.add_sub_cancel_left, star_mul]
              simp only [mul_assoc]
        _ = t p * (∑ j ∈ Finset.range r, u j * star (u j)) * star (t p) := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = t p * star (t p) := by rw [hu3, mul_one]
    have hs3 : ∑ j ∈ Finset.range (n - 1 - p),
        refineTuple p r t u (p + r + j) * star (refineTuple p r t u (p + r + j)) =
        ∑ j ∈ Finset.range (n - 1 - p), t (p + 1 + j) * star (t (p + 1 + j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : p + r + j + 1 - r = p + 1 + j := by omega
      rw [hgt (p + r + j) (by omega), hidx]
    rw [hs1, hs2, hs3, ← Finset.sum_range_succ, ← Finset.sum_range_add, ← hsplit2]
    exact ht3
  · intro x
    rw [htd x]
    constructor
    · rintro ⟨hdiag, hlow⟩
      have hp_dir := (hud (star (t p) * x * t p)).mp (hdiag p hp)
      refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
      · by_cases h1 : i < p
        · rw [hlt i h1]; exact hdiag i (by omega)
        · by_cases h2 : i < p + r
          · rw [hmid i (by omega) h2, star_mul]
            simpa only [mul_assoc] using hp_dir.1 (i - p) (by omega)
          · rw [hgt i (by omega)]; exact hdiag (i + 1 - r) (by omega)
      · by_cases hi1 : i < p
        · rw [hlt i hi1, hlt j (by omega)]; exact hlow i (by omega) j (by omega) hji
        · by_cases hi2 : i < p + r
          · by_cases hj1 : j < p
            · rw [hmid i (by omega) hi2, hlt j hj1, star_mul]
              calc
                star (u (i - p)) * star (t p) * x * t j
                  = star (u (i - p)) * (star (t p) * x * t j) := by simp only [mul_assoc]
                _ = 0 := by rw [hlow p hp j (by omega) (by omega), mul_zero]
            · rw [hmid i (by omega) hi2, hmid j (by omega) (by omega), star_mul]
              simpa only [mul_assoc] using hp_dir.2 (i - p) (by omega) (j - p) (by omega) (by omega)
          · by_cases hj1 : j < p
            · rw [hgt i (by omega), hlt j hj1]
              exact hlow (i + 1 - r) (by omega) j (by omega) (by omega)
            · by_cases hj2 : j < p + r
              · rw [hgt i (by omega), hmid j (by omega) hj2]
                calc
                  star (t (i + 1 - r)) * x * (t p * u (j - p))
                    = (star (t (i + 1 - r)) * x * t p) * u (j - p) := by simp only [mul_assoc]
                  _ = 0 := by rw [hlow (i + 1 - r) (by omega) p hp (by omega), zero_mul]
              · rw [hgt i (by omega), hgt j (by omega)]
                exact hlow (i + 1 - r) (by omega) (j + 1 - r) (by omega) (by omega)
    · rintro ⟨hdiag', hlow'⟩
      refine ⟨fun a ha ↦ ?_, fun a ha b hb hba ↦ ?_⟩
      · by_cases h1 : a < p
        · have h := hdiag' a (by omega); rwa [hlt a h1] at h
        · by_cases h2 : a = p
          · subst h2
            rw [hud]
            refine ⟨fun c hc ↦ ?_, fun c hc d hd hdc ↦ ?_⟩
            · have h := hdiag' (a + c) (by omega)
              rw [hmid (a + c) (by omega) (by omega), Nat.add_sub_cancel_left, star_mul] at h
              simpa only [mul_assoc] using h
            · have h := hlow' (a + c) (by omega) (a + d) (by omega) (by omega)
              rw [hmid (a + c) (by omega) (by omega), hmid (a + d) (by omega) (by omega),
                Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, star_mul] at h
              simpa only [mul_assoc] using h
          · have h := hdiag' (a + r - 1) (by omega)
            have hidx : a + r - 1 + 1 - r = a := by omega
            rw [hgt (a + r - 1) (by omega), hidx] at h
            exact h
      · by_cases ha1 : a < p
        · have h := hlow' a (by omega) b (by omega) hba
          rwa [hlt a ha1, hlt b (by omega)] at h
        · by_cases ha2 : a = p
          · subst ha2
            calc
              star (t a) * x * t b
                = (∑ c ∈ Finset.range r, u c * star (u c)) * (star (t a) * x * t b) := by
                    rw [hu3, one_mul]
              _ = ∑ c ∈ Finset.range r,
                    u c * (star (refineTuple a r t u (a + c)) * x * refineTuple a r t u b) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun c hc ↦ ?_
                    have hc' := Finset.mem_range.mp hc
                    rw [hmid (a + c) (by omega) (by omega), Nat.add_sub_cancel_left, hlt b hba,
                      star_mul]
                    simp only [mul_assoc]
              _ = 0 := by
                    refine Finset.sum_eq_zero fun c hc ↦ ?_
                    have hc' := Finset.mem_range.mp hc
                    rw [hlow' (a + c) (by omega) b (by omega) (by omega), mul_zero]
          · by_cases hb1 : b < p
            · have h := hlow' (a + r - 1) (by omega) b (by omega) (by omega)
              have hidx : a + r - 1 + 1 - r = a := by omega
              rwa [hgt (a + r - 1) (by omega), hidx, hlt b hb1] at h
            · by_cases hb2 : b = p
              · subst hb2
                calc
                  star (t a) * x * t b
                    = (star (t a) * x * t b) * ∑ d ∈ Finset.range r, u d * star (u d) := by
                        rw [hu3, mul_one]
                  _ = ∑ d ∈ Finset.range r,
                        (star (refineTuple b r t u (a + r - 1)) * x *
                          refineTuple b r t u (b + d)) * star (u d) := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun d hd ↦ ?_
                        have hd' := Finset.mem_range.mp hd
                        have hidx : a + r - 1 + 1 - r = a := by omega
                        rw [hgt (a + r - 1) (by omega), hidx, hmid (b + d) (by omega) (by omega),
                          Nat.add_sub_cancel_left]
                        simp only [mul_assoc]
                  _ = 0 := by
                        refine Finset.sum_eq_zero fun d hd ↦ ?_
                        have hd' := Finset.mem_range.mp hd
                        rw [hlow' (a + r - 1) (by omega) (b + d) (by omega) (by omega), zero_mul]
              · have h := hlow' (a + r - 1) (by omega) (b + r - 1) (by omega) (by omega)
                have hidx1 : a + r - 1 + 1 - r = a := by omega
                have hidx2 : b + r - 1 + 1 - r = b := by omega
                rwa [hgt (a + r - 1) (by omega), hidx1, hgt (b + r - 1) (by omega), hidx2] at h

private theorem kFold_kms_all
    {k : ℕ} (hk : 1 ≤ k) {t : ℕ → B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : ∀ i < k, star (t i) * t i = 1)
    (h2 : ∀ i < k, ∀ j < k, i ≠ j → star (t i) * t j = 0)
    (h3 : ∑ i ∈ Finset.range k, t i * star (t i) = 1)
    (hω : ∀ x : B.Alg, ω (kFoldCoarseMap k t x) = ω x) :
    (∀ m, ∀ i < k ^ m, ∀ y : B.Alg,
      ω (kAryIsom k t m i * y) = ((k : ℂ) ^ m)⁻¹ * ω (y * kAryIsom k t m i)) ∧
    (∀ m, ∀ i < k ^ m, ∀ y : B.Alg,
      ω (star (kAryIsom k t m i) * y) = (k : ℂ) ^ m * ω (y * star (kAryIsom k t m i))) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hconj : ∀ i < k, ∀ j < k, ∀ y : B.Alg,
      ω (t i * y * star (t j)) = if i = j then (k : ℂ)⁻¹ * ω y else 0 := by
    intro i hi j hj y
    rw [← hω, kFoldCoarseMap_conj h1 h2 hi hj y]
    split_ifs <;> simp
  have hkmsL : ∀ i < k, ∀ y : B.Alg, ω (t i * y) = (k : ℂ)⁻¹ * ω (y * t i) := by
    intro i hi y
    have hdecomp : t i * y = ∑ j ∈ Finset.range k, t i * (y * t j) * star (t j) := by
      calc
        t i * y = t i * y * ∑ j ∈ Finset.range k, t j * star (t j) := by rw [h3, mul_one]
        _ = ∑ j ∈ Finset.range k, t i * (y * t j) * star (t j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc]
    rw [hdecomp, map_sum, Finset.sum_eq_single i]
    · rw [hconj i hi i hi, ite_eq_left rfl]
    · intro j hj hne; rw [hconj i hi j (Finset.mem_range.mp hj), ite_eq_right hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  have hkmsR : ∀ i < k, ∀ y : B.Alg, ω (star (t i) * y) = (k : ℂ) * ω (y * star (t i)) := by
    intro i hi y
    have hdecomp : y * star (t i) = ∑ j ∈ Finset.range k, t j * (star (t j) * y) * star (t i) := by
      calc
        y * star (t i) = (∑ j ∈ Finset.range k, t j * star (t j)) * y * star (t i) := by
          rw [h3, one_mul]
        _ = ∑ j ∈ Finset.range k, t j * (star (t j) * y) * star (t i) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc]
    have hval : ω (y * star (t i)) = (k : ℂ)⁻¹ * ω (star (t i) * y) := by
      rw [hdecomp, map_sum, Finset.sum_eq_single i]
      · rw [hconj i hi i hi, ite_eq_left rfl]
      · intro j hj hne; rw [hconj j (Finset.mem_range.mp hj) i hi, ite_eq_right hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
    have hmul := congrArg ((k : ℂ) * ·) hval
    rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul] at hmul
    exact hmul.symm
  refine ⟨?_, ?_⟩
  · intro m
    induction m with
    | zero => intro i _ y; simp [kAryIsom]
    | succ m ih =>
      intro i hi y
      have hpow : 0 < k ^ m := pow_pos hk m
      have hd : i / k ^ m < k := by rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]; exact hi
      have hr : i % k ^ m < k ^ m := Nat.mod_lt i hpow
      unfold kAryIsom
      calc
        ω (t (i / k ^ m) * kAryIsom k t m (i % k ^ m) * y)
          = ω (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * y)) := by rw [mul_assoc]
        _ = (k : ℂ)⁻¹ * ω (kAryIsom k t m (i % k ^ m) * (y * t (i / k ^ m))) := by
              rw [hkmsL _ hd, mul_assoc]
        _ = (k : ℂ)⁻¹ * (((k : ℂ) ^ m)⁻¹ * ω (y * t (i / k ^ m) * kAryIsom k t m (i % k ^ m))) :=
              by rw [ih _ hr]
        _ = ((k : ℂ) ^ (m + 1))⁻¹ * ω (y * (t (i / k ^ m) * kAryIsom k t m (i % k ^ m))) := by
              rw [pow_succ', mul_inv, mul_assoc, mul_assoc]
  · intro m
    induction m with
    | zero => intro i _ y; simp [kAryIsom]
    | succ m ih =>
      intro i hi y
      have hpow : 0 < k ^ m := pow_pos hk m
      have hd : i / k ^ m < k := by rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]; exact hi
      have hr : i % k ^ m < k ^ m := Nat.mod_lt i hpow
      unfold kAryIsom
      calc
        ω (star (t (i / k ^ m) * kAryIsom k t m (i % k ^ m)) * y)
          = ω (star (kAryIsom k t m (i % k ^ m)) * (star (t (i / k ^ m)) * y)) := by
              rw [star_mul, mul_assoc]
        _ = (k : ℂ) ^ m * ω (star (t (i / k ^ m)) * (y * star (kAryIsom k t m (i % k ^ m)))) := by
              rw [ih _ hr, mul_assoc]
        _ = (k : ℂ) ^ m * ((k : ℂ) * ω (y * star (kAryIsom k t m (i % k ^ m)) *
              star (t (i / k ^ m)))) := by rw [hkmsR _ hd]
        _ = (k : ℂ) ^ (m + 1) * ω (y * star (t (i / k ^ m) * kAryIsom k t m (i % k ^ m))) := by
              rw [← mul_assoc, ← pow_succ, star_mul, mul_assoc]

private def pairWord (s₁ s₂ : B.Alg) : List Bool → B.Alg
  | [] => 1
  | false :: l => s₁ * pairWord s₁ s₂ l
  | true :: l => s₂ * pairWord s₁ s₂ l

private def pairStarWord (s₁ s₂ : B.Alg) : List Bool → B.Alg
  | [] => 1
  | false :: l => star s₁ * pairStarWord s₁ s₂ l
  | true :: l => star s₂ * pairStarWord s₁ s₂ l

private theorem pairWord_append (s₁ s₂ : B.Alg) (l₁ l₂ : List Bool) :
    pairWord s₁ s₂ (l₁ ++ l₂) = pairWord s₁ s₂ l₁ * pairWord s₁ s₂ l₂ := by
  induction l₁ with
  | nil => simp [pairWord]
  | cons b l₁ ih => cases b <;> simp [pairWord, ih, mul_assoc]

private theorem pairStarWord_append (s₁ s₂ : B.Alg) (l₁ l₂ : List Bool) :
    pairStarWord s₁ s₂ (l₁ ++ l₂) = pairStarWord s₁ s₂ l₁ * pairStarWord s₁ s₂ l₂ := by
  induction l₁ with
  | nil => simp [pairStarWord]
  | cons b l₁ ih => cases b <;> simp [pairStarWord, ih, mul_assoc]

private theorem star_pairWord (s₁ s₂ : B.Alg) (l : List Bool) :
    star (pairWord s₁ s₂ l) = pairStarWord s₁ s₂ l.reverse := by
  induction l with
  | nil => simp [pairWord, pairStarWord]
  | cons b l ih =>
    cases b <;>
      simp [pairWord, star_mul, ih, List.reverse_cons, pairStarWord_append, pairStarWord]

private theorem pair_star_orth {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    star s₁ * s₂ = 0 ∧ star s₂ * s₁ = 0 := by
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h
    exact add_eq_left.mp h
  exact ⟨h12, by have h := congrArg star h12; simpa [star_mul] using h⟩

private theorem pair_state_unique {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    {φ₁ φ₂ : B.Alg →ₚ[ℂ] ℂ} (hφ₁1 : φ₁ 1 = 1) (hφ₂1 : φ₂ 1 = 1)
    (hφ₁ : ∀ x : B.Alg, φ₁ (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * φ₁ x)
    (hφ₂ : ∀ x : B.Alg, φ₂ (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * φ₂ x) :
    φ₁ = φ₂ := by
  rcases pair_star_orth h1 h2 hsum with ⟨h12, h21⟩
  let t : ℕ → B.Alg := fun i ↦ if i = 0 then s₁ else s₂
  have ht1 : ∀ i < 2, star (t i) * t i = 1 := fun i hi ↦ by interval_cases i <;> simp [t, h1, h2]
  have ht2 : ∀ i < 2, ∀ j < 2, i ≠ j → star (t i) * t j = 0 := fun i hi j hj hne ↦ by
    interval_cases i <;> interval_cases j
    · exact absurd rfl hne
    · simpa [t] using h12
    · simpa [t] using h21
    · exact absurd rfl hne
  have ht3 : ∑ i ∈ Finset.range 2, t i * star (t i) = 1 := by
    simp [t, Finset.sum_range_succ, hsum]
  have hcoarse : ∀ (φ : B.Alg →ₚ[ℂ] ℂ),
      (∀ x : B.Alg, φ (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * φ x) →
      ∀ x : B.Alg, φ (kFoldCoarseMap 2 t x) = φ x := by
    intro φ hφ x
    rw [kFoldCoarseMap_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [t, ↓reduceIte, one_ne_zero, map_smul, smul_eq_mul, Nat.cast_ofNat]
    rw [hφ x, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  have heval : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), φ 1 = 1 →
      (∀ x : B.Alg, φ (kFoldCoarseMap 2 t x) = φ x) →
      ∀ l₁ l₂ : List Bool,
        φ (pairWord s₁ s₂ l₁ * star (pairWord s₁ s₂ l₂)) =
          if l₁ = l₂ then ((2 : ℂ)⁻¹) ^ l₁.length else 0 := by
    intro φ hφ1 hφc
    have hkms := kFold_kms_all (by omega : 1 ≤ 2) ht1 ht2 ht3 hφc
    let g : Bool → B.Alg := fun b ↦ if b then s₂ else s₁
    have hconj : ∀ a b : Bool, ∀ y : B.Alg,
        φ (g a * y * star (g b)) = if a = b then (2 : ℂ)⁻¹ * φ y else 0 := by
      intro a b y
      have hidx : ∀ c : Bool, g c = t (if c then 1 else 0) := fun c ↦ by cases c <;> simp [g, t]
      rw [hidx a, hidx b, ← hφc,
        kFoldCoarseMap_conj ht1 ht2 (by cases a <;> norm_num) (by cases b <;> norm_num)]
      cases a <;> cases b <;> simp
    have hkmsL : ∀ b : Bool, ∀ y : B.Alg, φ (g b * y) = (2 : ℂ)⁻¹ * φ (y * g b) := by
      intro b y
      have h := hkms.1 1 (if b then 1 else 0) (by cases b <;> norm_num) y
      cases b <;> simpa [kAryIsom, t, g] using h
    have hkmsR : ∀ b : Bool, ∀ y : B.Alg, φ (star (g b) * y) = 2 * φ (y * star (g b)) := by
      intro b y
      have h := hkms.2 1 (if b then 1 else 0) (by cases b <;> norm_num) y
      cases b <;> simpa [kAryIsom, t, g] using h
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
              rw [List.length_cons, pow_succ', mul_assoc, List.append_assoc, List.singleton_append]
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
            = φ (star (g b) * pairStarWord s₁ s₂ (l₁ ++ l₂)) := by rw [List.cons_append, hpsw_cons]
          _ = 2 * φ (pairStarWord s₁ s₂ (l₁ ++ l₂) * star (g b)) := hkmsR b _
          _ = 2 * φ (pairStarWord s₁ s₂ (l₁ ++ (l₂ ++ [b]))) := by
              rw [pairStarWord_append, pairStarWord_append, pairStarWord_append, mul_assoc]
              cases b <;> simp [pairStarWord, g]
          _ = 2 * ((2 : ℂ) ^ l₁.length * φ (pairStarWord s₁ s₂ ((l₂ ++ [b]) ++ l₁))) := by
                rw [ih (l₂ ++ [b])]
          _ = (2 : ℂ) ^ (b :: l₁).length * φ (pairStarWord s₁ s₂ (l₂ ++ (b :: l₁))) := by
              rw [List.length_cons, pow_succ', mul_assoc, List.append_assoc, List.singleton_append]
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
        simp only [pairWord, one_mul, reduceCtorEq, ↓reduceIte]
        exact hneg_zero (b :: l₂) (List.cons_ne_nil b l₂)
    | cons a l₁ ih =>
      intro l₂
      cases l₂ with
      | nil =>
        simp only [pairWord, star_one, mul_one, reduceCtorEq, ↓reduceIte]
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
            simp only [pairWord, star_mul, mul_assoc]
          rw [hm, h1, mul_one]; exact ih l₂
        · left
          have hm : star (pairWord s₁ s₂ (false :: l₁)) * pairWord s₁ s₂ (true :: l₂) =
              star (pairWord s₁ s₂ l₁) * (star s₁ * s₂) * pairWord s₁ s₂ l₂ := by
            simp only [pairWord, star_mul, mul_assoc]
          rw [hm, h12, mul_zero, zero_mul]
        · left
          have hm : star (pairWord s₁ s₂ (true :: l₁)) * pairWord s₁ s₂ (false :: l₂) =
              star (pairWord s₁ s₂ l₁) * (star s₂ * s₁) * pairWord s₁ s₂ l₂ := by
            simp only [pairWord, star_mul, mul_assoc]
          rw [hm, h21, mul_zero, zero_mul]
        · have hm : star (pairWord s₁ s₂ (true :: l₁)) * pairWord s₁ s₂ (true :: l₂) =
              star (pairWord s₁ s₂ l₁) * (star s₂ * s₂) * pairWord s₁ s₂ l₂ := by
            simp only [pairWord, star_mul, mul_assoc]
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
    rw [heval φ₁ hφ₁1 (hcoarse φ₁ hφ₁) l₁ l₂, heval φ₂ hφ₂1 (hcoarse φ₂ hφ₂) l₁ l₂]
  have hcl : (StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) :
      Set B.Alg) ⊆ { x : B.Alg | φ₁ x = φ₂ x } :=
    closure_minimal (fun x hx ↦ hW_sub (hgen_le hx)) hEq_closed
  ext x
  exact hcl (by rw [hgen]; trivial)

end PrivateKFoldMachinery

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- For `k ≥ 1`, `B` admits a normalized state `ω` and a `k`-ary hierarchy of orthogonal isometries
`V m i` (`i < k ^ m`) whose matrix units `V m i * star (V m j)` lie in `stateCentralizer ω` with
equal diagonal weights `k⁻ᵐ`, lie in `B.Dir` for `i < j`, and witness `k ^ m ≤ rank (ω.GNS)`. -/
theorem exists_k_fold_hierarchy (k : ℕ) (hk : 1 ≤ k) :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (V : ℕ → ℕ → B.Alg),
      ω 1 = 1 ∧
      (∀ m, ∀ i < k ^ m, star (V m i) * V m i = 1) ∧
      (∀ m, ∀ i < k ^ m, ∀ j < k ^ m, i ≠ j → star (V m i) * V m j = 0) ∧
      (∀ m, ∑ i ∈ Finset.range (k ^ m), V m i * star (V m i) = 1) ∧
      (∀ m, ∀ i < k ^ m, ∀ j < k ^ m,
        V m i * star (V m j) ∈ stateCentralizer ω ∧
        ω (V m i * star (V m j)) = if i = j then ((k : ℂ) ^ m)⁻¹ else 0) ∧
      (∀ m, ∀ i < k ^ m, ∀ j < k ^ m, i < j → V m i * star (V m j) ∈ B.Dir) ∧
      (∀ m, ((k ^ m : ℕ) : Cardinal) ≤ Module.rank ℂ ω.GNS) := by
  rcases B.exists_k_fold_dir_isometries k hk with ⟨t, ht1, ht2, ht3, htdir⟩
  rcases exists_kFoldCoarseMap_state hk ht1 with ⟨ω, hω1, hωinv⟩
  have hkms := kFold_kms_all hk ht1 ht2 ht3 hωinv
  let V : ℕ → ℕ → B.Alg := kAryIsom k t
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hunit : ∀ m, ∀ i < k ^ m, ∀ j < k ^ m,
      V m i * star (V m j) ∈ stateCentralizer ω ∧
      ω (V m i * star (V m j)) = if i = j then ((k : ℂ) ^ m)⁻¹ else 0 := by
    intro m i hi j hj
    have hkm : ((k : ℂ) ^ m) ≠ 0 := pow_ne_zero m hk_ne
    refine ⟨fun y ↦ ?_, ?_⟩
    · calc
        ω ((V m i * star (V m j)) * y)
          = ω (V m i * (star (V m j) * y)) := by rw [mul_assoc]
        _ = ((k : ℂ) ^ m)⁻¹ * ω ((star (V m j) * y) * V m i) := hkms.1 m i hi _
        _ = ((k : ℂ) ^ m)⁻¹ * ω (star (V m j) * (y * V m i)) := by rw [mul_assoc]
        _ = ((k : ℂ) ^ m)⁻¹ * ((k : ℂ) ^ m * ω ((y * V m i) * star (V m j))) := by
              rw [hkms.2 m j hj]
        _ = ω (y * (V m i * star (V m j))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hkm, one_mul, mul_assoc]
    · rw [hkms.1 m i hi]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, kAryIsom_star_mul ht1 m i hi, hω1, mul_one]
      · rw [ite_eq_right hij, kAryIsom_star_mul_of_ne ht1 ht2 m j i hj hi (Ne.symm hij),
          map_zero, mul_zero]
  refine ⟨ω, V, hω1,
    fun m i hi ↦ kAryIsom_star_mul ht1 m i hi,
    fun m i hi j hj hne ↦ kAryIsom_star_mul_of_ne ht1 ht2 m i j hi hj hne,
    fun m ↦ kAryIsom_range_sum hk ht3 m,
    hunit,
    fun m i _ j hj hij ↦ kAryUnit_mem_dir_of_upper ht1 ht2 htdir m i j hij hj,
    fun m ↦ ?_⟩
  let v : Fin (k ^ m) → ω.GNS := fun i ↦
    ω.gnsStarAlgHom (V m i.val * star (V m i.val)) (gnsCyclicVector ω)
  have hinner : ∀ i j : Fin (k ^ m), ⟪v i, v j⟫_ℂ = if i = j then ((k : ℂ) ^ m)⁻¹ else 0 := by
    intro i j
    dsimp only [v]
    have hPstar : star (V m i.val * star (V m i.val)) = V m i.val * star (V m i.val) := by
      rw [star_mul, star_star]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← mul_apply_eq_comp, ← map_mul, hPstar, gns_expectation]
    by_cases hij : i = j
    · subst hij
      have hidem : (V m i.val * star (V m i.val)) * (V m i.val * star (V m i.val)) =
          V m i.val * star (V m i.val) := by
        calc
          (V m i.val * star (V m i.val)) * (V m i.val * star (V m i.val))
            = V m i.val * (star (V m i.val) * V m i.val) * star (V m i.val) := by
                simp only [mul_assoc]
          _ = V m i.val * star (V m i.val) := by rw [kAryIsom_star_mul ht1 m i.val i.isLt, mul_one]
      rw [ite_eq_left rfl, hidem, (hunit m i.val i.isLt i.val i.isLt).2, ite_eq_left rfl]
    · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      have horth : (V m i.val * star (V m i.val)) * (V m j.val * star (V m j.val)) = 0 := by
        calc
          (V m i.val * star (V m i.val)) * (V m j.val * star (V m j.val))
            = V m i.val * (star (V m i.val) * V m j.val) * star (V m j.val) := by
                simp only [mul_assoc]
          _ = 0 := by
                rw [kAryIsom_star_mul_of_ne ht1 ht2 m i.val j.val i.isLt j.isLt hne,
                  mul_zero, zero_mul]
      rw [ite_eq_right hij, horth, map_zero]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ⟪v i, ∑ j : Fin (k ^ m), c j • v j⟫_ℂ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    have hsum : ∑ j : Fin (k ^ m), ⟪v i, c j • v j⟫_ℂ = c i * ((k : ℂ) ^ m)⁻¹ := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, hinner i i, ite_eq_left rfl, mul_comm]
      · intro j _ hji
        rw [inner_smul_right, hinner i j, ite_eq_right (Ne.symm hji), mul_zero]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (pow_ne_zero m hk_ne))
  have hcard := hli.cardinal_lift_le_rank
  rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at hcard
  exact hcard

/-- `B` admits a normalized state `ω` with infinite GNS rank. -/
theorem exists_state :
    ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧ ∀ n : ℕ, (n : Cardinal) ≤ Module.rank ℂ ω.GNS := by
  rcases B.exists_k_fold_hierarchy 2 (by omega) with ⟨ω, _, hω1, _, _, _, _, _, hrank⟩
  refine ⟨ω, hω1, fun n ↦ ?_⟩
  have hle : (n : Cardinal) ≤ ((2 ^ n : ℕ) : Cardinal) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact hle.trans (hrank n)

/-- `B` admits a faithful Klein-4-invariant normalized state `ω` together with a symmetric pair of
orthogonal isometries `(s₁, s₂)` and derived Klein-4 symmetries `(flipAut, signAut)` whose matrix
units lie in `stateCentralizer ω`, such that `ω` is the unique normalized `2`-fold equal-weight
invariant state for `(s₁, s₂)`. -/
theorem exists_symmetric_splitting_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ : B.Alg) (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      (∀ x : B.Alg, flipAut (flipAut x) = x) ∧
      (∀ x : B.Alg, signAut (signAut x) = x) ∧
      (∀ x : B.Alg, flipAut (signAut x) = signAut (flipAut x)) ∧
      (∀ x : B.Alg, x ∈ B.Dir ↔ star (flipAut x) ∈ B.Dir) ∧
      (∀ x : B.Alg, x ∈ B.Dir ↔ signAut x ∈ B.Dir) ∧
      (∀ x : B.Alg, ω (flipAut x) = ω x) ∧
      (∀ x : B.Alg, ω (signAut x) = ω x) ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
        (∀ x : B.Alg, φ (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * φ x) → φ = ω) ∧
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ star s₁ * s₂ = 0 ∧ star s₂ * s₁ = 0 ∧
      s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      flipAut s₁ = s₂ ∧ signAut s₁ = -s₁ ∧ signAut s₂ = -s₂ ∧
      s₁ * star s₂ ∈ B.Dir ∧
      s₁ * star s₁ ∈ stateCentralizer ω ∧ s₂ * star s₂ ∈ stateCentralizer ω ∧
      s₁ * star s₂ ∈ stateCentralizer ω ∧
      ω (s₁ * star s₁) = (2 : ℂ)⁻¹ ∧ ω (s₂ * star s₂) = (2 : ℂ)⁻¹ ∧ ω (s₁ * star s₂) = 0 := by
  rcases B.exists_klein4_dir_splitting with
    ⟨s₁, s₂, flipAut, signAut, h1, h2, hsum, hflip, hflip2, hflip_inv, hsign1, hsign2, hsign_inv,
      hcomm, hflip_dir, hsign_dir, hdir, hgen'⟩
  have hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤ :=
    top_unique fun x _ ↦ hgen' _ (StarSubalgebra.isClosed_topologicalClosure _)
      (StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp)))
      (StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))) x
  rcases pair_star_orth h1 h2 hsum with ⟨h12, h21⟩
  let t : ℕ → B.Alg := fun i ↦ if i = 0 then s₁ else s₂
  have ht1 : ∀ i < 2, star (t i) * t i = 1 := fun i hi ↦ by interval_cases i <;> simp [t, h1, h2]
  have ht2 : ∀ i < 2, ∀ j < 2, i ≠ j → star (t i) * t j = 0 := fun i hi j hj hne ↦ by
    interval_cases i <;> interval_cases j
    · exact absurd rfl hne
    · simpa [t] using h12
    · simpa [t] using h21
    · exact absurd rfl hne
  have ht3 : ∑ i ∈ Finset.range 2, t i * star (t i) = 1 := by
    simp [t, Finset.sum_range_succ, hsum]
  rcases exists_kFoldCoarseMap_state (by omega : 1 ≤ 2) ht1 with ⟨ω, hω1, hωinv⟩
  have hω2 : ∀ x : B.Alg, ω (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * ω x := by
    intro x
    have hc := hωinv x
    rw [kFoldCoarseMap_apply, Finset.sum_range_succ, Finset.sum_range_one] at hc
    simp only [t, ↓reduceIte, one_ne_zero, map_smul, smul_eq_mul, Nat.cast_ofNat] at hc
    have hmul := congrArg ((2 : ℂ) * ·) hc
    rwa [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul] at hmul
  have hfaith : IsFaithful ω := by
    intro x hx
    have h0 := isFaithful_of_two_fold_kms h1 h2 hsum hgen' ω hω1 hω2 (star x * x)
      (star_mul_self_nonneg x) hx
    have hsq : ‖x‖ * ‖x‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
  have huniq : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
      (∀ x : B.Alg, φ (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * φ x) → φ = ω :=
    fun φ hφ1 hφ2 ↦ pair_state_unique h1 h2 hsum hgen hφ1 hω1 hφ2 hω2
  have hω_flip : ∀ x : B.Alg, ω (flipAut x) = ω x := by
    have heq : pullbackPosMap flipAut.toStarAlgHom ω = ω := by
      refine huniq _ (by change ω (flipAut 1) = 1; rw [map_one, hω1]) fun x ↦ ?_
      change ω (flipAut (star s₁ * x * s₁ + star s₂ * x * s₂)) = (2 : ℂ) * ω (flipAut x)
      rw [map_add, map_mul, map_mul, map_mul, map_mul, map_star, map_star, hflip, hflip2,
        add_comm, hω2]
    exact fun x ↦ congrArg (fun ψ : B.Alg →ₚ[ℂ] ℂ ↦ ψ x) heq
  have hω_sign : ∀ x : B.Alg, ω (signAut x) = ω x := by
    have heq : pullbackPosMap signAut.toStarAlgHom ω = ω := by
      refine huniq _ (by change ω (signAut 1) = 1; rw [map_one, hω1]) fun x ↦ ?_
      change ω (signAut (star s₁ * x * s₁ + star s₂ * x * s₂)) = (2 : ℂ) * ω (signAut x)
      rw [map_add, map_mul, map_mul, map_mul, map_mul, map_star, map_star, hsign1, hsign2,
        star_neg, star_neg]
      simp only [neg_mul, mul_neg, neg_neg]
      exact hω2 (signAut x)
    exact fun x ↦ congrArg (fun ψ : B.Alg →ₚ[ℂ] ℂ ↦ ψ x) heq
  have hkms := kFold_kms_all (by omega : 1 ≤ 2) ht1 ht2 ht3 hωinv
  have hcent_ij : ∀ i < 2, ∀ j < 2, t i * star (t j) ∈ stateCentralizer ω := by
    intro i hi j hj y
    have hL := hkms.1 1 i (by simpa using hi) (star (t j) * y)
    have hR := hkms.2 1 j (by simpa using hj) (y * t i)
    simp only [kAryIsom, pow_one, pow_zero, Nat.div_one, mul_one, Nat.cast_ofNat]
      at hL hR
    calc
      ω ((t i * star (t j)) * y) = ω (t i * (star (t j) * y)) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ω (star (t j) * (y * t i)) := by rw [hL, mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ) * ω (y * (t i * star (t j)))) := by rw [hR, mul_assoc]
      _ = ω (y * (t i * star (t j))) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  have heval_ij : ∀ i < 2, ∀ j < 2, ω (t i * star (t j)) = if i = j then (2 : ℂ)⁻¹ else 0 := by
    intro i hi j hj
    have hL := hkms.1 1 i (by simpa using hi) (star (t j))
    simp only [kAryIsom, pow_one, pow_zero, Nat.div_one, mul_one, Nat.cast_ofNat]
      at hL
    rw [hL]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ht1 i hi, hω1, mul_one]
    · rw [ite_eq_right hij, ht2 j hj i hi (Ne.symm hij), map_zero, mul_zero]
  have hcross_dir : s₁ * star s₂ ∈ B.Dir := by
    rw [hdir]
    refine ⟨?_, ?_, ?_⟩
    · have h0 : star s₁ * (s₁ * star s₂) * s₁ = 0 := by
        calc
          star s₁ * (s₁ * star s₂) * s₁ = (star s₁ * s₁) * (star s₂ * s₁) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero]
      rw [h0]; exact B.Dir.zero_mem
    · have h0 : star s₂ * (s₁ * star s₂) * s₂ = 0 := by
        calc
          star s₂ * (s₁ * star s₂) * s₂ = (star s₂ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul]
      rw [h0]; exact B.Dir.zero_mem
    · calc
        star s₂ * (s₁ * star s₂) * s₁ = (star s₂ * s₁) * (star s₂ * s₁) := by
          simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
  refine ⟨ω, s₁, s₂, flipAut, signAut, hω1, hfaith, hflip_inv, hsign_inv, hcomm, hflip_dir,
    hsign_dir, hω_flip, hω_sign, huniq, h1, h2, h12, h21, hsum, hflip, hsign1, hsign2,
    hcross_dir,
    by simpa [t] using hcent_ij 0 (by omega) 0 (by omega),
    by simpa [t] using hcent_ij 1 (by omega) 1 (by omega),
    by simpa [t] using hcent_ij 0 (by omega) 1 (by omega),
    by simpa [t] using heval_ij 0 (by omega) 0 (by omega),
    by simpa [t] using heval_ij 1 (by omega) 1 (by omega),
    by simpa [t] using heval_ij 0 (by omega) 1 (by omega)⟩

/-- No normalized state on `B` is simultaneously invariant under `2`-fold equal-weight averaging
and a nested `k`-fold equal-weight averaging (`k ≥ 3`). -/
theorem not_exists_common_equal_weight_state (k : ℕ) (hk : 3 ≤ k) :
    ∃ (s₁ s₂ : B.Alg) (t : ℕ → B.Alg),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      (∀ i < k, star (t i) * t i = 1) ∧
      (∀ i < k, ∀ j < k, i ≠ j → star (t i) * t j = 0) ∧
      (∑ i ∈ Finset.range k, t i * star (t i) = 1) ∧
      ¬ ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧
        (∀ x : B.Alg, ω (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * ω x) ∧
        (∀ x : B.Alg, ω (∑ i ∈ Finset.range k, star (t i) * x * t i) = (k : ℂ) * ω x) := by
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, _, hdir, _⟩
  rcases pair_star_orth h1 h2 hsum with ⟨h12, h21⟩
  let u : ℕ → B.Alg := fun i ↦ if i = 0 then s₁ else s₂
  have hu1 : ∀ i < 2, star (u i) * u i = 1 := fun i hi ↦ by interval_cases i <;> simp [u, h1, h2]
  have hu2 : ∀ i < 2, ∀ j < 2, i ≠ j → star (u i) * u j = 0 := fun i hi j hj hne ↦ by
    interval_cases i <;> interval_cases j
    · exact absurd rfl hne
    · simpa [u] using h12
    · simpa [u] using h21
    · exact absurd rfl hne
  have hu3 : ∑ i ∈ Finset.range 2, u i * star (u i) = 1 := by simp [u, Finset.sum_range_succ, hsum]
  have hud : ∀ x : B.Alg, x ∈ B.Dir ↔
      (∀ i < 2, star (u i) * x * u i ∈ B.Dir) ∧
      (∀ i < 2, ∀ j < 2, j < i → star (u i) * x * u j = 0) := by
    intro x
    rw [hdir]
    constructor
    · rintro ⟨hd1, hd2, hl⟩
      refine ⟨fun i hi ↦ by interval_cases i <;> simpa [u], fun i hi j hj hji ↦ ?_⟩
      have hi1 : i = 1 := by omega
      have hj0 : j = 0 := by omega
      subst hi1; subst hj0; simpa [u] using hl
    · rintro ⟨hd, hl⟩
      exact ⟨by simpa [u] using hd 0 (by omega), by simpa [u] using hd 1 (by omega),
        by simpa [u] using hl 1 (by omega) 0 (by omega) (by omega)⟩
  have hbuild : ∀ m : ℕ, ∃ t : ℕ → B.Alg,
      (∀ i < 2 + m, star (t i) * t i = 1) ∧
      (∀ i < 2 + m, ∀ j < 2 + m, i ≠ j → star (t i) * t j = 0) ∧
      (∑ i ∈ Finset.range (2 + m), t i * star (t i) = 1) ∧
      (∀ x : B.Alg, x ∈ B.Dir ↔
        (∀ i < 2 + m, star (t i) * x * t i ∈ B.Dir) ∧
        (∀ i < 2 + m, ∀ j < 2 + m, j < i → star (t i) * x * t j = 0)) ∧
      t 0 = s₁ := by
    intro m
    induction m with
    | zero => exact ⟨u, hu1, hu2, hu3, hud, by simp [u]⟩
    | succ m ih =>
      rcases ih with ⟨t, ht1, ht2, ht3, htd, ht0⟩
      let n : ℕ := 2 + m
      have href := refine_upper_dir (D := B.Dir) (n := n) (r := 2) (p := n - 1)
        (by omega) (by omega) (by omega) ht1 ht2 ht3 htd hu1 hu2 hu3 hud
      have hlen : n + 2 - 1 = 2 + (m + 1) := by omega
      rw [hlen] at href
      refine ⟨refineTuple (n - 1) 2 t u, href.1, href.2.1, href.2.2.1, href.2.2.2, ?_⟩
      have h0 : 0 < n - 1 := by omega
      simp [refineTuple, h0, ht0]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rcases hbuild m with ⟨t, ht1, ht2, ht3, _, ht0⟩
  refine ⟨s₁, s₂, t, h1, h2, hsum, ht1, ht2, ht3, ?_⟩
  rintro ⟨ω, hω1, hinv2, hinvk⟩
  have h2_val : ω (s₁ * star s₁) = (2 : ℂ)⁻¹ := by
    have h := hinv2 (s₁ * star s₁)
    have hL : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
      calc
        star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    have hR : star s₂ * (s₁ * star s₁) * s₂ = 0 := by
      calc
        star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [hL, hR, add_zero, hω1] at h
    have hmul := congrArg ((2 : ℂ)⁻¹ * ·) h.symm
    rwa [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, mul_one] at hmul
  have hk_val : ω (s₁ * star s₁) = ((2 + m : ℕ) : ℂ)⁻¹ := by
    have h := hinvk (s₁ * star s₁)
    have hterm : ∑ i ∈ Finset.range (2 + m), star (t i) * (s₁ * star s₁) * t i = 1 := by
      rw [Finset.sum_eq_single 0]
      · rw [ht0]
        calc
          star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
          _ = 1 := by rw [h1, mul_one]
      · intro i hi hne
        rw [← ht0]
        calc
          star (t i) * (t 0 * star (t 0)) * t i = (star (t i) * t 0) * (star (t 0) * t i) := by
            simp only [mul_assoc]
          _ = 0 := by rw [ht2 i (Finset.mem_range.mp hi) 0 (by omega) hne, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hterm, hω1] at h
    have hne : ((2 + m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := congrArg (((2 + m : ℕ) : ℂ)⁻¹ * ·) h.symm
    rwa [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_one] at hmul
  rw [h2_val] at hk_val
  have heq_n : 2 = 2 + m := by exact_mod_cast (inv_injective hk_val)
  omega

/-- An inner automorphism preserving `B.Dir` and commuting with the derived Klein-4 symmetries
shifts the weight of an orthogonal projection under the unique `2`-fold equal-weight invariant
state, showing that absolute `2⁻ᵐ` weights depend on the splitting gauge. -/
theorem exists_axiom_preserving_aut_shifting_equal_weight_state :
    ∃ (s₁ s₂ : B.Alg) (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ),
      ω 1 = 1 ∧
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      flipAut s₁ = s₂ ∧ signAut s₁ = -s₁ ∧ signAut s₂ = -s₂ ∧
      (∀ x : B.Alg, ω (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * ω x) ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
        (∀ x : B.Alg, φ (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * φ x) → φ = ω) ∧
      ∃ Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg,
        (∀ x : B.Alg, Φ x ∈ B.Dir ↔ x ∈ B.Dir) ∧
        (∀ x : B.Alg, Φ (flipAut x) = flipAut (Φ x)) ∧
        (∀ x : B.Alg, Φ (signAut x) = signAut (Φ x)) ∧
        ∃ P : B.Alg, IsProjection P ∧ ω (Φ P) ≠ ω P := by
  rcases B.exists_klein4_dir_splitting with
    ⟨s₁, s₂, flipAut, signAut, h1, h2, hsum, hflip, hflip2, _, hsign1, hsign2, _, _, _, _,
      hdir, hgen'⟩
  have hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤ :=
    top_unique fun x _ ↦ hgen' _ (StarSubalgebra.isClosed_topologicalClosure _)
      (StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp)))
      (StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))) x
  rcases pair_star_orth h1 h2 hsum with ⟨h12, h21⟩
  let t : ℕ → B.Alg := fun i ↦ if i = 0 then s₁ else s₂
  have ht1 : ∀ i < 2, star (t i) * t i = 1 := fun i hi ↦ by interval_cases i <;> simp [t, h1, h2]
  have ht2 : ∀ i < 2, ∀ j < 2, i ≠ j → star (t i) * t j = 0 := fun i hi j hj hne ↦ by
    interval_cases i <;> interval_cases j
    · exact absurd rfl hne
    · simpa [t] using h12
    · simpa [t] using h21
    · exact absurd rfl hne
  have ht3 : ∑ i ∈ Finset.range 2, t i * star (t i) = 1 := by simp [t, Finset.sum_range_succ, hsum]
  have htd : ∀ x : B.Alg, x ∈ B.Dir ↔
      (∀ i < 2, star (t i) * x * t i ∈ B.Dir) ∧
      (∀ i < 2, ∀ j < 2, j < i → star (t i) * x * t j = 0) := by
    intro x
    rw [hdir]
    constructor
    · rintro ⟨hd1, hd2, hl⟩
      refine ⟨fun i hi ↦ by interval_cases i <;> simpa [t], fun i hi j hj hji ↦ ?_⟩
      have hi1 : i = 1 := by omega
      have hj0 : j = 0 := by omega
      subst hi1; subst hj0; simpa [t] using hl
    · rintro ⟨hd, hl⟩
      exact ⟨by simpa [t] using hd 0 (by omega), by simpa [t] using hd 1 (by omega),
        by simpa [t] using hl 1 (by omega) 0 (by omega) (by omega)⟩
  rcases exists_kFoldCoarseMap_state (by omega : 1 ≤ 2) ht1 with ⟨ω, hω1, hωinv⟩
  have hω2 : ∀ x : B.Alg, ω (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * ω x := by
    intro x
    have hc := hωinv x
    rw [kFoldCoarseMap_apply, Finset.sum_range_succ, Finset.sum_range_one] at hc
    simp only [t, ↓reduceIte, one_ne_zero, map_smul, smul_eq_mul, Nat.cast_ofNat] at hc
    have hmul := congrArg ((2 : ℂ) * ·) hc
    rwa [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul] at hmul
  have huniq : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
      (∀ x : B.Alg, φ (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * φ x) → φ = ω :=
    fun φ hφ1 hφ2 ↦ pair_state_unique h1 h2 hsum hgen hφ1 hω1 hφ2 hω2
  have hkms := kFold_kms_all (by omega : 1 ≤ 2) ht1 ht2 ht3 hωinv
  let t3 : ℕ → B.Alg := refineTuple 1 2 t t
  have ht3_props := refine_upper_dir (D := B.Dir) (n := 2) (r := 2) (p := 1)
    (by omega) (by omega) (by omega) ht1 ht2 ht3 htd ht1 ht2 ht3 htd
  let t4 : ℕ → B.Alg := refineTuple 0 2 t3 t
  have ht4_props := refine_upper_dir (D := B.Dir) (n := 3) (r := 2) (p := 0)
    (by omega) (by omega) (by omega)
    ht3_props.1 ht3_props.2.1 ht3_props.2.2.1 ht3_props.2.2.2 ht1 ht2 ht3 htd
  have ht4_eq : ∀ j < 4, t4 j = kAryIsom 2 t 2 j := fun j hj ↦ by
    interval_cases j <;> simp [t4, t3, refineTuple, kAryIsom, t]
  let D₁ : ℕ → B.Alg := refineTuple 3 4 t4 t4
  have hD₁ := refine_upper_dir (D := B.Dir) (n := 4) (r := 4) (p := 3)
    (by omega) (by omega) (by omega)
    ht4_props.1 ht4_props.2.1 ht4_props.2.2.1 ht4_props.2.2.2
    ht4_props.1 ht4_props.2.1 ht4_props.2.2.1 ht4_props.2.2.2
  let D : ℕ → B.Alg := refineTuple 0 4 D₁ t4
  have hD := refine_upper_dir (D := B.Dir) (n := 7) (r := 4) (p := 0)
    (by omega) (by omega) (by omega)
    hD₁.1 hD₁.2.1 hD₁.2.2.1 hD₁.2.2.2
    ht4_props.1 ht4_props.2.1 ht4_props.2.2.1 ht4_props.2.2.2
  let E₁ : ℕ → B.Alg := refineTuple 2 4 t4 t4
  have hE₁ := refine_upper_dir (D := B.Dir) (n := 4) (r := 4) (p := 2)
    (by omega) (by omega) (by omega)
    ht4_props.1 ht4_props.2.1 ht4_props.2.2.1 ht4_props.2.2.2
    ht4_props.1 ht4_props.2.1 ht4_props.2.2.1 ht4_props.2.2.2
  let E : ℕ → B.Alg := refineTuple 1 4 E₁ t4
  have hE := refine_upper_dir (D := B.Dir) (n := 7) (r := 4) (p := 1)
    (by omega) (by omega) (by omega)
    hE₁.1 hE₁.2.1 hE₁.2.2.1 hE₁.2.2.2
    ht4_props.1 ht4_props.2.1 ht4_props.2.2.1 ht4_props.2.2.2
  have hflip_t4 : ∀ j < 4, flipAut (t4 j) = t4 (3 - j) := fun j hj ↦ by
    interval_cases j <;> simp [t4, t3, refineTuple, t, map_mul, hflip, hflip2]
  have hsign_t4 : ∀ j < 4, signAut (t4 j) = t4 j := fun j hj ↦ by
    interval_cases j <;> simp [t4, t3, refineTuple, t, map_mul, hsign1, hsign2]
  have hflip_D : ∀ r < 10, flipAut (D r) = D (9 - r) := fun r hr ↦ by
    interval_cases r <;>
      simp [D, D₁, refineTuple, map_mul, hflip_t4 0 (by omega), hflip_t4 1 (by omega),
        hflip_t4 2 (by omega), hflip_t4 3 (by omega)]
  have hflip_E : ∀ r < 10, flipAut (E r) = E (9 - r) := fun r hr ↦ by
    interval_cases r <;>
      simp [E, E₁, refineTuple, map_mul, hflip_t4 0 (by omega), hflip_t4 1 (by omega),
        hflip_t4 2 (by omega), hflip_t4 3 (by omega)]
  have hsign_D : ∀ r < 10, signAut (D r) = D r := fun r hr ↦ by
    interval_cases r <;>
      simp [D, D₁, refineTuple, map_mul, hsign_t4 0 (by omega), hsign_t4 1 (by omega),
        hsign_t4 2 (by omega), hsign_t4 3 (by omega)]
  have hsign_E : ∀ r < 10, signAut (E r) = E r := fun r hr ↦ by
    interval_cases r <;>
      simp [E, E₁, refineTuple, map_mul, hsign_t4 0 (by omega), hsign_t4 1 (by omega),
        hsign_t4 2 (by omega), hsign_t4 3 (by omega)]
  let U : B.Alg := ∑ r ∈ Finset.range 10, E r * star (D r)
  have hUD : ∀ i < 10, U * D i = E i := by
    intro i hi
    change (∑ r ∈ Finset.range 10, E r * star (D r)) * D i = E i
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [mul_assoc, hD.1 i hi, mul_one]
    · intro r hr hne; rw [mul_assoc, hD.2.1 r (Finset.mem_range.mp hr) i hi hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  have hsUE : ∀ i < 10, star U * E i = D i := by
    intro i hi
    have hstarU : star U = ∑ r ∈ Finset.range 10, D r * star (E r) := by
      simp [U, star_sum, star_mul]
    rw [hstarU, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [mul_assoc, hE.1 i hi, mul_one]
    · intro r hr hne; rw [mul_assoc, hE.2.1 r (Finset.mem_range.mp hr) i hi hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  have hU_left : star U * U = 1 := by
    change star U * ∑ i ∈ Finset.range 10, E i * star (D i) = 1
    rw [Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range 10, star U * (E i * star (D i)) = D i * star (D i) :=
      fun i hi ↦ by rw [← mul_assoc, hsUE i (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl hterm]
    exact hD.2.2.1
  have hU_right : U * star U = 1 := by
    have hstarU : star U = ∑ i ∈ Finset.range 10, D i * star (E i) := by
      simp [U, star_sum, star_mul]
    rw [hstarU, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range 10, U * (D i * star (E i)) = E i * star (E i) :=
      fun i hi ↦ by rw [← mul_assoc, hUD i (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl hterm]
    exact hE.2.2.1
  have hU_dir : ∀ x : B.Alg, U * x * star U ∈ B.Dir ↔ x ∈ B.Dir := by
    intro x
    rw [hE.2.2.2, hD.2.2.2]
    have hconj : ∀ i < 10, ∀ j < 10,
        star (E i) * (U * x * star U) * E j = star (D i) * x * D j := by
      intro i hi j hj
      have hst : star (E i) * U = star (D i) := by
        have h := congrArg star (hsUE i hi)
        rwa [star_mul, star_star] at h
      calc
        star (E i) * (U * x * star U) * E j = (star (E i) * U) * x * (star U * E j) := by
          simp only [mul_assoc]
        _ = star (D i) * x * D j := by rw [hst, hsUE j hj]
    constructor
    · rintro ⟨hd, hl⟩
      exact ⟨fun i hi ↦ by rw [← hconj i hi i hi]; exact hd i hi,
        fun i hi j hj hji ↦ by rw [← hconj i hi j hj]; exact hl i hi j hj hji⟩
    · rintro ⟨hd, hl⟩
      exact ⟨fun i hi ↦ by rw [hconj i hi i hi]; exact hd i hi,
        fun i hi j hj hji ↦ by rw [hconj i hi j hj]; exact hl i hi j hj hji⟩
  have hflip_U : flipAut U = U := by
    change flipAut (∑ r ∈ Finset.range 10, E r * star (D r)) =
      ∑ r ∈ Finset.range 10, E r * star (D r)
    rw [map_sum]
    have hterm : ∀ r ∈ Finset.range 10,
        flipAut (E r * star (D r)) = E (9 - r) * star (D (9 - r)) := fun r hr ↦ by
      rw [map_mul, map_star, hflip_E r (Finset.mem_range.mp hr), hflip_D r (Finset.mem_range.mp hr)]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_nbij (fun r ↦ 9 - r) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega
    · intro s hs; have := Finset.mem_range.mp hs
      exact ⟨9 - s, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro _ _; rfl
  have hsign_U : signAut U = U := by
    change signAut (∑ r ∈ Finset.range 10, E r * star (D r)) =
      ∑ r ∈ Finset.range 10, E r * star (D r)
    rw [map_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [map_mul, map_star, hsign_E r (Finset.mem_range.mp hr), hsign_D r (Finset.mem_range.mp hr)]
  let Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg := innerStarAlgEquiv hU_left hU_right
  refine ⟨s₁, s₂, flipAut, signAut, ω, hω1, h1, h2, hsum, hflip, hsign1, hsign2, hω2, huniq, Φ,
    hU_dir, ?_, ?_, D 0 * star (D 0), ?_, ?_⟩
  · intro x
    change U * flipAut x * star U = flipAut (U * x * star U)
    rw [map_mul, map_mul, map_star, hflip_U]
  · intro x
    change U * signAut x * star U = signAut (U * x * star U)
    rw [map_mul, map_mul, map_star, hsign_U]
  · refine ⟨?_, ?_⟩
    · calc
        (D 0 * star (D 0)) * (D 0 * star (D 0)) = D 0 * (star (D 0) * D 0) * star (D 0) := by
          simp only [mul_assoc]
        _ = D 0 * star (D 0) := by rw [hD.1 0 (by omega), mul_one]
    · change star (D 0 * star (D 0)) = D 0 * star (D 0); rw [star_mul, star_star]
  · have hΦP : Φ (D 0 * star (D 0)) = E 0 * star (E 0) := by
      change U * (D 0 * star (D 0)) * star U = E 0 * star (E 0)
      have hst : star (D 0) * star U = star (E 0) := by
        have h := congrArg star (hUD 0 (by omega)); rwa [star_mul] at h
      calc
        U * (D 0 * star (D 0)) * star U = (U * D 0) * (star (D 0) * star U) := by
          simp only [mul_assoc]
        _ = E 0 * star (E 0) := by rw [hUD 0 (by omega), hst]
    have hE0 : E 0 = t4 0 := by simp [E, E₁, refineTuple]
    have hD0 : D 0 = t4 0 * t4 0 := by simp [D, D₁, refineTuple]
    have ht40 : t4 0 = kAryIsom 2 t 2 0 := ht4_eq 0 (by omega)
    have hwE : ω (E 0 * star (E 0)) = ((2 : ℂ) ^ 2)⁻¹ := by
      rw [hE0, ht40, hkms.1 2 0 (by norm_num), kAryIsom_star_mul ht1 2 0 (by norm_num), hω1,
        mul_one, Nat.cast_ofNat]
    have hwD : ω (D 0 * star (D 0)) = ((2 : ℂ) ^ 2)⁻¹ * ((2 : ℂ) ^ 2)⁻¹ := by
      rw [hD0, star_mul]
      calc
        ω (t4 0 * t4 0 * (star (t4 0) * star (t4 0)))
          = ω (t4 0 * (t4 0 * (star (t4 0) * star (t4 0)))) := by rw [mul_assoc]
        _ = ((2 : ℂ) ^ 2)⁻¹ * ω ((t4 0 * (star (t4 0) * star (t4 0))) * t4 0) := by
              rw [ht40, hkms.1 2 0 (by norm_num), Nat.cast_ofNat]
        _ = ((2 : ℂ) ^ 2)⁻¹ * ω (t4 0 * star (t4 0)) := by
              have hred : t4 0 * (star (t4 0) * star (t4 0)) * t4 0 = t4 0 * star (t4 0) := by
                calc
                  t4 0 * (star (t4 0) * star (t4 0)) * t4 0
                    = t4 0 * star (t4 0) * (star (t4 0) * t4 0) := by simp only [mul_assoc]
                  _ = t4 0 * star (t4 0) := by rw [ht4_props.1 0 (by omega), mul_one]
              rw [hred]
        _ = ((2 : ℂ) ^ 2)⁻¹ * ((2 : ℂ) ^ 2)⁻¹ := by rw [← hE0, hwE]
    rw [hΦP, hwE, hwD]
    norm_num

end BoundedSystem
