module

public import BoundedSystem.GNS
public import BoundedSystem.Projections
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
This module constructs the Klein-4-invariant self-similar `β = log 2` KMS vacuum state
`B.vacuum : B.Alg →ₚ[ℂ] ℂ` and the dyadic hierarchy inside any `BoundedSystem` `B`:

- Unital contractive coarse-graining map `B.coarseMap x = (1/2) • (s₁* x s₁ + s₂* x s₂)` commuting
  with `B.flipAut`, `B.signAut`, and `B.ctAut`.
- Existence of `B.vacuum` via Hahn–Banach extension, Cesàro averaging, weak-* compactness
  (Banach–Alaoglu), and Klein-4 symmetrization, satisfying `B.vacuum 1 = 1` and
  `‖B.vacuum x‖ ≤ ‖x‖`, invariance under `B.coarseMap`, `B.flipAut`, `B.signAut`, `B.ctAut`,
  vanishing on `B.Dir`, and `B.vacuum (s_i * y) = (1/2) * B.vacuum (y * s_i)`.
- Dyadic recursive isometries `B.dyadicIsom k i` (`i < 2 ^ k`), projections `B.dyadicProj k i`, and
  the closed UHF `2^∞` core `B.dyadicCore`, on which `B.vacuum` is central against all of `B.Alg`
  while remaining non-tracial on `B.Alg`.
- Infinite-dimensionality of `B.vacuum.GNS`, with `(2 ^ k : Cardinal) ≤ Module.rank ℂ B.vacuum.GNS`
  for every `k : ℕ`.
-/

@[expose] public section

open scoped ComplexOrder Topology InnerProductSpace
open Filter

universe u

/-- For any `ℂ`-linear functional `f` on a `StarOrderedRing` `A`, nonnegativity on elements of the
form `star s * s` suffices for monotonicity. -/
theorem monotone_of_nonneg_star_mul_self {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [StarOrderedRing A] [Module ℂ A] (f : A →ₗ[ℂ] ℂ)
    (hpos : ∀ s : A, (0 : ℂ) ≤ f (star s * s)) : Monotone f := by
  intro x y hxy
  rw [StarOrderedRing.le_iff] at hxy
  rcases hxy with ⟨p, hp, rfl⟩
  rw [map_add]
  refine le_add_of_nonneg_right ?_
  induction hp using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    exact hpos s
  | zero =>
    rw [map_zero]
  | add u v _ _ ihu ihv =>
    rw [map_add]
    exact add_nonneg ihu ihv

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Contractive unital coarse-graining map `x ↦ (1/2) • (s₁* x s₁ + s₂* x s₂)` associated with the
recursive splitting `(B.splitLeft, B.splitRight)`. -/
noncomputable def coarseMap : B.Alg →L[ℂ] B.Alg :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ((2 : ℂ)⁻¹) • (star B.splitLeft * x * B.splitLeft + star B.splitRight * x * B.splitRight)
      map_add' := fun x y ↦ by
        simp only [mul_add, add_mul, ← smul_add]
        congr 1
        abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_add,
          smul_comm ((2 : ℂ)⁻¹) c] }
    1
    fun x ↦ by
      have hs := B.isRecursiveSplitting_split
      have h1 : ‖star B.splitLeft * x * B.splitLeft‖ ≤ ‖x‖ := by
        calc
          ‖star B.splitLeft * x * B.splitLeft‖
            ≤ ‖star B.splitLeft * x‖ * ‖B.splitLeft‖ := norm_mul_le _ _
          _ ≤ (‖star B.splitLeft‖ * ‖x‖) * ‖B.splitLeft‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = ‖x‖ := by rw [norm_star, hs.norm_left, one_mul, mul_one]
      have h2 : ‖star B.splitRight * x * B.splitRight‖ ≤ ‖x‖ := by
        calc
          ‖star B.splitRight * x * B.splitRight‖
            ≤ ‖star B.splitRight * x‖ * ‖B.splitRight‖ := norm_mul_le _ _
          _ ≤ (‖star B.splitRight‖ * ‖x‖) * ‖B.splitRight‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = ‖x‖ := by rw [norm_star, hs.norm_right, one_mul, mul_one]
      have hhalf : ‖((2 : ℂ)⁻¹)‖ = (2 : ℝ)⁻¹ := by norm_num
      change ‖((2 : ℂ)⁻¹) •
          (star B.splitLeft * x * B.splitLeft + star B.splitRight * x * B.splitRight)‖ ≤ 1 * ‖x‖
      rw [norm_smul, hhalf, one_mul]
      calc
        (2 : ℝ)⁻¹ * ‖star B.splitLeft * x * B.splitLeft + star B.splitRight * x * B.splitRight‖
          ≤ (2 : ℝ)⁻¹ * (‖star B.splitLeft * x * B.splitLeft‖ +
              ‖star B.splitRight * x * B.splitRight‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ ≤ (2 : ℝ)⁻¹ * (‖x‖ + ‖x‖) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
        _ = ‖x‖ := by ring

theorem coarseMap_apply (x : B.Alg) :
    B.coarseMap x =
      ((2 : ℂ)⁻¹) • (star B.splitLeft * x * B.splitLeft + star B.splitRight * x * B.splitRight) :=
  rfl

@[simp]
theorem coarseMap_one : B.coarseMap 1 = 1 := by
  have hs := B.isRecursiveSplitting_split
  rw [coarseMap_apply, mul_one, mul_one, hs.star_left_mul_left, hs.star_right_mul_right,
    ← two_smul ℂ (1 : B.Alg), smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

theorem norm_coarseMap_le (x : B.Alg) : ‖B.coarseMap x‖ ≤ ‖x‖ := by
  have hhop : ‖B.coarseMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    have hs := B.isRecursiveSplitting_split
    have h1 : ‖star B.splitLeft * y * B.splitLeft‖ ≤ ‖y‖ := by
      calc
        ‖star B.splitLeft * y * B.splitLeft‖
          ≤ ‖star B.splitLeft * y‖ * ‖B.splitLeft‖ := norm_mul_le _ _
        _ ≤ (‖star B.splitLeft‖ * ‖y‖) * ‖B.splitLeft‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖y‖ := by rw [norm_star, hs.norm_left, one_mul, mul_one]
    have h2 : ‖star B.splitRight * y * B.splitRight‖ ≤ ‖y‖ := by
      calc
        ‖star B.splitRight * y * B.splitRight‖
          ≤ ‖star B.splitRight * y‖ * ‖B.splitRight‖ := norm_mul_le _ _
        _ ≤ (‖star B.splitRight‖ * ‖y‖) * ‖B.splitRight‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖y‖ := by rw [norm_star, hs.norm_right, one_mul, mul_one]
    have hhalf : ‖((2 : ℂ)⁻¹)‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [coarseMap_apply, norm_smul, hhalf, one_mul]
    calc
      (2 : ℝ)⁻¹ * ‖star B.splitLeft * y * B.splitLeft + star B.splitRight * y * B.splitRight‖
        ≤ (2 : ℝ)⁻¹ * (‖star B.splitLeft * y * B.splitLeft‖ +
            ‖star B.splitRight * y * B.splitRight‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ (2 : ℝ)⁻¹ * (‖y‖ + ‖y‖) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
      _ = ‖y‖ := by ring
  exact (B.coarseMap.le_opNorm x).trans
    (by simpa using mul_le_mul_of_nonneg_right hhop (norm_nonneg x))

theorem norm_coarseMap_pow_le (k : ℕ) (x : B.Alg) : ‖(B.coarseMap ^ k) x‖ ≤ ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    exact (B.norm_coarseMap_le _).trans ih

@[simp]
theorem coarseMap_pow_one (k : ℕ) : (B.coarseMap ^ k) 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change B.coarseMap ((B.coarseMap ^ k) 1) = 1
    rw [ih, B.coarseMap_one]

theorem coarseMap_flipAut (x : B.Alg) :
    B.coarseMap (B.flipAut x) = B.flipAut (B.coarseMap x) := by
  have hs := B.isRecursiveSplitting_split
  rw [coarseMap_apply, coarseMap_apply, map_smul, map_add, map_mul, map_mul, map_mul, map_mul,
    map_star, map_star, hs.flipAut_left, hs.flipAut_right, add_comm]

theorem coarseMap_signAut (x : B.Alg) :
    B.coarseMap (B.signAut x) = B.signAut (B.coarseMap x) := by
  have hs := B.isRecursiveSplitting_split
  rw [coarseMap_apply, coarseMap_apply, map_smul, map_add, map_mul, map_mul, map_mul, map_mul,
    map_star, map_star, hs.signAut_left, hs.signAut_right, star_neg, star_neg]
  simp only [neg_mul, mul_neg, neg_neg]

theorem coarseMap_ctAut (x : B.Alg) :
    B.coarseMap (B.ctAut x) = B.ctAut (B.coarseMap x) := by
  rw [ctAut_apply, ctAut_apply, B.coarseMap_signAut, B.coarseMap_flipAut]

theorem coarseMap_left_conj (y : B.Alg) :
    B.coarseMap (B.splitLeft * y * star B.splitLeft) = ((2 : ℂ)⁻¹) • y := by
  have hs := B.isRecursiveSplitting_split
  rw [coarseMap_apply]
  have h1 : star B.splitLeft * (B.splitLeft * y * star B.splitLeft) * B.splitLeft = y := by
    calc
      star B.splitLeft * (B.splitLeft * y * star B.splitLeft) * B.splitLeft
        = (star B.splitLeft * B.splitLeft) * y * (star B.splitLeft * B.splitLeft) := by
            simp only [mul_assoc]
      _ = y := by rw [hs.star_left_mul_left, one_mul, mul_one]
  have h2 : star B.splitRight * (B.splitLeft * y * star B.splitLeft) * B.splitRight = 0 := by
    calc
      star B.splitRight * (B.splitLeft * y * star B.splitLeft) * B.splitRight
        = (star B.splitRight * B.splitLeft) * y * (star B.splitLeft * B.splitRight) := by
            simp only [mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, zero_mul, zero_mul]
  rw [h1, h2, add_zero]

theorem coarseMap_right_conj (y : B.Alg) :
    B.coarseMap (B.splitRight * y * star B.splitRight) = ((2 : ℂ)⁻¹) • y := by
  have hs := B.isRecursiveSplitting_split
  rw [coarseMap_apply]
  have h1 : star B.splitLeft * (B.splitRight * y * star B.splitRight) * B.splitLeft = 0 := by
    calc
      star B.splitLeft * (B.splitRight * y * star B.splitRight) * B.splitLeft
        = (star B.splitLeft * B.splitRight) * y * (star B.splitRight * B.splitLeft) := by
            simp only [mul_assoc]
      _ = 0 := by rw [hs.star_left_mul_right, zero_mul, zero_mul]
  have h2 : star B.splitRight * (B.splitRight * y * star B.splitRight) * B.splitRight = y := by
    calc
      star B.splitRight * (B.splitRight * y * star B.splitRight) * B.splitRight
        = (star B.splitRight * B.splitRight) * y * (star B.splitRight * B.splitRight) := by
            simp only [mul_assoc]
      _ = y := by rw [hs.star_right_mul_right, one_mul, mul_one]
  rw [h1, h2, zero_add]

theorem coarseMap_cross_lr (a : B.Alg) :
    B.coarseMap (B.splitLeft * a * star B.splitRight) = 0 := by
  have hs := B.isRecursiveSplitting_split
  rw [coarseMap_apply]
  have h1 : star B.splitLeft * (B.splitLeft * a * star B.splitRight) * B.splitLeft = 0 := by
    calc
      star B.splitLeft * (B.splitLeft * a * star B.splitRight) * B.splitLeft
        = (star B.splitLeft * B.splitLeft) * a * (star B.splitRight * B.splitLeft) := by
            simp only [mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero]
  have h2 : star B.splitRight * (B.splitLeft * a * star B.splitRight) * B.splitRight = 0 := by
    calc
      star B.splitRight * (B.splitLeft * a * star B.splitRight) * B.splitRight
        = (star B.splitRight * B.splitLeft) * a * (star B.splitRight * B.splitRight) := by
            simp only [mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, zero_mul, zero_mul]
  rw [h1, h2, add_zero, smul_zero]

theorem coarseMap_cross_rl (a : B.Alg) :
    B.coarseMap (B.splitRight * a * star B.splitLeft) = 0 := by
  have hs := B.isRecursiveSplitting_split
  rw [coarseMap_apply]
  have h1 : star B.splitLeft * (B.splitRight * a * star B.splitLeft) * B.splitLeft = 0 := by
    calc
      star B.splitLeft * (B.splitRight * a * star B.splitLeft) * B.splitLeft
        = (star B.splitLeft * B.splitRight) * a * (star B.splitLeft * B.splitLeft) := by
            simp only [mul_assoc]
      _ = 0 := by rw [hs.star_left_mul_right, zero_mul, zero_mul]
  have h2 : star B.splitRight * (B.splitRight * a * star B.splitLeft) * B.splitRight = 0 := by
    calc
      star B.splitRight * (B.splitRight * a * star B.splitLeft) * B.splitRight
        = (star B.splitRight * B.splitRight) * a * (star B.splitLeft * B.splitRight) := by
            simp only [mul_assoc]
      _ = 0 := by rw [hs.star_left_mul_right, mul_zero]
  rw [h1, h2, add_zero, smul_zero]

theorem exists_selfSimilarVacuumCLM :
    ∃ ω : B.Alg →L[ℂ] ℂ,
      ω 1 = 1 ∧ ‖ω‖ ≤ 1 ∧
      (∀ x : B.Alg, ω (B.coarseMap x) = ω x) ∧
      (∀ x : B.Alg, ω (B.flipAut x) = ω x) ∧
      (∀ x : B.Alg, ω (B.signAut x) = ω x) ∧
      (∀ x : B.Alg, ω (B.ctAut x) = ω x) := by
  obtain ⟨g, hg_norm, hg_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hg1 : g 1 = 1 := by simpa using hg_one
  let cesaro : ℕ → StrongDual ℂ B.Alg := fun n ↦
    (((n + 1 : ℕ) : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1), g.comp (B.coarseMap ^ k)
  have hcesaro_one : ∀ n : ℕ, cesaro n 1 = 1 := by
    intro n
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [cesaro, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply, B.coarseMap_pow_one, hg1,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul,
      inv_mul_cancel₀ hn]
  have hcesaro_norm : ∀ n : ℕ, ‖cesaro n‖ ≤ 1 := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    simp only [cesaro, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, norm_mul, norm_inv,
      Complex.norm_natCast, one_mul]
    have hsum : ‖∑ k ∈ Finset.range (n + 1), g ((B.coarseMap ^ k) x)‖ ≤
        ((n + 1 : ℕ) : ℝ) * ‖x‖ := by
      calc
        ‖∑ k ∈ Finset.range (n + 1), g ((B.coarseMap ^ k) x)‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖g ((B.coarseMap ^ k) x)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), ‖x‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            calc
              ‖g ((B.coarseMap ^ k) x)‖ ≤ ‖g‖ * ‖(B.coarseMap ^ k) x‖ := g.le_opNorm _
              _ = ‖(B.coarseMap ^ k) x‖ := by rw [hg_norm, one_mul]
              _ ≤ ‖x‖ := B.norm_coarseMap_pow_le k x
        _ = ((n + 1 : ℕ) : ℝ) * ‖x‖ := by simp
    calc
      ((n + 1 : ℕ) : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (n + 1), g ((B.coarseMap ^ k) x)‖
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hcesaro_diff : ∀ (n : ℕ) (x : B.Alg),
      ‖cesaro n (B.coarseMap x) - cesaro n x‖ ≤ (2 * ‖x‖) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    intro n x
    have htele :
        (∑ k ∈ Finset.range (n + 1), g ((B.coarseMap ^ (k + 1)) x)) -
          (∑ k ∈ Finset.range (n + 1), g ((B.coarseMap ^ k) x)) =
        g ((B.coarseMap ^ (n + 1)) x) - g x := by
      have h := Finset.sum_range_sub (fun k ↦ g ((B.coarseMap ^ k) x)) (n + 1)
      simpa using h
    have hcomp : ∀ k : ℕ, (B.coarseMap ^ k) (B.coarseMap x) = (B.coarseMap ^ (k + 1)) x := by
      intro k
      rw [pow_succ]
      rfl
    have heq : cesaro n (B.coarseMap x) - cesaro n x =
        (((n + 1 : ℕ) : ℂ)⁻¹) * (g ((B.coarseMap ^ (n + 1)) x) - g x) := by
      simp only [cesaro, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hcomp, ← mul_sub, htele]
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖g ((B.coarseMap ^ (n + 1)) x)‖ ≤ ‖x‖ := by
      calc
        ‖g ((B.coarseMap ^ (n + 1)) x)‖ ≤ ‖g‖ * ‖(B.coarseMap ^ (n + 1)) x‖ := g.le_opNorm _
        _ = ‖(B.coarseMap ^ (n + 1)) x‖ := by rw [hg_norm, one_mul]
        _ ≤ ‖x‖ := B.norm_coarseMap_pow_le (n + 1) x
    have h2 : ‖g x‖ ≤ ‖x‖ := by
      calc
        ‖g x‖ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
        _ = ‖x‖ := by rw [hg_norm, one_mul]
    have hsub : ‖g ((B.coarseMap ^ (n + 1)) x) - g x‖ ≤ 2 * ‖x‖ := by
      calc
        ‖g ((B.coarseMap ^ (n + 1)) x) - g x‖
          ≤ ‖g ((B.coarseMap ^ (n + 1)) x)‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖x‖ := add_le_add h1 h2
        _ = 2 * ‖x‖ := by ring
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr (Nat.cast_nonneg _))
  let seq : ℕ → WeakDual ℂ B.Alg := fun n ↦ WeakDual.toStrongDual.symm (cesaro n)
  have hmem_ball : ∀ n : ℕ,
      seq n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ B.Alg) 1 := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, seq,
      LinearEquiv.apply_symm_apply]
    exact hcesaro_norm n
  have hcomp_ball :
      IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ B.Alg) 1) :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℂ B.Alg) 1
  obtain ⟨φ₀, hφ₀_ball, hcp⟩ :=
    hcomp_ball.exists_mapClusterPt (f := atTop)
      (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hmem_ball))
  let ω₀ : StrongDual ℂ B.Alg := WeakDual.toStrongDual φ₀
  have hω₀_norm : ‖ω₀‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right, ω₀] using hφ₀_ball
  have hcluster_eval : ∀ (y : B.Alg) (c : ℂ),
      Tendsto (fun n ↦ cesaro n y) atTop (𝓝 c) → ω₀ y = c := by
    intro y c htend
    have hcont : Continuous (fun ψ : WeakDual ℂ B.Alg ↦ ψ y) :=
      WeakBilin.eval_continuous (topDualPairing ℂ B.Alg) y
    have hcp_y : ClusterPt (ω₀ y) (Filter.map (fun n ↦ cesaro n y) atTop) :=
      hcp.map hcont.continuousAt Filter.tendsto_map
    have hne : NeBot (𝓝 (ω₀ y) ⊓ 𝓝 c) :=
      hcp_y.neBot.mono (inf_le_inf_left _ htend)
    exact eq_of_nhds_neBot hne
  have hω₀_one : ω₀ 1 = 1 :=
    hcluster_eval 1 1 (by simp [hcesaro_one])
  have hω₀_coarse : ∀ x : B.Alg, ω₀ (B.coarseMap x) = ω₀ x := by
    intro x
    have hzero : ω₀ (B.coarseMap x - x) = 0 := by
      apply hcluster_eval (B.coarseMap x - x) 0
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [map_sub] using hcesaro_diff n x) ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using hinv.const_mul (2 * ‖x‖)
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  let toCLM : (B.Alg ≃⋆ₐ[ℂ] B.Alg) → (B.Alg →L[ℂ] B.Alg) := fun Φ ↦
    LinearMap.mkContinuous Φ.toAlgEquiv.toLinearEquiv.toLinearMap 1 fun x ↦ by
      change ‖Φ x‖ ≤ 1 * ‖x‖
      rw [StarAlgEquiv.norm_map, one_mul]
  let ω : B.Alg →L[ℂ] ℂ :=
    ((4 : ℂ)⁻¹) • (ω₀ + ω₀.comp (toCLM B.flipAut) + ω₀.comp (toCLM B.signAut) +
      ω₀.comp (toCLM B.ctAut))
  have hω_apply : ∀ x : B.Alg,
      ω x = (4 : ℂ)⁻¹ * (ω₀ x + ω₀ (B.flipAut x) + ω₀ (B.signAut x) + ω₀ (B.ctAut x)) := by
    intro x
    simp only [ω, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      toCLM, LinearMap.mkContinuous_apply, smul_eq_mul]
    rfl
  refine ⟨ω, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hω_apply, map_one B.flipAut, map_one B.signAut, map_one B.ctAut, hω₀_one]
    norm_num
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [hω_apply, norm_mul, norm_inv, one_mul]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]
    have h0 : ‖ω₀ x‖ ≤ ‖x‖ := (ω₀.le_opNorm x).trans (by nlinarith [norm_nonneg x])
    have h1 : ‖ω₀ (B.flipAut x)‖ ≤ ‖x‖ :=
      (ω₀.le_opNorm _).trans (by rw [B.flipAut_norm]; nlinarith [norm_nonneg x])
    have h2 : ‖ω₀ (B.signAut x)‖ ≤ ‖x‖ :=
      (ω₀.le_opNorm _).trans (by rw [B.signAut_norm]; nlinarith [norm_nonneg x])
    have h3 : ‖ω₀ (B.ctAut x)‖ ≤ ‖x‖ :=
      (ω₀.le_opNorm _).trans (by rw [B.ctAut_norm]; nlinarith [norm_nonneg x])
    have hsum : ‖ω₀ x + ω₀ (B.flipAut x) + ω₀ (B.signAut x) + ω₀ (B.ctAut x)‖ ≤ 4 * ‖x‖ := by
      have ha := norm_add_le (ω₀ x + ω₀ (B.flipAut x) + ω₀ (B.signAut x)) (ω₀ (B.ctAut x))
      have hb := norm_add_le (ω₀ x + ω₀ (B.flipAut x)) (ω₀ (B.signAut x))
      have hc := norm_add_le (ω₀ x) (ω₀ (B.flipAut x))
      linarith
    nlinarith
  · intro x
    rw [hω_apply, hω_apply, ← B.coarseMap_flipAut, ← B.coarseMap_signAut, ← B.coarseMap_ctAut,
      hω₀_coarse, hω₀_coarse, hω₀_coarse, hω₀_coarse]
  · intro x
    have hsf : B.signAut (B.flipAut x) = B.ctAut x := rfl
    have hcf : B.ctAut (B.flipAut x) = B.signAut x := by
      rw [ctAut_apply, B.flipAut_flipAut]
    rw [hω_apply, hω_apply, B.flipAut_flipAut, hsf, hcf]
    ring
  · intro x
    have hfs : B.flipAut (B.signAut x) = B.ctAut x := by
      rw [B.flipAut_signAut_comm, ← ctAut_apply]
    have hcs : B.ctAut (B.signAut x) = B.flipAut x := by
      rw [ctAut_apply, ← B.flipAut_signAut_comm, B.signAut_signAut]
    rw [hω_apply, hω_apply, B.signAut_signAut, hfs, hcs]
    ring
  · intro x
    rw [hω_apply, hω_apply, B.flipAut_ctAut, B.signAut_ctAut, B.ctAut_ctAut]
    ring

/-- Continuous linear functional underlying the Klein-4-invariant self-similar vacuum state on
`B`. -/
noncomputable def vacuumCLM : B.Alg →L[ℂ] ℂ :=
  Classical.choose B.exists_selfSimilarVacuumCLM

private theorem vacuumCLM_spec :
    B.vacuumCLM 1 = 1 ∧ ‖B.vacuumCLM‖ ≤ 1 ∧
    (∀ x : B.Alg, B.vacuumCLM (B.coarseMap x) = B.vacuumCLM x) ∧
    (∀ x : B.Alg, B.vacuumCLM (B.flipAut x) = B.vacuumCLM x) ∧
    (∀ x : B.Alg, B.vacuumCLM (B.signAut x) = B.vacuumCLM x) ∧
    (∀ x : B.Alg, B.vacuumCLM (B.ctAut x) = B.vacuumCLM x) :=
  Classical.choose_spec B.exists_selfSimilarVacuumCLM

theorem norm_vacuumCLM : ‖B.vacuumCLM‖ = 1 := by
  refine le_antisymm B.vacuumCLM_spec.2.1 ?_
  have h1 := B.vacuumCLM.le_opNorm 1
  rw [B.vacuumCLM_spec.1, norm_one, norm_one, mul_one] at h1
  exact h1

/-- Klein-4-invariant self-similar `β = log 2` KMS vacuum state `B.vacuum : B.Alg →ₚ[ℂ] ℂ` on any
`BoundedSystem` `B`. -/
noncomputable def vacuum : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap := B.vacuumCLM.toLinearMap
  monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr (by
    rw [B.norm_vacuumCLM, B.vacuumCLM_spec.1, Complex.ofReal_one])

@[simp]
theorem vacuum_one : B.vacuum 1 = 1 :=
  B.vacuumCLM_spec.1

theorem norm_vacuum_le (x : B.Alg) : ‖B.vacuum x‖ ≤ ‖x‖ := by
  change ‖B.vacuumCLM x‖ ≤ ‖x‖
  calc
    ‖B.vacuumCLM x‖ ≤ ‖B.vacuumCLM‖ * ‖x‖ := B.vacuumCLM.le_opNorm x
    _ = ‖x‖ := by rw [B.norm_vacuumCLM, one_mul]

@[simp]
theorem vacuum_coarseMap (x : B.Alg) : B.vacuum (B.coarseMap x) = B.vacuum x :=
  B.vacuumCLM_spec.2.2.1 x

@[simp]
theorem vacuum_flipAut (x : B.Alg) : B.vacuum (B.flipAut x) = B.vacuum x :=
  B.vacuumCLM_spec.2.2.2.1 x

@[simp]
theorem vacuum_signAut (x : B.Alg) : B.vacuum (B.signAut x) = B.vacuum x :=
  B.vacuumCLM_spec.2.2.2.2.1 x

@[simp]
theorem vacuum_ctAut (x : B.Alg) : B.vacuum (B.ctAut x) = B.vacuum x :=
  B.vacuumCLM_spec.2.2.2.2.2 x

theorem vacuum_nonneg {x : B.Alg} (hx : (0 : B.Alg) ≤ x) : (0 : ℂ) ≤ B.vacuum x := by
  simpa using B.vacuum.monotone' hx

theorem vacuum_star (x : B.Alg) : B.vacuum (star x) = star (B.vacuum x) := by
  have h1 := gns_expectation B.vacuum (star x)
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, gns_expectation] at h1
  exact h1.symm

theorem vacuum_left_conj (y : B.Alg) :
    B.vacuum (B.splitLeft * y * star B.splitLeft) = (2 : ℂ)⁻¹ * B.vacuum y := by
  rw [← B.vacuum_coarseMap, B.coarseMap_left_conj, map_smul, smul_eq_mul]

theorem vacuum_right_conj (y : B.Alg) :
    B.vacuum (B.splitRight * y * star B.splitRight) = (2 : ℂ)⁻¹ * B.vacuum y := by
  rw [← B.vacuum_coarseMap, B.coarseMap_right_conj, map_smul, smul_eq_mul]

theorem vacuum_cross_lr (a : B.Alg) :
    B.vacuum (B.splitLeft * a * star B.splitRight) = 0 := by
  rw [← B.vacuum_coarseMap, B.coarseMap_cross_lr, map_zero]

theorem vacuum_cross_rl (a : B.Alg) :
    B.vacuum (B.splitRight * a * star B.splitLeft) = 0 := by
  rw [← B.vacuum_coarseMap, B.coarseMap_cross_rl, map_zero]

/-- `β = log 2` KMS identity `ω (s₁ * y) = (1/2) * ω (y * s₁)` for `B.splitLeft`. -/
theorem vacuum_kms_splitLeft (y : B.Alg) :
    B.vacuum (B.splitLeft * y) = (2 : ℂ)⁻¹ * B.vacuum (y * B.splitLeft) := by
  have hs := B.isRecursiveSplitting_split
  have hdecomp : B.splitLeft * y =
      B.splitLeft * (y * B.splitLeft) * star B.splitLeft +
      B.splitLeft * (y * B.splitRight) * star B.splitRight := by
    calc
      B.splitLeft * y = B.splitLeft * y * (B.splitLeft * star B.splitLeft +
          B.splitRight * star B.splitRight) := by rw [hs.range_add, mul_one]
      _ = B.splitLeft * (y * B.splitLeft) * star B.splitLeft +
          B.splitLeft * (y * B.splitRight) * star B.splitRight := by
            simp only [mul_add, mul_assoc]
  rw [hdecomp, map_add, B.vacuum_left_conj, B.vacuum_cross_lr, add_zero]

/-- `β = log 2` KMS identity `ω (s₂ * y) = (1/2) * ω (y * s₂)` for `B.splitRight`. -/
theorem vacuum_kms_splitRight (y : B.Alg) :
    B.vacuum (B.splitRight * y) = (2 : ℂ)⁻¹ * B.vacuum (y * B.splitRight) := by
  have hs := B.isRecursiveSplitting_split
  have hdecomp : B.splitRight * y =
      B.splitRight * (y * B.splitLeft) * star B.splitLeft +
      B.splitRight * (y * B.splitRight) * star B.splitRight := by
    calc
      B.splitRight * y = B.splitRight * y * (B.splitLeft * star B.splitLeft +
          B.splitRight * star B.splitRight) := by rw [hs.range_add, mul_one]
      _ = B.splitRight * (y * B.splitLeft) * star B.splitLeft +
          B.splitRight * (y * B.splitRight) * star B.splitRight := by
            simp only [mul_add, mul_assoc]
  rw [hdecomp, map_add, B.vacuum_cross_rl, B.vacuum_right_conj, zero_add]

/-- Inverse `β = log 2` KMS identity `ω (s₁* * y) = 2 * ω (y * s₁*)` for `star B.splitLeft`. -/
theorem vacuum_kms_star_splitLeft (y : B.Alg) :
    B.vacuum (star B.splitLeft * y) = 2 * B.vacuum (y * star B.splitLeft) := by
  have hs := B.isRecursiveSplitting_split
  have hdecomp : y * star B.splitLeft =
      B.splitLeft * (star B.splitLeft * y) * star B.splitLeft +
      B.splitRight * (star B.splitRight * y) * star B.splitLeft := by
    calc
      y * star B.splitLeft = (B.splitLeft * star B.splitLeft + B.splitRight * star B.splitRight) *
          y * star B.splitLeft := by rw [hs.range_add, one_mul]
      _ = B.splitLeft * (star B.splitLeft * y) * star B.splitLeft +
          B.splitRight * (star B.splitRight * y) * star B.splitLeft := by
            simp only [add_mul, mul_assoc]
  have h := congrArg B.vacuum hdecomp
  rw [map_add, B.vacuum_left_conj, B.vacuum_cross_rl, add_zero] at h
  have h2 := congrArg ((2 : ℂ) * ·) h
  simpa [← mul_assoc] using h2.symm

/-- Inverse `β = log 2` KMS identity `ω (s₂* * y) = 2 * ω (y * s₂*)` for `star B.splitRight`. -/
theorem vacuum_kms_star_splitRight (y : B.Alg) :
    B.vacuum (star B.splitRight * y) = 2 * B.vacuum (y * star B.splitRight) := by
  have hs := B.isRecursiveSplitting_split
  have hdecomp : y * star B.splitRight =
      B.splitLeft * (star B.splitLeft * y) * star B.splitRight +
      B.splitRight * (star B.splitRight * y) * star B.splitRight := by
    calc
      y * star B.splitRight = (B.splitLeft * star B.splitLeft + B.splitRight * star B.splitRight) *
          y * star B.splitRight := by rw [hs.range_add, one_mul]
      _ = B.splitLeft * (star B.splitLeft * y) * star B.splitRight +
          B.splitRight * (star B.splitRight * y) * star B.splitRight := by
            simp only [add_mul, mul_assoc]
  have h := congrArg B.vacuum hdecomp
  rw [map_add, B.vacuum_cross_lr, B.vacuum_right_conj, zero_add] at h
  have h2 := congrArg ((2 : ℂ) * ·) h
  simpa [← mul_assoc] using h2.symm

/-- The vacuum state vanishes on the entire directed subspace `B.Dir`. -/
theorem vacuum_eq_zero_of_mem_dir {x : B.Alg} (hx : x ∈ B.Dir) :
    B.vacuum x = 0 := by
  have hs := B.isRecursiveSplitting_split
  let S : Submodule ℂ B.Alg := LinearMap.ker B.vacuumCLM.toLinearMap
  have hS_closed : IsClosed (S : Set B.Alg) :=
    isClosed_eq B.vacuumCLM.continuous continuous_const
  have hle : B.Dir ≤ S := by
    refine hs.2.2.2.2.2.2.2 S hS_closed ?_ ?_ ?_
    · intro u hu
      have hu' : B.vacuum u = 0 := hu
      change B.vacuum (B.splitLeft * u * star B.splitLeft) = 0
      rw [B.vacuum_left_conj, hu', mul_zero]
    · intro u hu
      have hu' : B.vacuum u = 0 := hu
      change B.vacuum (B.splitRight * u * star B.splitRight) = 0
      rw [B.vacuum_right_conj, hu', mul_zero]
    · intro a
      exact B.vacuum_cross_lr a
  exact hle hx

/-- The vacuum state vanishes on `star '' B.Dir`. -/
theorem vacuum_eq_zero_of_star_mem_dir {x : B.Alg} (hx : star x ∈ B.Dir) :
    B.vacuum x = 0 := by
  have h0 : B.vacuum (star x) = 0 := B.vacuum_eq_zero_of_mem_dir hx
  rw [B.vacuum_star] at h0
  simpa using congrArg star h0

/-- Any `flipAut`-odd observable has vanishing vacuum expectation. -/
theorem vacuum_eq_zero_of_flipAut_odd {x : B.Alg} (hx : B.flipAut x = -x) :
    B.vacuum x = 0 := by
  have hinv := B.vacuum_flipAut x
  rw [hx, map_neg] at hinv
  have h2 : (2 : ℂ) * B.vacuum x = 0 := by
    rw [two_mul]
    calc
      B.vacuum x + B.vacuum x = -B.vacuum x + B.vacuum x := by rw [hinv]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Any `signAut`-odd observable has vanishing vacuum expectation. -/
theorem vacuum_eq_zero_of_signAut_odd {x : B.Alg} (hx : B.signAut x = -x) :
    B.vacuum x = 0 := by
  have hinv := B.vacuum_signAut x
  rw [hx, map_neg] at hinv
  have h2 : (2 : ℂ) * B.vacuum x = 0 := by
    rw [two_mul]
    calc
      B.vacuum x + B.vacuum x = -B.vacuum x + B.vacuum x := by rw [hinv]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- `B.vacuum` is non-tracial on `B.Alg`, reflecting its `β = log 2` KMS thermal character. -/
theorem vacuum_not_tracial :
    ¬ ∀ x y : B.Alg, B.vacuum (x * y) = B.vacuum (y * x) := by
  intro htr
  have h := htr B.splitLeft (star B.splitLeft)
  have hl : B.vacuum (B.splitLeft * star B.splitLeft) = (2 : ℂ)⁻¹ := by
    simpa [mul_one, B.vacuum_one] using B.vacuum_left_conj 1
  have hr : B.vacuum (star B.splitLeft * B.splitLeft) = 1 := by
    rw [B.isRecursiveSplitting_split.star_left_mul_left, B.vacuum_one]
  rw [hl, hr] at h
  norm_num at h

/-- Dyadic refinement isometries `B.dyadicIsom k i` (`i < 2 ^ k`) recursively generated from
`(B.splitLeft, B.splitRight)`. -/
noncomputable def dyadicIsom : ℕ → ℕ → B.Alg
  | 0, _ => 1
  | k + 1, i =>
    if i < 2 ^ k then B.splitLeft * dyadicIsom k i
    else B.splitRight * dyadicIsom k (i - 2 ^ k)

/-- Dyadic refinement projection `B.dyadicProj k i = V_{k,i} * V_{k,i}*` at scale `k`. -/
noncomputable def dyadicProj (k i : ℕ) : B.Alg :=
  B.dyadicIsom k i * star (B.dyadicIsom k i)

theorem dyadicIsom_star_mul (k i : ℕ) :
    star (B.dyadicIsom k i) * B.dyadicIsom k i = 1 := by
  induction k generalizing i with
  | zero => simp [dyadicIsom]
  | succ k ih =>
    have hs := B.isRecursiveSplitting_split
    unfold dyadicIsom
    split_ifs
    · rw [star_mul]
      calc
        star (B.dyadicIsom k i) * star B.splitLeft * (B.splitLeft * B.dyadicIsom k i)
          = star (B.dyadicIsom k i) * (star B.splitLeft * B.splitLeft) * B.dyadicIsom k i := by
              simp only [mul_assoc]
        _ = star (B.dyadicIsom k i) * B.dyadicIsom k i := by
              rw [hs.star_left_mul_left, mul_one]
        _ = 1 := ih i
    · rw [star_mul]
      calc
        star (B.dyadicIsom k (i - 2 ^ k)) * star B.splitRight *
            (B.splitRight * B.dyadicIsom k (i - 2 ^ k))
          = star (B.dyadicIsom k (i - 2 ^ k)) * (star B.splitRight * B.splitRight) *
              B.dyadicIsom k (i - 2 ^ k) := by simp only [mul_assoc]
        _ = star (B.dyadicIsom k (i - 2 ^ k)) * B.dyadicIsom k (i - 2 ^ k) := by
              rw [hs.star_right_mul_right, mul_one]
        _ = 1 := ih (i - 2 ^ k)

theorem dyadicIsom_star_mul_of_ne (k i j : ℕ) (hi : i < 2 ^ k) (hj : j < 2 ^ k) (hne : i ≠ j) :
    star (B.dyadicIsom k i) * B.dyadicIsom k j = 0 := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    have hs := B.isRecursiveSplitting_split
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    unfold dyadicIsom
    by_cases hi' : i < 2 ^ k <;> by_cases hj' : j < 2 ^ k
    · rw [ite_eq_left hi', ite_eq_left hj', star_mul]
      calc
        star (B.dyadicIsom k i) * star B.splitLeft * (B.splitLeft * B.dyadicIsom k j)
          = star (B.dyadicIsom k i) * (star B.splitLeft * B.splitLeft) * B.dyadicIsom k j := by
              simp only [mul_assoc]
        _ = star (B.dyadicIsom k i) * B.dyadicIsom k j := by rw [hs.star_left_mul_left, mul_one]
        _ = 0 := ih i j hi' hj' hne
    · rw [ite_eq_left hi', ite_eq_right hj', star_mul]
      calc
        star (B.dyadicIsom k i) * star B.splitLeft *
            (B.splitRight * B.dyadicIsom k (j - 2 ^ k))
          = star (B.dyadicIsom k i) * (star B.splitLeft * B.splitRight) *
              B.dyadicIsom k (j - 2 ^ k) := by simp only [mul_assoc]
        _ = 0 := by rw [hs.star_left_mul_right, mul_zero, zero_mul]
    · rw [ite_eq_right hi', ite_eq_left hj', star_mul]
      calc
        star (B.dyadicIsom k (i - 2 ^ k)) * star B.splitRight * (B.splitLeft * B.dyadicIsom k j)
          = star (B.dyadicIsom k (i - 2 ^ k)) * (star B.splitRight * B.splitLeft) *
              B.dyadicIsom k j := by simp only [mul_assoc]
        _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
    · rw [ite_eq_right hi', ite_eq_right hj', star_mul]
      calc
        star (B.dyadicIsom k (i - 2 ^ k)) * star B.splitRight *
            (B.splitRight * B.dyadicIsom k (j - 2 ^ k))
          = star (B.dyadicIsom k (i - 2 ^ k)) * (star B.splitRight * B.splitRight) *
              B.dyadicIsom k (j - 2 ^ k) := by simp only [mul_assoc]
        _ = star (B.dyadicIsom k (i - 2 ^ k)) * B.dyadicIsom k (j - 2 ^ k) := by
              rw [hs.star_right_mul_right, mul_one]
        _ = 0 := ih (i - 2 ^ k) (j - 2 ^ k) (by omega) (by omega) (by omega)

theorem dyadicProj_sum (k : ℕ) :
    ∑ i ∈ Finset.range (2 ^ k), B.dyadicProj k i = 1 := by
  induction k with
  | zero => simp [dyadicProj, dyadicIsom]
  | succ k ih =>
    have hs := B.isRecursiveSplitting_split
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hpow, Finset.sum_range_add]
    have hleft : ∑ i ∈ Finset.range (2 ^ k), B.dyadicProj (k + 1) i =
        B.splitLeft * (∑ i ∈ Finset.range (2 ^ k), B.dyadicProj k i) * star B.splitLeft := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < 2 ^ k := Finset.mem_range.mp hi
      rw [dyadicProj, dyadicIsom, ite_eq_left hi', star_mul, dyadicProj]
      simp only [mul_assoc]
    have hright : ∑ i ∈ Finset.range (2 ^ k), B.dyadicProj (k + 1) (2 ^ k + i) =
        B.splitRight * (∑ i ∈ Finset.range (2 ^ k), B.dyadicProj k i) * star B.splitRight := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi' : ¬ (2 ^ k + i < 2 ^ k) := by omega
      rw [dyadicProj, dyadicIsom, ite_eq_right hi', Nat.add_sub_cancel_left, star_mul, dyadicProj]
      simp only [mul_assoc]
    rw [hleft, hright, ih, mul_one, mul_one, hs.range_add]

theorem isProjection_dyadicProj (k i : ℕ) : IsProjection (B.dyadicProj k i) := by
  refine ⟨?_, ?_⟩
  · calc
      B.dyadicProj k i * B.dyadicProj k i
        = B.dyadicIsom k i * (star (B.dyadicIsom k i) * B.dyadicIsom k i) *
            star (B.dyadicIsom k i) := by simp only [dyadicProj, mul_assoc]
      _ = B.dyadicProj k i := by rw [B.dyadicIsom_star_mul, mul_one, dyadicProj]
  · change star (B.dyadicIsom k i * star (B.dyadicIsom k i)) =
      B.dyadicIsom k i * star (B.dyadicIsom k i)
    rw [star_mul, star_star]

theorem dyadicProj_mul_of_ne {k i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) (hne : i ≠ j) :
    B.dyadicProj k i * B.dyadicProj k j = 0 := by
  calc
    B.dyadicProj k i * B.dyadicProj k j
      = B.dyadicIsom k i * (star (B.dyadicIsom k i) * B.dyadicIsom k j) *
          star (B.dyadicIsom k j) := by simp only [dyadicProj, mul_assoc]
    _ = 0 := by rw [B.dyadicIsom_star_mul_of_ne k i j hi hj hne, mul_zero, zero_mul]

theorem flipAut_dyadicIsom (k i : ℕ) (hi : i < 2 ^ k) :
    B.flipAut (B.dyadicIsom k i) = B.dyadicIsom k (2 ^ k - 1 - i) := by
  induction k generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [dyadicIsom]
  | succ k ih =>
    have hs := B.isRecursiveSplitting_split
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    unfold dyadicIsom
    by_cases hi' : i < 2 ^ k
    · have hrev : ¬ (2 ^ (k + 1) - 1 - i < 2 ^ k) := by omega
      have hidx : 2 ^ (k + 1) - 1 - i - 2 ^ k = 2 ^ k - 1 - i := by omega
      rw [ite_eq_left hi', ite_eq_right hrev, hidx, map_mul, hs.flipAut_left, ih i hi']
    · have hrev : 2 ^ (k + 1) - 1 - i < 2 ^ k := by omega
      have hidx : 2 ^ k - 1 - (i - 2 ^ k) = 2 ^ (k + 1) - 1 - i := by omega
      rw [ite_eq_right hi', ite_eq_left hrev, map_mul, hs.flipAut_right,
        ih (i - 2 ^ k) (by omega), hidx]

theorem flipAut_dyadicProj (k i : ℕ) (hi : i < 2 ^ k) :
    B.flipAut (B.dyadicProj k i) = B.dyadicProj k (2 ^ k - 1 - i) := by
  rw [dyadicProj, dyadicProj, map_mul, map_star, B.flipAut_dyadicIsom k i hi]

theorem signAut_dyadicIsom (k i : ℕ) :
    B.signAut (B.dyadicIsom k i) = (-1 : ℂ) ^ k • B.dyadicIsom k i := by
  induction k generalizing i with
  | zero => simp [dyadicIsom]
  | succ k ih =>
    have hs := B.isRecursiveSplitting_split
    unfold dyadicIsom
    split_ifs
    · rw [map_mul, hs.signAut_left, ih i, neg_mul, mul_smul_comm, ← neg_smul, pow_succ, mul_neg_one]
    · rw [map_mul, hs.signAut_right, ih (i - 2 ^ k), neg_mul, mul_smul_comm, ← neg_smul, pow_succ,
        mul_neg_one]

theorem signAut_dyadicProj (k i : ℕ) :
    B.signAut (B.dyadicProj k i) = B.dyadicProj k i := by
  rw [dyadicProj, map_mul, map_star, B.signAut_dyadicIsom, star_smul, smul_mul_smul_comm]
  have hstar : star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by
    rw [star_pow, star_neg, star_one]
  rw [hstar, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

theorem dyadicUnit_mem_dir (k i j : ℕ) (hij : i < j) (hj : j < 2 ^ k) :
    B.dyadicIsom k i * star (B.dyadicIsom k j) ∈ B.Dir := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    have hs := B.isRecursiveSplitting_split
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    unfold dyadicIsom
    by_cases hi' : i < 2 ^ k <;> by_cases hj' : j < 2 ^ k
    · rw [ite_eq_left hi', ite_eq_left hj', star_mul]
      have heq : B.splitLeft * B.dyadicIsom k i * (star (B.dyadicIsom k j) * star B.splitLeft) =
          B.splitLeft * (B.dyadicIsom k i * star (B.dyadicIsom k j)) * star B.splitLeft := by
        simp only [mul_assoc]
      rw [heq]
      exact hs.left_mul_mem_dir (ih i j hij hj')
    · rw [ite_eq_left hi', ite_eq_right hj', star_mul]
      have heq : B.splitLeft * B.dyadicIsom k i *
          (star (B.dyadicIsom k (j - 2 ^ k)) * star B.splitRight) =
          B.splitLeft * (B.dyadicIsom k i * star (B.dyadicIsom k (j - 2 ^ k))) *
            star B.splitRight := by
        simp only [mul_assoc]
      rw [heq]
      exact hs.cross_mem_dir _
    · omega
    · rw [ite_eq_right hi', ite_eq_right hj', star_mul]
      have heq : B.splitRight * B.dyadicIsom k (i - 2 ^ k) *
          (star (B.dyadicIsom k (j - 2 ^ k)) * star B.splitRight) =
          B.splitRight * (B.dyadicIsom k (i - 2 ^ k) * star (B.dyadicIsom k (j - 2 ^ k))) *
            star B.splitRight := by
        simp only [mul_assoc]
      rw [heq]
      exact hs.right_mul_mem_dir (ih (i - 2 ^ k) (j - 2 ^ k) (by omega) (by omega))

/-- `β = log 2` KMS identity for `B.dyadicIsom k i`. -/
theorem vacuum_kms_dyadicIsom (k i : ℕ) (y : B.Alg) :
    B.vacuum (B.dyadicIsom k i * y) = ((2 : ℂ) ^ k)⁻¹ * B.vacuum (y * B.dyadicIsom k i) := by
  induction k generalizing i y with
  | zero => simp [dyadicIsom]
  | succ k ih =>
    unfold dyadicIsom
    split_ifs
    · calc
        B.vacuum (B.splitLeft * B.dyadicIsom k i * y)
          = B.vacuum (B.splitLeft * (B.dyadicIsom k i * y)) := by rw [mul_assoc]
        _ = (2 : ℂ)⁻¹ * B.vacuum (B.dyadicIsom k i * (y * B.splitLeft)) := by
            rw [B.vacuum_kms_splitLeft, mul_assoc]
        _ = (2 : ℂ)⁻¹ * (((2 : ℂ) ^ k)⁻¹ * B.vacuum (y * B.splitLeft * B.dyadicIsom k i)) := by
            rw [ih i (y * B.splitLeft)]
        _ = ((2 : ℂ) ^ (k + 1))⁻¹ * B.vacuum (y * (B.splitLeft * B.dyadicIsom k i)) := by
            rw [pow_succ', mul_inv, mul_assoc, mul_assoc]
    · calc
        B.vacuum (B.splitRight * B.dyadicIsom k (i - 2 ^ k) * y)
          = B.vacuum (B.splitRight * (B.dyadicIsom k (i - 2 ^ k) * y)) := by rw [mul_assoc]
        _ = (2 : ℂ)⁻¹ * B.vacuum (B.dyadicIsom k (i - 2 ^ k) * (y * B.splitRight)) := by
            rw [B.vacuum_kms_splitRight, mul_assoc]
        _ = (2 : ℂ)⁻¹ * (((2 : ℂ) ^ k)⁻¹ *
              B.vacuum (y * B.splitRight * B.dyadicIsom k (i - 2 ^ k))) := by
            rw [ih (i - 2 ^ k) (y * B.splitRight)]
        _ = ((2 : ℂ) ^ (k + 1))⁻¹ *
              B.vacuum (y * (B.splitRight * B.dyadicIsom k (i - 2 ^ k))) := by
            rw [pow_succ', mul_inv, mul_assoc, mul_assoc]

/-- Inverse `β = log 2` KMS identity for `star (B.dyadicIsom k i)`. -/
theorem vacuum_kms_star_dyadicIsom (k i : ℕ) (y : B.Alg) :
    B.vacuum (star (B.dyadicIsom k i) * y) =
      (2 : ℂ) ^ k * B.vacuum (y * star (B.dyadicIsom k i)) := by
  induction k generalizing i y with
  | zero => simp [dyadicIsom]
  | succ k ih =>
    unfold dyadicIsom
    split_ifs
    · calc
        B.vacuum (star (B.splitLeft * B.dyadicIsom k i) * y)
          = B.vacuum (star (B.dyadicIsom k i) * (star B.splitLeft * y)) := by
            rw [star_mul, mul_assoc]
        _ = (2 : ℂ) ^ k * B.vacuum (star B.splitLeft * (y * star (B.dyadicIsom k i))) := by
            rw [ih i (star B.splitLeft * y), mul_assoc]
        _ = (2 : ℂ) ^ k * (2 * B.vacuum (y * star (B.dyadicIsom k i) * star B.splitLeft)) := by
            rw [B.vacuum_kms_star_splitLeft]
        _ = (2 : ℂ) ^ (k + 1) * B.vacuum (y * star (B.splitLeft * B.dyadicIsom k i)) := by
            rw [← mul_assoc, ← pow_succ, star_mul, mul_assoc]
    · calc
        B.vacuum (star (B.splitRight * B.dyadicIsom k (i - 2 ^ k)) * y)
          = B.vacuum (star (B.dyadicIsom k (i - 2 ^ k)) * (star B.splitRight * y)) := by
            rw [star_mul, mul_assoc]
        _ = (2 : ℂ) ^ k *
              B.vacuum (star B.splitRight * (y * star (B.dyadicIsom k (i - 2 ^ k)))) := by
            rw [ih (i - 2 ^ k) (star B.splitRight * y), mul_assoc]
        _ = (2 : ℂ) ^ k *
              (2 * B.vacuum (y * star (B.dyadicIsom k (i - 2 ^ k)) * star B.splitRight)) := by
            rw [B.vacuum_kms_star_splitRight]
        _ = (2 : ℂ) ^ (k + 1) *
              B.vacuum (y * star (B.splitRight * B.dyadicIsom k (i - 2 ^ k))) := by
            rw [← mul_assoc, ← pow_succ, star_mul, mul_assoc]

/-- Every dyadic matrix unit `V_{k,i} * V_{k,j}*` is strictly central for `B.vacuum`. -/
theorem vacuum_mul_comm_dyadicUnit (k i j : ℕ) (y : B.Alg) :
    B.vacuum ((B.dyadicIsom k i * star (B.dyadicIsom k j)) * y) =
      B.vacuum (y * (B.dyadicIsom k i * star (B.dyadicIsom k j))) := by
  have h2k : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  calc
    B.vacuum ((B.dyadicIsom k i * star (B.dyadicIsom k j)) * y)
      = B.vacuum (B.dyadicIsom k i * (star (B.dyadicIsom k j) * y)) := by rw [mul_assoc]
    _ = ((2 : ℂ) ^ k)⁻¹ * B.vacuum ((star (B.dyadicIsom k j) * y) * B.dyadicIsom k i) :=
        B.vacuum_kms_dyadicIsom k i _
    _ = ((2 : ℂ) ^ k)⁻¹ * B.vacuum (star (B.dyadicIsom k j) * (y * B.dyadicIsom k i)) := by
        rw [mul_assoc]
    _ = ((2 : ℂ) ^ k)⁻¹ * ((2 : ℂ) ^ k * B.vacuum ((y * B.dyadicIsom k i) *
          star (B.dyadicIsom k j))) := by rw [B.vacuum_kms_star_dyadicIsom k j]
    _ = B.vacuum (y * (B.dyadicIsom k i * star (B.dyadicIsom k j))) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2k, one_mul, mul_assoc]

/-- Vacuum expectation of any dyadic matrix unit `V_{k,i} * V_{k,j}*` at scale `k`. -/
theorem vacuum_dyadicUnit (k i j : ℕ) (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    B.vacuum (B.dyadicIsom k i * star (B.dyadicIsom k j)) =
      if i = j then ((2 : ℂ) ^ k)⁻¹ else 0 := by
  rw [B.vacuum_kms_dyadicIsom]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, B.dyadicIsom_star_mul, B.vacuum_one, mul_one]
  · rw [ite_eq_right hij, B.dyadicIsom_star_mul_of_ne k j i hj hi (Ne.symm hij), map_zero,
      mul_zero]

/-- Vacuum weight `B.vacuum (B.dyadicProj k i) = 2⁻ᵏ` of each level-`k` dyadic cell. -/
theorem vacuum_dyadicProj (k i : ℕ) (hi : i < 2 ^ k) :
    B.vacuum (B.dyadicProj k i) = ((2 : ℂ) ^ k)⁻¹ := by
  simpa [dyadicProj] using B.vacuum_dyadicUnit k i i hi hi

/-- Closed gauge-invariant UHF `2^∞` core `B.dyadicCore ⊆ B.Alg` generated by all dyadic matrix
units `V_{k,i} * V_{k,j}*`. -/
noncomputable def dyadicCore : StarSubalgebra ℂ B.Alg :=
  StarSubalgebra.topologicalClosure
    (StarAlgebra.adjoin ℂ
      { u : B.Alg | ∃ k i j : ℕ, i < 2 ^ k ∧ j < 2 ^ k ∧
          u = B.dyadicIsom k i * star (B.dyadicIsom k j) })

theorem dyadicCore_closed : IsClosed (B.dyadicCore : Set B.Alg) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem dyadicUnit_mem_dyadicCore (k i j : ℕ) (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    B.dyadicIsom k i * star (B.dyadicIsom k j) ∈ B.dyadicCore :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨k, i, j, hi, hj, rfl⟩)

theorem dyadicProj_mem_dyadicCore (k i : ℕ) (hi : i < 2 ^ k) :
    B.dyadicProj k i ∈ B.dyadicCore :=
  B.dyadicUnit_mem_dyadicCore k i i hi hi

/-- Every element of the UHF core `B.dyadicCore` lies in the centralizer of `B.vacuum`, so
`B.vacuum (a * y) = B.vacuum (y * a)` for all `a ∈ B.dyadicCore` and all `y : B.Alg`. -/
theorem vacuum_mul_comm_of_mem_dyadicCore {a : B.Alg} (ha : a ∈ B.dyadicCore) (y : B.Alg) :
    B.vacuum (a * y) = B.vacuum (y * a) := by
  let C : StarSubalgebra ℂ B.Alg :=
    { carrier := { u : B.Alg | ∀ z : B.Alg, B.vacuum (u * z) = B.vacuum (z * u) }
      mul_mem' := fun {u v} hu hv z ↦ by
        calc
          B.vacuum ((u * v) * z) = B.vacuum (u * (v * z)) := by rw [mul_assoc]
          _ = B.vacuum ((v * z) * u) := hu (v * z)
          _ = B.vacuum (v * (z * u)) := by rw [mul_assoc]
          _ = B.vacuum ((z * u) * v) := hv (z * u)
          _ = B.vacuum (z * (u * v)) := by rw [mul_assoc]
      one_mem' := fun z ↦ by rw [one_mul, mul_one]
      add_mem' := fun {u v} hu hv z ↦ by rw [add_mul, mul_add, map_add, map_add, hu z, hv z]
      zero_mem' := fun z ↦ by rw [zero_mul, mul_zero]
      algebraMap_mem' := fun c z ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      star_mem' := fun {u} hu z ↦ by
        have h := congrArg star (hu (star z))
        rw [← B.vacuum_star, ← B.vacuum_star, star_mul, star_mul, star_star] at h
        exact h.symm }
  have hC_closed : IsClosed (C : Set B.Alg) := by
    have heq : (C : Set B.Alg) =
        ⋂ z : B.Alg, { u : B.Alg | B.vacuumCLM (u * z) = B.vacuumCLM (z * u) } := by
      ext u
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    rw [heq]
    refine isClosed_iInter fun z ↦ isClosed_eq
      (B.vacuumCLM.continuous.comp (continuous_id.mul continuous_const))
      (B.vacuumCLM.continuous.comp (continuous_const.mul continuous_id))
  have hadj : StarAlgebra.adjoin ℂ
      { u : B.Alg | ∃ k i j : ℕ, i < 2 ^ k ∧ j < 2 ^ k ∧
          u = B.dyadicIsom k i * star (B.dyadicIsom k j) } ≤ C := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro u ⟨k, i, j, _, _, rfl⟩ z
    exact B.vacuum_mul_comm_dyadicUnit k i j z
  exact (StarSubalgebra.topologicalClosure_minimal hadj hC_closed ha) y

/-- `B.flipAut` preserves the UHF core `B.dyadicCore`. -/
theorem flipAut_mem_dyadicCore {a : B.Alg} (ha : a ∈ B.dyadicCore) :
    B.flipAut a ∈ B.dyadicCore := by
  let S : StarSubalgebra ℂ B.Alg :=
    { carrier := { u : B.Alg | B.flipAut u ∈ B.dyadicCore }
      mul_mem' := fun {a b} ha hb ↦ by
        change B.flipAut (a * b) ∈ B.dyadicCore
        rw [map_mul]
        exact mul_mem ha hb
      one_mem' := by
        change B.flipAut 1 ∈ B.dyadicCore
        rw [map_one]
        exact one_mem B.dyadicCore
      add_mem' := fun {a b} ha hb ↦ by
        change B.flipAut (a + b) ∈ B.dyadicCore
        rw [map_add]
        exact add_mem ha hb
      zero_mem' := by
        change B.flipAut 0 ∈ B.dyadicCore
        rw [map_zero]
        exact zero_mem B.dyadicCore
      algebraMap_mem' := fun c ↦ by
        change B.flipAut (algebraMap ℂ B.Alg c) ∈ B.dyadicCore
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
        exact B.dyadicCore.algebraMap_mem c
      star_mem' := fun {a} ha ↦ by
        change B.flipAut (star a) ∈ B.dyadicCore
        rw [map_star]
        exact star_mem ha }
  have hS_closed : IsClosed (S : Set B.Alg) :=
    B.dyadicCore_closed.preimage B.flipAut_isometry.continuous
  have hadj : StarAlgebra.adjoin ℂ
      { u : B.Alg | ∃ k i j : ℕ, i < 2 ^ k ∧ j < 2 ^ k ∧
          u = B.dyadicIsom k i * star (B.dyadicIsom k j) } ≤ S := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro u ⟨k, i, j, hi, hj, rfl⟩
    change B.flipAut (B.dyadicIsom k i * star (B.dyadicIsom k j)) ∈ B.dyadicCore
    rw [map_mul, map_star, B.flipAut_dyadicIsom k i hi, B.flipAut_dyadicIsom k j hj]
    exact B.dyadicUnit_mem_dyadicCore k (2 ^ k - 1 - i) (2 ^ k - 1 - j) (by omega) (by omega)
  exact StarSubalgebra.topologicalClosure_minimal hadj hS_closed ha

/-- Every element of `B.dyadicCore` is fixed by `B.signAut`. -/
theorem signAut_eq_self_of_mem_dyadicCore {a : B.Alg} (ha : a ∈ B.dyadicCore) :
    B.signAut a = a := by
  let S : StarSubalgebra ℂ B.Alg :=
    { carrier := { u : B.Alg | B.signAut u = u }
      mul_mem' := fun {x y} hx hy ↦ by change B.signAut (x * y) = x * y; rw [map_mul, hx, hy]
      one_mem' := map_one B.signAut
      add_mem' := fun {x y} hx hy ↦ by change B.signAut (x + y) = x + y; rw [map_add, hx, hy]
      zero_mem' := map_zero B.signAut
      algebraMap_mem' := fun c ↦ by
        change B.signAut (algebraMap ℂ B.Alg c) = algebraMap ℂ B.Alg c
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      star_mem' := fun {x} hx ↦ by change B.signAut (star x) = star x; rw [map_star, hx] }
  have hS_closed : IsClosed (S : Set B.Alg) :=
    isClosed_eq B.signAut_isometry.continuous continuous_id
  have hadj : StarAlgebra.adjoin ℂ
      { u : B.Alg | ∃ k i j : ℕ, i < 2 ^ k ∧ j < 2 ^ k ∧
          u = B.dyadicIsom k i * star (B.dyadicIsom k j) } ≤ S := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro u ⟨k, i, j, _, _, rfl⟩
    change B.signAut (B.dyadicIsom k i * star (B.dyadicIsom k j)) =
      B.dyadicIsom k i * star (B.dyadicIsom k j)
    rw [map_mul, map_star, B.signAut_dyadicIsom, B.signAut_dyadicIsom, star_smul,
      smul_mul_smul_comm]
    have hstar : star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by rw [star_pow, star_neg, star_one]
    rw [hstar, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  exact StarSubalgebra.topologicalClosure_minimal hadj hS_closed ha

/-- Every positive element `ρ ∈ B.dyadicCore` admits a self-adjoint square root inside
`B.dyadicCore`. -/
theorem exists_sqrt_mem_dyadicCore {ρ : B.Alg} (hρ_core : ρ ∈ B.dyadicCore) (hρ : (0 : B.Alg) ≤ ρ) :
    ∃ r : B.Alg, r ∈ B.dyadicCore ∧ IsSelfAdjoint r ∧ r * r = ρ := by
  have : IsClosed (B.dyadicCore : Set B.Alg) := B.dyadicCore_closed
  have : IsSelfAdjoint ρ := IsSelfAdjoint.of_nonneg hρ
  refine ⟨cfc Real.sqrt ρ, cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) Real.sqrt hρ_core, cfc_predicate Real.sqrt ρ,
    ?_⟩
  rw [← cfc_mul Real.sqrt Real.sqrt ρ Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) ρ = cfc (id : ℝ → ℝ) ρ :=
    cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hρ hx)
  rw [hcongr, cfc_id ℝ ρ]

/-- Positive core densities induce positive functionals `x ↦ B.vacuum (ρ * x)` on all of `B.Alg`. -/
theorem vacuum_nonneg_mul_star_mul_self_of_mem_dyadicCore {ρ : B.Alg}
    (hρ_core : ρ ∈ B.dyadicCore) (hρ : (0 : B.Alg) ≤ ρ) (x : B.Alg) :
    (0 : ℂ) ≤ B.vacuum (ρ * (star x * x)) := by
  rcases B.exists_sqrt_mem_dyadicCore hρ_core hρ with ⟨r, hr_core, hr_sa, hr_sq⟩
  have heq : B.vacuum (ρ * (star x * x)) = B.vacuum (star (x * r) * (x * r)) := by
    calc
      B.vacuum (ρ * (star x * x)) = B.vacuum ((r * r) * (star x * x)) := by rw [hr_sq]
      _ = B.vacuum (r * (r * (star x * x))) := by rw [mul_assoc]
      _ = B.vacuum ((r * (star x * x)) * r) := B.vacuum_mul_comm_of_mem_dyadicCore hr_core _
      _ = B.vacuum (star (x * r) * (x * r)) := by
          rw [star_mul, hr_sa.star_eq]
          simp only [mul_assoc]
  rw [heq]
  exact B.vacuum_nonneg (star_mul_self_nonneg (x * r))

/-- Monotonicity of `x ↦ B.vacuum (ρ * x)` for every positive core density `ρ ∈ B.dyadicCore`. -/
theorem vacuum_mul_le_of_mem_dyadicCore {ρ a b : B.Alg}
    (hρ_core : ρ ∈ B.dyadicCore) (hρ : (0 : B.Alg) ≤ ρ) (hab : a ≤ b) :
    B.vacuum (ρ * a) ≤ B.vacuum (ρ * b) := by
  let f : B.Alg →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ B.vacuum (ρ * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add]
      map_smul' := fun c x ↦ by rw [mul_smul_comm, map_smul]; rfl }
  exact monotone_of_nonneg_star_mul_self f
    (fun s ↦ B.vacuum_nonneg_mul_star_mul_self_of_mem_dyadicCore hρ_core hρ s) hab

/-- The vacuum GNS Hilbert space has rank at least `2 ^ k` for every `k : ℕ`, hence is
infinite-dimensional. -/
theorem two_pow_le_rank_vacuum_gns (k : ℕ) :
    ((2 ^ k : ℕ) : Cardinal) ≤ Module.rank ℂ B.vacuum.GNS := by
  let v : Fin (2 ^ k) → B.vacuum.GNS := fun i ↦
    B.vacuum.gnsStarAlgHom (B.dyadicProj k i.val) (gnsCyclicVector B.vacuum)
  have hinner : ∀ i j : Fin (2 ^ k),
      ⟪v i, v j⟫_ℂ = if i = j then ((2 : ℂ) ^ k)⁻¹ else 0 := by
    intro i j
    dsimp only [v]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← mul_apply_eq_comp, ← map_mul,
      (B.isProjection_dyadicProj k i.val).2.star_eq, gns_expectation]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, (B.isProjection_dyadicProj k i.val).1,
        B.vacuum_dyadicProj k i.val i.isLt]
    · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right hij, B.dyadicProj_mul_of_ne i.isLt j.isLt hne, map_zero]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ⟪v i, ∑ j : Fin (2 ^ k), c j • v j⟫_ℂ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    have hsum : ∑ j : Fin (2 ^ k), ⟪v i, c j • v j⟫_ℂ = c i * ((2 : ℂ) ^ k)⁻¹ := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, hinner i i, ite_eq_left rfl, mul_comm]
      · intro j _ hji
        rw [inner_smul_right, hinner i j, ite_eq_right (Ne.symm hji), mul_zero]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (pow_ne_zero k (by norm_num)))
  have hcard := hli.cardinal_lift_le_rank
  rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at hcard
  exact hcard

end BoundedSystem
