module

public import BoundedSystem.CuntzRigidity
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
This module defines `BoundedSystem` from Axioms 1–5 and derives its core algebraic consequences:

- Symmetrized and signed-flux self-adjoint observables `symGenOf f = f + star f` and
  `fluxGenOf f = Complex.I • (f - star f)`.
- Minimal `BoundedSystem` carrying only the nontrivial unital C⋆-algebra `Alg`, closed directed
  subspace `Dir`, and generating recursive node-edge scale covariance `dir_recursive`.
- Derived purely infinite algebraic simplicity (`exists_mul_eq_one_of_ne_zero`), derived acyclicity
  `Dir ∩ {x | 0 ≤ x} = {0}` (`acyclic`), derived internal Klein-4 group symmetries
  (`exists_klein4_dir_splitting`, `exists_signAut_odd_mem_dir`), derived internal generation
  (`generated`), trivial center (`trivial_center`), antisymmetry `Dir ∩ star '' Dir = {0}`,
  non-commutativity, infinite-dimensionality, absence of normalized tracial linear maps,
  impossibility of product decompositions `A₁ × A₂`, `k`-fold orthogonal isometries (`k ≥ 1`), and
  nilpotent directed chains of arbitrary index `k + 1` (`k ≥ 1`).
-/

@[expose] public section

open Filter
open scoped ComplexOrder Topology

universe u

/-- A bounded system formalized from Axioms 1–5. -/
structure BoundedSystem : Type (u + 1) where
  /-- The closed unital C⋆-algebra of all internal observables (Axiom 1). -/
  Alg : Type u
  /-- C⋆-algebra structure on `Alg`. -/
  [cstar : CStarAlgebra Alg]
  /-- Spectral partial order on `Alg`. -/
  [partialOrder : PartialOrder Alg]
  /-- Star-ordered ring structure on `Alg`. -/
  [starOrdered : StarOrderedRing Alg]
  /-- Non-triviality distinguishing a bounded system from the null system (Axiom 2). -/
  [nontrivial : Nontrivial Alg]
  /-- Closed directed-communication subspace of forward transitions inside `Alg` (Axiom 4). -/
  Dir : Submodule ℂ Alg
  /-- Topological closure of `Dir` inside `Alg`. -/
  dir_closed : IsClosed (Dir : Set Alg)
  /-- Generating recursive node-edge scale covariance making multiplicity indistinguishable from
  `1`, leaving no hidden internal fibers outside the recursion, and defining `Dir` as the least
  closed subspace fixed by `Dir = s₁ Dir s₁* + s₂ Dir s₂* + s₁ Alg s₂*` (Axioms 1, 3, 4, and derived
  acyclicity via minimality). -/
  dir_recursive :
    ∃ s₁ s₂ : Alg,
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set Alg)) = ⊤ ∧
      (∀ x : Alg, x ∈ Dir ↔
        star s₁ * x * s₁ ∈ Dir ∧ star s₂ * x * s₂ ∈ Dir ∧ star s₂ * x * s₁ = 0) ∧
      (∀ S : Submodule ℂ Alg, IsClosed (S : Set Alg) →
        (∀ x ∈ S, s₁ * x * star s₁ ∈ S) →
        (∀ x ∈ S, s₂ * x * star s₂ ∈ S) →
        (∀ a : Alg, s₁ * a * star s₂ ∈ S) →
        Dir ≤ S)

attribute [instance] BoundedSystem.cstar BoundedSystem.partialOrder
  BoundedSystem.starOrdered BoundedSystem.nontrivial

section SelfAdjointGenerators

variable {B : BoundedSystem.{u}}

/-- Symmetrized self-adjoint observable `f + star f`. -/
def symGenOf (f : B.Alg) : B.Alg :=
  f + star f

/-- Signed-flux self-adjoint observable `Complex.I • (f - star f)`. -/
def fluxGenOf (f : B.Alg) : B.Alg :=
  Complex.I • (f - star f)

theorem isSelfAdjoint_symGenOf (f : B.Alg) : IsSelfAdjoint (symGenOf f) := by
  change star (f + star f) = f + star f
  rw [star_add, star_star, add_comm]

theorem isSelfAdjoint_fluxGenOf (f : B.Alg) : IsSelfAdjoint (fluxGenOf f) := by
  change star (Complex.I • (f - star f)) = Complex.I • (f - star f)
  rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
    neg_sub]

theorem eq_half_symGenOf_sub_fluxGenOf (f : B.Alg) :
    f = ((2 : ℂ)⁻¹) • (symGenOf f - Complex.I • fluxGenOf f) := by
  rw [symGenOf, fluxGenOf, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  have h : (f + star f) + (f - star f) = (2 : ℂ) • f := by
    rw [two_smul]
    abel
  rw [h, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

end SelfAdjointGenerators

section PrivatePairCoarse

variable {B : BoundedSystem.{u}}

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

private theorem pair_star_left_mul_right {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    star s₁ * s₂ = 0 := by
  have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hsum
  rw [mul_one, mul_add, add_mul] at h
  have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
    rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
  have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
    rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
  rw [ha, hb] at h
  exact add_eq_left.mp h

private theorem pair_star_right_mul_left {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) :
    star s₂ * s₁ = 0 := by
  have h := congrArg star (pair_star_left_mul_right h1 h2 hsum)
  simpa [star_mul] using h

private theorem star_pairWord_mul_pairWord {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (l₁ l₂ : List Bool) :
    star (pairWord s₁ s₂ l₁) * pairWord s₁ s₂ l₂ = 0 ∨
    (∃ p : List Bool, star (pairWord s₁ s₂ l₁) * pairWord s₁ s₂ l₂ = pairWord s₁ s₂ p) ∨
    (∃ q : List Bool, star (pairWord s₁ s₂ l₁) * pairWord s₁ s₂ l₂ = star (pairWord s₁ s₂ q)) := by
  have h12 := pair_star_left_mul_right h1 h2 hsum
  have h21 := pair_star_right_mul_left h1 h2 hsum
  induction l₁ generalizing l₂ with
  | nil => right; left; exact ⟨l₂, by simp [pairWord]⟩
  | cons a l₁ ih =>
    cases l₂ with
    | nil => right; right; exact ⟨a :: l₁, by simp [pairWord]⟩
    | cons b l₂ =>
      cases a <;> cases b
      · have hmul : star (pairWord s₁ s₂ (false :: l₁)) * pairWord s₁ s₂ (false :: l₂) =
            star (pairWord s₁ s₂ l₁) * (star s₁ * s₁) * pairWord s₁ s₂ l₂ := by
          simp only [pairWord, star_mul, mul_assoc]
        rw [hmul, h1, mul_one]
        exact ih l₂
      · left
        have hmul : star (pairWord s₁ s₂ (false :: l₁)) * pairWord s₁ s₂ (true :: l₂) =
            star (pairWord s₁ s₂ l₁) * (star s₁ * s₂) * pairWord s₁ s₂ l₂ := by
          simp only [pairWord, star_mul, mul_assoc]
        rw [hmul, h12, mul_zero, zero_mul]
      · left
        have hmul : star (pairWord s₁ s₂ (true :: l₁)) * pairWord s₁ s₂ (false :: l₂) =
            star (pairWord s₁ s₂ l₁) * (star s₂ * s₁) * pairWord s₁ s₂ l₂ := by
          simp only [pairWord, star_mul, mul_assoc]
        rw [hmul, h21, mul_zero, zero_mul]
      · have hmul : star (pairWord s₁ s₂ (true :: l₁)) * pairWord s₁ s₂ (true :: l₂) =
            star (pairWord s₁ s₂ l₁) * (star s₂ * s₂) * pairWord s₁ s₂ l₂ := by
          simp only [pairWord, star_mul, mul_assoc]
        rw [hmul, h2, mul_one]
        exact ih l₂

private noncomputable def pairCoarseMap (s₁ s₂ : B.Alg) : B.Alg →L[ℂ] B.Alg :=
  ((2 : ℂ)⁻¹) •
    ((ContinuousLinearMap.mul ℂ B.Alg (star s₁)).comp ((ContinuousLinearMap.mul ℂ B.Alg).flip s₁) +
     (ContinuousLinearMap.mul ℂ B.Alg (star s₂)).comp ((ContinuousLinearMap.mul ℂ B.Alg).flip s₂))

private theorem pairCoarseMap_apply (s₁ s₂ x : B.Alg) :
    pairCoarseMap s₁ s₂ x = ((2 : ℂ)⁻¹) • (star s₁ * x * s₁ + star s₂ * x * s₂) := by
  simp [pairCoarseMap, mul_assoc]

private theorem pairCoarseMap_one {s₁ s₂ : B.Alg} (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) :
    pairCoarseMap s₁ s₂ 1 = 1 := by
  rw [pairCoarseMap_apply, mul_one, mul_one, h1, h2]
  have h : (1 : B.Alg) + 1 = (2 : ℂ) • (1 : B.Alg) := (two_smul ℂ (1 : B.Alg)).symm
  rw [h, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private theorem norm_pairCoarseMap_le {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (x : B.Alg) :
    ‖pairCoarseMap s₁ s₂ x‖ ≤ ‖x‖ := by
  have hn1 : ‖s₁‖ ≤ 1 := by
    have hsq : ‖s₁‖ * ‖s₁‖ ≤ 1 := by rw [← CStarRing.norm_star_mul_self, h1, norm_one]
    nlinarith [norm_nonneg s₁]
  have hn2 : ‖s₂‖ ≤ 1 := by
    have hsq : ‖s₂‖ * ‖s₂‖ ≤ 1 := by rw [← CStarRing.norm_star_mul_self, h2, norm_one]
    nlinarith [norm_nonneg s₂]
  have hterm : ∀ s : B.Alg, ‖s‖ ≤ 1 → ‖star s * x * s‖ ≤ ‖x‖ := fun s hs ↦ by
    calc
      ‖star s * x * s‖ ≤ ‖star s * x‖ * ‖s‖ := norm_mul_le _ _
      _ ≤ (‖star s‖ * ‖x‖) * ‖s‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖x‖) * 1 := by
          rw [norm_star]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hs (norm_nonneg x)) hs
            (norm_nonneg _) (by positivity)
      _ = ‖x‖ := by ring
  rw [pairCoarseMap_apply, norm_smul, norm_inv, Complex.norm_ofNat]
  have hadd : ‖star s₁ * x * s₁ + star s₂ * x * s₂‖ ≤ 2 * ‖x‖ := by
    calc
      ‖star s₁ * x * s₁ + star s₂ * x * s₂‖
        ≤ ‖star s₁ * x * s₁‖ + ‖star s₂ * x * s₂‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖x‖ := add_le_add (hterm s₁ hn1) (hterm s₂ hn2)
      _ = 2 * ‖x‖ := by ring
  calc
    (2 : ℝ)⁻¹ * ‖star s₁ * x * s₁ + star s₂ * x * s₂‖ ≤ (2 : ℝ)⁻¹ * (2 * ‖x‖) :=
      mul_le_mul_of_nonneg_left hadd (by norm_num)
    _ = ‖x‖ := by ring

private theorem norm_pairCoarseMap_pow_le {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (n : ℕ) (x : B.Alg) :
    ‖(pairCoarseMap s₁ s₂ ^ n) x‖ ≤ ‖x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact (norm_pairCoarseMap_le h1 h2 _).trans (ih x)

private theorem exists_pairCoarseMap_invariant {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (g : StrongDual ℂ B.Alg) :
    ∃ φ : StrongDual ℂ B.Alg,
      ‖φ‖ ≤ ‖g‖ ∧
      (∀ x : B.Alg, φ (pairCoarseMap s₁ s₂ x) = φ x) ∧
      (∀ x : B.Alg, pairCoarseMap s₁ s₂ x = x → φ x = g x) := by
  let cesaro : ℕ → StrongDual ℂ B.Alg := fun n ↦
    (((n + 1 : ℕ) : ℂ)⁻¹) • ∑ j ∈ Finset.range (n + 1), g.comp (pairCoarseMap s₁ s₂ ^ j)
  have hcesaro_norm : ∀ n : ℕ, ‖cesaro n‖ ≤ ‖g‖ := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ ?_
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    simp only [cesaro, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ j ∈ Finset.range (n + 1), g ((pairCoarseMap s₁ s₂ ^ j) x)‖ ≤
        ((n + 1 : ℕ) : ℝ) * (‖g‖ * ‖x‖) := by
      calc
        ‖∑ j ∈ Finset.range (n + 1), g ((pairCoarseMap s₁ s₂ ^ j) x)‖
          ≤ ∑ j ∈ Finset.range (n + 1), ‖g ((pairCoarseMap s₁ s₂ ^ j) x)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (n + 1), ‖g‖ * ‖x‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact (g.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (norm_pairCoarseMap_pow_le h1 h2 j x) (norm_nonneg g))
        _ = ((n + 1 : ℕ) : ℝ) * (‖g‖ * ‖x‖) := by simp
    calc
      ((n + 1 : ℕ) : ℝ)⁻¹ * ‖∑ j ∈ Finset.range (n + 1), g ((pairCoarseMap s₁ s₂ ^ j) x)‖
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * (‖g‖ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = ‖g‖ * ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hcesaro_diff : ∀ (n : ℕ) (x : B.Alg),
      ‖cesaro n (pairCoarseMap s₁ s₂ x) - cesaro n x‖ ≤
        (2 * ‖g‖ * ‖x‖) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    intro n x
    have htele :
        (∑ j ∈ Finset.range (n + 1), g ((pairCoarseMap s₁ s₂ ^ (j + 1)) x)) -
          (∑ j ∈ Finset.range (n + 1), g ((pairCoarseMap s₁ s₂ ^ j) x)) =
        g ((pairCoarseMap s₁ s₂ ^ (n + 1)) x) - g x := by
      simpa using Finset.sum_range_sub (fun j ↦ g ((pairCoarseMap s₁ s₂ ^ j) x)) (n + 1)
    have hcomp : ∀ j : ℕ, (pairCoarseMap s₁ s₂ ^ j) (pairCoarseMap s₁ s₂ x) =
        (pairCoarseMap s₁ s₂ ^ (j + 1)) x := fun j ↦ by rw [pow_succ]; rfl
    have heq : cesaro n (pairCoarseMap s₁ s₂ x) - cesaro n x =
        (((n + 1 : ℕ) : ℂ)⁻¹) * (g ((pairCoarseMap s₁ s₂ ^ (n + 1)) x) - g x) := by
      simp only [cesaro, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, hcomp, ← mul_sub, htele]
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
    have h1' : ‖g ((pairCoarseMap s₁ s₂ ^ (n + 1)) x)‖ ≤ ‖g‖ * ‖x‖ :=
      (g.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_pairCoarseMap_pow_le h1 h2 _ x) (norm_nonneg g))
    have hsub : ‖g ((pairCoarseMap s₁ s₂ ^ (n + 1)) x) - g x‖ ≤ 2 * ‖g‖ * ‖x‖ := by
      calc
        ‖g ((pairCoarseMap s₁ s₂ ^ (n + 1)) x) - g x‖
          ≤ ‖g ((pairCoarseMap s₁ s₂ ^ (n + 1)) x)‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ ‖g‖ * ‖x‖ + ‖g‖ * ‖x‖ := add_le_add h1' (g.le_opNorm x)
        _ = 2 * ‖g‖ * ‖x‖ := by ring
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr (Nat.cast_nonneg _))
  let seq : ℕ → WeakDual ℂ B.Alg := fun n ↦ WeakDual.toStrongDual.symm (cesaro n)
  have hmem_ball : ∀ n : ℕ,
      seq n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ B.Alg) ‖g‖ := by
    intro n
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
  have hφ_norm : ‖φ‖ ≤ ‖g‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, φ] using hφ₀_ball
  have hcluster_eval : ∀ (y : B.Alg) (c :
    ℂ), Tendsto (fun n ↦ cesaro n y) atTop (𝓝 c) → φ y = c := by
    intro y c htend
    have hcont : Continuous (fun ψ : WeakDual ℂ B.Alg ↦ ψ y) :=
      WeakBilin.eval_continuous (topDualPairing ℂ B.Alg) y
    have hcp_y : ClusterPt (φ y) (Filter.map (fun n ↦ cesaro n y) atTop) :=
      hcp.map hcont.continuousAt Filter.tendsto_map
    exact eq_of_nhds_neBot (hcp_y.neBot.mono (inf_le_inf_left _ htend))
  have hφ_coarse : ∀ x : B.Alg, φ (pairCoarseMap s₁ s₂ x) = φ x := by
    intro x
    have h0 : φ (pairCoarseMap s₁ s₂ x - x) = 0 := by
      refine hcluster_eval (pairCoarseMap s₁ s₂ x - x) 0 ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [map_sub] using hcesaro_diff n x) ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
      simpa using hinv.const_mul (2 * ‖g‖ * ‖x‖)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hφ_fix : ∀ x : B.Alg, pairCoarseMap s₁ s₂ x = x → φ x = g x := by
    intro x hx
    have hpow : ∀ j : ℕ, (pairCoarseMap s₁ s₂ ^ j) x = x := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ']
        change pairCoarseMap s₁ s₂ ((pairCoarseMap s₁ s₂ ^ j) x) = x
        rw [ih, hx]
    have hconst : ∀ n : ℕ, cesaro n x = g x := by
      intro n
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simp only [cesaro, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    exact hcluster_eval x (g x) (by simp_rw [hconst]; exact tendsto_const_nhds)
  exact ⟨φ, hφ_norm, hφ_coarse, hφ_fix⟩

private theorem pairCoarseMap_invariant_eval_word {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    {φ : StrongDual ℂ B.Alg} (hφ : ∀ x : B.Alg, φ (pairCoarseMap s₁ s₂ x) = φ x) :
    ∀ l₁ l₂ : List Bool,
      φ (pairWord s₁ s₂ l₁ * star (pairWord s₁ s₂ l₂)) =
        (if l₁ = l₂ then ((2 : ℂ)⁻¹) ^ l₁.length else 0) * φ 1 := by
  have h12 := pair_star_left_mul_right h1 h2 hsum
  have h21 := pair_star_right_mul_left h1 h2 hsum
  have hgen : ∀ b : Bool, (if b then s₂ else s₁) = match b with | false => s₁ | true => s₂ :=
    fun b ↦ by cases b <;> rfl
  let g : Bool → B.Alg := fun b ↦ if b then s₂ else s₁
  have hg_isom : ∀ b : Bool, star (g b) * g b = 1 := fun b ↦ by cases b <;> simp [g, h1, h2]
  have hg_orth : ∀ a b : Bool, a ≠ b → star (g a) * g b = 0 := fun a b hne ↦ by
    cases a <;> cases b
    · exact absurd rfl hne
    · simpa [g] using h12
    · simpa [g] using h21
    · exact absurd rfl hne
  have hconj : ∀ a b : Bool, ∀ y : B.Alg,
      φ (g a * y * star (g b)) = if a = b then (2 : ℂ)⁻¹ * φ y else 0 := by
    intro a b y
    rw [← hφ, pairCoarseMap_apply, map_smul, map_add, smul_eq_mul]
    cases a <;> cases b
    · have ha : star s₁ * (s₁ * y * star s₁) * s₁ = y := by
        calc
          star s₁ * (s₁ * y * star s₁) * s₁ = (star s₁ * s₁) * y * (star s₁ * s₁) := by
            simp only [mul_assoc]
          _ = y := by rw [h1, one_mul, mul_one]
      have hb : star s₂ * (s₁ * y * star s₁) * s₂ = 0 := by
        calc
          star s₂ * (s₁ * y * star s₁) * s₂ = (star s₂ * s₁) * y * (star s₁ * s₂) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      simp [g, ha, hb]
    · have ha : star s₁ * (s₁ * y * star s₂) * s₁ = 0 := by
        calc
          star s₁ * (s₁ * y * star s₂) * s₁ = (star s₁ * s₁) * y * (star s₂ * s₁) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero]
      have hb : star s₂ * (s₁ * y * star s₂) * s₂ = 0 := by
        calc
          star s₂ * (s₁ * y * star s₂) * s₂ = (star s₂ * s₁) * y * (star s₂ * s₂) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      simp [g, ha, hb]
    · have ha : star s₁ * (s₂ * y * star s₁) * s₁ = 0 := by
        calc
          star s₁ * (s₂ * y * star s₁) * s₁ = (star s₁ * s₂) * y * (star s₁ * s₁) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul, zero_mul]
      have hb : star s₂ * (s₂ * y * star s₁) * s₂ = 0 := by
        calc
          star s₂ * (s₂ * y * star s₁) * s₂ = (star s₂ * s₂) * y * (star s₁ * s₂) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero]
      simp [g, ha, hb]
    · have ha : star s₁ * (s₂ * y * star s₂) * s₁ = 0 := by
        calc
          star s₁ * (s₂ * y * star s₂) * s₁ = (star s₁ * s₂) * y * (star s₂ * s₁) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul, zero_mul]
      have hb : star s₂ * (s₂ * y * star s₂) * s₂ = y := by
        calc
          star s₂ * (s₂ * y * star s₂) * s₂ = (star s₂ * s₂) * y * (star s₂ * s₂) := by
            simp only [mul_assoc]
          _ = y := by rw [h2, one_mul, mul_one]
      simp [g, ha, hb]
  have hkmsL : ∀ b : Bool, ∀ y : B.Alg, φ (g b * y) = (2 : ℂ)⁻¹ * φ (y * g b) := by
    intro b y
    have hdecomp : g b * y = g b * (y * g false) * star (g false) +
        g b * (y * g true) * star (g true) := by
      calc
        g b * y = g b * y * (s₁ * star s₁ + s₂ * star s₂) := by rw [hsum, mul_one]
        _ = g b * (y * g false) * star (g false) + g b * (y * g true) * star (g true) := by
            simp only [g, mul_add, mul_assoc]; simp
    rw [hdecomp, map_add, hconj b false, hconj b true]
    cases b <;> simp
  have hkmsR : ∀ b : Bool, ∀ y : B.Alg, φ (star (g b) * y) = 2 * φ (y * star (g b)) := by
    intro b y
    have hdecomp : y * star (g b) = g false * (star (g false) * y) * star (g b) +
        g true * (star (g true) * y) * star (g b) := by
      calc
        y * star (g b) = (s₁ * star s₁ + s₂ * star s₂) * y * star (g b) := by rw [hsum, one_mul]
        _ = g false * (star (g false) * y) * star (g b) +
              g true * (star (g true) * y) * star (g b) := by
            simp only [g, add_mul, mul_assoc]; simp
    have hval : φ (y * star (g b)) = (2 : ℂ)⁻¹ * φ (star (g b) * y) := by
      rw [hdecomp, map_add, hconj false b, hconj true b]
      cases b <;> simp
    have hmul := congrArg ((2 : ℂ) * ·) hval
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul] at hmul
    exact hmul.symm
  have hpw_cons : ∀ b l, pairWord s₁ s₂ (b :: l) = g b * pairWord s₁ s₂ l := fun b l ↦ by
    cases b <;> rfl
  have hpsw_cons : ∀ b l, pairStarWord s₁ s₂ (b :: l) = star (g b) * pairStarWord s₁ s₂ l :=
    fun b l ↦ by cases b <;> rfl
  have hrot_pos : ∀ l₁ l₂ : List Bool,
      φ (pairWord s₁ s₂ (l₁ ++ l₂)) = ((2 : ℂ)⁻¹) ^ l₁.length * φ (pairWord s₁ s₂ (l₂ ++ l₁)) := by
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
        _ = (2 : ℂ)⁻¹ * (((2 : ℂ)⁻¹) ^ l₁.length * φ (pairWord s₁ s₂ ((l₂ ++ [b]) ++ l₁))) := by
            rw [ih (l₂ ++ [b])]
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
      have hpow_lt : (2 : ℝ)⁻¹ ^ l.length < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hlen.ne'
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
    | nil => simp [pairWord]
    | cons b l₂ =>
      simp only [pairWord, one_mul, reduceCtorEq, ↓reduceIte, zero_mul]
      exact hneg_zero (b :: l₂) (List.cons_ne_nil b l₂)
  | cons a l₁ ih =>
    intro l₂
    cases l₂ with
    | nil =>
      simp only [pairWord, star_one, mul_one, reduceCtorEq, ↓reduceIte, zero_mul]
      exact hpos_zero (a :: l₁) (List.cons_ne_nil a l₁)
    | cons b l₂ =>
      have hmul : pairWord s₁ s₂ (a :: l₁) * star (pairWord s₁ s₂ (b :: l₂)) =
          g a * (pairWord s₁ s₂ l₁ * star (pairWord s₁ s₂ l₂)) * star (g b) := by
        rw [hpw_cons, hpw_cons, star_mul]
        simp only [mul_assoc]
      rw [hmul, hconj a b]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, ih l₂]
        by_cases hll : l₁ = l₂
        · subst hll
          simp [List.length_cons, pow_succ', mul_assoc]
        · have hne : (a :: l₁) ≠ (a :: l₂) := fun h ↦ hll (List.cons.inj h).2
          rw [ite_eq_right hll, ite_eq_right hne, zero_mul, mul_zero]
      · have hne : (a :: l₁) ≠ (b :: l₂) := fun h ↦ hab (List.cons.inj h).1
        rw [ite_eq_right hab, ite_eq_right hne, zero_mul]

private theorem pairCoarseMap_invariant_eq_smul {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    {φ₁ φ₂ : StrongDual ℂ B.Alg}
    (hφ₁ : ∀ x : B.Alg, φ₁ (pairCoarseMap s₁ s₂ x) = φ₁ x)
    (hφ₂ : ∀ x : B.Alg, φ₂ (pairCoarseMap s₁ s₂ x) = φ₂ x) (h21 : φ₂ 1 = 1) :
    ∀ x : B.Alg, φ₁ x = φ₁ 1 * φ₂ x := by
  let Wset : Set B.Alg :=
    { x : B.Alg | ∃ l₁ l₂ : List Bool, x = pairWord s₁ s₂ l₁ * star (pairWord s₁ s₂ l₂) }
  let W : Submodule ℂ B.Alg := Submodule.span ℂ Wset
  have hW_mul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx
    refine Submodule.span_induction (p := fun u _ ↦ ∀ y ∈ W, u * y ∈ W)
      ?_ (fun y _ ↦ by rw [zero_mul]; exact W.zero_mem)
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
    rcases star_pairWord_mul_pairWord h1 h2 hsum r₁ l₂ with h0 | ⟨p, heq⟩ | ⟨q, heq⟩
    · rw [h0, mul_zero, zero_mul]; exact W.zero_mem
    · rw [heq, ← pairWord_append]
      exact Submodule.subset_span ⟨l₁ ++ p, r₂, rfl⟩
    · rw [heq, mul_assoc, ← star_mul, ← pairWord_append]
      exact Submodule.subset_span ⟨l₁, r₂ ++ q, rfl⟩
  have hW_star : ∀ x ∈ W, star x ∈ W := by
    intro x hx
    refine Submodule.span_induction (p := fun u _ ↦ star u ∈ W)
      ?_ (by rw [star_zero]; exact W.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [star_add]; exact W.add_mem hu hv)
      (fun c u _ hu ↦ by rw [star_smul]; exact W.smul_mem (star c) hu) hx
    rintro u ⟨l₁, l₂, rfl⟩
    rw [star_mul, star_star]
    exact Submodule.subset_span ⟨l₂, l₁, rfl⟩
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
  let EqSet : Set B.Alg := { x : B.Alg | φ₁ x = φ₁ 1 * φ₂ x }
  have hEq_closed : IsClosed EqSet :=
    isClosed_eq φ₁.continuous (continuous_const.mul φ₂.continuous)
  have hW_sub : (W : Set B.Alg) ⊆ EqSet := by
    intro x hx
    refine Submodule.span_induction (p := fun u _ ↦ φ₁ u = φ₁ 1 * φ₂ u)
      ?_ (by simp)
      (fun u v _ _ hu hv ↦ by simp [map_add, hu, hv, mul_add])
      (fun c u _ hu ↦ by simp [map_smul, hu, mul_left_comm]) hx
    rintro u ⟨l₁, l₂, rfl⟩
    rw [pairCoarseMap_invariant_eval_word h1 h2 hsum hφ₁ l₁ l₂,
      pairCoarseMap_invariant_eval_word h1 h2 hsum hφ₂ l₁ l₂, h21, mul_one, mul_comm]
  have hcl_sub : (StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) :
      Set B.Alg) ⊆ EqSet :=
    closure_minimal (fun x hx ↦ hW_sub (hgen_le hx)) hEq_closed
  intro x
  have hx : x ∈ StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) :=
    by
    rw [hgen]; trivial
  exact hcl_sub hx

end PrivatePairCoarse

namespace BoundedSystem

variable (B : BoundedSystem.{u})

private theorem gen_of_topClosure_eq_top {s₁ s₂ : B.Alg}
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤) :
    ∀ S : StarSubalgebra ℂ B.Alg, IsClosed (S : Set B.Alg) →
      s₁ ∈ S → s₂ ∈ S → ∀ x : B.Alg, x ∈ S := by
  intro S hS hs1 hs2 x
  have hadj : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ S := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro y (rfl | rfl)
    · exact hs1
    · exact hs2
  have hcl : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) ≤ S :=
    StarSubalgebra.topologicalClosure_minimal hadj hS
  rw [hgen] at hcl
  exact hcl trivial

/-- Every nonzero observable `a : B.Alg` satisfies `x * a * y = 1` for some `x, y : B.Alg`. -/
theorem exists_mul_eq_one_of_ne_zero (a : B.Alg) (ha : a ≠ 0) :
    ∃ x y : B.Alg, x * a * y = 1 := by
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, hgen, _, _⟩
  exact cuntz_exists_mul_eq_one_of_ne_zero h1 h2 hsum (B.gen_of_topClosure_eq_top hgen) ha

/-- No nonzero positive observable lies in `B.Dir`. -/
theorem acyclic :
    (B.Dir : Set B.Alg) ∩ { x : B.Alg | (0 : B.Alg) ≤ x } = {0} := by
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, hgen, _, hmin⟩
  have h12 := pair_star_left_mul_right h1 h2 hsum
  have h21 := pair_star_right_mul_left h1 h2 hsum
  obtain ⟨g0, hg0_norm, hg0_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hg01 : g0 1 = 1 := by simpa using hg0_one
  obtain ⟨φ, hφ_norm_le, hφ_coarse, hφ_fix⟩ := exists_pairCoarseMap_invariant h1 h2 g0
  have hφ1 : φ 1 = 1 := (hφ_fix 1 (pairCoarseMap_one h1 h2)).trans hg01
  have hφ_norm : ‖φ‖ = 1 := by
    refine le_antisymm (hφ_norm_le.trans_eq hg0_norm) ?_
    have h := φ.le_opNorm (1 : B.Alg)
    simpa [hφ1] using h
  have hφ_mono : Monotone φ :=
    ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr (by rw [hφ_norm, hφ1]; norm_num)
  let ω : B.Alg →ₚ[ℂ] ℂ := ⟨φ.toLinearMap, hφ_mono⟩
  have hkms : ∀ x : B.Alg, ω (star s₁ * x * s₁ + star s₂ * x * s₂) = (2 : ℂ) * ω x := by
    intro x
    have h := hφ_coarse x
    rw [pairCoarseMap_apply, map_smul, smul_eq_mul] at h
    have hm := congrArg ((2 : ℂ) * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul] at hm
    exact hm
  have hfaith := isFaithful_of_two_fold_kms h1 h2 hsum (B.gen_of_topClosure_eq_top hgen) ω hφ1 hkms
  let K : Submodule ℂ B.Alg := LinearMap.ker φ.toLinearMap
  have hK_closed : IsClosed (K : Set B.Alg) :=
    isClosed_eq φ.continuous continuous_const
  have hDir_le_K : B.Dir ≤ K := by
    refine hmin K hK_closed ?_ ?_ ?_
    · intro x hx
      change φ (s₁ * x * star s₁) = 0
      rw [← hφ_coarse, pairCoarseMap_apply, map_smul, map_add, smul_eq_mul]
      have ha : star s₁ * (s₁ * x * star s₁) * s₁ = x := by
        calc
          star s₁ * (s₁ * x * star s₁) * s₁ = (star s₁ * s₁) * x * (star s₁ * s₁) := by
            simp only [mul_assoc]
          _ = x := by rw [h1, one_mul, mul_one]
      have hb : star s₂ * (s₁ * x * star s₁) * s₂ = 0 := by
        calc
          star s₂ * (s₁ * x * star s₁) * s₂ = (star s₂ * s₁) * x * (star s₁ * s₂) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      have hx0 : φ x = 0 := hx
      rw [ha, hb, hx0, map_zero, add_zero, mul_zero]
    · intro x hx
      change φ (s₂ * x * star s₂) = 0
      rw [← hφ_coarse, pairCoarseMap_apply, map_smul, map_add, smul_eq_mul]
      have ha : star s₁ * (s₂ * x * star s₂) * s₁ = 0 := by
        calc
          star s₁ * (s₂ * x * star s₂) * s₁ = (star s₁ * s₂) * x * (star s₂ * s₁) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul, zero_mul]
      have hb : star s₂ * (s₂ * x * star s₂) * s₂ = x := by
        calc
          star s₂ * (s₂ * x * star s₂) * s₂ = (star s₂ * s₂) * x * (star s₂ * s₂) := by
            simp only [mul_assoc]
          _ = x := by rw [h2, one_mul, mul_one]
      have hx0 : φ x = 0 := hx
      rw [ha, hb, hx0, map_zero, zero_add, mul_zero]
    · intro a
      change φ (s₁ * a * star s₂) = 0
      rw [← hφ_coarse, pairCoarseMap_apply, map_smul, map_add, smul_eq_mul]
      have ha : star s₁ * (s₁ * a * star s₂) * s₁ = 0 := by
        calc
          star s₁ * (s₁ * a * star s₂) * s₁ = (star s₁ * s₁) * a * (star s₂ * s₁) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h21, mul_zero]
      have hb : star s₂ * (s₁ * a * star s₂) * s₂ = 0 := by
        calc
          star s₂ * (s₁ * a * star s₂) * s₂ = (star s₂ * s₁) * a * (star s₂ * s₂) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      rw [ha, hb, map_zero, add_zero, mul_zero]
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hpos⟩
    exact hfaith x hpos (hDir_le_K hx)
  · rintro rfl
    exact ⟨B.Dir.zero_mem, le_rfl⟩

private theorem eq_zero_of_mem_dir_of_nonneg {x : B.Alg} (hx : x ∈ B.Dir)
    (hpos : (0 : B.Alg) ≤ x) : x = 0 := by
  have hmem : x ∈ (B.Dir : Set B.Alg) ∩ { y : B.Alg | (0 : B.Alg) ≤ y } := ⟨hx, hpos⟩
  rw [B.acyclic, Set.mem_singleton_iff] at hmem
  exact hmem

private theorem left_mul_mem_dir {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hdir : ∀ x : B.Alg, x ∈ B.Dir ↔
      star s₁ * x * s₁ ∈ B.Dir ∧ star s₂ * x * s₂ ∈ B.Dir ∧ star s₂ * x * s₁ = 0)
    {x : B.Alg} (hx : x ∈ B.Dir) : s₁ * x * star s₁ ∈ B.Dir := by
  have h12 := pair_star_left_mul_right h1 h2 hsum
  have h21 := pair_star_right_mul_left h1 h2 hsum
  rw [hdir]
  refine ⟨?_, ?_, ?_⟩
  · have h : star s₁ * (s₁ * x * star s₁) * s₁ = x := by
      calc
        star s₁ * (s₁ * x * star s₁) * s₁ = (star s₁ * s₁) * x * (star s₁ * s₁) := by
          simp only [mul_assoc]
        _ = x := by rw [h1, one_mul, mul_one]
    rwa [h]
  · have h : star s₂ * (s₁ * x * star s₁) * s₂ = 0 := by
      calc
        star s₂ * (s₁ * x * star s₁) * s₂ = (star s₂ * s₁) * x * (star s₁ * s₂) := by
          simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul, zero_mul]
    rw [h]
    exact B.Dir.zero_mem
  · calc
      star s₂ * (s₁ * x * star s₁) * s₁ = (star s₂ * s₁) * x * (star s₁ * s₁) := by
        simp only [mul_assoc]
      _ = 0 := by rw [h21, zero_mul, zero_mul]

private theorem right_mul_mem_dir {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hdir : ∀ x : B.Alg, x ∈ B.Dir ↔
      star s₁ * x * s₁ ∈ B.Dir ∧ star s₂ * x * s₂ ∈ B.Dir ∧ star s₂ * x * s₁ = 0)
    {x : B.Alg} (hx : x ∈ B.Dir) : s₂ * x * star s₂ ∈ B.Dir := by
  have h12 := pair_star_left_mul_right h1 h2 hsum
  have h21 := pair_star_right_mul_left h1 h2 hsum
  rw [hdir]
  refine ⟨?_, ?_, ?_⟩
  · have h : star s₁ * (s₂ * x * star s₂) * s₁ = 0 := by
      calc
        star s₁ * (s₂ * x * star s₂) * s₁ = (star s₁ * s₂) * x * (star s₂ * s₁) := by
          simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul, zero_mul]
    rw [h]
    exact B.Dir.zero_mem
  · have h : star s₂ * (s₂ * x * star s₂) * s₂ = x := by
      calc
        star s₂ * (s₂ * x * star s₂) * s₂ = (star s₂ * s₂) * x * (star s₂ * s₂) := by
          simp only [mul_assoc]
        _ = x := by rw [h2, one_mul, mul_one]
    rwa [h]
  · calc
      star s₂ * (s₂ * x * star s₂) * s₁ = (star s₂ * s₂) * x * (star s₂ * s₁) := by
        simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero]

private theorem cross_mem_dir {s₁ s₂ : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hdir : ∀ x : B.Alg, x ∈ B.Dir ↔
      star s₁ * x * s₁ ∈ B.Dir ∧ star s₂ * x * s₂ ∈ B.Dir ∧ star s₂ * x * s₁ = 0)
    (a : B.Alg) : s₁ * a * star s₂ ∈ B.Dir := by
  have h21 := pair_star_right_mul_left h1 h2 hsum
  rw [hdir]
  refine ⟨?_, ?_, ?_⟩
  · have h : star s₁ * (s₁ * a * star s₂) * s₁ = 0 := by
      calc
        star s₁ * (s₁ * a * star s₂) * s₁ = (star s₁ * s₁) * a * (star s₂ * s₁) := by
          simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero]
    rw [h]
    exact B.Dir.zero_mem
  · have h : star s₂ * (s₁ * a * star s₂) * s₂ = 0 := by
      calc
        star s₂ * (s₁ * a * star s₂) * s₂ = (star s₂ * s₁) * a * (star s₂ * s₂) := by
          simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul, zero_mul]
    rw [h]
    exact B.Dir.zero_mem
  · calc
      star s₂ * (s₁ * a * star s₂) * s₁ = (star s₂ * s₁) * a * (star s₂ * s₁) := by
        simp only [mul_assoc]
      _ = 0 := by rw [h21, zero_mul, zero_mul]

/-- `B.Dir` generates `B.Alg` as a unital C⋆-algebra. -/
theorem generated :
    StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ (B.Dir : Set B.Alg)) = ⊤ := by
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, hgen, hdir, _⟩
  let A : StarSubalgebra ℂ B.Alg :=
    StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ (B.Dir : Set B.Alg))
  have hdir_le : ∀ x ∈ B.Dir, x ∈ A := fun x hx ↦
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ (B.Dir : Set B.Alg) hx)
  have he : s₁ * star s₂ ∈ A := hdir_le _ (by simpa using B.cross_mem_dir h1 h2 hsum hdir 1)
  have hes : s₂ * star s₁ ∈ A := by
    have h := star_mem he
    simpa [star_mul, star_star] using h
  have hp2 : s₂ * star s₂ ∈ A := by
    have h : (s₂ * star s₁) * (s₁ * star s₂) = s₂ * star s₂ := by
      calc
        (s₂ * star s₁) * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
        _ = s₂ * star s₂ := by rw [h1, mul_one]
    rw [← h]
    exact mul_mem hes he
  have hx1 : s₁ * s₁ * star s₂ ∈ A := hdir_le _ (B.cross_mem_dir h1 h2 hsum hdir s₁)
  have hx2 : s₁ * s₂ * star s₂ ∈ A := hdir_le _ (B.cross_mem_dir h1 h2 hsum hdir s₂)
  have hs1 : s₁ ∈ A := by
    have heq :
        (s₁ * s₁ * star s₂) * (s₂ * star s₁) + (s₁ * s₂ * star s₂) * (s₂ * star s₂) = s₁ := by
      calc
        (s₁ * s₁ * star s₂) * (s₂ * star s₁) + (s₁ * s₂ * star s₂) * (s₂ * star s₂)
          = s₁ * s₁ * (star s₂ * s₂) * star s₁ + s₁ * s₂ * (star s₂ * s₂) * star s₂ := by
              simp only [mul_assoc]
        _ = s₁ * (s₁ * star s₁ + s₂ * star s₂) := by
              rw [h2, mul_one, mul_add]
              simp only [mul_assoc, one_mul]
        _ = s₁ := by rw [hsum, mul_one]
    rw [← heq]
    exact add_mem (mul_mem hx1 hes) (mul_mem hx2 hp2)
  have hs2 : s₂ ∈ A := by
    have heq : (s₂ * star s₁) * (s₁ * s₁ * star s₂) * (s₂ * star s₁) +
        (s₂ * star s₁) * (s₁ * s₂ * star s₂) = s₂ := by
      calc
        (s₂ * star s₁) * (s₁ * s₁ * star s₂) * (s₂ * star s₁) +
            (s₂ * star s₁) * (s₁ * s₂ * star s₂)
          = s₂ * (star s₁ * s₁) * s₁ * (star s₂ * s₂) * star s₁ +
              s₂ * (star s₁ * s₁) * s₂ * star s₂ := by simp only [mul_assoc]
        _ = s₂ * (s₁ * star s₁ + s₂ * star s₂) := by
              rw [h1, h2, mul_one, mul_add]
              simp only [mul_assoc, mul_one]
        _ = s₂ := by rw [hsum, mul_one]
    rw [← heq]
    exact add_mem (mul_mem (mul_mem hes hx1) hes) (mul_mem hes hx2)
  have hadj : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ A := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact hs1
    · exact hs2
  have htop : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) ≤ A :=
    StarSubalgebra.topologicalClosure_minimal hadj (StarSubalgebra.isClosed_topologicalClosure _)
  rw [hgen] at htop
  exact top_unique htop

/-- `B.Alg` has trivial center `Z(B.Alg) = ℂ • 1`. -/
theorem trivial_center :
    ∀ z : B.Alg, (∀ x : B.Alg, z * x = x * z) → ∃ c : ℂ, z = c • (1 : B.Alg) := by
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, hgen, _, _⟩
  obtain ⟨g0, _, hg0_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hg01 : g0 1 = 1 := by simpa using hg0_one
  obtain ⟨ω, _, hω_coarse, hω_fix⟩ := exists_pairCoarseMap_invariant h1 h2 g0
  have hω1 : ω 1 = 1 := (hω_fix 1 (pairCoarseMap_one h1 h2)).trans hg01
  intro z hz_eq
  have hz : ∀ x : B.Alg, Commute z x := hz_eq
  refine ⟨ω z, ?_⟩
  let y : B.Alg := z - ω z • (1 : B.Alg)
  have hy_cent : ∀ x : B.Alg, Commute y x := fun x ↦
    (hz x).sub_left ((Commute.one_left x).smul_left _)
  have hy_vac : ω y = 0 := by simp [y, hω1]
  let φ : StrongDual ℂ B.Alg := ω.comp (ContinuousLinearMap.mul ℂ B.Alg y)
  have hφ_coarse : ∀ x : B.Alg, φ (pairCoarseMap s₁ s₂ x) = φ x := by
    intro x
    change ω (y * pairCoarseMap s₁ s₂ x) = ω (y * x)
    have hcomm : y * pairCoarseMap s₁ s₂ x = pairCoarseMap s₁ s₂ (y * x) := by
      rw [pairCoarseMap_apply, pairCoarseMap_apply, mul_smul_comm, mul_add]
      congr 1
      have hL : y * (star s₁ * x * s₁) = star s₁ * (y * x) * s₁ := by
        calc
          y * (star s₁ * x * s₁) = (y * star s₁) * x * s₁ := by simp only [mul_assoc]
          _ = (star s₁ * y) * x * s₁ := by rw [(hy_cent (star s₁)).eq]
          _ = star s₁ * (y * x) * s₁ := by simp only [mul_assoc]
      have hR : y * (star s₂ * x * s₂) = star s₂ * (y * x) * s₂ := by
        calc
          y * (star s₂ * x * s₂) = (y * star s₂) * x * s₂ := by simp only [mul_assoc]
          _ = (star s₂ * y) * x * s₂ := by rw [(hy_cent (star s₂)).eq]
          _ = star s₂ * (y * x) * s₂ := by simp only [mul_assoc]
      rw [hL, hR]
    rw [hcomm, hω_coarse]
  have hφ_zero : ∀ x : B.Alg, φ x = 0 := by
    intro x
    have heq := pairCoarseMap_invariant_eq_smul h1 h2 hsum hgen hφ_coarse hω_coarse hω1 x
    have hφ1 : φ 1 = 0 := by change ω (y * 1) = 0; rw [mul_one, hy_vac]
    rw [hφ1, zero_mul] at heq
    exact heq
  let a : B.Alg := star y * y
  have ha_vac : ω a = 0 := by
    have hφs : φ (star y) = 0 := hφ_zero (star y)
    change ω (y * star y) = 0 at hφs
    change ω (star y * y) = 0
    rwa [← (hy_cent (star y)).eq]
  have ha_cent : ∀ x : B.Alg, Commute a x := fun x ↦ by
    have hsy : Commute (star y) x := by
      change star y * x = x * star y
      have h := congrArg star (hy_cent (star x)).eq
      simpa [star_mul] using h.symm
    exact hsy.mul_left (hy_cent x)
  have ha_fix : pairCoarseMap s₁ s₂ a = a := by
    rw [pairCoarseMap_apply]
    have ht1 : star s₁ * a * s₁ = a := by
      rw [mul_assoc, (ha_cent s₁).eq, ← mul_assoc, h1, one_mul]
    have ht2 : star s₂ * a * s₂ = a := by
      rw [mul_assoc, (ha_cent s₂).eq, ← mul_assoc, h2, one_mul]
    rw [ht1, ht2, ← two_smul ℂ a, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have ha0 : a = 0 := by
    by_contra hne
    obtain ⟨g, _, hg_a⟩ := exists_dual_vector ℂ a (norm_ne_zero_iff.mpr hne)
    obtain ⟨ψ, _, hψ_coarse, hψ_fix⟩ := exists_pairCoarseMap_invariant h1 h2 g
    have hψ_a : ψ a = (‖a‖ : ℂ) := (hψ_fix a ha_fix).trans hg_a
    have hψ_smul := pairCoarseMap_invariant_eq_smul h1 h2 hsum hgen hψ_coarse hω_coarse hω1 a
    rw [ha_vac, mul_zero] at hψ_smul
    rw [hψ_smul] at hψ_a
    exact hne (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hψ_a.symm))
  have hy0 : y = 0 := by
    have hsq : ‖y‖ * ‖y‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self]
      change ‖a‖ = 0
      rw [ha0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
  exact sub_eq_zero.mp hy0

private theorem dir_mul_mem {x y : B.Alg} (hx : x ∈ B.Dir) (hy : y ∈ B.Dir) : x * y ∈ B.Dir := by
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, _, hdir, hmin⟩
  have h12 := pair_star_left_mul_right h1 h2 hsum
  have h21 := pair_star_right_mul_left h1 h2 hsum
  let S : Submodule ℂ B.Alg :=
    { carrier := { u : B.Alg | ∀ v ∈ B.Dir, u * v ∈ B.Dir }
      add_mem' := fun {a b} ha hb v hv ↦ by rw [add_mul]; exact B.Dir.add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ ↦ by rw [zero_mul]; exact B.Dir.zero_mem
      smul_mem' := fun c {a} ha v hv ↦ by rw [smul_mul_assoc]; exact B.Dir.smul_mem c (ha v hv) }
  have hS_closed : IsClosed (S : Set B.Alg) := by
    have heq : (S : Set B.Alg) = ⋂ v : B.Dir, { u : B.Alg | u * (v : B.Alg) ∈ B.Dir } := by
      ext u; simp [S]
    rw [heq]
    exact isClosed_iInter fun _ ↦ B.dir_closed.preimage (continuous_id.mul continuous_const)
  have hle : B.Dir ≤ S := by
    refine hmin S hS_closed ?_ ?_ ?_
    · intro u hu v hv
      have hv1 : star s₁ * v * s₁ ∈ B.Dir := ((hdir v).mp hv).1
      rw [hdir]
      refine ⟨?_, ?_, ?_⟩
      · have h : star s₁ * (s₁ * u * star s₁ * v) * s₁ = u * (star s₁ * v * s₁) := by
          calc
            star s₁ * (s₁ * u * star s₁ * v) * s₁ = (star s₁ * s₁) * (u * (star s₁ * v * s₁)) := by
              simp only [mul_assoc]
            _ = u * (star s₁ * v * s₁) := by rw [h1, one_mul]
        rw [h]; exact hu _ hv1
      · have h : star s₂ * (s₁ * u * star s₁ * v) * s₂ = 0 := by
          calc
            star s₂ * (s₁ * u * star s₁ * v) * s₂ = (star s₂ * s₁) * (u * star s₁ * v * s₂) := by
              simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul]
        rw [h]; exact B.Dir.zero_mem
      · calc
          star s₂ * (s₁ * u * star s₁ * v) * s₁ = (star s₂ * s₁) * (u * star s₁ * v * s₁) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul]
    · intro u hu v hv
      have hv2 : star s₂ * v * s₂ ∈ B.Dir := ((hdir v).mp hv).2.1
      have hv21 : star s₂ * v * s₁ = 0 := ((hdir v).mp hv).2.2
      rw [hdir]
      refine ⟨?_, ?_, ?_⟩
      · have h : star s₁ * (s₂ * u * star s₂ * v) * s₁ = 0 := by
          calc
            star s₁ * (s₂ * u * star s₂ * v) * s₁ = (star s₁ * s₂) * (u * star s₂ * v * s₁) := by
              simp only [mul_assoc]
            _ = 0 := by rw [h12, zero_mul]
        rw [h]; exact B.Dir.zero_mem
      · have h : star s₂ * (s₂ * u * star s₂ * v) * s₂ = u * (star s₂ * v * s₂) := by
          calc
            star s₂ * (s₂ * u * star s₂ * v) * s₂ = (star s₂ * s₂) * (u * (star s₂ * v * s₂)) := by
              simp only [mul_assoc]
            _ = u * (star s₂ * v * s₂) := by rw [h2, one_mul]
        rw [h]; exact hu _ hv2
      · calc
          star s₂ * (s₂ * u * star s₂ * v) * s₁ = (star s₂ * s₂) * u * (star s₂ * v * s₁) := by
            simp only [mul_assoc]
          _ = 0 := by rw [hv21, mul_zero]
    · intro a v hv
      have hv21 : star s₂ * v * s₁ = 0 := ((hdir v).mp hv).2.2
      rw [hdir]
      refine ⟨?_, ?_, ?_⟩
      · have h : star s₁ * (s₁ * a * star s₂ * v) * s₁ = 0 := by
          calc
            star s₁ * (s₁ * a * star s₂ * v) * s₁ = (star s₁ * s₁) * a * (star s₂ * v * s₁) := by
              simp only [mul_assoc]
            _ = 0 := by rw [hv21, mul_zero]
        rw [h]; exact B.Dir.zero_mem
      · have h : star s₂ * (s₁ * a * star s₂ * v) * s₂ = 0 := by
          calc
            star s₂ * (s₁ * a * star s₂ * v) * s₂ = (star s₂ * s₁) * (a * star s₂ * v * s₂) := by
              simp only [mul_assoc]
            _ = 0 := by rw [h21, zero_mul]
        rw [h]; exact B.Dir.zero_mem
      · calc
          star s₂ * (s₁ * a * star s₂ * v) * s₁ = (star s₂ * s₁) * (a * star s₂ * v * s₁) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul]
  exact hle hx y hy

/-- Antisymmetry `B.Dir ∩ star '' B.Dir = {0}`. -/
theorem dir_inter_star_eq_zero :
    (B.Dir : Set B.Alg) ∩ (star '' (B.Dir : Set B.Alg)) = {0} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, ⟨y, hy, rfl⟩⟩
    have hmul : y * star y ∈ B.Dir := B.dir_mul_mem hy hx
    have h0 : y * star y = 0 := B.eq_zero_of_mem_dir_of_nonneg hmul (mul_star_self_nonneg y)
    have h0' : star (star y) * star y = 0 := by rwa [star_star]
    have hn : ‖star y‖ * ‖star y‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0', norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  · rintro rfl
    exact ⟨B.Dir.zero_mem, ⟨0, B.Dir.zero_mem, star_zero B.Alg⟩⟩

/-- No nonzero self-adjoint element lies in `B.Dir`. -/
theorem dir_inter_isSelfAdjoint_eq_zero :
    (B.Dir : Set B.Alg) ∩ { x : B.Alg | IsSelfAdjoint x } = {0} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hsa⟩
    have hmem : x ∈ (B.Dir : Set B.Alg) ∩ (star '' (B.Dir : Set B.Alg)) :=
      ⟨hx, ⟨x, hx, hsa.star_eq⟩⟩
    rw [B.dir_inter_star_eq_zero, Set.mem_singleton_iff] at hmem
    exact hmem
  · rintro rfl
    exact ⟨B.Dir.zero_mem, IsSelfAdjoint.zero B.Alg⟩

/-- The unit `1` does not belong to `B.Dir`. -/
theorem one_not_mem_dir : (1 : B.Alg) ∉ B.Dir := by
  intro h1
  exact one_ne_zero (B.eq_zero_of_mem_dir_of_nonneg h1 zero_le_one)

/-- `flipAut` swaps `s₁ ↔ s₂` and `B.Dir ↔ star '' B.Dir`, while `signAut` negates `(s₁, s₂)` and
preserves `B.Dir`, with both automorphisms involutive and commuting. -/
theorem exists_klein4_dir_splitting :
    ∃ (s₁ s₂ : B.Alg) (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      flipAut s₁ = s₂ ∧ flipAut s₂ = s₁ ∧ (∀ x : B.Alg, flipAut (flipAut x) = x) ∧
      signAut s₁ = -s₁ ∧ signAut s₂ = -s₂ ∧ (∀ x : B.Alg, signAut (signAut x) = x) ∧
      (∀ x : B.Alg, flipAut (signAut x) = signAut (flipAut x)) ∧
      (∀ x : B.Alg, x ∈ B.Dir ↔ star (flipAut x) ∈ B.Dir) ∧
      (∀ x : B.Alg, x ∈ B.Dir ↔ signAut x ∈ B.Dir) ∧
      (∀ x : B.Alg, x ∈ B.Dir ↔
        star s₁ * x * s₁ ∈ B.Dir ∧ star s₂ * x * s₂ ∈ B.Dir ∧ star s₂ * x * s₁ = 0) ∧
      (∀ S : StarSubalgebra ℂ B.Alg, IsClosed (S : Set B.Alg) →
        s₁ ∈ S → s₂ ∈ S → ∀ x : B.Alg, x ∈ S) := by
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, hgen, hdir, hmin⟩
  have hgen' := B.gen_of_topClosure_eq_top hgen
  obtain ⟨flipAut, signAut, hflip1, hflip2, hflip_inv, hsign1, hsign2, hsign_inv, hcomm⟩ :=
    exists_cuntz_klein4_auts h1 h2 hsum hgen'
  have hflip_dir : ∀ x : B.Alg, x ∈ B.Dir ↔ star (flipAut x) ∈ B.Dir := by
    have himp : ∀ u ∈ B.Dir, star (flipAut u) ∈ B.Dir := by
      let S : Submodule ℂ B.Alg :=
        { carrier := { u : B.Alg | star (flipAut u) ∈ B.Dir }
          add_mem' := fun {a b} ha hb ↦ by
            change star (flipAut (a + b)) ∈ B.Dir
            rw [map_add, star_add]
            exact B.Dir.add_mem ha hb
          zero_mem' := by
            change star (flipAut 0) ∈ B.Dir
            rw [map_zero, star_zero]
            exact B.Dir.zero_mem
          smul_mem' := fun c {a} ha ↦ by
            change star (flipAut (c • a)) ∈ B.Dir
            rw [map_smul, star_smul]
            exact B.Dir.smul_mem (star c) ha }
      have hS_closed : IsClosed (S : Set B.Alg) :=
        B.dir_closed.preimage (continuous_star.comp (StarAlgEquiv.isometry flipAut).continuous)
      have hle : B.Dir ≤ S := by
        refine hmin S hS_closed ?_ ?_ ?_
        · intro u hu
          change star (flipAut (s₁ * u * star s₁)) ∈ B.Dir
          rw [map_mul, map_mul, map_star, hflip1, star_mul, star_mul, star_star, ← mul_assoc]
          exact B.right_mul_mem_dir h1 h2 hsum hdir hu
        · intro u hu
          change star (flipAut (s₂ * u * star s₂)) ∈ B.Dir
          rw [map_mul, map_mul, map_star, hflip2, star_mul, star_mul, star_star, ← mul_assoc]
          exact B.left_mul_mem_dir h1 h2 hsum hdir hu
        · intro a
          change star (flipAut (s₁ * a * star s₂)) ∈ B.Dir
          rw [map_mul, map_mul, map_star, hflip1, hflip2, star_mul, star_mul, star_star,
            ← mul_assoc]
          exact B.cross_mem_dir h1 h2 hsum hdir (star (flipAut a))
      exact fun u hu ↦ hle hu
    intro x
    exact ⟨himp x, fun h ↦ by have h2 := himp _ h; rwa [map_star, hflip_inv, star_star] at h2⟩
  have hsign_dir : ∀ x : B.Alg, x ∈ B.Dir ↔ signAut x ∈ B.Dir := by
    have himp : ∀ u ∈ B.Dir, signAut u ∈ B.Dir := by
      let S : Submodule ℂ B.Alg :=
        { carrier := { u : B.Alg | signAut u ∈ B.Dir }
          add_mem' := fun {a b} ha hb ↦ by
            change signAut (a + b) ∈ B.Dir; rw [map_add]; exact B.Dir.add_mem ha hb
          zero_mem' := by change signAut 0 ∈ B.Dir; rw [map_zero]; exact B.Dir.zero_mem
          smul_mem' := fun c {a} ha ↦ by
            change signAut (c • a) ∈ B.Dir; rw [map_smul]; exact B.Dir.smul_mem c ha }
      have hS_closed : IsClosed (S : Set B.Alg) :=
        B.dir_closed.preimage (StarAlgEquiv.isometry signAut).continuous
      have hle : B.Dir ≤ S := by
        refine hmin S hS_closed ?_ ?_ ?_
        · intro u hu
          change signAut (s₁ * u * star s₁) ∈ B.Dir
          rw [map_mul, map_mul, map_star, hsign1, star_neg, neg_mul, mul_neg, neg_mul, neg_neg]
          exact B.left_mul_mem_dir h1 h2 hsum hdir hu
        · intro u hu
          change signAut (s₂ * u * star s₂) ∈ B.Dir
          rw [map_mul, map_mul, map_star, hsign2, star_neg, neg_mul, mul_neg, neg_mul, neg_neg]
          exact B.right_mul_mem_dir h1 h2 hsum hdir hu
        · intro a
          change signAut (s₁ * a * star s₂) ∈ B.Dir
          rw [map_mul, map_mul, map_star, hsign1, hsign2, star_neg, neg_mul, mul_neg, neg_mul,
            neg_neg]
          exact B.cross_mem_dir h1 h2 hsum hdir (signAut a)
      exact fun u hu ↦ hle hu
    intro x
    exact ⟨himp x, fun h ↦ by have h2 := himp _ h; rwa [hsign_inv] at h2⟩
  exact ⟨s₁, s₂, flipAut, signAut, h1, h2, hsum, hflip1, hflip2, hflip_inv, hsign1, hsign2,
    hsign_inv, hcomm, hflip_dir, hsign_dir, hdir, hgen'⟩

/-- `B.Dir` contains nonzero elements. -/
theorem exists_nonzero_mem_dir : ∃ x : B.Alg, x ∈ B.Dir ∧ x ≠ 0 := by
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, _, hdir, _⟩
  refine ⟨s₁ * star s₂, by simpa using B.cross_mem_dir h1 h2 hsum hdir 1, ?_⟩
  intro h0
  have heq := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) h0
  simp only [mul_zero, zero_mul] at heq
  have hlhs : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
    calc
      star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by simp only [mul_assoc]
      _ = 1 := by rw [h1, h2, mul_one]
  rw [hlhs] at heq
  exact one_ne_zero heq

/-- Every `BoundedSystem` admits an involutive `Dir`-preserving automorphism with a nonzero odd
directed mode. -/
theorem exists_signAut_odd_mem_dir :
    ∃ (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (x : B.Alg),
      (∀ y : B.Alg, Φ (Φ y) = y) ∧ (∀ y : B.Alg, y ∈ B.Dir ↔ Φ y ∈ B.Dir) ∧
      x ∈ B.Dir ∧ x ≠ 0 ∧ Φ x = -x := by
  rcases B.exists_klein4_dir_splitting with
    ⟨s₁, s₂, _, signAut, h1, h2, hsum, _, _, _, hsign1, hsign2, hsign_inv, _, _, hsign_dir,
      hdir, _⟩
  refine ⟨signAut, s₁ * s₁ * star s₂, hsign_inv, hsign_dir, B.cross_mem_dir h1 h2 hsum hdir s₁,
    ?_, ?_⟩
  · intro h0
    have heq := congrArg (fun u : B.Alg ↦ star s₁ * (star s₁ * u * s₂)) h0
    simp only [mul_zero, zero_mul] at heq
    have hlhs : star s₁ * (star s₁ * (s₁ * s₁ * star s₂) * s₂) = 1 := by
      calc
        star s₁ * (star s₁ * (s₁ * s₁ * star s₂) * s₂)
          = star s₁ * ((star s₁ * s₁) * s₁ * (star s₂ * s₂)) := by simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one, h1, one_mul, h1]
    rw [hlhs] at heq
    exact one_ne_zero heq
  · rw [map_mul, map_mul, map_star, hsign1, hsign2, star_neg]
    simp

/-- `B.Alg` is non-commutative. -/
theorem exists_not_commute : ∃ x y : B.Alg, ¬ Commute x y := by
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, _, _, _⟩
  refine ⟨s₁, star s₁, ?_⟩
  intro hcomm
  have heq : s₁ * star s₁ = 1 := hcomm.eq.trans h1
  have h20 : s₂ * star s₂ = 0 := by
    rw [heq] at hsum
    exact add_eq_left.mp hsum
  have h10 : (1 : B.Alg) = 0 := by
    calc
      (1 : B.Alg) = (star s₂ * s₂) * (star s₂ * s₂) := by rw [h2, mul_one]
      _ = star s₂ * (s₂ * star s₂) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h20, mul_zero, zero_mul]
  exact one_ne_zero h10

/-- `B.Alg` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℂ B.Alg := by
  intro hfin
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, _, _, _⟩
  have h21 := pair_star_right_mul_left h1 h2 hsum
  let L : B.Alg →ₗ[ℂ] B.Alg := LinearMap.mulLeft ℂ s₁
  have hinj : Function.Injective L := by
    intro a b hab
    have h := congrArg (star s₁ * ·) hab
    change star s₁ * (s₁ * a) = star s₁ * (s₁ * b) at h
    simpa only [← mul_assoc, h1, one_mul] using h
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  rcases hsurj s₂ with ⟨y, hy⟩
  have h0 := congrArg (star s₂ * ·) hy
  change star s₂ * (s₁ * y) = star s₂ * s₂ at h0
  rw [← mul_assoc, h21, zero_mul, h2] at h0
  exact zero_ne_one h0

/-- No normalized tracial linear functional exists on `B.Alg`. -/
theorem not_exists_tracial_linearMap :
    ¬ ∃ f : B.Alg →ₗ[ℂ] ℂ, f 1 = 1 ∧ ∀ x y : B.Alg, f (x * y) = f (y * x) := by
  rintro ⟨f, hf1, htr⟩
  rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, _, _, _⟩
  have h1' : f (s₁ * star s₁) = 1 := by rw [htr, h1, hf1]
  have h2' : f (s₂ * star s₂) = 1 := by rw [htr, h2, hf1]
  have hadd : f (s₁ * star s₁) + f (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hf1]
  rw [h1', h2'] at hadd
  norm_num at hadd

/-- `B.Alg` cannot be `*-algebra`-isomorphic to any product `A₁ × A₂` of two nontrivial complex
algebras. -/
theorem not_nonempty_starAlgEquiv_prod
    {A₁ A₂ : Type*} [Ring A₁] [StarRing A₁] [Algebra ℂ A₁] [Nontrivial A₁]
    [Ring A₂] [StarRing A₂] [Algebra ℂ A₂] [Nontrivial A₂] :
    IsEmpty (B.Alg ≃⋆ₐ[ℂ] A₁ × A₂) := by
  refine ⟨fun e ↦ ?_⟩
  let z : B.Alg := e.symm ((1 : A₁), (0 : A₂))
  have hz_cent : ∀ x : B.Alg, Commute z x := by
    intro x
    apply e.injective
    change e (z * x) = e (x * z)
    rw [map_mul, map_mul, show e z = (1, 0) from e.apply_symm_apply _]
    ext <;> simp
  rcases B.trivial_center z (fun x ↦ (hz_cent x).eq) with ⟨c, hc⟩
  have hpair : ((1 : A₁), (0 : A₂)) = (c • (1 : A₁), c • (1 : A₂)) := by
    have h := congrArg e hc
    rw [e.apply_symm_apply, map_smul, map_one] at h
    exact h
  have h1 : (1 : A₁) = c • (1 : A₁) := congrArg Prod.fst hpair
  have h2 : (0 : A₂) = c • (1 : A₂) := congrArg Prod.snd hpair
  have hc0 : c = 0 := by
    by_contra hne
    have h1' : (1 : A₂) = 0 := by
      have hm := congrArg (c⁻¹ • ·) h2.symm
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hm
      exact hm
    exact one_ne_zero h1'
  rw [hc0, zero_smul] at h1
  exact one_ne_zero h1

/-- For `k ≥ 1`, `B.Alg` splits into `k` orthogonal isometries whose range projections partition `1`
and characterize `B.Dir` upper-triangularly. -/
theorem exists_k_fold_dir_isometries (k : ℕ) (hk : 1 ≤ k) :
    ∃ t : ℕ → B.Alg,
      (∀ i < k, star (t i) * t i = 1) ∧
      (∀ i < k, ∀ j < k, i ≠ j → star (t i) * t j = 0) ∧
      (∑ i ∈ Finset.range k, t i * star (t i) = 1) ∧
      (∀ x : B.Alg, x ∈ B.Dir ↔
        (∀ i < k, star (t i) * x * t i ∈ B.Dir) ∧
        (∀ i < k, ∀ j < k, j < i → star (t i) * x * t j = 0)) := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨fun _ ↦ 1, fun _ _ ↦ by simp, fun i hi j hj hne ↦ by omega, by simp, fun x ↦ ?_⟩
    constructor
    · intro hx; exact ⟨fun _ _ ↦ by simpa using hx, fun i hi j hj hji ↦ by omega⟩
    · rintro ⟨hd, _⟩; simpa using hd 0 (by omega)
  · rcases B.dir_recursive with ⟨s₁, s₂, h1, h2, hsum, _, hdir, _⟩
    have h12 := pair_star_left_mul_right h1 h2 hsum
    have h21 := pair_star_right_mul_left h1 h2 hsum
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
    induction m with
    | zero =>
      let t : ℕ → B.Alg := fun i ↦ if i = 0 then s₁ else s₂
      refine ⟨t, ?_, ?_, ?_, ?_⟩
      · intro i hi; interval_cases i <;> simp [t, h1, h2]
      · intro i hi j hj hne
        interval_cases i <;> interval_cases j
        · exact absurd rfl hne
        · simpa [t] using h12
        · simpa [t] using h21
        · exact absurd rfl hne
      · simp [t, Finset.sum_range_succ, hsum]
      · intro x
        rw [hdir]
        constructor
        · rintro ⟨hd1, hd2, hlow⟩
          refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
          · interval_cases i <;> simpa [t]
          · have hi1 : i = 1 := by omega
            have hj0 : j = 0 := by omega
            subst hi1; subst hj0
            simpa [t] using hlow
        · rintro ⟨hd, hl⟩
          exact ⟨by simpa [t] using hd 0 (by omega), by simpa [t] using hd 1 (by omega),
            by simpa [t] using hl 1 (by omega) 0 (by omega) (by omega)⟩
    | succ m ih =>
      rcases ih (by omega) (by omega) with ⟨t, hisom, horth, ht_sum, ht_dir⟩
      let n : ℕ := 2 + m
      let t' : ℕ → B.Alg := fun i ↦
        if i < n - 1 then t i
        else if i = n - 1 then t (n - 1) * s₁
        else t (n - 1) * s₂
      have ht'_lt : ∀ i, i < n - 1 → t' i = t i := fun i h ↦ by simp [t', h]
      have ht'_mid : t' (n - 1) = t (n - 1) * s₁ := by simp [t']
      have ht'_last : t' n = t (n - 1) * s₂ := by
        have hlt : ¬ (n < n - 1) := by omega
        have hne : n ≠ n - 1 := by omega
        simp [t', hlt, hne]
      have hsplit_sum :
          t' (n - 1) * star (t' (n - 1)) + t' n * star (t' n) = t (n - 1) * star (t (n - 1)) := by
        rw [ht'_mid, ht'_last, star_mul, star_mul]
        calc
          t (n - 1) * s₁ * (star s₁ * star (t (n - 1))) +
              t (n - 1) * s₂ * (star s₂ * star (t (n - 1)))
            = t (n - 1) * (s₁ * star s₁ + s₂ * star s₂) * star (t (n - 1)) := by
                simp only [mul_add, add_mul, mul_assoc]
          _ = t (n - 1) * star (t (n - 1)) := by rw [hsum, mul_one]
      refine ⟨t', ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hlt : i < n - 1
        · rw [ht'_lt i hlt]; exact hisom i (by omega)
        · by_cases heq : i = n - 1
          · rw [heq, ht'_mid, star_mul]
            calc
              star s₁ * star (t (n - 1)) * (t (n - 1) * s₁)
                = star s₁ * (star (t (n - 1)) * t (n - 1)) * s₁ := by simp only [mul_assoc]
              _ = 1 := by rw [hisom (n - 1) (by omega), mul_one, h1]
          · have hi_eq : i = n := by omega
            rw [hi_eq, ht'_last, star_mul]
            calc
              star s₂ * star (t (n - 1)) * (t (n - 1) * s₂)
                = star s₂ * (star (t (n - 1)) * t (n - 1)) * s₂ := by simp only [mul_assoc]
              _ = 1 := by rw [hisom (n - 1) (by omega), mul_one, h2]
      · intro i hi j hj hne
        by_cases hi1 : i < n - 1 <;> by_cases hj1 : j < n - 1
        · rw [ht'_lt i hi1, ht'_lt j hj1]; exact horth i (by omega) j (by omega) hne
        · by_cases hj2 : j = n - 1
          · rw [ht'_lt i hi1, hj2, ht'_mid, ← mul_assoc,
              horth i (by omega) (n - 1) (by omega) (by omega), zero_mul]
          · have hj_eq : j = n := by omega
            rw [ht'_lt i hi1, hj_eq, ht'_last, ← mul_assoc,
              horth i (by omega) (n - 1) (by omega) (by omega), zero_mul]
        · by_cases hi2 : i = n - 1
          · rw [hi2, ht'_mid, ht'_lt j hj1, star_mul, mul_assoc,
              horth (n - 1) (by omega) j (by omega) (by omega), mul_zero]
          · have hi_eq : i = n := by omega
            rw [hi_eq, ht'_last, ht'_lt j hj1, star_mul, mul_assoc,
              horth (n - 1) (by omega) j (by omega) (by omega), mul_zero]
        · by_cases hi2 : i = n - 1 <;> by_cases hj2 : j = n - 1
          · exact absurd (hi2.trans hj2.symm) hne
          · have hj_eq : j = n := by omega
            rw [hi2, ht'_mid, hj_eq, ht'_last, star_mul]
            calc
              star s₁ * star (t (n - 1)) * (t (n - 1) * s₂)
                = star s₁ * (star (t (n - 1)) * t (n - 1)) * s₂ := by simp only [mul_assoc]
              _ = 0 := by rw [hisom (n - 1) (by omega), mul_one, h12]
          · have hi_eq : i = n := by omega
            rw [hi_eq, ht'_last, hj2, ht'_mid, star_mul]
            calc
              star s₂ * star (t (n - 1)) * (t (n - 1) * s₁)
                = star s₂ * (star (t (n - 1)) * t (n - 1)) * s₁ := by simp only [mul_assoc]
              _ = 0 := by rw [hisom (n - 1) (by omega), mul_one, h21]
          · omega
      · have hrange : 2 + (m + 1) = (n - 1) + 2 := by omega
        have hrange_n : n = (n - 1) + 1 := by omega
        rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
        have hsub : ∑ i ∈ Finset.range (n - 1), t' i * star (t' i) =
            ∑ i ∈ Finset.range (n - 1), t i * star (t i) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [ht'_lt i (Finset.mem_range.mp hi)]
        rw [hsub, add_assoc]
        have hidx : (n - 1) + 1 = n := by omega
        rw [hidx, hsplit_sum, ← Finset.sum_range_succ, ← hrange_n]
        exact ht_sum
      · intro x
        rw [ht_dir x]
        constructor
        · rintro ⟨hdiag, hlow⟩
          have hlast := (hdir (star (t (n - 1)) * x * t (n - 1))).mp (hdiag (n - 1) (by omega))
          refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
          · by_cases hi1 : i < n - 1
            · rw [ht'_lt i hi1]; exact hdiag i (by omega)
            · by_cases hi2 : i = n - 1
              · rw [hi2, ht'_mid, star_mul]; simpa only [mul_assoc] using hlast.1
              · have hi_eq : i = n := by omega
                rw [hi_eq, ht'_last, star_mul]; simpa only [mul_assoc] using hlast.2.1
          · by_cases hi1 : i < n - 1
            · rw [ht'_lt i hi1, ht'_lt j (by omega)]; exact hlow i (by omega) j (by omega) hji
            · by_cases hj1 : j < n - 1
              · by_cases hi2 : i = n - 1
                · rw [hi2, ht'_mid, ht'_lt j hj1, star_mul]
                  calc
                    star s₁ * star (t (n - 1)) * x * t j
                      = star s₁ * (star (t (n - 1)) * x * t j) := by simp only [mul_assoc]
                    _ = 0 := by rw [hlow (n - 1) (by omega) j (by omega) (by omega), mul_zero]
                · have hi_eq : i = n := by omega
                  rw [hi_eq, ht'_last, ht'_lt j hj1, star_mul]
                  calc
                    star s₂ * star (t (n - 1)) * x * t j
                      = star s₂ * (star (t (n - 1)) * x * t j) := by simp only [mul_assoc]
                    _ = 0 := by rw [hlow (n - 1) (by omega) j (by omega) (by omega), mul_zero]
              · have hi_eq : i = n := by omega
                have hj_eq : j = n - 1 := by omega
                rw [hi_eq, ht'_last, hj_eq, ht'_mid, star_mul]
                simpa only [mul_assoc] using hlast.2.2
        · rintro ⟨hdiag', hlow'⟩
          refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
          · by_cases hi1 : i < n - 1
            · have h := hdiag' i (by omega); rwa [ht'_lt i hi1] at h
            · have hi_eq : i = n - 1 := by omega
              rw [hi_eq, hdir]
              have hd1 := hdiag' (n - 1) (by omega)
              have hd2 := hdiag' n (by omega)
              have h21' := hlow' n (by omega) (n - 1) (by omega) (by omega)
              rw [ht'_mid, star_mul] at hd1
              rw [ht'_last, star_mul] at hd2
              rw [ht'_last, ht'_mid, star_mul] at h21'
              exact ⟨by simpa only [mul_assoc] using hd1, by simpa only [mul_assoc] using hd2,
                by simpa only [mul_assoc] using h21'⟩
          · by_cases hi1 : i < n - 1
            · have h := hlow' i (by omega) j (by omega) hji
              rwa [ht'_lt i hi1, ht'_lt j (by omega)] at h
            · have hi_eq : i = n - 1 := by omega
              have hj1 : j < n - 1 := by omega
              have hl1 := hlow' (n - 1) (by omega) j (by omega) (by omega)
              have hl2 := hlow' n (by omega) j (by omega) (by omega)
              rw [ht'_mid, ht'_lt j hj1, star_mul] at hl1
              rw [ht'_last, ht'_lt j hj1, star_mul] at hl2
              rw [hi_eq]
              calc
                star (t (n - 1)) * x * t j
                  = (s₁ * star s₁ + s₂ * star s₂) * (star (t (n - 1)) * x * t j) := by
                      rw [hsum, one_mul]
                _ = s₁ * (star s₁ * star (t (n - 1)) * x * t j) +
                      s₂ * (star s₂ * star (t (n - 1)) * x * t j) := by
                      simp only [add_mul, mul_assoc]
                _ = 0 := by rw [hl1, hl2, mul_zero, mul_zero, add_zero]

/-- For `k ≥ 1`, `B.Dir` contains a nilpotent directed chain of index `k + 1` (`e ^ k ≠ 0` and
`e ^ (k + 1) = 0`). -/
theorem exists_nilpotent_chain_in_dir (k : ℕ) (hk : 1 ≤ k) :
    ∃ e : B.Alg, e ∈ B.Dir ∧ e ^ k ≠ 0 ∧ e ^ (k + 1) = 0 := by
  rcases B.exists_k_fold_dir_isometries (k + 1) (by omega) with ⟨t, hisom, horth, _, hdir⟩
  have hmem_unit : ∀ i j : ℕ, i < j → j < k + 1 → t i * star (t j) ∈ B.Dir := by
    intro i j hij hj
    rw [hdir]
    refine ⟨fun r hr ↦ ?_, fun r hr s hs hsr ↦ ?_⟩
    · have h0 : star (t r) * (t i * star (t j)) * t r = 0 := by
        by_cases hri : r = i
        · subst hri; rw [← mul_assoc, hisom r hr, one_mul, horth j hj r hr (by omega)]
        · rw [← mul_assoc, horth r hr i (by omega) hri, zero_mul, zero_mul]
      rw [h0]; exact B.Dir.zero_mem
    · by_cases hri : r = i
      · subst hri; rw [← mul_assoc, hisom r hr, one_mul, horth j hj s hs (by omega)]
      · rw [← mul_assoc, horth r hr i (by omega) hri, zero_mul, zero_mul]
  let e : B.Alg := ∑ i ∈ Finset.range k, t i * star (t (i + 1))
  have he_dir : e ∈ B.Dir :=
    B.Dir.sum_mem fun i hi ↦ hmem_unit i (i + 1) (Nat.lt_succ_self i)
      (by have := Finset.mem_range.mp hi; omega)
  have hpow : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      e ^ m = ∑ i ∈ Finset.range (k + 1 - m), t i * star (t (i + m)) := by
    intro m hm1 hmk
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [e]
      | succ m =>
        have ih' := ih (by omega) (by omega)
        rw [pow_succ, ih', Finset.sum_mul]
        have hstep : ∀ i ∈ Finset.range (k + 1 - (m + 1)),
            t i * star (t (i + (m + 1))) * e =
              if i < k + 1 - (m + 2) then t i * star (t (i + (m + 2))) else 0 := by
          intro i hi
          have hi_lt : i < k + 1 - (m + 1) := Finset.mem_range.mp hi
          change t i * star (t (i + (m + 1))) *
              ∑ j ∈ Finset.range k, t j * star (t (j + 1)) = _
          rw [Finset.mul_sum]
          by_cases hlt : i < k + 1 - (m + 2)
          · rw [ite_eq_left hlt, Finset.sum_eq_single (i + (m + 1))]
            · have hidx : i + (m + 1) + 1 = i + (m + 2) := by omega
              calc
                t i * star (t (i + (m + 1))) * (t (i + (m + 1)) * star (t (i + (m + 1) + 1)))
                  = t i * (star (t (i + (m + 1))) * t (i + (m + 1))) * star (t (i + (m + 2))) := by
                      rw [hidx]; simp only [mul_assoc]
                _ = t i * star (t (i + (m + 2))) := by
                      rw [hisom (i + (m + 1)) (by omega), mul_one]
            · intro j hj hne
              have hj_lt : j < k := Finset.mem_range.mp hj
              calc
                t i * star (t (i + (m + 1))) * (t j * star (t (j + 1)))
                  = t i * (star (t (i + (m + 1))) * t j) * star (t (j + 1)) := by
                      simp only [mul_assoc]
                _ = 0 := by
                      rw [horth (i + (m + 1)) (by omega) j (by omega) hne.symm, mul_zero, zero_mul]
            · intro hnot
              exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [ite_eq_right hlt]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj_lt : j < k := Finset.mem_range.mp hj
            calc
              t i * star (t (i + (m + 1))) * (t j * star (t (j + 1)))
                = t i * (star (t (i + (m + 1))) * t j) * star (t (j + 1)) := by
                    simp only [mul_assoc]
              _ = 0 := by
                    rw [horth (i + (m + 1)) (by omega) j (by omega) (by omega), mul_zero, zero_mul]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
        have hfilt : (Finset.range (k + 1 - (m + 1))).filter (fun i ↦ i < k + 1 - (m + 2)) =
            Finset.range (k + 1 - (m + 2)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
  have hek : e ^ k = t 0 * star (t k) := by
    have h := hpow k hk le_rfl
    have h1 : k + 1 - k = 1 := by omega
    rw [h1, Finset.sum_range_one, zero_add] at h
    exact h
  refine ⟨e, he_dir, ?_, ?_⟩
  · intro h0
    rw [hek] at h0
    have heq := congrArg (fun u : B.Alg ↦ star (t 0) * u * t k) h0
    simp only [mul_zero, zero_mul] at heq
    have hlhs : star (t 0) * (t 0 * star (t k)) * t k = 1 := by
      calc
        star (t 0) * (t 0 * star (t k)) * t k = (star (t 0) * t 0) * (star (t k) * t k) := by
          simp only [mul_assoc]
        _ = 1 := by rw [hisom 0 (by omega), hisom k (by omega), mul_one]
    rw [hlhs] at heq
    exact one_ne_zero heq
  · rw [pow_succ, hek]
    change t 0 * star (t k) * ∑ j ∈ Finset.range k, t j * star (t (j + 1)) = 0
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    calc
      t 0 * star (t k) * (t j * star (t (j + 1)))
        = t 0 * (star (t k) * t j) * star (t (j + 1)) := by simp only [mul_assoc]
      _ = 0 := by rw [horth k (by omega) j (by omega) (by omega), mul_zero, zero_mul]

end BoundedSystem
