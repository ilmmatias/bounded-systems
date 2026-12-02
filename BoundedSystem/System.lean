module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
This module defines the `BoundedSystem` structure directly from Axioms 1 to 5 and derives its core
algebraic consequences:

- Closed unital C⋆-algebra `Alg` (`Nontrivial`, `trivial_center`), closed directed-communication
  subspace `Dir` generating `Alg`, involutive commuting symmetries `flipAut` (`T`) and `signAut`
  (`C`), acyclicity (`∀ x ∈ Dir, 0 ≤ x → x = 0`), and recursive node-edge scale covariance
  (`dir_recursive`, making multiplicity indistinguishable from `1`).
- Multiplicative closure of `Dir`, antisymmetry `Dir ∩ star '' Dir = {0}`, `flipAut` reversal
  `x ∈ Dir ↔ star (flipAut x) ∈ Dir`, `signAut` invariance `x ∈ Dir ↔ signAut x ∈ Dir`, and the
  internal Klein-4 group with `ctAut = flipAut.trans signAut`.
- Structural no-go consequences showing every `BoundedSystem` is non-commutative,
  infinite-dimensional (`¬ FiniteDimensional ℂ B.Alg`), admits no faithful tracial linear
  functional, admits no direct product decomposition `B.Alg ≃⋆ₐ[ℂ] A₁ × A₂`, and splits into `k`
  isomorphic recursive copies for every `k ≥ 2`, embedding nilpotent directed chains of arbitrary
  length `k ≥ 1` inside `B.Dir`.
-/

@[expose] public section

open scoped ComplexOrder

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
  /-- Internal `ℤ₂` causal-reversal automorphism swapping `Dir` and `star '' Dir` (part of
  Axiom 3). -/
  flipAut : Alg ≃⋆ₐ[ℂ] Alg
  /-- Involution law for `flipAut`. -/
  flipAut_involutive : ∀ x, flipAut (flipAut x) = x
  /-- Internal `ℤ₂` flux-parity automorphism preserving `Dir` and commuting with `flipAut` (part of
  Axiom 3). -/
  signAut : Alg ≃⋆ₐ[ℂ] Alg
  /-- Involution law for `signAut`. -/
  signAut_involutive : ∀ x, signAut (signAut x) = x
  /-- Commutation of `flipAut` and `signAut` forming the internal Klein four-group. -/
  flipAut_signAut_comm : ∀ x, flipAut (signAut x) = signAut (flipAut x)
  /-- Trivial center ruling out distinguishable superselection sectors (Axioms 1 and 3). -/
  trivial_center : ∀ z : Alg, (∀ x : Alg, Commute z x) → ∃ c : ℂ, z = c • (1 : Alg)
  /-- `Alg` is internally generated as a unital C⋆-algebra by `Dir` (Axioms 1 and 4). -/
  generated : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ (Dir : Set Alg)) = ⊤
  /-- Acyclicity ruling out nonzero positive directed elements and closed cycles (Axiom 5). -/
  acyclic : ∀ x ∈ Dir, (0 : Alg) ≤ x → x = 0
  /-- Recursive node-edge scale covariance making multiplicity indistinguishable from `1` and
  defining `Dir` as the least closed subspace fixed by `Dir = s₁ Dir s₁* + s₂ Dir s₂* + s₁ Alg s₂*`
  (part of Axiom 3). -/
  dir_recursive :
    ∃ s₁ s₂ : Alg,
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      flipAut s₁ = s₂ ∧ signAut s₁ = -s₁ ∧ signAut s₂ = -s₂ ∧
      (∀ x : Alg, x ∈ Dir ↔
        star s₁ * x * s₁ ∈ Dir ∧ star s₂ * x * s₂ ∈ Dir ∧ star s₂ * x * s₁ = 0) ∧
      (∀ S : Submodule ℂ Alg, IsClosed (S : Set Alg) →
        (∀ x ∈ S, s₁ * x * star s₁ ∈ S) →
        (∀ x ∈ S, s₂ * x * star s₂ ∈ S) →
        (∀ a : Alg, s₁ * a * star s₂ ∈ S) →
        Dir ≤ S)

attribute [instance] BoundedSystem.cstar BoundedSystem.partialOrder
  BoundedSystem.starOrdered BoundedSystem.nontrivial

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Predicate asserting that `(s₁, s₂)` is a recursive node-edge splitting of `B`. -/
def IsRecursiveSplitting (s₁ s₂ : B.Alg) : Prop :=
  star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
  B.flipAut s₁ = s₂ ∧ B.signAut s₁ = -s₁ ∧ B.signAut s₂ = -s₂ ∧
  (∀ x : B.Alg, x ∈ B.Dir ↔
    star s₁ * x * s₁ ∈ B.Dir ∧ star s₂ * x * s₂ ∈ B.Dir ∧ star s₂ * x * s₁ = 0) ∧
  (∀ S : Submodule ℂ B.Alg, IsClosed (S : Set B.Alg) →
    (∀ x ∈ S, s₁ * x * star s₁ ∈ S) →
    (∀ x ∈ S, s₂ * x * star s₂ ∈ S) →
    (∀ a : B.Alg, s₁ * a * star s₂ ∈ S) →
    B.Dir ≤ S)

theorem exists_recursiveSplitting : ∃ s₁ s₂ : B.Alg, B.IsRecursiveSplitting s₁ s₂ :=
  B.dir_recursive

/-- Choice of first splitting isometry witnessing `B.dir_recursive`. -/
noncomputable def splitLeft : B.Alg :=
  Classical.choose B.dir_recursive

/-- Choice of second splitting isometry witnessing `B.dir_recursive`. -/
noncomputable def splitRight : B.Alg :=
  Classical.choose (Classical.choose_spec B.dir_recursive)

theorem isRecursiveSplitting_split : B.IsRecursiveSplitting B.splitLeft B.splitRight :=
  Classical.choose_spec (Classical.choose_spec B.dir_recursive)

/-- Symmetrized self-adjoint observable `f + star f` associated to `f : B.Alg`. -/
def symGenOf (f : B.Alg) : B.Alg :=
  f + star f

/-- Signed-flux self-adjoint observable `i • (f - star f)` associated to `f : B.Alg`. -/
def fluxGenOf (f : B.Alg) : B.Alg :=
  Complex.I • (f - star f)

theorem isSelfAdjoint_symGenOf (f : B.Alg) : IsSelfAdjoint (B.symGenOf f) := by
  change star (f + star f) = f + star f
  rw [star_add, star_star, add_comm]

theorem isSelfAdjoint_fluxGenOf (f : B.Alg) : IsSelfAdjoint (B.fluxGenOf f) := by
  change star (Complex.I • (f - star f)) = Complex.I • (f - star f)
  rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
    neg_sub]

theorem eq_half_symGenOf_sub_fluxGenOf (f : B.Alg) :
    f = ((2 : ℂ)⁻¹) • (B.symGenOf f - Complex.I • B.fluxGenOf f) := by
  rw [symGenOf, fluxGenOf, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  have h : (f + star f) + (f - star f) = (2 : ℂ) • f := by
    rw [two_smul]
    abel
  rw [h, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

/-- Combined `CT` automorphism `flipAut ∘ signAut` completing the internal Klein four-group. -/
def ctAut : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
  B.flipAut.trans B.signAut

@[simp]
theorem flipAut_flipAut (x : B.Alg) : B.flipAut (B.flipAut x) = x :=
  B.flipAut_involutive x

@[simp]
theorem signAut_signAut (x : B.Alg) : B.signAut (B.signAut x) = x :=
  B.signAut_involutive x

@[simp]
theorem ctAut_apply (x : B.Alg) : B.ctAut x = B.signAut (B.flipAut x) :=
  rfl

@[simp]
theorem ctAut_ctAut (x : B.Alg) : B.ctAut (B.ctAut x) = x := by
  rw [ctAut_apply, ctAut_apply, B.flipAut_signAut_comm, B.signAut_signAut, B.flipAut_flipAut]

theorem flipAut_ctAut (x : B.Alg) : B.flipAut (B.ctAut x) = B.signAut x := by
  rw [ctAut_apply, ← B.flipAut_signAut_comm, B.flipAut_flipAut]

theorem signAut_ctAut (x : B.Alg) : B.signAut (B.ctAut x) = B.flipAut x := by
  rw [ctAut_apply, B.signAut_signAut]

theorem flipAut_isometry : Isometry B.flipAut :=
  StarAlgEquiv.isometry B.flipAut

theorem flipAut_norm (x : B.Alg) : ‖B.flipAut x‖ = ‖x‖ :=
  StarAlgEquiv.norm_map B.flipAut x

theorem signAut_isometry : Isometry B.signAut :=
  StarAlgEquiv.isometry B.signAut

theorem signAut_norm (x : B.Alg) : ‖B.signAut x‖ = ‖x‖ :=
  StarAlgEquiv.norm_map B.signAut x

theorem ctAut_norm (x : B.Alg) : ‖B.ctAut x‖ = ‖x‖ :=
  StarAlgEquiv.norm_map B.ctAut x

section RecursiveSplitting

variable {B} {s₁ s₂ : B.Alg}

theorem IsRecursiveSplitting.star_left_mul_left (hs : B.IsRecursiveSplitting s₁ s₂) :
    star s₁ * s₁ = 1 :=
  hs.1

theorem IsRecursiveSplitting.star_right_mul_right (hs : B.IsRecursiveSplitting s₁ s₂) :
    star s₂ * s₂ = 1 :=
  hs.2.1

theorem IsRecursiveSplitting.range_add (hs : B.IsRecursiveSplitting s₁ s₂) :
    s₁ * star s₁ + s₂ * star s₂ = 1 :=
  hs.2.2.1

theorem IsRecursiveSplitting.flipAut_left (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.flipAut s₁ = s₂ :=
  hs.2.2.2.1

theorem IsRecursiveSplitting.flipAut_right (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.flipAut s₂ = s₁ := by
  rw [← hs.flipAut_left, B.flipAut_flipAut]

theorem IsRecursiveSplitting.signAut_left (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.signAut s₁ = -s₁ :=
  hs.2.2.2.2.1

theorem IsRecursiveSplitting.signAut_right (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.signAut s₂ = -s₂ :=
  hs.2.2.2.2.2.1

theorem IsRecursiveSplitting.mem_dir_iff (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    x ∈ B.Dir ↔ star s₁ * x * s₁ ∈ B.Dir ∧ star s₂ * x * s₂ ∈ B.Dir ∧ star s₂ * x * s₁ = 0 :=
  hs.2.2.2.2.2.2.1 x

private theorem IsRecursiveSplitting.dir_le (hs : B.IsRecursiveSplitting s₁ s₂)
    (S : Submodule ℂ B.Alg) (hS : IsClosed (S : Set B.Alg))
    (h1 : ∀ x ∈ S, s₁ * x * star s₁ ∈ S) (h2 : ∀ x ∈ S, s₂ * x * star s₂ ∈ S)
    (h12 : ∀ a : B.Alg, s₁ * a * star s₂ ∈ S) :
    B.Dir ≤ S :=
  hs.2.2.2.2.2.2.2 S hS h1 h2 h12

/-- Orthogonality `star s₁ * s₂ = 0` of any recursive splitting pair `(s₁, s₂)`. -/
theorem IsRecursiveSplitting.star_left_mul_right (hs : B.IsRecursiveSplitting s₁ s₂) :
    star s₁ * s₂ = 0 := by
  have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hs.range_add
  rw [mul_one, mul_add, add_mul] at h
  have h1 : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
    rw [← mul_assoc (star s₁) s₁ (star s₁), hs.star_left_mul_left, one_mul]
  have h2 : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
    rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂,
      hs.star_right_mul_right, mul_one]
  rw [h1, h2] at h
  exact add_eq_left.mp h

/-- Orthogonality `star s₂ * s₁ = 0` of any recursive splitting pair `(s₁, s₂)`. -/
theorem IsRecursiveSplitting.star_right_mul_left (hs : B.IsRecursiveSplitting s₁ s₂) :
    star s₂ * s₁ = 0 := by
  have h := congrArg star hs.star_left_mul_right
  simpa [star_mul] using h

theorem IsRecursiveSplitting.left_ne_zero (hs : B.IsRecursiveSplitting s₁ s₂) : s₁ ≠ 0 := by
  intro h0
  have h1 := hs.star_left_mul_left
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

theorem IsRecursiveSplitting.right_ne_zero (hs : B.IsRecursiveSplitting s₁ s₂) : s₂ ≠ 0 := by
  intro h0
  have h1 := hs.star_right_mul_right
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

theorem IsRecursiveSplitting.norm_left (hs : B.IsRecursiveSplitting s₁ s₂) : ‖s₁‖ = 1 := by
  have hsq : ‖s₁‖ * ‖s₁‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, hs.star_left_mul_left, norm_one]
  nlinarith [norm_nonneg s₁]

theorem IsRecursiveSplitting.norm_right (hs : B.IsRecursiveSplitting s₁ s₂) : ‖s₂‖ = 1 := by
  have hsq : ‖s₂‖ * ‖s₂‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, hs.star_right_mul_right, norm_one]
  nlinarith [norm_nonneg s₂]

theorem IsRecursiveSplitting.left_mul_mem_dir (hs : B.IsRecursiveSplitting s₁ s₂)
    {x : B.Alg} (hx : x ∈ B.Dir) :
    s₁ * x * star s₁ ∈ B.Dir := by
  rw [hs.mem_dir_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h : star s₁ * (s₁ * x * star s₁) * s₁ = x := by
      calc
        star s₁ * (s₁ * x * star s₁) * s₁
          = (star s₁ * s₁) * x * (star s₁ * s₁) := by simp only [mul_assoc]
        _ = x := by rw [hs.star_left_mul_left, one_mul, mul_one]
    rwa [h]
  · have h : star s₂ * (s₁ * x * star s₁) * s₂ = 0 := by
      calc
        star s₂ * (s₁ * x * star s₁) * s₂
          = (star s₂ * s₁) * x * (star s₁ * s₂) := by simp only [mul_assoc]
        _ = 0 := by rw [hs.star_right_mul_left, zero_mul, zero_mul]
    rw [h]
    exact B.Dir.zero_mem
  · calc
      star s₂ * (s₁ * x * star s₁) * s₁
        = (star s₂ * s₁) * x * (star s₁ * s₁) := by simp only [mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, zero_mul, zero_mul]

theorem IsRecursiveSplitting.right_mul_mem_dir (hs : B.IsRecursiveSplitting s₁ s₂)
    {x : B.Alg} (hx : x ∈ B.Dir) :
    s₂ * x * star s₂ ∈ B.Dir := by
  rw [hs.mem_dir_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h : star s₁ * (s₂ * x * star s₂) * s₁ = 0 := by
      calc
        star s₁ * (s₂ * x * star s₂) * s₁
          = (star s₁ * s₂) * x * (star s₂ * s₁) := by simp only [mul_assoc]
        _ = 0 := by rw [hs.star_left_mul_right, zero_mul, zero_mul]
    rw [h]
    exact B.Dir.zero_mem
  · have h : star s₂ * (s₂ * x * star s₂) * s₂ = x := by
      calc
        star s₂ * (s₂ * x * star s₂) * s₂
          = (star s₂ * s₂) * x * (star s₂ * s₂) := by simp only [mul_assoc]
        _ = x := by rw [hs.star_right_mul_right, one_mul, mul_one]
    rwa [h]
  · calc
      star s₂ * (s₂ * x * star s₂) * s₁
        = (star s₂ * s₂) * x * (star s₂ * s₁) := by simp only [mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero]

theorem IsRecursiveSplitting.cross_mem_dir (hs : B.IsRecursiveSplitting s₁ s₂) (a : B.Alg) :
    s₁ * a * star s₂ ∈ B.Dir := by
  rw [hs.mem_dir_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h : star s₁ * (s₁ * a * star s₂) * s₁ = 0 := by
      calc
        star s₁ * (s₁ * a * star s₂) * s₁
          = (star s₁ * s₁) * a * (star s₂ * s₁) := by simp only [mul_assoc]
        _ = 0 := by rw [hs.star_right_mul_left, mul_zero]
    rw [h]
    exact B.Dir.zero_mem
  · have h : star s₂ * (s₁ * a * star s₂) * s₂ = 0 := by
      calc
        star s₂ * (s₁ * a * star s₂) * s₂
          = (star s₂ * s₁) * a * (star s₂ * s₂) := by simp only [mul_assoc]
        _ = 0 := by rw [hs.star_right_mul_left, zero_mul, zero_mul]
    rw [h]
    exact B.Dir.zero_mem
  · calc
      star s₂ * (s₁ * a * star s₂) * s₁
        = (star s₂ * s₁) * a * (star s₂ * s₁) := by simp only [mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, zero_mul, zero_mul]

/-- Unique `2 × 2` block decomposition of any `x : B.Alg` in a recursive splitting `(s₁, s₂)`. -/
theorem IsRecursiveSplitting.block_decomp (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    x = s₁ * (star s₁ * x * s₁) * star s₁ + s₂ * (star s₂ * x * s₂) * star s₂ +
      s₁ * (star s₁ * x * s₂) * star s₂ + s₂ * (star s₂ * x * s₁) * star s₁ := by
  calc
    x = (1 : B.Alg) * x * 1 := by rw [one_mul, mul_one]
    _ = (s₁ * star s₁ + s₂ * star s₂) * x * (s₁ * star s₁ + s₂ * star s₂) := by rw [hs.range_add]
    _ = s₁ * (star s₁ * x * s₁) * star s₁ + s₂ * (star s₂ * x * s₂) * star s₂ +
          s₁ * (star s₁ * x * s₂) * star s₂ + s₂ * (star s₂ * x * s₁) * star s₁ := by
        simp only [add_mul, mul_add, mul_assoc]
        abel

/-- Upper-triangular decomposition of any `x ∈ B.Dir` in a recursive splitting `(s₁, s₂)`. -/
theorem IsRecursiveSplitting.dir_block_decomp (hs : B.IsRecursiveSplitting s₁ s₂)
    {x : B.Alg} (hx : x ∈ B.Dir) :
    x = s₁ * (star s₁ * x * s₁) * star s₁ + s₂ * (star s₂ * x * s₂) * star s₂ +
      s₁ * (star s₁ * x * s₂) * star s₂ := by
  have h0 : star s₂ * x * s₁ = 0 := ((hs.mem_dir_iff x).mp hx).2.2
  have hb := hs.block_decomp x
  rw [h0, mul_zero, zero_mul, add_zero] at hb
  exact hb

end RecursiveSplitting

/-- Multiplicative closure of `B.Dir` derived from the recursive fixed-point principle. -/
theorem dir_mul_mem {x y : B.Alg} (hx : x ∈ B.Dir) (hy : y ∈ B.Dir) : x * y ∈ B.Dir := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  let S : Submodule ℂ B.Alg :=
    { carrier := { u : B.Alg | ∀ v ∈ B.Dir, u * v ∈ B.Dir }
      add_mem' := fun {a b} ha hb v hv ↦ by
        rw [add_mul]
        exact B.Dir.add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ ↦ by
        rw [zero_mul]
        exact B.Dir.zero_mem
      smul_mem' := fun c {a} ha v hv ↦ by
        rw [smul_mul_assoc]
        exact B.Dir.smul_mem c (ha v hv) }
  have hS_closed : IsClosed (S : Set B.Alg) := by
    have heq : (S : Set B.Alg) = ⋂ v : B.Dir, { u : B.Alg | u * (v : B.Alg) ∈ B.Dir } := by
      ext u
      simp [S]
    rw [heq]
    refine isClosed_iInter fun v ↦ ?_
    exact B.dir_closed.preimage (continuous_id.mul continuous_const)
  have hle : B.Dir ≤ S := by
    refine hs.dir_le S hS_closed ?_ ?_ ?_
    · intro u hu v hv
      have hv1 : star s₁ * v * s₁ ∈ B.Dir := ((hs.mem_dir_iff v).mp hv).1
      rw [hs.mem_dir_iff]
      refine ⟨?_, ?_, ?_⟩
      · have h : star s₁ * (s₁ * u * star s₁ * v) * s₁ = u * (star s₁ * v * s₁) := by
          calc
            star s₁ * (s₁ * u * star s₁ * v) * s₁
              = (star s₁ * s₁) * (u * (star s₁ * v * s₁)) := by simp only [mul_assoc]
            _ = u * (star s₁ * v * s₁) := by rw [hs.star_left_mul_left, one_mul]
        rw [h]
        exact hu _ hv1
      · have h : star s₂ * (s₁ * u * star s₁ * v) * s₂ = 0 := by
          calc
            star s₂ * (s₁ * u * star s₁ * v) * s₂
              = (star s₂ * s₁) * (u * star s₁ * v * s₂) := by simp only [mul_assoc]
            _ = 0 := by rw [hs.star_right_mul_left, zero_mul]
        rw [h]
        exact B.Dir.zero_mem
      · calc
          star s₂ * (s₁ * u * star s₁ * v) * s₁
            = (star s₂ * s₁) * (u * star s₁ * v * s₁) := by simp only [mul_assoc]
          _ = 0 := by rw [hs.star_right_mul_left, zero_mul]
    · intro u hu v hv
      have hv2 : star s₂ * v * s₂ ∈ B.Dir := ((hs.mem_dir_iff v).mp hv).2.1
      have hv21 : star s₂ * v * s₁ = 0 := ((hs.mem_dir_iff v).mp hv).2.2
      rw [hs.mem_dir_iff]
      refine ⟨?_, ?_, ?_⟩
      · have h : star s₁ * (s₂ * u * star s₂ * v) * s₁ = 0 := by
          calc
            star s₁ * (s₂ * u * star s₂ * v) * s₁
              = (star s₁ * s₂) * (u * star s₂ * v * s₁) := by simp only [mul_assoc]
            _ = 0 := by rw [hs.star_left_mul_right, zero_mul]
        rw [h]
        exact B.Dir.zero_mem
      · have h : star s₂ * (s₂ * u * star s₂ * v) * s₂ = u * (star s₂ * v * s₂) := by
          calc
            star s₂ * (s₂ * u * star s₂ * v) * s₂
              = (star s₂ * s₂) * (u * (star s₂ * v * s₂)) := by simp only [mul_assoc]
            _ = u * (star s₂ * v * s₂) := by rw [hs.star_right_mul_right, one_mul]
        rw [h]
        exact hu _ hv2
      · calc
          star s₂ * (s₂ * u * star s₂ * v) * s₁
            = (star s₂ * s₂) * u * (star s₂ * v * s₁) := by simp only [mul_assoc]
          _ = 0 := by rw [hv21, mul_zero]
    · intro a v hv
      have hv21 : star s₂ * v * s₁ = 0 := ((hs.mem_dir_iff v).mp hv).2.2
      rw [hs.mem_dir_iff]
      refine ⟨?_, ?_, ?_⟩
      · have h : star s₁ * (s₁ * a * star s₂ * v) * s₁ = 0 := by
          calc
            star s₁ * (s₁ * a * star s₂ * v) * s₁
              = (star s₁ * s₁) * a * (star s₂ * v * s₁) := by simp only [mul_assoc]
            _ = 0 := by rw [hv21, mul_zero]
        rw [h]
        exact B.Dir.zero_mem
      · have h : star s₂ * (s₁ * a * star s₂ * v) * s₂ = 0 := by
          calc
            star s₂ * (s₁ * a * star s₂ * v) * s₂
              = (star s₂ * s₁) * (a * star s₂ * v * s₂) := by simp only [mul_assoc]
            _ = 0 := by rw [hs.star_right_mul_left, zero_mul]
        rw [h]
        exact B.Dir.zero_mem
      · calc
          star s₂ * (s₁ * a * star s₂ * v) * s₁
            = (star s₂ * s₁) * (a * star s₂ * v * s₁) := by simp only [mul_assoc]
          _ = 0 := by rw [hs.star_right_mul_left, zero_mul]
  exact hle hx y hy

/-- Positive powers of elements in `B.Dir` remain in `B.Dir`. -/
theorem dir_pow_mem {x : B.Alg} (hx : x ∈ B.Dir) {k : ℕ} (hk : 0 < k) : x ^ k ∈ B.Dir := by
  cases k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k =>
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ]
      exact B.dir_mul_mem (ih (Nat.succ_pos k)) hx

/-- Antisymmetry `B.Dir ∩ star '' B.Dir = {0}` derived from `B.acyclic` and `B.dir_mul_mem`. -/
theorem dir_inter_star_eq_zero {x : B.Alg} (hx : x ∈ B.Dir) (hstar : star x ∈ B.Dir) :
    x = 0 := by
  have hmul : star x * x ∈ B.Dir := B.dir_mul_mem hstar hx
  have h0 : star x * x = 0 := B.acyclic _ hmul (star_mul_self_nonneg x)
  have hn : ‖x‖ * ‖x‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)

/-- The unit `1` does not belong to `B.Dir`. -/
theorem one_not_mem_dir : (1 : B.Alg) ∉ B.Dir := by
  intro h1
  have h0 : (1 : B.Alg) = 0 := B.acyclic 1 h1 zero_le_one
  exact one_ne_zero h0

/-- No nonzero self-adjoint element lies in `B.Dir`. -/
theorem eq_zero_of_mem_dir_of_isSelfAdjoint {x : B.Alg} (hx : x ∈ B.Dir)
    (hsa : IsSelfAdjoint x) : x = 0 :=
  B.dir_inter_star_eq_zero hx (by rwa [hsa.star_eq])

/-- `B.flipAut` swaps `B.Dir` onto `star '' B.Dir`. -/
theorem flipAut_mem_dir_iff (x : B.Alg) :
    x ∈ B.Dir ↔ star (B.flipAut x) ∈ B.Dir := by
  have himp : ∀ u ∈ B.Dir, star (B.flipAut u) ∈ B.Dir := by
    rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
    let S : Submodule ℂ B.Alg :=
      { carrier := { u : B.Alg | star (B.flipAut u) ∈ B.Dir }
        add_mem' := fun {a b} ha hb ↦ by
          change star (B.flipAut (a + b)) ∈ B.Dir
          rw [map_add, star_add]
          exact B.Dir.add_mem ha hb
        zero_mem' := by
          change star (B.flipAut 0) ∈ B.Dir
          rw [map_zero, star_zero]
          exact B.Dir.zero_mem
        smul_mem' := fun c {a} ha ↦ by
          change star (B.flipAut (c • a)) ∈ B.Dir
          rw [map_smul, star_smul]
          exact B.Dir.smul_mem (star c) ha }
    have hS_closed : IsClosed (S : Set B.Alg) :=
      B.dir_closed.preimage (continuous_star.comp B.flipAut_isometry.continuous)
    have hle : B.Dir ≤ S := by
      refine hs.dir_le S hS_closed ?_ ?_ ?_
      · intro u hu
        change star (B.flipAut (s₁ * u * star s₁)) ∈ B.Dir
        rw [map_mul, map_mul, map_star, hs.flipAut_left, star_mul, star_mul, star_star, ← mul_assoc]
        exact hs.right_mul_mem_dir hu
      · intro u hu
        change star (B.flipAut (s₂ * u * star s₂)) ∈ B.Dir
        rw [map_mul, map_mul, map_star, hs.flipAut_right, star_mul, star_mul, star_star,
          ← mul_assoc]
        exact hs.left_mul_mem_dir hu
      · intro a
        change star (B.flipAut (s₁ * a * star s₂)) ∈ B.Dir
        rw [map_mul, map_mul, map_star, hs.flipAut_left, hs.flipAut_right, star_mul, star_mul,
          star_star, ← mul_assoc]
        exact hs.cross_mem_dir (star (B.flipAut a))
    exact fun u hu ↦ hle hu
  constructor
  · exact himp x
  · intro h
    have h2 := himp _ h
    rwa [map_star, B.flipAut_flipAut, star_star] at h2

/-- `B.signAut` preserves `B.Dir`. -/
theorem signAut_mem_dir_iff (x : B.Alg) :
    x ∈ B.Dir ↔ B.signAut x ∈ B.Dir := by
  have himp : ∀ u ∈ B.Dir, B.signAut u ∈ B.Dir := by
    rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
    let S : Submodule ℂ B.Alg :=
      { carrier := { u : B.Alg | B.signAut u ∈ B.Dir }
        add_mem' := fun {a b} ha hb ↦ by
          change B.signAut (a + b) ∈ B.Dir
          rw [map_add]
          exact B.Dir.add_mem ha hb
        zero_mem' := by
          change B.signAut 0 ∈ B.Dir
          rw [map_zero]
          exact B.Dir.zero_mem
        smul_mem' := fun c {a} ha ↦ by
          change B.signAut (c • a) ∈ B.Dir
          rw [map_smul]
          exact B.Dir.smul_mem c ha }
    have hS_closed : IsClosed (S : Set B.Alg) :=
      B.dir_closed.preimage B.signAut_isometry.continuous
    have hle : B.Dir ≤ S := by
      refine hs.dir_le S hS_closed ?_ ?_ ?_
      · intro u hu
        change B.signAut (s₁ * u * star s₁) ∈ B.Dir
        rw [map_mul, map_mul, map_star, hs.signAut_left, star_neg, neg_mul, mul_neg, neg_mul,
          neg_neg]
        exact hs.left_mul_mem_dir hu
      · intro u hu
        change B.signAut (s₂ * u * star s₂) ∈ B.Dir
        rw [map_mul, map_mul, map_star, hs.signAut_right, star_neg, neg_mul, mul_neg, neg_mul,
          neg_neg]
        exact hs.right_mul_mem_dir hu
      · intro a
        change B.signAut (s₁ * a * star s₂) ∈ B.Dir
        rw [map_mul, map_mul, map_star, hs.signAut_left, hs.signAut_right, star_neg, neg_mul,
          mul_neg, neg_mul, neg_neg]
        exact hs.cross_mem_dir (B.signAut a)
    exact fun u hu ↦ hle hu
  constructor
  · exact himp x
  · intro h
    have h2 := himp _ h
    rwa [B.signAut_signAut] at h2

/-- `B.ctAut` swaps `B.Dir` onto `star '' B.Dir`. -/
theorem ctAut_mem_dir_iff (x : B.Alg) :
    x ∈ B.Dir ↔ star (B.ctAut x) ∈ B.Dir := by
  rw [B.flipAut_mem_dir_iff x, B.signAut_mem_dir_iff (star (B.flipAut x)), map_star, ctAut_apply]

/-- `B.Dir` contains nonzero elements (for example `s₁ * star s₂`). -/
theorem exists_nonzero_mem_dir : ∃ x : B.Alg, x ∈ B.Dir ∧ x ≠ 0 := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  refine ⟨s₁ * star s₂, by simpa using hs.cross_mem_dir 1, ?_⟩
  intro h0
  have h1 := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) h0
  simp only [mul_zero, zero_mul] at h1
  have hlhs : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
    calc
      star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by simp only [mul_assoc]
      _ = 1 := by rw [hs.star_left_mul_left, hs.star_right_mul_right, mul_one]
  rw [hlhs] at h1
  exact one_ne_zero h1

/-- `B.signAut` acts non-trivially on `B.Dir`, yielding a nonzero `signAut`-odd directed element. -/
theorem exists_signAut_odd_mem_dir :
    ∃ x : B.Alg, x ∈ B.Dir ∧ x ≠ 0 ∧ B.signAut x = -x := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  refine ⟨s₁ * s₁ * star s₂, hs.cross_mem_dir s₁, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun u : B.Alg ↦ star s₁ * (star s₁ * u * s₂)) h0
    simp only [mul_zero, zero_mul] at h1
    have hlhs : star s₁ * (star s₁ * (s₁ * s₁ * star s₂) * s₂) = 1 := by
      calc
        star s₁ * (star s₁ * (s₁ * s₁ * star s₂) * s₂)
          = star s₁ * ((star s₁ * s₁) * s₁ * (star s₂ * s₂)) := by simp only [mul_assoc]
        _ = 1 := by
            rw [hs.star_right_mul_right, mul_one, hs.star_left_mul_left, one_mul,
              hs.star_left_mul_left]
    rw [hlhs] at h1
    exact one_ne_zero h1
  · rw [map_mul, map_mul, map_star, hs.signAut_left, hs.signAut_right, star_neg]
    simp

/-- Every `BoundedSystem` algebra `B.Alg` is non-commutative. -/
theorem exists_not_commute : ∃ x y : B.Alg, ¬ Commute x y := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  refine ⟨s₁, star s₁, ?_⟩
  intro hcomm
  have heq : s₁ * star s₁ = 1 := hcomm.eq.trans hs.star_left_mul_left
  have h2 : s₂ * star s₂ = 0 := by
    have hsum := hs.range_add
    rw [heq] at hsum
    exact add_eq_left.mp hsum
  have h1 : (1 : B.Alg) = 0 := by
    calc
      (1 : B.Alg) = (star s₂ * s₂) * (star s₂ * s₂) := by rw [hs.star_right_mul_right, mul_one]
      _ = star s₂ * (s₂ * star s₂) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h2, mul_zero, zero_mul]
  exact one_ne_zero h1

/-- Every `BoundedSystem` algebra `B.Alg` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℂ B.Alg := by
  intro hfin
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  let L : B.Alg →ₗ[ℂ] B.Alg := LinearMap.mulLeft ℂ s₁
  have hinj : Function.Injective L := by
    intro a b hab
    have h := congrArg (star s₁ * ·) hab
    change star s₁ * (s₁ * a) = star s₁ * (s₁ * b) at h
    simpa only [← mul_assoc, hs.star_left_mul_left, one_mul] using h
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  rcases hsurj s₂ with ⟨y, hy⟩
  have h0 := congrArg (star s₂ * ·) hy
  change star s₂ * (s₁ * y) = star s₂ * s₂ at h0
  rw [← mul_assoc, hs.star_right_mul_left, zero_mul, hs.star_right_mul_right] at h0
  exact zero_ne_one h0

/-- No faithful normalized tracial linear functional exists on `B.Alg`, reflecting that multiplicity
is indistinguishable from `1`. -/
theorem not_exists_faithful_tracial_linearMap :
    ¬ ∃ f : B.Alg →ₗ[ℂ] ℂ,
        f 1 = 1 ∧ (∀ x y : B.Alg, f (x * y) = f (y * x)) ∧
        (∀ x : B.Alg, f (star x * x) = 0 → x = 0) := by
  rintro ⟨f, h1, htr, hfaith⟩
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  have hf1 : f (s₁ * star s₁) = 1 := by
    rw [htr, hs.star_left_mul_left, h1]
  have hf2 : f (s₂ * star s₂) = 0 := by
    have hsum : f (s₁ * star s₁) + f (s₂ * star s₂) = 1 := by
      rw [← map_add, hs.range_add, h1]
    rw [hf1] at hsum
    exact add_eq_left.mp hsum
  have hstar : f (star (star s₂) * star s₂) = 0 := by
    simpa [star_star] using hf2
  have hs2 : star s₂ = 0 := hfaith (star s₂) hstar
  have h0 : s₂ = 0 := by simpa using congrArg star hs2
  exact hs.right_ne_zero h0

/-- `B.Alg` cannot be `*-algebra`-isomorphic to any product `A₁ × A₂` of two nontrivial complex
algebras (Axioms 1 and 3). -/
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
    ext
    · simp
    · simp
  rcases B.trivial_center z hz_cent with ⟨c, hc⟩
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

/-- For every `k ≥ 2`, `B.Alg` splits into `k` orthogonal isometries satisfying the identical
recursive upper-triangular characterization of `B.Dir`. -/
theorem exists_cuntz_dir_splitting (k : ℕ) (hk : 2 ≤ k) :
    ∃ t : ℕ → B.Alg,
      (∀ i < k, star (t i) * t i = 1) ∧
      (∀ i < k, ∀ j < k, i ≠ j → star (t i) * t j = 0) ∧
      (∑ i ∈ Finset.range k, t i * star (t i) = 1) ∧
      (∀ x : B.Alg, x ∈ B.Dir ↔
        (∀ i < k, star (t i) * x * t i ∈ B.Dir) ∧
        (∀ i < k, ∀ j < k, j < i → star (t i) * x * t j = 0)) := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    refine ⟨fun i ↦ if i = 0 then s₁ else s₂, ?_, ?_, ?_, ?_⟩
    · intro i hi
      interval_cases i
      · simp [hs.star_left_mul_left]
      · simp [hs.star_right_mul_right]
    · intro i hi j hj hne
      interval_cases i <;> interval_cases j
      · exact absurd rfl hne
      · simp [hs.star_left_mul_right]
      · simp [hs.star_right_mul_left]
      · exact absurd rfl hne
    · simp [Finset.sum_range_succ, hs.range_add]
    · intro x
      rw [hs.mem_dir_iff]
      constructor
      · rintro ⟨h1, h2, h21⟩
        refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
        · interval_cases i
          · simpa using h1
          · simpa using h2
        · have hi1 : i = 1 := by omega
          have hj0 : j = 0 := by omega
          subst hi1; subst hj0
          simpa using h21
      · rintro ⟨hdiag, hlow⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa using hdiag 0 (by omega)
        · simpa using hdiag 1 (by omega)
        · simpa using hlow 1 (by omega) 0 (by omega) (by omega)
  | succ m ih =>
    rcases ih (by omega) with ⟨t, hisom, horth, hsum, hdir⟩
    let n : ℕ := 2 + m
    let t' : ℕ → B.Alg := fun i ↦
      if i < n - 1 then t i
      else if i = n - 1 then t (n - 1) * s₁
      else t (n - 1) * s₂
    have hn_pos : 1 ≤ n := by omega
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
        _ = t (n - 1) * star (t (n - 1)) := by rw [hs.range_add, mul_one]
    refine ⟨t', ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hlt : i < n - 1
      · rw [ht'_lt i hlt]
        exact hisom i (by omega)
      · by_cases heq : i = n - 1
        · rw [heq, ht'_mid, star_mul]
          calc
            star s₁ * star (t (n - 1)) * (t (n - 1) * s₁)
              = star s₁ * (star (t (n - 1)) * t (n - 1)) * s₁ := by simp only [mul_assoc]
            _ = star s₁ * s₁ := by rw [hisom (n - 1) (by omega), mul_one]
            _ = 1 := hs.star_left_mul_left
        · have hi_eq : i = n := by omega
          rw [hi_eq, ht'_last, star_mul]
          calc
            star s₂ * star (t (n - 1)) * (t (n - 1) * s₂)
              = star s₂ * (star (t (n - 1)) * t (n - 1)) * s₂ := by simp only [mul_assoc]
            _ = star s₂ * s₂ := by rw [hisom (n - 1) (by omega), mul_one]
            _ = 1 := hs.star_right_mul_right
    · intro i hi j hj hne
      by_cases hi1 : i < n - 1 <;> by_cases hj1 : j < n - 1
      · rw [ht'_lt i hi1, ht'_lt j hj1]
        exact horth i (by omega) j (by omega) hne
      · by_cases hj2 : j = n - 1
        · rw [ht'_lt i hi1, hj2, ht'_mid, ← mul_assoc, horth i (by omega) (n - 1) (by omega)
            (by omega), zero_mul]
        · have hj_eq : j = n := by omega
          rw [ht'_lt i hi1, hj_eq, ht'_last, ← mul_assoc, horth i (by omega) (n - 1) (by omega)
            (by omega), zero_mul]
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
            _ = star s₁ * s₂ := by rw [hisom (n - 1) (by omega), mul_one]
            _ = 0 := hs.star_left_mul_right
        · have hi_eq : i = n := by omega
          rw [hi_eq, ht'_last, hj2, ht'_mid, star_mul]
          calc
            star s₂ * star (t (n - 1)) * (t (n - 1) * s₁)
              = star s₂ * (star (t (n - 1)) * t (n - 1)) * s₁ := by simp only [mul_assoc]
            _ = star s₂ * s₁ := by rw [hisom (n - 1) (by omega), mul_one]
            _ = 0 := hs.star_right_mul_left
        · have hi_eq : i = n := by omega
          have hj_eq : j = n := by omega
          exact absurd (hi_eq.trans hj_eq.symm) hne
    · have hrange : 2 + (m + 1) = (n - 1) + 2 := by omega
      have hrange_n : n = (n - 1) + 1 := by omega
      rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
      have hsub : ∑ i ∈ Finset.range (n - 1), t' i * star (t' i) =
          ∑ i ∈ Finset.range (n - 1), t i * star (t i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [ht'_lt i (Finset.mem_range.mp hi)]
      rw [hsub, add_assoc]
      have hidx : (n - 1) + 1 = n := by omega
      rw [hidx, hsplit_sum, ← Finset.sum_range_succ, ← hrange_n]
      exact hsum
    · intro x
      rw [hdir x]
      constructor
      · rintro ⟨hdiag, hlow⟩
        have hlast :=
          (hs.mem_dir_iff (star (t (n - 1)) * x * t (n - 1))).mp (hdiag (n - 1) (by omega))
        refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
        · by_cases hi1 : i < n - 1
          · rw [ht'_lt i hi1]
            exact hdiag i (by omega)
          · by_cases hi2 : i = n - 1
            · rw [hi2, ht'_mid, star_mul]
              simpa only [mul_assoc] using hlast.1
            · have hi_eq : i = n := by omega
              rw [hi_eq, ht'_last, star_mul]
              simpa only [mul_assoc] using hlast.2.1
        · by_cases hi1 : i < n - 1
          · have hj1 : j < n - 1 := by omega
            rw [ht'_lt i hi1, ht'_lt j hj1]
            exact hlow i (by omega) j (by omega) hji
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
          · have h := hdiag' i (by omega)
            rwa [ht'_lt i hi1] at h
          · have hi_eq : i = n - 1 := by omega
            rw [hi_eq, hs.mem_dir_iff]
            have h1 := hdiag' (n - 1) (by omega)
            have h2 := hdiag' n (by omega)
            have h21 := hlow' n (by omega) (n - 1) (by omega) (by omega)
            rw [ht'_mid, star_mul] at h1
            rw [ht'_last, star_mul] at h2
            rw [ht'_last, ht'_mid, star_mul] at h21
            exact ⟨by simpa only [mul_assoc] using h1, by simpa only [mul_assoc] using h2,
              by simpa only [mul_assoc] using h21⟩
        · by_cases hi1 : i < n - 1
          · have hj1 : j < n - 1 := by omega
            have h := hlow' i (by omega) j (by omega) hji
            rwa [ht'_lt i hi1, ht'_lt j hj1] at h
          · have hi_eq : i = n - 1 := by omega
            have hj1 : j < n - 1 := by omega
            have h1 := hlow' (n - 1) (by omega) j (by omega) (by omega)
            have h2 := hlow' n (by omega) j (by omega) (by omega)
            rw [ht'_mid, ht'_lt j hj1, star_mul] at h1
            rw [ht'_last, ht'_lt j hj1, star_mul] at h2
            rw [hi_eq]
            calc
              star (t (n - 1)) * x * t j
                = (s₁ * star s₁ + s₂ * star s₂) * (star (t (n - 1)) * x * t j) := by
                    rw [hs.range_add, one_mul]
              _ = s₁ * (star s₁ * star (t (n - 1)) * x * t j) +
                    s₂ * (star s₂ * star (t (n - 1)) * x * t j) := by
                    simp only [add_mul, mul_assoc]
              _ = 0 := by rw [h1, h2, mul_zero, mul_zero, add_zero]

/-- For every `k ≥ 1`, `B.Dir` contains a nilpotent directed chain of index `k + 1` (`e ^ k ≠ 0` and
`e ^ (k + 1) = 0`), proving there is no finite causal-depth bound inside `B`. -/
theorem exists_nilpotent_chain_in_dir (k : ℕ) (hk : 1 ≤ k) :
    ∃ e : B.Alg, e ∈ B.Dir ∧ e ^ k ≠ 0 ∧ e ^ (k + 1) = 0 := by
  rcases B.exists_cuntz_dir_splitting (k + 1) (by omega) with ⟨t, hisom, horth, _, hdir⟩
  have hmem_unit : ∀ i j : ℕ, i < j → j < k + 1 → t i * star (t j) ∈ B.Dir := by
    intro i j hij hj
    rw [hdir]
    refine ⟨fun r hr ↦ ?_, fun r hr s hs hsr ↦ ?_⟩
    · have h0 : star (t r) * (t i * star (t j)) * t r = 0 := by
        by_cases hri : r = i
        · subst hri
          rw [← mul_assoc, hisom r hr, one_mul, horth j hj r hr (by omega)]
        · rw [← mul_assoc, horth r hr i (by omega) hri, zero_mul, zero_mul]
      rw [h0]
      exact B.Dir.zero_mem
    · by_cases hri : r = i
      · subst hri
        rw [← mul_assoc, hisom r hr, one_mul, horth j hj s hs (by omega)]
      · rw [← mul_assoc, horth r hr i (by omega) hri, zero_mul, zero_mul]
  let e : B.Alg := ∑ i ∈ Finset.range k, t i * star (t (i + 1))
  have he_dir : e ∈ B.Dir :=
    B.Dir.sum_mem fun i hi ↦ hmem_unit i (i + 1) (Nat.lt_succ_self i) (by
      have := Finset.mem_range.mp hi; omega)
  have hpow : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      e ^ m = ∑ i ∈ Finset.range (k + 1 - m), t i * star (t (i + m)) := by
    intro m hm1 hmk
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp [e]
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
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt]
  have hek : e ^ k = t 0 * star (t k) := by
    have h := hpow k hk le_rfl
    have h1 : k + 1 - k = 1 := by omega
    rw [h1, Finset.sum_range_one, zero_add] at h
    exact h
  refine ⟨e, he_dir, ?_, ?_⟩
  · intro h0
    rw [hek] at h0
    have h1 := congrArg (fun u : B.Alg ↦ star (t 0) * u * t k) h0
    simp only [mul_zero, zero_mul] at h1
    have hlhs : star (t 0) * (t 0 * star (t k)) * t k = 1 := by
      calc
        star (t 0) * (t 0 * star (t k)) * t k
          = (star (t 0) * t 0) * (star (t k) * t k) := by simp only [mul_assoc]
        _ = 1 := by rw [hisom 0 (by omega), hisom k (by omega), mul_one]
    rw [hlhs] at h1
    exact one_ne_zero h1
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
