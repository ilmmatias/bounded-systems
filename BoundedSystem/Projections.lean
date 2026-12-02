module

public import BoundedSystem.System

/-!
This module formalizes orthogonal projections, compression defects, recursive splitting projections,
and causal boundary leakage on a `*-ring` and on `B.Alg`:

- Orthogonal projections `IsProjection P` (`P * P = P ∧ IsSelfAdjoint P`) and complement `1 - P`.
- Compression defect identity for any isometry `U` and equivalence between isometric compression
  `star (P * U * P) * (P * U * P) = P` and zero leakage `(1 - P) * U * P = 0`.
- Any projection on a `BoundedSystem` commuting with `B.Dir` is `0` or `1`, so every non-trivial
  projection `P ≠ 0, 1` has strict causal boundary leakage `P * f * (1 - P) ≠ 0` or
  `(1 - P) * f * P ≠ 0` for some `f ∈ B.Dir`.
- Recursive splitting range projections `s₁ * star s₁` and `s₂ * star s₂` are nontrivial orthogonal
  complements swapped by `B.flipAut` and fixed by `B.signAut`.
-/

@[expose] public section

universe u

section AlgebraicProjections

variable {A : Type*} [Ring A] [StarRing A]

/-- An algebraic orthogonal projection `P` in a `*-ring` (`P * P = P` and `star P = P`). -/
def IsProjection (P : A) : Prop :=
  P * P = P ∧ IsSelfAdjoint P

theorem IsProjection.complement {P : A} (hP : IsProjection P) : IsProjection (1 - P) := by
  refine ⟨?_, ?_⟩
  · calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P - P + P := by rw [hP.1]
      _ = 1 - P := by abel
  · change star (1 - P) = 1 - P
    rw [star_sub, star_one, hP.2.star_eq]

theorem IsProjection.mul_complement {P : A} (hP : IsProjection P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.1, sub_self]

theorem IsProjection.complement_mul {P : A} (hP : IsProjection P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.1, sub_self]

theorem isProjection_zero : IsProjection (0 : A) :=
  ⟨zero_mul 0, star_zero A⟩

theorem isProjection_one : IsProjection (1 : A) :=
  ⟨one_mul 1, star_one A⟩

theorem IsProjection.add_of_mul_eq_zero {P Q : A} (hP : IsProjection P) (hQ : IsProjection Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) : IsProjection (P + Q) := by
  refine ⟨?_, ?_⟩
  · calc
      (P + Q) * (P + Q) = P * P + P * Q + Q * P + Q * Q := by noncomm_ring
      _ = P + Q := by rw [hP.1, hQ.1, hPQ, hQP, add_zero, add_zero]
  · change star (P + Q) = P + Q
    rw [star_add, hP.2.star_eq, hQ.2.star_eq]

theorem IsProjection.mul_of_commute {P Q : A} (hP : IsProjection P) (hQ : IsProjection Q)
    (hcomm : Commute P Q) : IsProjection (P * Q) := by
  refine ⟨?_, ?_⟩
  · calc
      (P * Q) * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
      _ = P * (P * Q) * Q := by rw [hcomm.symm.eq]
      _ = (P * P) * (Q * Q) := by simp only [mul_assoc]
      _ = P * Q := by rw [hP.1, hQ.1]
  · change star (P * Q) = P * Q
    rw [star_mul, hP.2.star_eq, hQ.2.star_eq, hcomm.symm.eq]

theorem projection_compression_defect {P U : A} (hP : IsProjection P) (hU : star U * U = 1) :
    P - star (P * U * P) * (P * U * P) = star ((1 - P) * U * P) * ((1 - P) * U * P) := by
  have hPc := hP.complement
  have h1 : star (P * U * P) * (P * U * P) = P * star U * P * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc P P, hP.1]
  have h2 : star ((1 - P) * U * P) * ((1 - P) * U * P) = P * star U * (1 - P) * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq, hPc.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc (1 - P) (1 - P), hPc.1]
  rw [h1, h2]
  calc
    P - P * star U * P * U * P
      = P * (star U * U) * P - P * star U * P * U * P := by rw [hU, mul_one, hP.1]
    _ = P * star U * (1 - P) * U * P := by noncomm_ring

theorem projection_compression_isometric_iff {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    {P U : R} (hP : IsProjection P) (hU : star U * U = 1) :
    star (P * U * P) * (P * U * P) = P ↔ (1 - P) * U * P = 0 := by
  constructor
  · intro hiso
    have hdef := projection_compression_defect hP hU
    rw [hiso, sub_self] at hdef
    have hnorm : ‖(1 - P) * U * P‖ * ‖(1 - P) * U * P‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, ← hdef, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
  · intro hleak
    have hdef := projection_compression_defect hP hU
    rw [hleak, star_zero, zero_mul, sub_eq_zero] at hdef
    exact hdef.symm

end AlgebraicProjections

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Any element of `B.Alg` commuting with `B.Dir` and its adjoints is central, hence scalar. -/
theorem exists_smul_one_of_commute_dir {z : B.Alg}
    (hf : ∀ f ∈ B.Dir, Commute z f) (hb : ∀ f ∈ B.Dir, Commute z (star f)) :
    ∃ c : ℂ, z = c • (1 : B.Alg) := by
  let C : StarSubalgebra ℂ B.Alg :=
    { carrier := { x : B.Alg | Commute z x ∧ Commute z (star x) }
      mul_mem' := fun {a b} ha hb' ↦ by
        refine ⟨ha.1.mul_right hb'.1, ?_⟩
        rw [star_mul]
        exact hb'.2.mul_right ha.2
      one_mem' := ⟨Commute.one_right z, by rw [star_one]; exact Commute.one_right z⟩
      add_mem' := fun {a b} ha hb' ↦
        ⟨ha.1.add_right hb'.1, by rw [star_add]; exact ha.2.add_right hb'.2⟩
      zero_mem' := ⟨Commute.zero_right z, by rw [star_zero]; exact Commute.zero_right z⟩
      algebraMap_mem' := fun c ↦ by
        refine ⟨(Algebra.commutes c z).symm, ?_⟩
        rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
        exact (Algebra.commutes (star c) z).symm
      star_mem' := fun {a} ha ↦ ⟨ha.2, by rw [star_star]; exact ha.1⟩ }
  have hclosed : IsClosed (C : Set B.Alg) := by
    have h1 : IsClosed { x : B.Alg | z * x = x * z } :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    have h2 : IsClosed { x : B.Alg | z * star x = star x * z } :=
      isClosed_eq (continuous_const.mul continuous_star) (continuous_star.mul continuous_const)
    exact h1.inter h2
  have hadj : StarAlgebra.adjoin ℂ (B.Dir : Set B.Alg) ≤ C := by
    rw [StarAlgebra.adjoin_le_iff]
    intro f hf'
    exact ⟨hf f hf', hb f hf'⟩
  have htop : (⊤ : StarSubalgebra ℂ B.Alg) ≤ C := by
    rw [← B.generated]
    exact StarSubalgebra.topologicalClosure_minimal hadj hclosed
  exact B.trivial_center z fun x ↦ (htop (by trivial : x ∈ (⊤ : StarSubalgebra ℂ B.Alg))).1

/-- Any orthogonal projection `P : B.Alg` commuting with `B.Dir` is trivial (`P = 0` or `P = 1`). -/
theorem isProjection_eq_zero_or_one_of_commute_dir {P : B.Alg} (hP : IsProjection P)
    (hf : ∀ f ∈ B.Dir, Commute P f) :
    P = 0 ∨ P = 1 := by
  have hb : ∀ f ∈ B.Dir, Commute P (star f) := by
    intro f hf'
    have hs := congrArg star (hf f hf').eq
    rw [star_mul, star_mul, hP.2.star_eq] at hs
    exact hs.symm
  rcases B.exists_smul_one_of_commute_dir hf hb with ⟨c, rfl⟩
  have hidem : (c * c - c) • (1 : B.Alg) = 0 := by
    have h := hP.1
    rw [smul_mul_smul_comm, mul_one] at h
    rw [sub_smul, h, sub_self]
  have h1ne : (1 : B.Alg) ≠ 0 := one_ne_zero
  have hcc : c * c - c = 0 := by
    by_contra hne
    have hinv := congrArg (fun a : B.Alg ↦ (c * c - c)⁻¹ • a) hidem
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
    exact h1ne hinv
  have hfac : c * (c - 1) = 0 := by linear_combination hcc
  rcases mul_eq_zero.mp hfac with hc0 | hc1
  · left; rw [hc0, zero_smul]
  · right; rw [sub_eq_zero.mp hc1, one_smul]

/-- Every non-trivial orthogonal projection `P ≠ 0, 1` has strictly non-zero causal transport across
its boundary (`P` ↔ `1 - P`) for some directed element `f ∈ B.Dir`. -/
theorem exists_dir_leakage_of_isProjection_ne_zero_ne_one {P : B.Alg} (hP : IsProjection P)
    (h0 : P ≠ 0) (h1 : P ≠ 1) :
    ∃ f ∈ B.Dir, P * f * (1 - P) ≠ 0 ∨ (1 - P) * f * P ≠ 0 := by
  by_contra h
  push Not at h
  have hcomm : ∀ f ∈ B.Dir, Commute P f := by
    intro f hf
    rcases h f hf with ⟨hR, hL⟩
    have h1' : P * f = P * f * P := sub_eq_zero.mp (by simpa [mul_sub, mul_one] using hR)
    have h2' : f * P = P * f * P := sub_eq_zero.mp (by simpa [sub_mul, one_mul] using hL)
    exact h1'.trans h2'.symm
  rcases B.isProjection_eq_zero_or_one_of_commute_dir hP hcomm with rfl | rfl
  · exact h0 rfl
  · exact h1 rfl

/-- The left range projection `s₁ * star s₁` of any recursive splitting is a nontrivial orthogonal
projection. -/
theorem IsRecursiveSplitting.isProjection_left {B : BoundedSystem.{u}} {s₁ s₂ : B.Alg}
    (hs : B.IsRecursiveSplitting s₁ s₂) :
    IsProjection (s₁ * star s₁) := by
  refine ⟨?_, ?_⟩
  · calc
      (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [hs.star_left_mul_left, mul_one]
  · change star (s₁ * star s₁) = s₁ * star s₁
    rw [star_mul, star_star]

/-- The right range projection `s₂ * star s₂` of any recursive splitting is a nontrivial orthogonal
projection. -/
theorem IsRecursiveSplitting.isProjection_right {B : BoundedSystem.{u}} {s₁ s₂ : B.Alg}
    (hs : B.IsRecursiveSplitting s₁ s₂) :
    IsProjection (s₂ * star s₂) := by
  refine ⟨?_, ?_⟩
  · calc
      (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [hs.star_right_mul_right, mul_one]
  · change star (s₂ * star s₂) = s₂ * star s₂
    rw [star_mul, star_star]

theorem IsRecursiveSplitting.left_proj_ne_zero {B : BoundedSystem.{u}} {s₁ s₂ : B.Alg}
    (hs : B.IsRecursiveSplitting s₁ s₂) :
    s₁ * star s₁ ≠ 0 := by
  intro h0
  have h1 := congrArg (fun u : B.Alg ↦ star s₁ * u * s₁) h0
  simp only [mul_zero, zero_mul] at h1
  have hlhs : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
    calc
      star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by simp only [mul_assoc]
      _ = 1 := by rw [hs.star_left_mul_left, mul_one]
  rw [hlhs] at h1
  exact one_ne_zero h1

theorem IsRecursiveSplitting.right_proj_ne_zero {B : BoundedSystem.{u}} {s₁ s₂ : B.Alg}
    (hs : B.IsRecursiveSplitting s₁ s₂) :
    s₂ * star s₂ ≠ 0 := by
  intro h0
  have h1 := congrArg (fun u : B.Alg ↦ star s₂ * u * s₂) h0
  simp only [mul_zero, zero_mul] at h1
  have hlhs : star s₂ * (s₂ * star s₂) * s₂ = 1 := by
    calc
      star s₂ * (s₂ * star s₂) * s₂ = (star s₂ * s₂) * (star s₂ * s₂) := by simp only [mul_assoc]
      _ = 1 := by rw [hs.star_right_mul_right, mul_one]
  rw [hlhs] at h1
  exact one_ne_zero h1

theorem IsRecursiveSplitting.left_proj_ne_one {B : BoundedSystem.{u}} {s₁ s₂ : B.Alg}
    (hs : B.IsRecursiveSplitting s₁ s₂) :
    s₁ * star s₁ ≠ 1 := by
  intro h1
  have hsum := hs.range_add
  rw [h1] at hsum
  exact hs.right_proj_ne_zero (add_eq_left.mp hsum)

theorem IsRecursiveSplitting.flipAut_left_proj {B : BoundedSystem.{u}} {s₁ s₂ : B.Alg}
    (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.flipAut (s₁ * star s₁) = s₂ * star s₂ := by
  rw [map_mul, map_star, hs.flipAut_left]

theorem IsRecursiveSplitting.signAut_left_proj {B : BoundedSystem.{u}} {s₁ s₂ : B.Alg}
    (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.signAut (s₁ * star s₁) = s₁ * star s₁ := by
  rw [map_mul, map_star, hs.signAut_left, star_neg, neg_mul, mul_neg, neg_neg]

end BoundedSystem
