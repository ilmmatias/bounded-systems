module

public import BoundedSystem.CausalFiltration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
This module provides finite-dimensional Hilbert-space operator infrastructure on
`FinOp n := EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)` for constructing concrete
`BoundedSystem` models and Axiom 3 necessity counterexamples:

- Standard orthonormal basis `stdBasis n` and matrix units `matUnit n i j` with multiplication,
  adjoint, and expansion identities.
- Trivial center of `FinOp n` (`finOp_trivial_center`), unitary-involution `*-automorphisms`
  (`conjStarAlgEquiv`), and the general C⋆-algebra lemma `norm_eq_one_of_partial_isometry`.
-/

@[expose] public section

open scoped ComplexOrder

namespace BoundedSystem

/-- Bounded linear operators on the `n`-dimensional complex Hilbert space `ℂⁿ`. -/
abbrev FinOp (n : ℕ) :=
  EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)

/-- `CStarAlgebra` structure on `FinOp n` from its operator norm and Hilbert adjoint. -/
noncomputable instance instCStarAlgebraFinOp (n : ℕ) : CStarAlgebra (FinOp n) where

/-- Any nonzero partial isometry (`T * star T * T = T`) in a C⋆-algebra has norm `1`. -/
theorem norm_eq_one_of_partial_isometry {A : Type*} [CStarAlgebra A] {T : A}
    (hT : T * star T * T = T) (hne : T ≠ 0) : ‖T‖ = 1 := by
  let P : A := star T * T
  have hP_star : star P = P := by
    change star (star T * T) = star T * T
    rw [star_mul, star_star]
  have hP_idem : P * P = P := by
    change (star T * T) * (star T * T) = star T * T
    rw [mul_assoc, ← mul_assoc T (star T) T, hT]
  have hP_norm : ‖P‖ = ‖T‖ * ‖T‖ := CStarRing.norm_star_mul_self
  have hP_sq : ‖P‖ * ‖P‖ = ‖P‖ := by
    calc
      ‖P‖ * ‖P‖ = ‖star P * P‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖P * P‖ := by rw [hP_star]
      _ = ‖P‖ := by rw [hP_idem]
  have hP_ne : ‖P‖ ≠ 0 := by
    rw [hP_norm]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hne)
  have hP_one : ‖P‖ = 1 := mul_left_cancel₀ hP_ne (by simpa [mul_one] using hP_sq)
  have hT_sq : ‖T‖ * ‖T‖ = 1 := by rw [← hP_norm, hP_one]
  nlinarith [norm_nonneg T]

/-- Standard orthonormal basis of `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def stdBasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  EuclideanSpace.basisFun (Fin n) ℂ

theorem inner_stdBasis (n : ℕ) (i j : Fin n) :
    inner ℂ (stdBasis n i) (stdBasis n j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (stdBasis n).orthonormal i j

theorem norm_stdBasis (n : ℕ) (i : Fin n) : ‖stdBasis n i‖ = 1 :=
  (stdBasis n).orthonormal.1 i

theorem stdBasis_ne_zero (n : ℕ) (i : Fin n) : stdBasis n i ≠ 0 := by
  intro h
  have h1 := norm_stdBasis n i
  rw [h, norm_zero] at h1
  norm_num at h1

theorem sum_repr_stdBasis (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    ∑ i : Fin n, inner ℂ (stdBasis n i) x • stdBasis n i = x :=
  (stdBasis n).sum_repr' x

/-- Extensionality on `FinOp n` by checking action on the standard orthonormal basis. -/
theorem finOp_ext_basis {n : ℕ} {S T : FinOp n}
    (h : ∀ i : Fin n, S (stdBasis n i) = T (stdBasis n i)) : S = T := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← sum_repr_stdBasis n x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, h i]

/-- Rank-one matrix unit `E_{ij} : x ↦ ⟪e_j, x⟫ • e_i` in `FinOp n`. -/
noncomputable def matUnit (n : ℕ) (i j : Fin n) : FinOp n :=
  ContinuousLinearMap.smulRight (innerSL ℂ (stdBasis n j)) (stdBasis n i)

theorem matUnit_apply (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    matUnit n i j x = inner ℂ (stdBasis n j) x • stdBasis n i :=
  rfl

@[simp]
theorem matUnit_basis (n : ℕ) (i j k : Fin n) :
    matUnit n i j (stdBasis n k) = if j = k then stdBasis n i else 0 := by
  rw [matUnit_apply, inner_stdBasis]
  split_ifs <;> simp

theorem matUnit_mul (n : ℕ) (i j k l : Fin n) :
    matUnit n i j * matUnit n k l = if j = k then matUnit n i l else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change matUnit n i j (matUnit n k l x) = (if j = k then matUnit n i l else 0) x
  rw [matUnit_apply, matUnit_apply, inner_smul_right, inner_stdBasis]
  split_ifs <;> simp [matUnit_apply]

@[simp]
theorem star_matUnit (n : ℕ) (i j : Fin n) :
    star (matUnit n i j) = matUnit n j i := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change inner ℂ y (ContinuousLinearMap.adjoint (matUnit n i j) x) =
    inner ℂ y (matUnit n j i x)
  rw [ContinuousLinearMap.adjoint_inner_right, matUnit_apply, matUnit_apply,
    inner_smul_left, inner_smul_right]
  have hconj : (starRingEnd ℂ) (inner ℂ (stdBasis n j) y) = inner ℂ y (stdBasis n j) :=
    inner_conj_symm y (stdBasis n j)
  rw [hconj, mul_comm]

/-- Every operator in `FinOp n` expands as a finite linear combination of matrix units. -/
theorem finOp_eq_sum_matUnit {n : ℕ} (T : FinOp n) :
    T = ∑ i : Fin n, ∑ j : Fin n,
      inner ℂ (stdBasis n i) (T (stdBasis n j)) • matUnit n i j := by
  apply finOp_ext_basis
  intro k
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, matUnit_basis]
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, inner ℂ (stdBasis n i) (T (stdBasis n j)) •
        (if j = k then stdBasis n i else (0 : EuclideanSpace ℂ (Fin n))) =
      inner ℂ (stdBasis n i) (T (stdBasis n k)) • stdBasis n i := by
    intro i
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  simp_rw [hinner]
  exact (sum_repr_stdBasis n (T (stdBasis n k))).symm

/-- `FinOp n` has trivial center whenever `n ≠ 0`. -/
theorem finOp_trivial_center {n : ℕ} [NeZero n] (Z : FinOp n)
    (hZ : ∀ T : FinOp n, Commute Z T) :
    ∃ c : ℂ, Z = c • (1 : FinOp n) := by
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨inner ℂ (stdBasis n i0) (Z (stdBasis n i0)), ?_⟩
  apply finOp_ext_basis
  intro i
  have hcomm := (hZ (matUnit n i i0)).eq
  have happ := congrArg (fun f : FinOp n ↦ f (stdBasis n i0)) hcomm
  change Z (matUnit n i i0 (stdBasis n i0)) = matUnit n i i0 (Z (stdBasis n i0)) at happ
  simpa [matUnit_apply] using happ

/-- Unitary-involution conjugation `x ↦ U * x * U` as an involutive `*-automorphism` of
`FinOp n`. -/
noncomputable def conjStarAlgEquiv {n : ℕ} (U : FinOp n) (hU : U * U = 1) (hstar : star U = U) :
    FinOp n ≃⋆ₐ[ℂ] FinOp n where
  toFun x := U * x * U
  invFun x := U * x * U
  left_inv x := by
    calc
      U * (U * x * U) * U = (U * U) * x * (U * U) := by simp only [mul_assoc]
      _ = x := by rw [hU, one_mul, mul_one]
  right_inv x := by
    calc
      U * (U * x * U) * U = (U * U) * x * (U * U) := by simp only [mul_assoc]
      _ = x := by rw [hU, one_mul, mul_one]
  map_mul' x y := by
    calc
      U * (x * y) * U = U * x * (U * U) * y * U := by rw [hU, mul_one]; simp only [mul_assoc]
      _ = (U * x * U) * (U * y * U) := by simp only [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' c x := by
    rw [mul_smul_comm, smul_mul_assoc]
  map_star' x := by
    rw [star_mul, star_mul, hstar, mul_assoc]

@[simp]
theorem conjStarAlgEquiv_apply {n : ℕ} (U : FinOp n) (hU : U * U = 1) (hstar : star U = U)
    (x : FinOp n) : conjStarAlgEquiv U hU hstar x = U * x * U :=
  rfl

theorem finOp_nontrivial (n : ℕ) [NeZero n] : Nontrivial (FinOp n) := by
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have h1 := congrArg (fun f : FinOp n ↦ f (stdBasis n i0)) h
  exact stdBasis_ne_zero n i0 (by simpa using h1)

end BoundedSystem
