module

public import BoundedSystem.CausalFiltration
public import BoundedSystem.PauliClifford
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

open scoped ComplexOrder InnerProductSpace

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

/-- Normalized trace linear functional `τ_n(T) = (1 / n) * ∑ i, ⟪e_i, T e_i⟫` on `FinOp n`. -/
noncomputable def finOpTraceLinearMap (n : ℕ) : FinOp n →ₗ[ℂ] ℂ where
  toFun T := (n : ℂ)⁻¹ * ∑ i : Fin n, ⟪stdBasis n i, T (stdBasis n i)⟫_ℂ
  map_add' S T := by
    simp only [FunLike.coe_add, Pi.add_apply, inner_add_right, Finset.sum_add_distrib, mul_add]
  map_smul' c T := by
    simp only [FunLike.coe_smul, Pi.smul_apply, inner_smul_right, RingHom.id_apply,
      ← Finset.mul_sum]
    ring

theorem finOpTraceLinearMap_star_mul_self_nonneg (n : ℕ) (T : FinOp n) :
    (0 : ℂ) ≤ finOpTraceLinearMap n (star T * T) := by
  have hsum : ∑ i : Fin n, ⟪stdBasis n i, (star T * T) (stdBasis n i)⟫_ℂ =
      ∑ i : Fin n, ((‖T (stdBasis n i)‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪stdBasis n i, star T (T (stdBasis n i))⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    change ((‖T (stdBasis n i)‖ : ℂ) ^ 2) = ((‖T (stdBasis n i)‖ ^ 2 : ℝ) : ℂ)
    exact (Complex.ofReal_pow _ 2).symm
  change (0 : ℂ) ≤ (n : ℂ)⁻¹ * ∑ i : Fin n, ⟪stdBasis n i, (star T * T) (stdBasis n i)⟫_ℂ
  rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul]
  rw [Complex.le_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

noncomputable instance instPartialOrderFinOp (n : ℕ) : PartialOrder (FinOp n) :=
  CStarAlgebra.spectralOrder (FinOp n)

noncomputable instance instStarOrderedRingFinOp (n : ℕ) : StarOrderedRing (FinOp n) :=
  CStarAlgebra.spectralOrderedRing (FinOp n)

/-- Normalized trace positive linear functional on `FinOp n` for `n ≥ 1`. -/
noncomputable def finOpTracePosMap (n : ℕ) : FinOp n →ₚ[ℂ] ℂ where
  toLinearMap := finOpTraceLinearMap n
  monotone' := by
    intro x y hxy
    have hsub : (0 : FinOp n) ≤ y - x := sub_nonneg.mpr hxy
    have hmem : y - x ∈ AddSubmonoid.closure (Set.range fun a : FinOp n ↦ star a * a) :=
      StarOrderedRing.nonneg_iff.mp hsub
    have hpos_all : ∀ z ∈ AddSubmonoid.closure (Set.range fun a : FinOp n ↦ star a * a),
        (0 : ℂ) ≤ finOpTraceLinearMap n z := by
      intro z hz
      induction hz using AddSubmonoid.closure_induction with
      | mem w hw =>
        rcases hw with ⟨a, rfl⟩
        exact finOpTraceLinearMap_star_mul_self_nonneg n a
      | zero => rw [map_zero]
      | add u v _ _ hu hv =>
        rw [map_add]
        exact add_nonneg hu hv
    have hpos : (0 : ℂ) ≤ finOpTraceLinearMap n (y - x) := hpos_all (y - x) hmem
    rw [map_sub, sub_nonneg] at hpos
    exact hpos

theorem finOpTracePosMap_one (n : ℕ) [NeZero n] : finOpTracePosMap n 1 = 1 := by
  change (n : ℂ)⁻¹ * ∑ i : Fin n, ⟪stdBasis n i, (1 : FinOp n) (stdBasis n i)⟫_ℂ = 1
  have h1 : ∀ i : Fin n, ⟪stdBasis n i, (1 : FinOp n) (stdBasis n i)⟫_ℂ = 1 := fun i ↦ by
    change ⟪stdBasis n i, stdBasis n i⟫_ℂ = 1
    rw [inner_stdBasis, ite_eq_left rfl]
  have hsum : ∑ i : Fin n, ⟪stdBasis n i, (1 : FinOp n) (stdBasis n i)⟫_ℂ = (n : ℂ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

private theorem finOpTraceLinearMap_matUnit (n : ℕ) (i j : Fin n) :
    finOpTraceLinearMap n (matUnit n i j) = if i = j then (n : ℂ)⁻¹ else 0 := by
  change (n : ℂ)⁻¹ * ∑ k : Fin n, ⟪stdBasis n k, matUnit n i j (stdBasis n k)⟫_ℂ = _
  rw [Finset.sum_eq_single j]
  · rw [matUnit_basis, ite_eq_left rfl, inner_stdBasis]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
  · intro k _ hkj
    rw [matUnit_basis, ite_eq_right (Ne.symm hkj), inner_zero_right]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

theorem finOpTracePosMap_tracial (n : ℕ) (S T : FinOp n) :
    finOpTracePosMap n (S * T) = finOpTracePosMap n (T * S) := by
  change finOpTraceLinearMap n (S * T) = finOpTraceLinearMap n (T * S)
  have hexp : ∀ A B : FinOp n,
      finOpTraceLinearMap n (A * B) =
        ∑ i : Fin n, ∑ j : Fin n,
          ⟪stdBasis n i, A (stdBasis n j)⟫_ℂ * ⟪stdBasis n j, B (stdBasis n i)⟫_ℂ *
            (n : ℂ)⁻¹ := by
    intro A B
    conv_lhs => rw [finOp_eq_sum_matUnit A, finOp_eq_sum_matUnit B]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single j]
    · rw [Finset.mul_sum, map_sum, Finset.sum_eq_single i]
      · rw [smul_mul_smul_comm, map_smul, smul_eq_mul, matUnit_mul, ite_eq_left rfl,
          finOpTraceLinearMap_matUnit, ite_eq_left rfl]
      · intro l _ hli
        rw [smul_mul_smul_comm, map_smul, smul_eq_mul, matUnit_mul, ite_eq_left rfl,
          finOpTraceLinearMap_matUnit, ite_eq_right (Ne.symm hli), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · intro k _ hkj
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [smul_mul_smul_comm, map_smul, smul_eq_mul, matUnit_mul,
        ite_eq_right (Ne.symm hkj), map_zero, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [hexp S T, hexp T S, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem finOpTracePosMap_faithful (n : ℕ) [NeZero n] : IsFaithful (finOpTracePosMap n) := by
  intro T h0
  change (n : ℂ)⁻¹ * ∑ i : Fin n, ⟪stdBasis n i, (star T * T) (stdBasis n i)⟫_ℂ = 0 at h0
  have hsum0 : ∑ i : Fin n, ⟪stdBasis n i, (star T * T) (stdBasis n i)⟫_ℂ = 0 :=
    (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)))
  have hreal : ∑ i : Fin n, ‖T (stdBasis n i)‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hsum0
    rw [Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = (⟪stdBasis n i, star T (T (stdBasis n i))⟫_ℂ).re
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    change ‖T (stdBasis n i)‖ ^ 2 = ((‖T (stdBasis n i)‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  apply finOp_ext_basis
  intro i
  have hi : ‖T (stdBasis n i)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hreal i (Finset.mem_univ i)
  have hni : ‖T (stdBasis n i)‖ = 0 := by nlinarith [norm_nonneg (T (stdBasis n i))]
  rw [norm_eq_zero.mp hni, zero_apply]

theorem finOpTracePosMap_conj (n : ℕ) (U : FinOp n) (hU : U * U = 1) (T : FinOp n) :
    finOpTracePosMap n (U * T * U) = finOpTracePosMap n T := by
  rw [finOpTracePosMap_tracial, ← mul_assoc, hU, one_mul]

private noncomputable def depthTwoEquivFinOpTwoAux (B : BoundedSystem.{u}) (h2 : B.fwd ^ 2 = 0)
    (hf : B.fwd ≠ 0) : B.Alg ≃⋆ₐ[ℂ] FinOp 2 := by
  have hr_pos : 0 < ‖B.fwd‖ := norm_pos_iff.mpr hf
  have hr_ne : ‖B.fwd‖ ≠ 0 := hr_pos.ne'
  let V : B.Alg := ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.fwd
  have hVV : V * V = 0 := by
    rw [smul_mul_smul_comm, ← sq B.fwd, h2, smul_zero]
  have hVsVs : star V * star V = 0 := by
    have h := congrArg star hVV
    rwa [star_mul, star_zero] at h
  have hcar : star V * V + V * star V = 1 := by
    have h := B.bwd_mul_fwd_add_fwd_mul_bwd_iff_fwd_sq_eq_zero.mpr h2
    have h1 : star V * V = (((‖B.fwd‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B.bwd * B.fwd) := by
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_fwd, smul_mul_smul_comm,
        ← Complex.ofReal_mul, ← sq, inv_pow]
    have h2' : V * star V = (((‖B.fwd‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B.fwd * B.bwd) := by
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_fwd, smul_mul_smul_comm,
        ← Complex.ofReal_mul, ← sq, inv_pow]
    rw [h1, h2', ← smul_add, h, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one, one_smul]
  let e00 : B.Alg := V * star V
  let e11 : B.Alg := star V * V
  have hV_mul_e11 : V * e11 = V := by
    have h := congrArg (V * ·) hcar
    rw [mul_add, mul_one, ← mul_assoc V V (star V), hVV, zero_mul, add_zero] at h
    exact h
  have hVs_mul_e00 : star V * e00 = star V := by
    have h := congrArg (star V * ·) hcar
    rw [mul_add, mul_one, ← mul_assoc (star V) (star V) V, hVsVs, zero_mul, zero_add] at h
    exact h
  have he00_mul_V : e00 * V = V := by
    simpa only [e00, e11, mul_assoc] using hV_mul_e11
  have he11_mul_Vs : e11 * star V = star V := by
    simpa only [e00, e11, mul_assoc] using hVs_mul_e00
  have he00_sq : e00 * e00 = e00 := by
    change (V * star V) * (V * star V) = V * star V
    rw [mul_assoc V (star V) (V * star V), ← mul_assoc (star V) V (star V)]
    simpa only [e00, e11, mul_assoc] using congrArg (· * star V) hV_mul_e11
  have he11_sq : e11 * e11 = e11 := by
    change (star V * V) * (star V * V) = star V * V
    simpa only [e00, e11, mul_assoc] using congrArg (· * V) hVs_mul_e00
  have he00_e11 : e00 * e11 = 0 := by
    change (V * star V) * (star V * V) = 0
    rw [mul_assoc V (star V), ← mul_assoc (star V) (star V), hVsVs, zero_mul, mul_zero]
  have he11_e00 : e11 * e00 = 0 := by
    change (star V * V) * (V * star V) = 0
    rw [mul_assoc (star V) V, ← mul_assoc V V, hVV, zero_mul, mul_zero]
  have hV_e00 : V * e00 = 0 := by
    change V * (V * star V) = 0
    rw [← mul_assoc, hVV, zero_mul]
  have he11_V : e11 * V = 0 := by
    change (star V * V) * V = 0
    rw [mul_assoc, hVV, mul_zero]
  have hVs_e11 : star V * e11 = 0 := by
    change star V * (star V * V) = 0
    rw [← mul_assoc, hVsVs, zero_mul]
  have he00_Vs : e00 * star V = 0 := by
    change (V * star V) * star V = 0
    rw [mul_assoc, hVsVs, mul_zero]
  let Φ : FinOp 2 →⋆ₐ[ℂ] B.Alg :=
    { toFun := fun T ↦
        ⟪stdBasis 2 0, T (stdBasis 2 0)⟫_ℂ • e00 +
        ⟪stdBasis 2 0, T (stdBasis 2 1)⟫_ℂ • V +
        ⟪stdBasis 2 1, T (stdBasis 2 0)⟫_ℂ • star V +
        ⟪stdBasis 2 1, T (stdBasis 2 1)⟫_ℂ • e11
      map_one' := by
        have h00 : ⟪stdBasis 2 0, (1 : FinOp 2) (stdBasis 2 0)⟫_ℂ = 1 := by
          change ⟪stdBasis 2 0, stdBasis 2 0⟫_ℂ = 1; rw [inner_stdBasis, ite_eq_left rfl]
        have h11 : ⟪stdBasis 2 1, (1 : FinOp 2) (stdBasis 2 1)⟫_ℂ = 1 := by
          change ⟪stdBasis 2 1, stdBasis 2 1⟫_ℂ = 1; rw [inner_stdBasis, ite_eq_left rfl]
        have h01 : ⟪stdBasis 2 0, (1 : FinOp 2) (stdBasis 2 1)⟫_ℂ = 0 := by
          change ⟪stdBasis 2 0, stdBasis 2 1⟫_ℂ = 0; rw [inner_stdBasis, ite_eq_right (by decide)]
        have h10 : ⟪stdBasis 2 1, (1 : FinOp 2) (stdBasis 2 0)⟫_ℂ = 0 := by
          change ⟪stdBasis 2 1, stdBasis 2 0⟫_ℂ = 0; rw [inner_stdBasis, ite_eq_right (by decide)]
        rw [h00, h01, h10, h11, one_smul, zero_smul, zero_smul, one_smul, add_zero, add_zero,
          add_comm]
        exact hcar
      map_mul' := fun S T ↦ by
        have hmul_entry : ∀ i j : Fin 2,
            ⟪stdBasis 2 i, (S * T) (stdBasis 2 j)⟫_ℂ =
              ⟪stdBasis 2 i, S (stdBasis 2 0)⟫_ℂ * ⟪stdBasis 2 0, T (stdBasis 2 j)⟫_ℂ +
              ⟪stdBasis 2 i, S (stdBasis 2 1)⟫_ℂ * ⟪stdBasis 2 1, T (stdBasis 2 j)⟫_ℂ := by
          intro i j
          have hT : T (stdBasis 2 j) =
              ⟪stdBasis 2 0, T (stdBasis 2 j)⟫_ℂ • stdBasis 2 0 +
              ⟪stdBasis 2 1, T (stdBasis 2 j)⟫_ℂ • stdBasis 2 1 := by
            conv_lhs => rw [finOp_eq_sum_matUnit T]
            rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two]
            simp only [Fin.sum_univ_two]
            fin_cases j <;> simp [matUnit_basis]
          change ⟪stdBasis 2 i, S (T (stdBasis 2 j))⟫_ℂ = _
          conv_lhs => rw [hT]
          rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
            inner_smul_right, mul_comm (⟪stdBasis 2 0, T (stdBasis 2 j)⟫_ℂ),
            mul_comm (⟪stdBasis 2 1, T (stdBasis 2 j)⟫_ℂ)]
        have hVVs : V * star V = e00 := rfl
        have hVsV : star V * V = e11 := rfl
        rw [hmul_entry 0 0, hmul_entry 0 1, hmul_entry 1 0, hmul_entry 1 1]
        simp only [add_mul, mul_add, smul_mul_smul_comm, add_smul]
        rw [he00_sq, he00_mul_V, he00_Vs, he00_e11, hV_e00, hVV, hVVs, hV_mul_e11,
          hVs_mul_e00, hVsV, hVsVs, hVs_e11, he11_e00, he11_V, he11_mul_Vs, he11_sq]
        simp only [smul_zero, add_zero, zero_add]
        abel
      map_zero' := by simp
      map_add' := fun S T ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, inner_add_right, add_smul]
        abel
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        have h00 : ⟪stdBasis 2 0, (c • (1 : FinOp 2)) (stdBasis 2 0)⟫_ℂ = c := by
          rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
          change c * ⟪stdBasis 2 0, stdBasis 2 0⟫_ℂ = c
          rw [inner_stdBasis, ite_eq_left rfl, mul_one]
        have h11 : ⟪stdBasis 2 1, (c • (1 : FinOp 2)) (stdBasis 2 1)⟫_ℂ = c := by
          rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
          change c * ⟪stdBasis 2 1, stdBasis 2 1⟫_ℂ = c
          rw [inner_stdBasis, ite_eq_left rfl, mul_one]
        have h01 : ⟪stdBasis 2 0, (c • (1 : FinOp 2)) (stdBasis 2 1)⟫_ℂ = 0 := by
          rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
          change c * ⟪stdBasis 2 0, stdBasis 2 1⟫_ℂ = 0
          rw [inner_stdBasis, ite_eq_right (by decide), mul_zero]
        have h10 : ⟪stdBasis 2 1, (c • (1 : FinOp 2)) (stdBasis 2 0)⟫_ℂ = 0 := by
          rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
          change c * ⟪stdBasis 2 1, stdBasis 2 0⟫_ℂ = 0
          rw [inner_stdBasis, ite_eq_right (by decide), mul_zero]
        rw [h00, h01, h10, h11, zero_smul, zero_smul, add_zero, add_zero, ← smul_add,
          add_comm, hcar]
      map_star' := fun T ↦ by
        have hst : ∀ i j : Fin 2,
            ⟪stdBasis 2 i, star T (stdBasis 2 j)⟫_ℂ =
              star ⟪stdBasis 2 j, T (stdBasis 2 i)⟫_ℂ := fun i j ↦ by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
            ← inner_conj_symm]
          rfl
        have hse00 : star e00 = e00 := by simp [e00]
        have hse11 : star e11 = e11 := by simp [e11]
        simp only [hst, star_add, star_smul, hse00, hse11, star_star]
        abel }
  have hV_ne : V ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_ne)) hf
  have hVs_ne : star V ≠ 0 := fun h ↦ hV_ne (by rw [← star_star V, h, star_zero])
  have he00_ne : e00 ≠ 0 := fun h ↦ hV_ne (by rw [← he00_mul_V, h, zero_mul])
  have he11_ne : e11 ≠ 0 := fun h ↦ hV_ne (by rw [← hV_mul_e11, h, mul_zero])
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro T hT
    have h00 : ⟪stdBasis 2 0, T (stdBasis 2 0)⟫_ℂ = 0 := by
      have h := congrArg (fun x ↦ e00 * x * e00) hT
      simp only [Φ, StarAlgHom.coe_mk, mul_zero, zero_mul, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, he00_sq, he00_mul_V, hV_e00, he00_Vs, he00_e11, smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right he00_ne
    have h01 : ⟪stdBasis 2 0, T (stdBasis 2 1)⟫_ℂ = 0 := by
      have h := congrArg (fun x ↦ e00 * x * e11) hT
      simp only [Φ, StarAlgHom.coe_mk, mul_zero, zero_mul, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, he00_sq, he00_mul_V, hV_mul_e11, he00_Vs, he00_e11, smul_zero, add_zero,
        zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hV_ne
    have h10 : ⟪stdBasis 2 1, T (stdBasis 2 0)⟫_ℂ = 0 := by
      have h := congrArg (fun x ↦ e11 * x * e00) hT
      simp only [Φ, StarAlgHom.coe_mk, mul_zero, zero_mul, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, he11_e00, he11_V, he11_mul_Vs, hVs_mul_e00, he11_sq, smul_zero, add_zero,
        zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hVs_ne
    have h11 : ⟪stdBasis 2 1, T (stdBasis 2 1)⟫_ℂ = 0 := by
      have h := congrArg (fun x ↦ e11 * x * e11) hT
      simp only [Φ, StarAlgHom.coe_mk, mul_zero, zero_mul, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, he11_e00, he11_V, he11_mul_Vs, hVs_e11, he11_sq, smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right he11_ne
    rw [finOp_eq_sum_matUnit T, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, h00, h01, h10, h11]
  have hsurj : Function.Surjective Φ := by
    let S : StarSubalgebra ℂ B.Alg := Φ.range
    have hfwd_mem : B.fwd ∈ S := by
      refine ⟨((‖B.fwd‖ : ℝ) : ℂ) • matUnit 2 0 1, ?_⟩
      change ⟪stdBasis 2 0, (((‖B.fwd‖ : ℝ) : ℂ) • matUnit 2 0 1) (stdBasis 2 0)⟫_ℂ • e00 +
        ⟪stdBasis 2 0, (((‖B.fwd‖ : ℝ) : ℂ) • matUnit 2 0 1) (stdBasis 2 1)⟫_ℂ • V +
        ⟪stdBasis 2 1, (((‖B.fwd‖ : ℝ) : ℂ) • matUnit 2 0 1) (stdBasis 2 0)⟫_ℂ • star V +
        ⟪stdBasis 2 1, (((‖B.fwd‖ : ℝ) : ℂ) • matUnit 2 0 1) (stdBasis 2 1)⟫_ℂ • e11 = B.fwd
      simp only [FunLike.coe_smul, Pi.smul_apply, matUnit_basis, inner_smul_right,
        Fin.reduceEq, ↓reduceIte, inner_zero_right, inner_stdBasis, mul_zero, mul_one,
        zero_smul, add_zero, zero_add]
      change ((‖B.fwd‖ : ℝ) : ℂ) • (((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.fwd) = B.fwd
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_ne, Complex.ofReal_one, one_smul]
    have hle_adjoin : StarAlgebra.adjoin ℂ ({B.fwd} : Set B.Alg) ≤ S :=
      StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr hfwd_mem)
    have hfin : FiniteDimensional ℂ S.toSubalgebra.toSubmodule := by
      have hspan : S.toSubalgebra.toSubmodule ≤
          Submodule.span ℂ ({e00, V, star V, e11} : Set B.Alg) := by
        rintro _ ⟨T, rfl⟩
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hfd : FiniteDimensional ℂ (Submodule.span ℂ ({e00, V, star V, e11} : Set B.Alg)) :=
        FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
      exact Submodule.finiteDimensional_of_le hspan
    have hclosed : IsClosed (S : Set B.Alg) :=
      Submodule.isClosed_of_finiteDimensional S.toSubalgebra.toSubmodule
    have htop : S = ⊤ := top_unique (by
      rw [← B.generated]
      exact StarSubalgebra.topologicalClosure_minimal hle_adjoin hclosed)
    intro y
    have hy : y ∈ S := by rw [htop]; trivial
    exact hy
  exact (StarAlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩).symm

/-- `B.Alg` is `*-isomorphic` to `FinOp 2` if and only if `B.Alg` is non-commutative and satisfies
Wagner's quadratic commutator identity. -/
theorem nonempty_starAlgEquiv_finOp_two_iff (B : BoundedSystem.{u}) :
    Nonempty (B.Alg ≃⋆ₐ[ℂ] FinOp 2) ↔
      (∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z) ∧ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, ?_⟩
    · intro x y z
      have hfin : ∀ S T U : FinOp 2, Commute ((S * T - T * S) ^ 2) U := by
        intro S T U
        set a₁ := ⟪stdBasis 2 0, S (stdBasis 2 0)⟫_ℂ
        set b₁ := ⟪stdBasis 2 0, S (stdBasis 2 1)⟫_ℂ
        set c₁ := ⟪stdBasis 2 1, S (stdBasis 2 0)⟫_ℂ
        set d₁ := ⟪stdBasis 2 1, S (stdBasis 2 1)⟫_ℂ
        set a₂ := ⟪stdBasis 2 0, T (stdBasis 2 0)⟫_ℂ
        set b₂ := ⟪stdBasis 2 0, T (stdBasis 2 1)⟫_ℂ
        set c₂ := ⟪stdBasis 2 1, T (stdBasis 2 0)⟫_ℂ
        set d₂ := ⟪stdBasis 2 1, T (stdBasis 2 1)⟫_ℂ
        have hS : S = a₁ • matUnit 2 0 0 + b₁ • matUnit 2 0 1 +
            c₁ • matUnit 2 1 0 + d₁ • matUnit 2 1 1 := by
          conv_lhs => rw [finOp_eq_sum_matUnit S]
          simp only [Fin.sum_univ_two, a₁, b₁, c₁, d₁]
          abel
        have hT : T = a₂ • matUnit 2 0 0 + b₂ • matUnit 2 0 1 +
            c₂ • matUnit 2 1 0 + d₂ • matUnit 2 1 1 := by
          conv_lhs => rw [finOp_eq_sum_matUnit T]
          simp only [Fin.sum_univ_two, a₂, b₂, c₂, d₂]
          abel
        have hone : (1 : FinOp 2) = matUnit 2 0 0 + matUnit 2 1 1 := by
          apply finOp_ext_basis
          intro k
          fin_cases k <;> simp [matUnit_basis]
        let α : ℂ := b₁ * c₂ - c₁ * b₂
        let β : ℂ := (a₁ - d₁) * b₂ - (a₂ - d₂) * b₁
        let γ : ℂ := (d₁ - a₁) * c₂ - (d₂ - a₂) * c₁
        have hcomm_eq : S * T - T * S =
            α • matUnit 2 0 0 + β • matUnit 2 0 1 + γ • matUnit 2 1 0 + (-α) • matUnit 2 1 1 := by
          rw [hS, hT]
          simp only [add_mul, mul_add, smul_mul_smul_comm, matUnit_mul, Fin.reduceEq, ↓reduceIte,
            smul_zero, add_zero, zero_add]
          simp only [α, β, γ]
          module
        have hsq_eq : (S * T - T * S) ^ 2 = (α * α + β * γ) • (1 : FinOp 2) := by
          rw [sq, hcomm_eq]
          simp only [add_mul, mul_add, smul_mul_smul_comm, matUnit_mul, Fin.reduceEq, ↓reduceIte,
            smul_zero, add_zero, zero_add, hone, smul_add]
          module
        rw [hsq_eq]
        exact (Commute.one_left U).smul_left _
      have hcomm := hfin (e x) (e y) (e z)
      apply e.injective
      change e ((x * y - y * x) ^ 2 * z) = e (z * (x * y - y * x) ^ 2)
      simp only [map_mul, map_pow, map_sub]
      exact hcomm.eq
    · refine ⟨e.symm (matUnit 2 0 1), e.symm (matUnit 2 1 0), fun hcomm ↦ ?_⟩
      have h := congrArg e hcomm.eq
      simp only [map_mul, e.apply_symm_apply, matUnit_mul, ↓reduceIte] at h
      have h0 := congrArg (fun f : FinOp 2 ↦ f (stdBasis 2 0)) h
      simp only [matUnit_basis, ↓reduceIte, Fin.reduceEq] at h0
      exact stdBasis_ne_zero 2 0 h0
  · rintro ⟨hwag, hnc⟩
    exact ⟨depthTwoEquivFinOpTwoAux B
      (B.commute_sq_commutator_iff_fwd_sq_eq_zero.mp hwag)
      (B.exists_not_commute_iff_fwd_ne_zero.mp hnc)⟩

end BoundedSystem
