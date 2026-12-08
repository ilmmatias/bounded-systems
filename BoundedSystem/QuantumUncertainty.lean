module

public import BoundedSystem.GNS
public import BoundedSystem.PauliClifford
public import BoundedSystem.CausalCutoff
public import BoundedSystem.Entropy

/-!
This module derives the C⋆-algebraic Robertson-Heisenberg uncertainty relation from the GNS
inner-product structure (`GNS.lean`) and proves saturation for a `BoundedSystem`:

- `gns_norm` relates the GNS Hilbert norm of `π_ω(a) Ω_ω` to `Real.sqrt (ω (star a * a)).re`.
- `gns_cauchy_schwarz_op` bounds `‖ω (star a * T a)‖` by the product of GNS norms for any bounded
  linear operator `T : B.Alg →L[ℂ] B.Alg`.
- `stateVariance ω x = (ω (star (x - ω x • 1) * (x - ω x • 1))).re ≥ 0`.
- `robertson_heisenberg_uncertainty_op` derives the uncertainty bound between a self-adjoint element
  `x` and `T x`.
- `exists_uncertainty_saturation` constructs a normalized state and non-commuting self-adjoint
  elements saturating the uncertainty bound with nonzero commutator expectation on `B`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

universe u

section GeneralUncertainty

variable {B : BoundedSystem.{u}}

/-- Norm of `π_ω(a) Ω_ω` in `ω.GNS` equals `Real.sqrt (ω (star a * a)).re`. -/
theorem gns_norm (ω : B.Alg →ₚ[ℂ] ℂ) (a : B.Alg) :
    ‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ = Real.sqrt (ω (star a * a)).re := by
  have h : ⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom a (gnsCyclicVector ω)⟫_ℂ =
      ω (star a * a) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star]
    change ⟪gnsCyclicVector ω,
      (ω.gnsStarAlgHom (star a) * ω.gnsStarAlgHom a) (gnsCyclicVector ω)⟫_ℂ = ω (star a * a)
    rw [← map_mul, gns_expectation]
  have hre := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at hre
  change ((‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ : ℂ) ^ 2).re = (ω (star a * a)).re at hre
  rw [← Complex.ofReal_pow, Complex.ofReal_re, sq] at hre
  rw [← hre, Real.sqrt_mul_self (norm_nonneg _)]

/-- Operator-level GNS Cauchy-Schwarz inequality for a positive functional `ω` and bounded linear
operator `T : B.Alg →L[ℂ] B.Alg`. -/
theorem gns_cauchy_schwarz_op (ω : B.Alg →ₚ[ℂ] ℂ) (T : B.Alg →L[ℂ] B.Alg) (a : B.Alg) :
    ‖ω (star a * T a)‖ ≤ Real.sqrt ((ω (star a * a)).re * (ω (star (T a) * T a)).re) := by
  have hinner : ⟪ω.gnsStarAlgHom a (gnsCyclicVector ω),
      ω.gnsStarAlgHom (T a) (gnsCyclicVector ω)⟫_ℂ = ω (star a * T a) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star]
    change ⟪gnsCyclicVector ω,
      (ω.gnsStarAlgHom (star a) * ω.gnsStarAlgHom (T a)) (gnsCyclicVector ω)⟫_ℂ = ω (star a * T a)
    rw [← map_mul, gns_expectation]
  rw [← hinner]
  have hcs : ‖⟪ω.gnsStarAlgHom a (gnsCyclicVector ω),
      ω.gnsStarAlgHom (T a) (gnsCyclicVector ω)⟫_ℂ‖ ≤
      ‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ *
        ‖ω.gnsStarAlgHom (T a) (gnsCyclicVector ω)‖ :=
    norm_inner_le_norm _ _
  have hnn_a : 0 ≤ (ω (star a * a)).re :=
    (Complex.le_def.mp (posMap_nonneg ω (star_mul_self_nonneg a))).1
  rw [gns_norm ω a, gns_norm ω (T a), ← Real.sqrt_mul hnn_a] at hcs
  exact hcs

/-- Variance of an element `x : B.Alg` in a positive linear functional `ω : B.Alg →ₚ[ℂ] ℂ`. -/
noncomputable def stateVariance (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : ℝ :=
  (ω (star (x - ω x • (1 : B.Alg)) * (x - ω x • (1 : B.Alg)))).re

theorem stateVariance_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : 0 ≤ stateVariance ω x :=
  (Complex.le_def.mp (posMap_nonneg ω (star_mul_self_nonneg _))).1

/-- A centered self-adjoint involution (`ω x = 0`, `star x * x = 1`) has unit variance in a
normalized state `ω`. -/
theorem stateVariance_eq_one_of_centered_involution {ω : B.Alg →ₚ[ℂ] ℂ} (hOne : ω 1 = 1)
    {x : B.Alg} (_hx : IsSelfAdjoint x) (hZero : ω x = 0) (hsq : star x * x = 1) :
    stateVariance ω x = 1 := by
  unfold stateVariance
  rw [hZero, zero_smul, sub_zero, hsq, hOne, Complex.one_re]

/-- Operator-level Robertson-Heisenberg uncertainty relation for a positive functional `ω`, a
bounded linear operator `T`, and a self-adjoint element `x` with self-adjoint `T x`. -/
theorem robertson_heisenberg_uncertainty_op (ω : B.Alg →ₚ[ℂ] ℂ) (T : B.Alg →L[ℂ] B.Alg)
    {x : B.Alg} (hx : IsSelfAdjoint x) (hTx : IsSelfAdjoint (T x)) :
    ω (adOp x (T x)) =
      ω ((x - ω x • 1) * (T x - ω (T x) • 1)) -
        star (ω ((x - ω x • 1) * (T x - ω (T x) • 1))) ∧
    ‖ω (adOp x (T x))‖ ≤
      ‖ω ((x - ω x • 1) * (T x - ω (T x) • 1))‖ +
        ‖ω ((T x - ω (T x) • 1) * (x - ω x • 1))‖ ∧
    ‖ω ((x - ω x • 1) * (T x - ω (T x) • 1))‖ *
        ‖ω ((T x - ω (T x) • 1) * (x - ω x • 1))‖ ≤
      stateVariance ω x * stateVariance ω (T x) ∧
    |(ω ((x - ω x • 1) * (T x - ω (T x) • 1))).im| ≤
      Real.sqrt (stateVariance ω x * stateVariance ω (T x)) := by
  let dx : B.Alg := x - ω x • (1 : B.Alg)
  let dy : B.Alg := T x - ω (T x) • (1 : B.Alg)
  have hwx : star (ω x) = ω x := by rw [← posMap_star, hx.star_eq]
  have hwy : star (ω (T x)) = ω (T x) := by rw [← posMap_star, hTx.star_eq]
  have hdx : star dx = dx := by
    simp only [dx, star_sub, star_smul, star_one, hx.star_eq, hwx]
  have hdy : star dy = dy := by
    simp only [dy, star_sub, star_smul, star_one, hTx.star_eq, hwy]
  have hcomm_eq : adOp x (T x) = dx * dy - dy * dx := by
    change x * T x - T x * x = dx * dy - dy * dx
    dsimp only [dx, dy]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      one_mul, mul_one, mul_comm (ω (T x)) (ω x)]
    abel
  have hstar_prod : star (dx * dy) = dy * dx := by rw [star_mul, hdx, hdy]
  have hω_sub : ω (adOp x (T x)) = ω (dx * dy) - ω (dy * dx) := by rw [hcomm_eq, map_sub]
  have hω_comm : ω (adOp x (T x)) = ω (dx * dy) - star (ω (dx * dy)) := by
    rw [hω_sub, ← posMap_star, hstar_prod]
  have hnorm_tri : ‖ω (adOp x (T x))‖ ≤ ‖ω (dx * dy)‖ + ‖ω (dy * dx)‖ := by
    rw [hω_sub]; exact norm_sub_le _ _
  have hnorm_sym : ‖ω (dy * dx)‖ = ‖ω (dx * dy)‖ := by
    rw [← hstar_prod, posMap_star ω, norm_star]
  have hcs_lin : ‖ω (dx * dy)‖ ≤ Real.sqrt (stateVariance ω x * stateVariance ω (T x)) := by
    have hinner : ⟪ω.gnsStarAlgHom dx (gnsCyclicVector ω),
        ω.gnsStarAlgHom dy (gnsCyclicVector ω)⟫_ℂ = ω (star dx * dy) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star]
      change ⟪gnsCyclicVector ω,
        (ω.gnsStarAlgHom (star dx) * ω.gnsStarAlgHom dy) (gnsCyclicVector ω)⟫_ℂ = ω (star dx * dy)
      rw [← map_mul, gns_expectation]
    rw [hdx] at hinner
    rw [← hinner]
    have hcs : ‖⟪ω.gnsStarAlgHom dx (gnsCyclicVector ω),
        ω.gnsStarAlgHom dy (gnsCyclicVector ω)⟫_ℂ‖ ≤
        ‖ω.gnsStarAlgHom dx (gnsCyclicVector ω)‖ *
          ‖ω.gnsStarAlgHom dy (gnsCyclicVector ω)‖ :=
      norm_inner_le_norm _ _
    have hnn_a : 0 ≤ (ω (star dx * dx)).re :=
      (Complex.le_def.mp (posMap_nonneg ω (star_mul_self_nonneg dx))).1
    rw [gns_norm ω dx, gns_norm ω dy, ← Real.sqrt_mul hnn_a] at hcs
    exact hcs
  have hcs : ‖ω (dx * dy)‖ * ‖ω (dx * dy)‖ ≤ stateVariance ω x * stateVariance ω (T x) := by
    have hnn : 0 ≤ stateVariance ω x * stateVariance ω (T x) :=
      mul_nonneg (stateVariance_nonneg ω x) (stateVariance_nonneg ω (T x))
    calc ‖ω (dx * dy)‖ * ‖ω (dx * dy)‖
        ≤ Real.sqrt (stateVariance ω x * stateVariance ω (T x)) *
            Real.sqrt (stateVariance ω x * stateVariance ω (T x)) :=
          mul_le_mul hcs_lin hcs_lin (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = stateVariance ω x * stateVariance ω (T x) := Real.mul_self_sqrt hnn
  have hprod : ‖ω (dx * dy)‖ * ‖ω (dy * dx)‖ ≤ stateVariance ω x * stateVariance ω (T x) := by
    rwa [hnorm_sym]
  have him : |(ω (dx * dy)).im| ≤ ‖ω (dx * dy)‖ := Complex.abs_im_le_norm (ω (dx * dy))
  exact ⟨hω_comm, hnorm_tri, hprod, him.trans hcs_lin⟩

end GeneralUncertainty

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a normalized state and two non-commuting self-adjoint elements saturating the
Robertson-Heisenberg uncertainty bound with nonzero commutator expectation. -/
theorem exists_uncertainty_saturation :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (rotY : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X : B.Alg),
      ω 1 = 1 ∧ IsSelfAdjoint X ∧ IsSelfAdjoint (rotY X) ∧
      ω X = 0 ∧ ω (rotY X) = 0 ∧
      |(ω (X * rotY X)).im| =
        Real.sqrt (stateVariance ω X * stateVariance ω (rotY X)) ∧
      ω (adOp X (rotY X)) ≠ 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, rotY, rotZ, X, hω1, _, _, _, _, _, hX_sa, hY_sa, hZ_sa,
      hXsq, hYsq, hZsq, hXY, _, hXYanti, _, _, _, _, _, _, _, hωX, hωY, hωZ⟩
  set Y := rotY X
  set Z := rotZ X
  have hZsq' : Z * Z = 1 := by rwa [hZ_sa.star_eq] at hZsq
  let P : B.Alg := ((2 : ℂ)⁻¹) • (1 + Z)
  have hP_sa : IsSelfAdjoint P := by
    change star (((2 : ℂ)⁻¹) • (1 + Z)) = ((2 : ℂ)⁻¹) • (1 + Z)
    rw [star_smul, star_add, star_one, hZ_sa.star_eq]; congr 1; simp
  have hPsq : P * P = P := by
    dsimp only [P]
    rw [smul_mul_smul_comm, add_mul, mul_add 1, mul_add Z, one_mul, one_mul, mul_one, hZsq']
    have h2 : (1 + Z) + (Z + 1) = (2 : ℂ) • (1 + Z) := by rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hP : IsProjection P := ⟨by rw [hP_sa.star_eq]; exact hPsq, hP_sa⟩
  have hωP : ω P = (2 : ℂ)⁻¹ := by
    dsimp only [P]; rw [map_smul, map_add, hω1, hωZ, add_zero, smul_eq_mul, mul_one]
  have hposP : 0 < (ω P).re := by rw [hωP]; norm_num
  let φ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun a ↦ (2 : ℂ) * ω (P * a * P)
          map_add' := fun a b ↦ by simp only [mul_add, add_mul, map_add]
          map_smul' := fun c a ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul,
              smul_eq_mul]
            ring }
      monotone' := fun x y hxy ↦ by
        have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have hconj : (0 : B.Alg) ≤ P * (y - x) * P := by
          rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hsub
          rcases hsub with ⟨w, hw⟩
          have heq : P * (y - x) * P = star (w * P) * (w * P) := by
            rw [hw, star_mul, hP.2.star_eq]; simp only [mul_assoc]
          rw [heq]; exact star_mul_self_nonneg _
        have h2 : (0 : ℂ) ≤ (2 : ℂ) := by norm_num
        have hd : (2 : ℂ) * ω (P * y * P) - (2 : ℂ) * ω (P * x * P) =
            (2 : ℂ) * ω (P * (y - x) * P) := by simp only [mul_sub, sub_mul, map_sub]
        change (2 : ℂ) * ω (P * x * P) ≤ (2 : ℂ) * ω (P * y * P)
        exact sub_nonneg.mp (by rw [hd]; exact mul_nonneg h2 (posMap_nonneg ω hconj)) }
  have hφ1 : φ 1 = 1 := by
    change (2 : ℂ) * ω (P * 1 * P) = 1
    rw [mul_one, hPsq, hωP]; norm_num
  have hPZ : P * Z * P = P := by
    have h1 : P * Z = P := by
      dsimp only [P]; rw [smul_mul_assoc, add_mul, one_mul, hZsq', add_comm]
    rw [h1, hPsq]
  have hφZ : φ Z = 1 := by
    change (2 : ℂ) * ω (P * Z * P) = 1
    rw [hPZ, hωP]; norm_num
  have hZX : Z * X = (-Complex.I) • Y := by
    have h1 : X * Y = (-Complex.I) • Z := hXY
    have h2 : X * (X * Y) = (-Complex.I) • (X * Z) := by rw [h1, mul_smul_comm]
    have hXsq' : X * X = 1 := by rwa [hX_sa.star_eq] at hXsq
    rw [← mul_assoc, hXsq', one_mul] at h2
    have hXZ : X * Z = Complex.I • Y := by
      have h3 := congrArg (Complex.I • ·) h2
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h3
      exact h3.symm
    have h3 := congrArg star hXZ
    rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq,
      Complex.star_def, Complex.conj_I] at h3
    exact h3
  have hXZ_anti : Z * X + X * Z = 0 := by
    have h1 := congrArg star hZX
    rw [star_mul, hX_sa.star_eq, hZ_sa.star_eq, star_smul, hY_sa.star_eq,
      star_neg, Complex.star_def, Complex.conj_I, neg_neg] at h1
    rw [hZX, h1, neg_smul, neg_add_cancel]
  have hYZ_anti : Z * Y + Y * Z = 0 := by
    have h1 : Z * Y = Complex.I • X := by
      have hZ_eq : Z = Complex.I • (X * Y) := by
        rw [hXY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      rw [hZ_eq, smul_mul_assoc, mul_assoc, (show Y * Y = 1 by rwa [hY_sa.star_eq] at hYsq),
        mul_one]
    have h2 := congrArg star h1
    rw [star_mul, hY_sa.star_eq, hZ_sa.star_eq, star_smul, hX_sa.star_eq,
      Complex.star_def, Complex.conj_I] at h2
    rw [h1, h2, neg_smul, add_neg_cancel]
  have hPXP : P * X * P = 0 := by
    have h1 : (1 + Z) * X * (1 + Z) = 0 := by
      rw [add_mul, one_mul, add_mul, mul_add, mul_add, mul_one, mul_one,
        eq_neg_of_add_eq_zero_left hXZ_anti, neg_mul, mul_assoc, hZsq', mul_one,
        eq_neg_of_add_eq_zero_right hXZ_anti]
      abel
    dsimp only [P]
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, h1, smul_zero, smul_zero]
  have hPYP : P * Y * P = 0 := by
    have h1 : (1 + Z) * Y * (1 + Z) = 0 := by
      rw [add_mul, one_mul, add_mul, mul_add, mul_add, mul_one, mul_one,
        eq_neg_of_add_eq_zero_left hYZ_anti, neg_mul, mul_assoc, hZsq', mul_one,
        eq_neg_of_add_eq_zero_right hYZ_anti]
      abel
    dsimp only [P]
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, h1, smul_zero, smul_zero]
  have hφX : φ X = 0 := by
    change (2 : ℂ) * ω (P * X * P) = 0
    rw [hPXP, map_zero, mul_zero]
  have hφY : φ Y = 0 := by
    change (2 : ℂ) * ω (P * Y * P) = 0
    rw [hPYP, map_zero, mul_zero]
  have hvarX : stateVariance φ X = 1 := by
    unfold stateVariance; rw [hφX, zero_smul, sub_zero, hXsq, hφ1, Complex.one_re]
  have hvarY : stateVariance φ Y = 1 := by
    unfold stateVariance; rw [hφY, zero_smul, sub_zero, hYsq, hφ1, Complex.one_re]
  have hφXY : φ (X * Y) = -Complex.I := by
    rw [hXY, map_smul, hφZ, smul_eq_mul, mul_one]
  have hsat : |(φ (X * Y)).im| = Real.sqrt (stateVariance φ X * stateVariance φ Y) := by
    rw [hφXY, hvarX, hvarY, mul_one, Real.sqrt_one]; simp
  have hcomm_ne : φ (adOp X Y) ≠ 0 := by
    change φ (X * Y - Y * X) ≠ 0
    rw [eq_neg_of_add_eq_zero_right hXYanti, sub_neg_eq_add, map_add, hφXY]
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  exact ⟨φ, rotY, X, hφ1, hX_sa, hY_sa, hφX, hφY, hsat, hcomm_ne⟩

end BoundedSystem
