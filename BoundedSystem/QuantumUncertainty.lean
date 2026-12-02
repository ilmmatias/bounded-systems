module

public import BoundedSystem.GNS
public import BoundedSystem.PauliClifford
public import BoundedSystem.CausalCutoff
public import BoundedSystem.Entropy

/-!
This module derives the C⋆-algebraic Robertson–Heisenberg uncertainty relation from the GNS
inner-product structure (`GNS.lean`) and proves saturation on every `BoundedSystem` `B`:

- GNS inner-product identities and Cauchy–Schwarz for any positive linear functional `ω : A →ₚ[ℂ] ℂ`
  on a unital C⋆-algebra `A`, `‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re`.
- `stateVariance ω x = (ω (star (x - ω x • 1) * (x - ω x • 1))).re ≥ 0`.
- Robertson–Heisenberg bound for any positive functional `ω` and self-adjoint `x, y`,
  `‖ω (x * y - y * x)‖ ^ 2 ≤ 4 * stateVariance ω x * stateVariance ω y`, together with its
  saturation identity for anticommuting scaled involutions.
- Vacuum variances `stateVariance B.vacuum B.pauliX = 1`, `stateVariance B.vacuum B.pauliY = 1`, and
  normalized half-system state `B.splitLeftState` saturating the Robertson–Heisenberg bound on
  `(B.pauliX, B.pauliY)` inside every `BoundedSystem`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

universe u

section GeneralUncertainty

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- GNS inner product between `π_ω(a) Ω_ω` and `π_ω(b) Ω_ω` equals `ω (star a * b)`. -/
theorem gns_inner_star_mul (ω : A →ₚ[ℂ] ℂ) (a b : A) :
    ⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ =
      ω (star a * b) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  change ⟪gnsCyclicVector ω, (ω.gnsStarAlgHom (star a) * ω.gnsStarAlgHom b) (gnsCyclicVector ω)⟫_ℂ =
    ω (star a * b)
  rw [← map_mul, gns_expectation]

/-- Any positive linear functional `ω : A →ₚ[ℂ] ℂ` commutes with `star`. -/
theorem posMap_star (ω : A →ₚ[ℂ] ℂ) (a : A) : ω (star a) = star (ω a) := by
  have h := gns_inner_star_mul ω a 1
  rw [mul_one, map_one] at h
  have h1 : (1 : ω.GNS →L[ℂ] ω.GNS) (gnsCyclicVector ω) = gnsCyclicVector ω := rfl
  rw [h1] at h
  rw [← h, ← inner_conj_symm, gns_expectation]
  rfl

/-- Norm squared of `π_ω(a) Ω_ω` in `ω.GNS` equals `(ω (star a * a)).re`. -/
theorem gns_norm_sq (ω : A →ₚ[ℂ] ℂ) (a : A) :
    ‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ ^ 2 = (ω (star a * a)).re := by
  have h := gns_inner_star_mul ω a a
  have hre := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at hre
  change ((‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ : ℂ) ^ 2).re = (ω (star a * a)).re at hre
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-- GNS Cauchy–Schwarz inequality for positive linear functionals on a unital C⋆-algebra. -/
theorem gns_cauchy_schwarz (ω : A →ₚ[ℂ] ℂ) (a b : A) :
    ‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re := by
  rw [← gns_inner_star_mul ω a b, ← gns_norm_sq ω a, ← gns_norm_sq ω b]
  have hcs : ‖⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ‖ ≤
      ‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ * ‖ω.gnsStarAlgHom b (gnsCyclicVector ω)‖ :=
    norm_inner_le_norm _ _
  have hsq : ‖⟪ω.gnsStarAlgHom a (gnsCyclicVector ω),
      ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ‖ ^ 2 ≤
      (‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ * ‖ω.gnsStarAlgHom b (gnsCyclicVector ω)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  simpa [mul_pow] using hsq

/-- Variance of an observable `x : A` in a positive linear functional `ω : A →ₚ[ℂ] ℂ`. -/
noncomputable def stateVariance (ω : A →ₚ[ℂ] ℂ) (x : A) : ℝ :=
  (ω (star (x - ω x • (1 : A)) * (x - ω x • (1 : A)))).re

theorem stateVariance_nonneg (ω : A →ₚ[ℂ] ℂ) (x : A) : 0 ≤ stateVariance ω x := by
  unfold stateVariance
  rw [← gns_norm_sq]
  positivity

/-- Robertson–Heisenberg uncertainty relation for any positive functional `ω` and any two
self-adjoint observables `x, y : A`. -/
theorem robertson_heisenberg_uncertainty (ω : A →ₚ[ℂ] ℂ) {x y : A}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    ‖ω (x * y - y * x)‖ ^ 2 ≤ 4 * stateVariance ω x * stateVariance ω y := by
  let dx : A := x - ω x • (1 : A)
  let dy : A := y - ω y • (1 : A)
  have hwx : star (ω x) = ω x := by rw [← posMap_star, hx.star_eq]
  have hwy : star (ω y) = ω y := by rw [← posMap_star, hy.star_eq]
  have hdx : star dx = dx := by
    simp only [dx, star_sub, star_smul, star_one, hx.star_eq, hwx]
  have hdy : star dy = dy := by
    simp only [dy, star_sub, star_smul, star_one, hy.star_eq, hwy]
  have hcomm : dx * dy - dy * dx = x * y - y * x := by
    simp only [dx, dy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_sub, smul_smul, mul_comm (ω x) (ω y)]
    abel
  have hconj : ω (dy * dx) = star (ω (dx * dy)) := by
    rw [← posMap_star, star_mul, hdx, hdy]
  have hdiff : ω (x * y - y * x) = ω (dx * dy) - star (ω (dx * dy)) := by
    rw [← hcomm, map_sub, hconj]
  have hnorm : ‖ω (x * y - y * x)‖ ≤ 2 * ‖ω (dx * dy)‖ := by
    rw [hdiff]
    calc
      ‖ω (dx * dy) - star (ω (dx * dy))‖ ≤ ‖ω (dx * dy)‖ + ‖star (ω (dx * dy))‖ :=
        norm_sub_le _ _
      _ = 2 * ‖ω (dx * dy)‖ := by rw [norm_star]; ring
  have hsq : ‖ω (x * y - y * x)‖ ^ 2 ≤ 4 * ‖ω (dx * dy)‖ ^ 2 := by
    have h1 : ‖ω (x * y - y * x)‖ ^ 2 ≤ (2 * ‖ω (dx * dy)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
  have hcs : ‖ω (dx * dy)‖ ^ 2 ≤ stateVariance ω x * stateVariance ω y := by
    have h := gns_cauchy_schwarz ω dx dy
    rw [hdx] at h
    simpa [stateVariance, dx, dy, hdx, hdy] using h
  linarith

omit [StarOrderedRing A] in
/-- Saturation of the Robertson–Heisenberg uncertainty relation for any centered anticommuting
scaled involutions `x, y` in a normalized state `ω` with `‖ω (x * y)‖ = r ^ 2`. -/
theorem robertson_heisenberg_uncertainty_eq_of_anticommute (ω : A →ₚ[ℂ] ℂ)
    {x y : A} {r : ℝ} (h1 : ω 1 = 1) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (hωx : ω x = 0) (hωy : ω y = 0)
    (hxsq : x ^ 2 = ((r ^ 2 : ℝ) : ℂ) • (1 : A))
    (hysq : y ^ 2 = ((r ^ 2 : ℝ) : ℂ) • (1 : A))
    (hanti : x * y + y * x = 0) (hxy : ‖ω (x * y)‖ = r ^ 2) :
    ‖ω (x * y - y * x)‖ ^ 2 = 4 * stateVariance ω x * stateVariance ω y := by
  have hvarx : stateVariance ω x = r ^ 2 := by
    unfold stateVariance
    rw [hωx, zero_smul, sub_zero, hx.star_eq, ← sq, hxsq, map_smul, h1, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  have hvary : stateVariance ω y = r ^ 2 := by
    unfold stateVariance
    rw [hωy, zero_smul, sub_zero, hy.star_eq, ← sq, hysq, map_smul, h1, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  have hyx : y * x = -(x * y) := eq_neg_of_add_eq_zero_right hanti
  have hcomm : x * y - y * x = (2 : ℂ) • (x * y) := by
    rw [hyx, sub_neg_eq_add, ← two_smul ℂ]
  rw [hcomm, map_smul, smul_eq_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hxy, hvarx, hvary]
  ring

end GeneralUncertainty

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Robertson–Heisenberg uncertainty relation for `B.pauliX` and `B.pauliY` in `B.vacuum`. -/
theorem pauliX_pauliY_vacuum_uncertainty :
    ‖B.vacuum (adOp B.pauliX B.pauliY)‖ ^ 2 ≤
      4 * stateVariance B.vacuum B.pauliX * stateVariance B.vacuum B.pauliY :=
  robertson_heisenberg_uncertainty B.vacuum B.isSelfAdjoint_pauliX B.isSelfAdjoint_pauliY

theorem vacuum_variance_pauliX : stateVariance B.vacuum B.pauliX = 1 := by
  unfold stateVariance
  rw [B.vacuum_pauliX, zero_smul, sub_zero, B.isSelfAdjoint_pauliX.star_eq, B.pauliX_mul_self,
    B.vacuum_one, Complex.one_re]

theorem vacuum_variance_pauliY : stateVariance B.vacuum B.pauliY = 1 := by
  unfold stateVariance
  rw [B.vacuum_pauliY, zero_smul, sub_zero, B.isSelfAdjoint_pauliY.star_eq, B.pauliY_mul_self,
    B.vacuum_one, Complex.one_re]

theorem vacuum_variance_pauliZ : stateVariance B.vacuum B.pauliZ = 1 := by
  unfold stateVariance
  rw [B.vacuum_pauliZ, zero_smul, sub_zero, B.isSelfAdjoint_pauliZ.star_eq, B.pauliZ_mul_self,
    B.vacuum_one, Complex.one_re]

/-- Normalized half-system state `x ↦ 2 * B.vacuum ((s₁ s₁*) * x * (s₁ s₁*))` supported on the left
recursive splitting sector. -/
noncomputable def splitLeftState : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun x ↦
        (2 : ℂ) * B.vacuum ((B.splitLeft * star B.splitLeft) * x * (B.splitLeft * star B.splitLeft))
      map_add' := fun x y ↦ by rw [mul_add, add_mul, map_add, mul_add]
      map_smul' := fun c x ↦ by
        rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
        ring }
  monotone' := monotone_of_nonneg_star_mul_self
    { toFun := fun x ↦
        (2 : ℂ) * B.vacuum ((B.splitLeft * star B.splitLeft) * x * (B.splitLeft * star B.splitLeft))
      map_add' := fun x y ↦ by rw [mul_add, add_mul, map_add, mul_add]
      map_smul' := fun c x ↦ by
        rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
        ring }
    fun s ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hP := B.isRecursiveSplitting_split.isProjection_left
      have heq : (B.splitLeft * star B.splitLeft) * (star s * s) *
          (B.splitLeft * star B.splitLeft) =
          star (s * (B.splitLeft * star B.splitLeft)) *
            (s * (B.splitLeft * star B.splitLeft)) := by
        rw [star_mul, hP.2.star_eq]
        simp only [mul_assoc]
      rw [heq]
      exact mul_nonneg (by norm_num : (0 : ℂ) ≤ 2) (B.vacuum_nonneg (star_mul_self_nonneg _))

@[simp]
theorem splitLeftState_apply (x : B.Alg) :
    B.splitLeftState x =
      (2 : ℂ) *
        B.vacuum ((B.splitLeft * star B.splitLeft) * x * (B.splitLeft * star B.splitLeft)) :=
  rfl

@[simp]
theorem splitLeftState_one : B.splitLeftState 1 = 1 := by
  have hP := B.isRecursiveSplitting_split.isProjection_left
  rw [splitLeftState_apply, mul_one, hP.1]
  have hv : B.vacuum (B.splitLeft * star B.splitLeft) = (2 : ℂ)⁻¹ := by
    simpa [mul_one, B.vacuum_one] using B.vacuum_left_conj 1
  rw [hv]
  norm_num

/-- Saturation of the Robertson–Heisenberg uncertainty relation for `(B.pauliX, B.pauliY)` in
`B.splitLeftState` on every `BoundedSystem`. -/
theorem pauliX_pauliY_splitLeftState_uncertainty_eq :
    ‖B.splitLeftState (adOp B.pauliX B.pauliY)‖ ^ 2 =
      4 * stateVariance B.splitLeftState B.pauliX * stateVariance B.splitLeftState B.pauliY := by
  have hs := B.isRecursiveSplitting_split
  let P1 : B.Alg := B.splitLeft * star B.splitLeft
  have hP1e : P1 * (B.splitLeft * star B.splitRight) * P1 = 0 := by
    calc
      P1 * (B.splitLeft * star B.splitRight) * P1
        = P1 * B.splitLeft * (star B.splitRight * B.splitLeft) * star B.splitLeft := by
            simp only [P1, mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  have hP1es : P1 * star (B.splitLeft * star B.splitRight) * P1 = 0 := by
    calc
      P1 * star (B.splitLeft * star B.splitRight) * P1
        = B.splitLeft * (star B.splitLeft * B.splitRight) * star B.splitLeft * P1 := by
            simp only [P1, star_mul, star_star, mul_assoc]
      _ = 0 := by rw [hs.star_left_mul_right, mul_zero, zero_mul, zero_mul]
  have hx0 : B.splitLeftState B.pauliX = 0 := by
    rw [splitLeftState_apply, pauliX, symGenOf, mul_add, add_mul, hP1e, hP1es, add_zero, map_zero,
      mul_zero]
  have hy0 : B.splitLeftState B.pauliY = 0 := by
    rw [splitLeftState_apply, pauliY, fluxGenOf, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      hP1e, hP1es, sub_zero, smul_zero, map_zero, mul_zero]
  have hP1Z : P1 * B.pauliZ * P1 = P1 := by
    have h12 : P1 * (B.splitRight * star B.splitRight) = 0 := by
      calc
        P1 * (B.splitRight * star B.splitRight)
          = B.splitLeft * (star B.splitLeft * B.splitRight) * star B.splitRight := by
              simp only [P1, mul_assoc]
        _ = 0 := by rw [hs.star_left_mul_right, mul_zero, zero_mul]
    rw [pauliZ, mul_sub, hs.isProjection_left.1, h12, sub_zero, hs.isProjection_left.1]
  have hZ1 : B.splitLeftState B.pauliZ = 1 := by
    rw [splitLeftState_apply, show B.splitLeft * star B.splitLeft = P1 from rfl, hP1Z]
    have hv : B.vacuum P1 = (2 : ℂ)⁻¹ := by
      simpa [P1, mul_one, B.vacuum_one] using B.vacuum_left_conj 1
    rw [hv]
    norm_num
  have hxy : ‖B.splitLeftState (B.pauliX * B.pauliY)‖ = 1 ^ 2 := by
    rw [B.pauliX_mul_pauliY, map_smul, hZ1, smul_eq_mul, mul_one, norm_neg, Complex.norm_I, one_pow]
  rw [adOp_apply]
  exact robertson_heisenberg_uncertainty_eq_of_anticommute B.splitLeftState B.splitLeftState_one
    B.isSelfAdjoint_pauliX B.isSelfAdjoint_pauliY hx0 hy0
    (by simpa using B.pauliX_sq) (by simpa using B.pauliY_sq) B.pauliX_anticommute_pauliY hxy

end BoundedSystem
