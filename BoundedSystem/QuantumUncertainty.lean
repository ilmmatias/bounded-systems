module

public import BoundedSystem.GNS
public import BoundedSystem.PauliClifford
public import BoundedSystem.CausalCutoff
public import BoundedSystem.Entropy

/-!
This module derives the C⋆-algebraic Robertson–Heisenberg uncertainty relation from the GNS
inner-product structure (`GNS.lean`) and proves saturation on `BoundedSystem`:

- GNS inner-product identities and Cauchy–Schwarz for positive linear functionals `ω : A →ₚ[ℂ] ℂ`,
  `‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re`.
- `stateVariance ω x = (ω (star (x - ω x • 1) * (x - ω x • 1))).re ≥ 0`.
- Robertson–Heisenberg bound for self-adjoint `x, y`,
  `‖ω (x * y - y * x)‖ ^ 2 ≤ 4 * stateVariance ω x * stateVariance ω y`, together with its
  saturation identity for anticommuting scaled involutions.
- Variances `stateVariance (splittingVacuum hs) (B.pauliX/Y/Z s₁ s₂) = 1` and normalized
  half-system state `splitLeftState hs` saturating the bound on `(B.pauliX s₁ s₂, B.pauliY s₁ s₂)`.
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

section SplittingUncertainty

variable {B} {s₁ s₂ : B.Alg}

/-- Robertson–Heisenberg uncertainty relation for `B.pauliX s₁ s₂` and `B.pauliY s₁ s₂` in
`splittingVacuum hs`. -/
theorem pauliX_pauliY_splittingVacuum_uncertainty (hs : B.IsRecursiveSplitting s₁ s₂) :
    ‖splittingVacuum hs (adOp (B.pauliX s₁ s₂) (B.pauliY s₁ s₂))‖ ^ 2 ≤
      4 * stateVariance (splittingVacuum hs) (B.pauliX s₁ s₂) *
        stateVariance (splittingVacuum hs) (B.pauliY s₁ s₂) :=
  robertson_heisenberg_uncertainty (splittingVacuum hs)
    (isSelfAdjoint_pauliX s₁ s₂) (isSelfAdjoint_pauliY s₁ s₂)

theorem splittingVacuum_variance_pauliX (hs : B.IsRecursiveSplitting s₁ s₂) :
    stateVariance (splittingVacuum hs) (B.pauliX s₁ s₂) = 1 := by
  unfold stateVariance
  rw [splittingVacuum_pauliX hs, zero_smul, sub_zero, (isSelfAdjoint_pauliX s₁ s₂).star_eq,
    pauliX_mul_self hs, splittingVacuum_one hs, Complex.one_re]

theorem splittingVacuum_variance_pauliY (hs : B.IsRecursiveSplitting s₁ s₂) :
    stateVariance (splittingVacuum hs) (B.pauliY s₁ s₂) = 1 := by
  unfold stateVariance
  rw [splittingVacuum_pauliY hs, zero_smul, sub_zero, (isSelfAdjoint_pauliY s₁ s₂).star_eq,
    pauliY_mul_self hs, splittingVacuum_one hs, Complex.one_re]

theorem splittingVacuum_variance_pauliZ (hs : B.IsRecursiveSplitting s₁ s₂) :
    stateVariance (splittingVacuum hs) (B.pauliZ s₁ s₂) = 1 := by
  unfold stateVariance
  rw [splittingVacuum_pauliZ hs, zero_smul, sub_zero, (isSelfAdjoint_pauliZ s₁ s₂).star_eq,
    pauliZ_mul_self hs, splittingVacuum_one hs, Complex.one_re]

/-- Normalized half-system state `x ↦ 2 * splittingVacuum hs ((s₁ s₁*) * x * (s₁ s₁*))` supported
on the left sector of a recursive splitting `(s₁, s₂)`. -/
noncomputable def splitLeftState (hs : B.IsRecursiveSplitting s₁ s₂) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun x ↦
        (2 : ℂ) * splittingVacuum hs ((s₁ * star s₁) * x * (s₁ * star s₁))
      map_add' := fun x y ↦ by rw [mul_add, add_mul, map_add, mul_add]
      map_smul' := fun c x ↦ by
        rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
        ring }
  monotone' := monotone_of_nonneg_star_mul_self
    { toFun := fun x ↦
        (2 : ℂ) * splittingVacuum hs ((s₁ * star s₁) * x * (s₁ * star s₁))
      map_add' := fun x y ↦ by rw [mul_add, add_mul, map_add, mul_add]
      map_smul' := fun c x ↦ by
        rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
        ring }
    fun s ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hP := hs.isProjection_left
      have heq : (s₁ * star s₁) * (star s * s) * (s₁ * star s₁) =
          star (s * (s₁ * star s₁)) * (s * (s₁ * star s₁)) := by
        rw [star_mul, hP.2.star_eq]
        simp only [mul_assoc]
      rw [heq]
      exact mul_nonneg (by norm_num : (0 : ℂ) ≤ 2)
        (posMap_nonneg (splittingVacuum hs) (star_mul_self_nonneg _))

@[simp]
theorem splitLeftState_apply (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    splitLeftState hs x = (2 : ℂ) * splittingVacuum hs ((s₁ * star s₁) * x * (s₁ * star s₁)) :=
  rfl

@[simp]
theorem splitLeftState_one (hs : B.IsRecursiveSplitting s₁ s₂) :
    splitLeftState hs 1 = 1 := by
  have hP := hs.isProjection_left
  rw [splitLeftState_apply, mul_one, hP.1]
  have hv : splittingVacuum hs (s₁ * star s₁) = (2 : ℂ)⁻¹ := by
    have h := kFold_conj hs.isCuntzTuple (splittingVacuum_coarseMap hs)
      (i := 0) (j := 0) (by omega) (by omega) 1
    simpa [pairTuple, splittingVacuum_one hs] using h
  rw [hv]
  norm_num

/-- Saturation of the Robertson–Heisenberg uncertainty relation for
`(B.pauliX s₁ s₂, B.pauliY s₁ s₂)` in `splitLeftState hs`. -/
theorem pauliX_pauliY_splitLeftState_uncertainty_eq (hs : B.IsRecursiveSplitting s₁ s₂) :
    ‖splitLeftState hs (adOp (B.pauliX s₁ s₂) (B.pauliY s₁ s₂))‖ ^ 2 =
      4 * stateVariance (splitLeftState hs) (B.pauliX s₁ s₂) *
        stateVariance (splitLeftState hs) (B.pauliY s₁ s₂) := by
  let P1 : B.Alg := s₁ * star s₁
  have hP1e : P1 * (s₁ * star s₂) * P1 = 0 := by
    calc
      P1 * (s₁ * star s₂) * P1 = P1 * s₁ * (star s₂ * s₁) * star s₁ := by simp only [P1, mul_assoc]
      _ = 0 := by rw [hs.star_right_mul_left, mul_zero, zero_mul]
  have hP1es : P1 * star (s₁ * star s₂) * P1 = 0 := by
    calc
      P1 * star (s₁ * star s₂) * P1 = s₁ * (star s₁ * s₂) * star s₁ * P1 := by
        simp only [P1, star_mul, star_star, mul_assoc]
      _ = 0 := by rw [hs.star_left_mul_right, mul_zero, zero_mul, zero_mul]
  have hx0 : splitLeftState hs (B.pauliX s₁ s₂) = 0 := by
    rw [splitLeftState_apply, pauliX, symGenOf, mul_add, add_mul, hP1e, hP1es, add_zero, map_zero,
      mul_zero]
  have hy0 : splitLeftState hs (B.pauliY s₁ s₂) = 0 := by
    rw [splitLeftState_apply, pauliY, fluxGenOf, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      hP1e, hP1es, sub_zero, smul_zero, map_zero, mul_zero]
  have hP1Z : P1 * B.pauliZ s₁ s₂ * P1 = P1 := by
    have h12 : P1 * (s₂ * star s₂) = 0 := by
      calc
        P1 * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by simp only [P1, mul_assoc]
        _ = 0 := by rw [hs.star_left_mul_right, mul_zero, zero_mul]
    rw [pauliZ, mul_sub, hs.isProjection_left.1, h12, sub_zero, hs.isProjection_left.1]
  have hZ1 : splitLeftState hs (B.pauliZ s₁ s₂) = 1 := by
    rw [splitLeftState_apply, show s₁ * star s₁ = P1 from rfl, hP1Z]
    have hv : splittingVacuum hs P1 = (2 : ℂ)⁻¹ := by
      have h := kFold_conj hs.isCuntzTuple (splittingVacuum_coarseMap hs)
        (i := 0) (j := 0) (by omega) (by omega) 1
      simpa [P1, pairTuple, splittingVacuum_one hs] using h
    rw [hv]
    norm_num
  have hxy : ‖splitLeftState hs (B.pauliX s₁ s₂ * B.pauliY s₁ s₂)‖ = 1 ^ 2 := by
    rw [pauliX_mul_pauliY hs, map_smul, hZ1, smul_eq_mul, mul_one, norm_neg, Complex.norm_I,
      one_pow]
  rw [adOp_apply]
  exact robertson_heisenberg_uncertainty_eq_of_anticommute (splitLeftState hs)
    (splitLeftState_one hs) (isSelfAdjoint_pauliX s₁ s₂) (isSelfAdjoint_pauliY s₁ s₂) hx0 hy0
    (by simpa using pauliX_sq hs) (by simpa using pauliY_sq hs)
    (pauliX_anticommute_pauliY hs) hxy

end SplittingUncertainty

/-- Every `BoundedSystem` admits a normalized state and two non-commuting self-adjoint observables
saturating the Robertson–Heisenberg uncertainty bound with nonzero commutator expectation. -/
theorem exists_uncertainty_saturation :
    ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧
      ∃ X Y : B.Alg, IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
        ‖ω (adOp X Y)‖ ^ 2 = 4 * stateVariance ω X * stateVariance ω Y ∧
        ω (adOp X Y) ≠ 0 := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  refine ⟨splitLeftState hs, splitLeftState_one hs, B.pauliX s₁ s₂, B.pauliY s₁ s₂,
    isSelfAdjoint_pauliX s₁ s₂, isSelfAdjoint_pauliY s₁ s₂,
    pauliX_pauliY_splitLeftState_uncertainty_eq hs, ?_⟩
  intro h0
  have hsat := pauliX_pauliY_splitLeftState_uncertainty_eq hs
  rw [h0, norm_zero, zero_pow (by norm_num)] at hsat
  have hxy : ‖splitLeftState hs (B.pauliX s₁ s₂ * B.pauliY s₁ s₂ -
      B.pauliY s₁ s₂ * B.pauliX s₁ s₂)‖ = 2 := by
    rw [pauliX_comm_pauliY hs, map_smul, smul_eq_mul]
    have hP1Z : (s₁ * star s₁) * B.pauliZ s₁ s₂ * (s₁ * star s₁) = s₁ * star s₁ := by
      have h12 : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
        calc
          (s₁ * star s₁) * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by
            simp only [mul_assoc]
          _ = 0 := by rw [hs.star_left_mul_right, mul_zero, zero_mul]
      rw [pauliZ, mul_sub, hs.isProjection_left.1, h12, sub_zero, hs.isProjection_left.1]
    have hZ1 : splitLeftState hs (B.pauliZ s₁ s₂) = 1 := by
      rw [splitLeftState_apply, hP1Z]
      have hv : splittingVacuum hs (s₁ * star s₁) = (2 : ℂ)⁻¹ := by
        have h := kFold_conj hs.isCuntzTuple (splittingVacuum_coarseMap hs)
          (i := 0) (j := 0) (by omega) (by omega) 1
        simpa [pairTuple, splittingVacuum_one hs] using h
      rw [hv]
      norm_num
    rw [hZ1, mul_one, norm_mul, norm_neg, Complex.norm_I]
    norm_num
  rw [adOp_apply] at h0
  rw [h0, norm_zero] at hxy
  norm_num at hxy

end BoundedSystem
