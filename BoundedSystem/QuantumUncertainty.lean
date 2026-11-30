module

public import BoundedSystem.GNS
public import BoundedSystem.PauliClifford
public import BoundedSystem.LiebRobinson

/-!
This module derives the general C⋆-algebraic Robertson–Heisenberg uncertainty relation from the
GNS inner-product structure (`GNS.lean`) and specializes it to `BoundedSystem`:

- `gns_inner_star_mul`, `posMap_star`, and `gns_cauchy_schwarz`: for any positive linear
  functional `ω : A →ₚ[ℂ] ℂ` on a unital C⋆-algebra `A`,
  `‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re`.
- `stateVariance ω x = (ω (star (x - ω x • 1) * (x - ω x • 1))).re ≥ 0`.
- `robertson_heisenberg_uncertainty`: for any state `ω` (`ω 1 = 1`) and self-adjoint `x, y`,
  `‖ω (x * y - y * x)‖ ^ 2 ≤ 4 * stateVariance ω x * stateVariance ω y`.
- Specialization to `B.symGen` and `B.fluxGen` (`symGen_fluxGen_uncertainty`), plus exact
  depth-2 tracial variances `stateVariance τ.toPosMap B.symGen = ‖B.fwd‖ ^ 2` and
  `stateVariance τ.toPosMap B.fluxGen = ‖B.fwd‖ ^ 2`.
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

/-- General Robertson–Heisenberg uncertainty relation for any state `ω` (`ω 1 = 1`) and any
two self-adjoint observables `x, y : A`. -/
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

end GeneralUncertainty

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Robertson–Heisenberg uncertainty relation for the internal generators `B.symGen` and
`B.fluxGen` in any positive linear functional `ω : B.Alg →ₚ[ℂ] ℂ`. -/
theorem symGen_fluxGen_uncertainty (ω : B.Alg →ₚ[ℂ] ℂ) :
    ‖ω (adOp B.symGen B.fluxGen)‖ ^ 2 ≤
      4 * stateVariance ω B.symGen * stateVariance ω B.fluxGen :=
  robertson_heisenberg_uncertainty ω B.isSelfAdjoint_symGen B.isSelfAdjoint_fluxGen

/-- Exact depth-2 tracial variance of `B.symGen`: `stateVariance τ B.symGen = ‖B.fwd‖ ^ 2`. -/
theorem tracial_variance_symGen_of_fwd_sq_eq_zero (τ : B.FaithfulTracialState)
    (h2 : B.fwd ^ 2 = 0) :
    stateVariance τ.toPosMap B.symGen = ‖B.fwd‖ ^ 2 := by
  have h0 : τ.toPosMap B.symGen = 0 := by
    simpa [pow_one] using FaithfulTracialState.odd_pow_symGen_eq_zero B τ 0
  unfold stateVariance
  rw [h0, zero_smul, sub_zero, B.isSelfAdjoint_symGen.star_eq, ← sq,
    B.symGen_sq_of_fwd_sq_eq_zero h2, map_smul, τ.map_one, smul_eq_mul, mul_one,
    Complex.ofReal_re]

/-- Exact depth-2 tracial variance of `B.fluxGen`: `stateVariance τ B.fluxGen = ‖B.fwd‖ ^ 2`. -/
theorem tracial_variance_fluxGen_of_fwd_sq_eq_zero (τ : B.FaithfulTracialState)
    (h2 : B.fwd ^ 2 = 0) :
    stateVariance τ.toPosMap B.fluxGen = ‖B.fwd‖ ^ 2 := by
  have h0 : τ.toPosMap B.fluxGen = 0 := by
    simpa [pow_one] using FaithfulTracialState.odd_pow_fluxGen_eq_zero B τ 0
  unfold stateVariance
  rw [h0, zero_smul, sub_zero, B.isSelfAdjoint_fluxGen.star_eq, ← sq,
    B.fluxGen_sq_of_fwd_sq_eq_zero h2, map_smul, τ.map_one, smul_eq_mul, mul_one,
    Complex.ofReal_re]

end BoundedSystem
