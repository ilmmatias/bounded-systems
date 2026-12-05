module

public import BoundedSystem.GNS
public import BoundedSystem.PauliClifford
public import BoundedSystem.CausalCutoff
public import BoundedSystem.Entropy

/-!
This module derives the C⋆-algebraic Robertson–Heisenberg uncertainty relation from the GNS
inner-product structure (`GNS.lean`) and proves saturation for any `BoundedSystem`:

- GNS inner-product identities and Cauchy–Schwarz for positive linear functionals `ω : A →ₚ[ℂ] ℂ`,
  `‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re`.
- `stateVariance ω x = (ω (star (x - ω x • 1) * (x - ω x • 1))).re ≥ 0`.
- Robertson–Heisenberg bound for self-adjoint `x, y`:
  `‖ω (adOp x y)‖ ≤ ‖ω (dx * dy)‖ + ‖ω (dy * dx)‖` with
  `‖ω (dx * dy)‖ * ‖ω (dy * dx)‖ ≤ stateVariance ω x * stateVariance ω y` and
  `(ω (dx * dy)).im * (ω (dx * dy)).im ≤ stateVariance ω x * stateVariance ω y`, together with its
  saturation identity for anticommuting centered involutions.
- Existence of a normalized state and non-commuting self-adjoint elements saturating the uncertainty
  bound with nonzero commutator expectation on every `BoundedSystem`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

universe u

section GeneralUncertainty

variable {B : BoundedSystem.{u}}

/-- GNS inner product between `π_ω(a) Ω_ω` and `π_ω(b) Ω_ω` equals `ω (star a * b)`. -/
theorem gns_inner_star_mul (ω : B.Alg →ₚ[ℂ] ℂ) (a b : B.Alg) :
    ⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ =
      ω (star a * b) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  change ⟪gnsCyclicVector ω, (ω.gnsStarAlgHom (star a) * ω.gnsStarAlgHom b) (gnsCyclicVector ω)⟫_ℂ =
    ω (star a * b)
  rw [← map_mul, gns_expectation]

/-- Norm squared of `π_ω(a) Ω_ω` in `ω.GNS` equals `(ω (star a * a)).re`. -/
theorem gns_norm_sq (ω : B.Alg →ₚ[ℂ] ℂ) (a : B.Alg) :
    ‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ * ‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ =
      (ω (star a * a)).re := by
  have h := gns_inner_star_mul ω a a
  have hre := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at hre
  change ((‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ : ℂ) ^ 2).re = (ω (star a * a)).re at hre
  rw [← Complex.ofReal_pow, Complex.ofReal_re, sq] at hre
  exact hre

/-- GNS Cauchy–Schwarz inequality for positive linear functionals on a unital C⋆-algebra. -/
theorem gns_cauchy_schwarz (ω : B.Alg →ₚ[ℂ] ℂ) (a b : B.Alg) :
    ‖ω (star a * b)‖ * ‖ω (star a * b)‖ ≤ (ω (star a * a)).re * (ω (star b * b)).re := by
  rw [← gns_inner_star_mul ω a b, ← gns_norm_sq ω a, ← gns_norm_sq ω b]
  have hcs : ‖⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ‖ ≤
      ‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ * ‖ω.gnsStarAlgHom b (gnsCyclicVector ω)‖ :=
    norm_inner_le_norm _ _
  have hsq : ‖⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ‖ *
      ‖⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ‖ ≤
      (‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ * ‖ω.gnsStarAlgHom b (gnsCyclicVector ω)‖) *
      (‖ω.gnsStarAlgHom a (gnsCyclicVector ω)‖ * ‖ω.gnsStarAlgHom b (gnsCyclicVector ω)‖) :=
    mul_le_mul hcs hcs (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  linarith

/-- Variance of an element `x : A` in a positive linear functional `ω : A →ₚ[ℂ] ℂ`. -/
noncomputable def stateVariance (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : ℝ :=
  (ω (star (x - ω x • (1 : B.Alg)) * (x - ω x • (1 : B.Alg)))).re

theorem stateVariance_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : 0 ≤ stateVariance ω x := by
  unfold stateVariance
  rw [← gns_norm_sq]
  positivity

/-- Any centered self-adjoint involution (`ω x = 0`, `x * x = 1`) has unit variance in a normalized
state `ω`. -/
theorem stateVariance_eq_one_of_centered_involution {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {x : B.Alg} (hx : IsSelfAdjoint x) (h0 : ω x = 0) (hsq : x * x = 1) :
    stateVariance ω x = 1 := by
  unfold stateVariance
  rw [h0, zero_smul, sub_zero, hx.star_eq, hsq, h1, Complex.one_re]

/-- Robertson–Heisenberg uncertainty relation for any positive functional `ω` and any two
self-adjoint elements `x, y : A`. -/
theorem robertson_heisenberg_uncertainty (ω : B.Alg →ₚ[ℂ] ℂ) {x y : B.Alg}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    let dx : B.Alg := x - ω x • (1 : B.Alg)
    let dy : B.Alg := y - ω y • (1 : B.Alg)
    ω (adOp x y) = ω (dx * dy) - star (ω (dx * dy)) ∧
    ‖ω (adOp x y)‖ ≤ ‖ω (dx * dy)‖ + ‖ω (dy * dx)‖ ∧
    ‖ω (dx * dy)‖ * ‖ω (dy * dx)‖ ≤ stateVariance ω x * stateVariance ω y ∧
    (ω (dx * dy)).im * (ω (dx * dy)).im ≤ stateVariance ω x * stateVariance ω y := by
  let dx : B.Alg := x - ω x • (1 : B.Alg)
  let dy : B.Alg := y - ω y • (1 : B.Alg)
  have hwx : star (ω x) = ω x := by rw [← posMap_star, hx.star_eq]
  have hwy : star (ω y) = ω y := by rw [← posMap_star, hy.star_eq]
  have hdx : star dx = dx := by
    simp only [dx, star_sub, star_smul, star_one, hx.star_eq, hwx]
  have hdy : star dy = dy := by
    simp only [dy, star_sub, star_smul, star_one, hy.star_eq, hwy]
  have hcomm_eq : adOp x y = dx * dy - dy * dx := by
    rw [adOp_apply]
    dsimp only [dx, dy]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      one_mul, mul_one, mul_comm (ω y) (ω x)]
    abel
  have hstar_prod : star (dx * dy) = dy * dx := by rw [star_mul, hdx, hdy]
  have hω_sub : ω (adOp x y) = ω (dx * dy) - ω (dy * dx) := by rw [hcomm_eq, map_sub]
  have hω_comm : ω (adOp x y) = ω (dx * dy) - star (ω (dx * dy)) := by
    rw [hω_sub, ← posMap_star, hstar_prod]
  have hnorm_tri : ‖ω (adOp x y)‖ ≤ ‖ω (dx * dy)‖ + ‖ω (dy * dx)‖ := by
    rw [hω_sub]; exact norm_sub_le _ _
  have hnorm_sym : ‖ω (dy * dx)‖ = ‖ω (dx * dy)‖ := by
    rw [← hstar_prod, posMap_star ω, norm_star]
  have hcs : ‖ω (dx * dy)‖ * ‖ω (dx * dy)‖ ≤ stateVariance ω x * stateVariance ω y := by
    have h := gns_cauchy_schwarz ω dx dy
    rw [hdx] at h
    simpa [stateVariance, dx, dy, hdx] using h
  have hprod : ‖ω (dx * dy)‖ * ‖ω (dy * dx)‖ ≤ stateVariance ω x * stateVariance ω y := by
    rwa [hnorm_sym]
  have him : |(ω (dx * dy)).im| ≤ ‖ω (dx * dy)‖ := Complex.abs_im_le_norm (ω (dx * dy))
  have him_sq : (ω (dx * dy)).im * (ω (dx * dy)).im ≤ ‖ω (dx * dy)‖ * ‖ω (dx * dy)‖ := by
    calc (ω (dx * dy)).im * (ω (dx * dy)).im
        = |(ω (dx * dy)).im| * |(ω (dx * dy)).im| := (abs_mul_abs_self _).symm
      _ ≤ ‖ω (dx * dy)‖ * ‖ω (dx * dy)‖ := mul_le_mul him him (abs_nonneg _) (norm_nonneg _)
  exact ⟨hω_comm, hnorm_tri, hprod, him_sq.trans hcs⟩

/-- Saturation of the Robertson–Heisenberg uncertainty relation for any centered anticommuting
involutions `x, y` in a normalized state `ω` with `‖ω (x * y)‖ = 1`. -/
theorem robertson_heisenberg_uncertainty_eq_of_anticommute (ω : B.Alg →ₚ[ℂ] ℂ)
    {x y : B.Alg} (h1 : ω 1 = 1) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (hωx : ω x = 0) (hωy : ω y = 0)
    (hxsq : x * x = 1) (hysq : y * y = 1)
    (hanti : x * y + y * x = 0) (hxy : ‖ω (x * y)‖ = 1) :
    (ω (x * y)).im * (ω (x * y)).im = stateVariance ω x * stateVariance ω y := by
  have hvarx : stateVariance ω x = 1 :=
    stateVariance_eq_one_of_centered_involution h1 hx hωx hxsq
  have hvary : stateVariance ω y = 1 :=
    stateVariance_eq_one_of_centered_involution h1 hy hωy hysq
  have hyx : y * x = -(x * y) := eq_neg_of_add_eq_zero_right hanti
  have hconj : star (ω (x * y)) = -ω (x * y) := by
    rw [← posMap_star, star_mul, hx.star_eq, hy.star_eq, hyx, map_neg]
  have hre0 : (ω (x * y)).re = 0 := by
    have h := congrArg Complex.re hconj
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
    linarith
  have hnsq : (ω (x * y)).im * (ω (x * y)).im = 1 := by
    have h := Complex.sq_norm (ω (x * y))
    rw [Complex.normSq_apply, hre0, zero_mul, zero_add, hxy, one_pow] at h
    exact h.symm
  rw [hnsq, hvarx, hvary, mul_one]

end GeneralUncertainty

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a normalized state and two non-commuting self-adjoint elements
saturating the Robertson–Heisenberg uncertainty bound with nonzero commutator expectation. -/
theorem exists_uncertainty_saturation :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (X Y : B.Alg),
      ω 1 = 1 ∧ IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧
      ω X = 0 ∧ ω Y = 0 ∧
      (ω (X * Y)).im * (ω (X * Y)).im = stateVariance ω X * stateVariance ω Y ∧
      ω (adOp X Y) ≠ 0 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω₀, s₁, s₂, _, _, hω01, _, _, _, _, _, _, _, _, _, h1, h2, h12, h21, hsum, _, _, _, _, _, _, _,
      hωeq, _, _⟩
  have hω11 : ω₀ (s₁ * star s₁) = (2 : ℂ)⁻¹ := by
    have hs : ω₀ (s₁ * star s₁) + ω₀ (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω01]
    rw [← hωeq] at hs
    have h2w : (2 : ℂ) * ω₀ (s₁ * star s₁) = 1 := by rw [two_mul]; exact hs
    have h := congrArg ((2 : ℂ)⁻¹ * ·) h2w
    rwa [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, mul_one] at h
  let P₁ : B.Alg := s₁ * star s₁
  let e : B.Alg := s₁ * star s₂
  let X : B.Alg := symGenOf e
  let Y : B.Alg := fluxGenOf e
  let Z : B.Alg := s₁ * star s₁ - s₂ * star s₂
  have hP₁ : IsProjection P₁ :=
    ⟨by
      change (s₁ * star s₁) * (s₁ * star s₁) = s₁ * star s₁
      calc
        (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  let ψ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ (2 : ℂ) * ω₀ (P₁ * x * P₁)
          map_add' := fun x y ↦ by rw [mul_add, add_mul, map_add, mul_add]
          map_smul' := fun c x ↦ by
            rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
            ring }
      monotone' := by
        intro x y hxy
        rw [StarOrderedRing.le_iff] at hxy
        rcases hxy with ⟨p, hp, rfl⟩
        change (2 : ℂ) * ω₀ (P₁ * x * P₁) ≤ (2 : ℂ) * ω₀ (P₁ * (x + p) * P₁)
        rw [mul_add, add_mul, map_add, mul_add]
        have hfp : (0 : ℂ) ≤ (2 : ℂ) * ω₀ (P₁ * p * P₁) := by
          have hmem : ∀ z ∈ AddSubmonoid.closure (Set.range fun s : B.Alg ↦ star s * s),
              (0 : ℂ) ≤ (2 : ℂ) * ω₀ (P₁ * z * P₁) := by
            intro z hz
            induction hz using AddSubmonoid.closure_induction with
            | mem _ hs =>
              rcases hs with ⟨s, rfl⟩
              have heq : P₁ * (star s * s) * P₁ = star (s * P₁) * (s * P₁) := by
                rw [star_mul, hP₁.2.star_eq]
                simp only [mul_assoc]
              rw [heq]
              exact mul_nonneg (by norm_num : (0 : ℂ) ≤ 2)
                (posMap_nonneg ω₀ (star_mul_self_nonneg _))
            | zero =>
              rw [mul_zero, zero_mul, map_zero, mul_zero]
            | add _ _ _ _ ha hb =>
              rw [mul_add, add_mul, map_add, mul_add]
              exact add_nonneg ha hb
          exact hmem p hp
        exact le_add_of_nonneg_right hfp }
  have hψ1 : ψ 1 = 1 := by
    change (2 : ℂ) * ω₀ (P₁ * 1 * P₁) = 1
    rw [mul_one, hP₁.1, hω11]
    norm_num
  have hX_sa : IsSelfAdjoint X := isSelfAdjoint_symGenOf e
  have hY_sa : IsSelfAdjoint Y := isSelfAdjoint_fluxGenOf e
  have hZ_sa : IsSelfAdjoint Z := by
    change star (s₁ * star s₁ - s₂ * star s₂) = s₁ * star s₁ - s₂ * star s₂
    rw [star_sub, star_mul, star_mul, star_star, star_star]
  have he2 : e * e = 0 := by
    calc
      e * e = s₁ * (star s₂ * s₁) * star s₂ := by simp only [e, mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  have hes : e * star e = s₁ * star s₁ := by
    calc
      e * star e = s₁ * (star s₂ * s₂) * star s₁ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₁ * star s₁ := by rw [h2, mul_one]
  have hse : star e * e = s₂ * star s₂ := by
    calc
      star e * e = s₂ * (star s₁ * s₁) * star s₂ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₂ * star s₂ := by rw [h1, mul_one]
  have hXsq : X ^ 2 = ((1 ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
    rw [sq]
    change (e + star e) * (e + star e) = _
    rw [add_mul, mul_add, mul_add, he2, hes2, hes, hse, zero_add, add_zero, hsum]
    simp
  have hYsq : Y ^ 2 = ((1 ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
    rw [sq]
    change (Complex.I • (e - star e)) * (Complex.I • (e - star e)) = _
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub, he2, hes2,
      hes, hse, zero_sub, sub_zero]
    have h1' : -(-(s₁ * star s₁) - s₂ * star s₂) = (1 : B.Alg) := by
      calc
        -(-(s₁ * star s₁) - s₂ * star s₂) = s₁ * star s₁ + s₂ * star s₂ := by abel
        _ = 1 := hsum
    rw [h1']
    simp
  have hXY : X * Y = (-Complex.I) • Z := by
    change (e + star e) * (Complex.I • (e - star e)) = (-Complex.I) • Z
    rw [mul_smul_comm, add_mul, mul_sub, mul_sub, he2, hes2, hes, hse, zero_sub, sub_zero,
      neg_smul, ← smul_neg]
    congr 1
    dsimp only [Z]
    abel
  have hanti : X * Y + Y * X = 0 := pauli_anticommute_of_mul hX_sa hY_sa hZ_sa hXY
  have hP1e : P₁ * e * P₁ = 0 := by
    calc
      P₁ * e * P₁ = P₁ * s₁ * (star s₂ * s₁) * star s₁ := by simp only [P₁, e, mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hP1es : P₁ * star e * P₁ = 0 := by
    calc
      P₁ * star e * P₁ = s₁ * (star s₁ * s₂) * star s₁ * P₁ := by
        simp only [P₁, e, star_mul, star_star, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
  have hψX : ψ X = 0 := by
    change (2 : ℂ) * ω₀ (P₁ * (e + star e) * P₁) = 0
    rw [mul_add, add_mul, hP1e, hP1es, add_zero, map_zero, mul_zero]
  have hψY : ψ Y = 0 := by
    change (2 : ℂ) * ω₀ (P₁ * (Complex.I • (e - star e)) * P₁) = 0
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hP1e, hP1es, sub_zero, smul_zero, map_zero,
      mul_zero]
  have hP1Z : P₁ * Z * P₁ = P₁ := by
    have h12' : P₁ * (s₂ * star s₂) = 0 := by
      calc
        P₁ * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by simp only [P₁, mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul]
    change P₁ * (s₁ * star s₁ - s₂ * star s₂) * P₁ = P₁
    rw [mul_sub, hP₁.1, h12', sub_zero, hP₁.1]
  have hψZ : ψ Z = 1 := by
    change (2 : ℂ) * ω₀ (P₁ * Z * P₁) = 1
    rw [hP1Z, hω11]
    norm_num
  have hψXY : ‖ψ (X * Y)‖ = 1 := by
    rw [hXY, map_smul, hψZ, smul_eq_mul, mul_one, norm_neg, Complex.norm_I]
  have hsat : (ψ (X * Y)).im * (ψ (X * Y)).im = stateVariance ψ X * stateVariance ψ Y :=
    robertson_heisenberg_uncertainty_eq_of_anticommute ψ hψ1 hX_sa hY_sa hψX hψY
      (by simpa [sq] using hXsq) (by simpa [sq] using hYsq)
      hanti hψXY
  refine ⟨ψ, X, Y, hψ1, hX_sa, hY_sa, hψX, hψY, hsat, ?_⟩
  rw [adOp_apply, hXY, pauli_mul_rev hX_sa hY_sa hZ_sa hXY, map_sub, map_smul, map_smul, hψZ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hne : -Complex.I - Complex.I = (-2 : ℂ) * Complex.I := by ring
  rw [hne]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

end BoundedSystem
