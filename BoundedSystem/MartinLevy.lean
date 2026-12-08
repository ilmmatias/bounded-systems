module

public import BoundedSystem.DoobSchur
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
This module develops generator-level noncommutative Martin kernels and Phillips-Levy-Bernstein
subordination on `B.Alg` for any `BoundedSystem`:

- Generator resolvent `markovResolvent L = (1 - L)⁻¹` for a bounded generator
  `L : B.Alg →L[ℂ] B.Alg`, with Neumann-series existence for `‖L‖ < 1`, conservativity, and Doob
  similarity intertwining.
- Noncommutative Martin kernel `martinKernel ω L x` defined as
  `(ω (markovResolvent L x))⁻¹ • markovResolvent L x`
  normalized at a basepoint state `ω`, satisfying basepoint normalization, the harmonic boundary
  equation, and conservativity of `doobGen L (martinKernel ω L x)`.
- Markov semigroup `markovSemigroup L = NormedSpace.exp L`, subordinated generator
  `levySubordGen L = L + L ∘ markovResolvent L`, and subordinated semigroup
  `levySubordSemigroup L = markovSemigroup (levySubordGen L)` obeying conservativity and Doob
  similarity intertwining.
- Schur-complement self-energy `dynSchurSelfEnergy E L`, its visible generator `dynSchurGen E L`,
  Mori-Zwanzig memory kernel `moriZwanzigKernel E L`, visible resolvent reduction
  (`dynSchur_visible_resolvent_eq`), one-way causal cut factorization
  (`oneWayCut_resolvent_factor`), and non-commutation with Levy subordination
  (`exists_schur_levy_noncomm_witness`).
- Riesz potential-harmonic decomposition (`riesz_potential_harmonic_decomp`,
  `riesz_potential_nonneg`, `exists_nontrivial_riesz_decomp_witness`).
- Existence witness `exists_martin_levy_witness` constructing a faithful state and conservative
  generator with `‖L‖ < 1` exhibiting nontrivial Martin-kernel normalization and Levy subordination.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

section MartinKernel

variable {B : BoundedSystem.{u}}

private theorem ml_ringInverse_eq_of_invOp {B : BoundedSystem.{u}}
    {Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL : Hinv.comp (leftMulCLM h) = 1) (hR : (leftMulCLM h).comp Hinv = 1) :
    Ring.inverse h = Hinv 1 ∧ Hinv 1 * h = 1 ∧ h * Hinv 1 = 1 := by
  have hL' : ∀ y : B.Alg, Hinv (h * y) = y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hL
  have hR' : ∀ y : B.Alg, h * Hinv y = y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hR
  have hgR : h * Hinv 1 = 1 := hR' 1
  have hgL : Hinv 1 * h = 1 := by
    have h1 : h * (Hinv 1 * h) = h * 1 := by rw [← mul_assoc, hgR, one_mul, mul_one]
    have h2 := congrArg Hinv h1
    rwa [hL' (Hinv 1 * h), hL' 1] at h2
  exact ⟨Ring.inverse_unit ⟨h, Hinv 1, hgR, hgL⟩, hgL, hgR⟩

noncomputable def markovResolvent (L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  Ring.inverse ((1 : B.Alg →L[ℂ] B.Alg) - L)

/-- Neumann-series existence and norm bound for `markovResolvent L` whenever `‖L‖ < 1`. -/
theorem markovResolvent_spec_of_norm_lt {L : B.Alg →L[ℂ] B.Alg} (hL : ‖L‖ < 1) :
    (markovResolvent L).comp ((1 : B.Alg →L[ℂ] B.Alg) - L) = 1 ∧
    ((1 : B.Alg →L[ℂ] B.Alg) - L).comp (markovResolvent L) = 1 ∧
    ‖markovResolvent L‖ ≤ (1 - ‖L‖)⁻¹ := by
  have hgeom : Summable (fun n : ℕ ↦ ‖L‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg L) hL
  have hpow : ∀ n : ℕ, ‖L ^ n‖ ≤ ‖L‖ ^ n := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg L))
  have hns : Summable (fun n : ℕ ↦ ‖L ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow hgeom
  have hs : Summable (fun n : ℕ ↦ L ^ n) := Summable.of_norm_bounded hgeom hpow
  let M : B.Alg →L[ℂ] B.Alg := ∑' n : ℕ, L ^ n
  have hM_norm : ‖M‖ ≤ (1 - ‖L‖)⁻¹ := by
    calc ‖∑' n : ℕ, L ^ n‖ ≤ ∑' n : ℕ, ‖L ^ n‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' n : ℕ, ‖L‖ ^ n := hns.tsum_le_tsum hpow hgeom
      _ = (1 - ‖L‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg L) hL
  have hM_R : (1 - L).comp M = 1 := by
    have hs1 : HasSum (fun n : ℕ ↦ L * L ^ n) (L * M) :=
      (ContinuousLinearMap.compL ℂ B.Alg B.Alg B.Alg L).hasSum hs.hasSum
    have hshift : ∀ n : ℕ, L * L ^ n = L ^ (n + 1) := fun n ↦ by rw [pow_succ']
    have hsplit : M = L ^ 0 + ∑' n : ℕ, L ^ (n + 1) := hs.tsum_eq_zero_add
    have hsum_eq : L * M = ∑' n : ℕ, L ^ (n + 1) := by
      rw [← hs1.tsum_eq]; simp_rw [hshift]
    rw [pow_zero, ← hsum_eq] at hsplit
    change (1 - L) * M = 1
    rw [sub_mul, one_mul]
    calc M - L * M = (1 + L * M) - L * M := by rw [← hsplit]
      _ = 1 := add_sub_cancel_right _ _
  have hM_L : M.comp (1 - L) = 1 := by
    have hs1 : HasSum (fun n : ℕ ↦ L ^ n * L) (M * L) :=
      ((ContinuousLinearMap.compL ℂ B.Alg B.Alg B.Alg).flip L).hasSum hs.hasSum
    have hshift : ∀ n : ℕ, L ^ n * L = L ^ (n + 1) := fun n ↦ by rw [pow_succ]
    have hsplit : M = L ^ 0 + ∑' n : ℕ, L ^ (n + 1) := hs.tsum_eq_zero_add
    have hsum_eq : M * L = ∑' n : ℕ, L ^ (n + 1) := by
      rw [← hs1.tsum_eq]; simp_rw [hshift]
    rw [pow_zero, ← hsum_eq] at hsplit
    change M * (1 - L) = 1
    rw [mul_sub, mul_one]
    calc M - M * L = (1 + M * L) - M * L := by rw [← hsplit]
      _ = 1 := add_sub_cancel_right _ _
  have hMeq : markovResolvent L = M := by
    unfold markovResolvent
    exact Ring.inverse_unit ⟨(1 : B.Alg →L[ℂ] B.Alg) - L, M, hM_R, hM_L⟩
  rw [hMeq]
  exact ⟨hM_L, hM_R, hM_norm⟩

/-- A conservative generator `L 1 = 0` with `‖L‖ < 1` satisfies `markovResolvent L 1 = 1`. -/
theorem markovResolvent_one {L : B.Alg →L[ℂ] B.Alg} (hL : ‖L‖ < 1) (hcons : L 1 = 0) :
    markovResolvent L 1 = 1 := by
  have hleft := (markovResolvent_spec_of_norm_lt hL).1
  have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) hleft
  change markovResolvent L (1 - L 1) = 1 at h1
  rwa [hcons, sub_zero] at h1

/-- Resolvent intertwining with Doob similarity
`doobSim (markovResolvent L) h = markovResolvent (doobSim L h)`. -/
theorem markovResolvent_doobSim {L Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL' : Hinv.comp (leftMulCLM h) = 1) (hR' : (leftMulCLM h).comp Hinv = 1) (hn : ‖L‖ < 1) :
    doobSim (markovResolvent L) h = markovResolvent (doobSim L h) := by
  rcases ml_ringInverse_eq_of_invOp hL' hR' with ⟨hinv, hgL, hgR⟩
  have hL : Ring.inverse h * h = 1 := by rw [hinv]; exact hgL
  have hR : h * Ring.inverse h = 1 := by rw [hinv]; exact hgR
  have hleft := (markovResolvent_spec_of_norm_lt hn).1
  have hright := (markovResolvent_spec_of_norm_lt hn).2.1
  have hsub : (1 : B.Alg →L[ℂ] B.Alg) - doobSim L h = doobSim (1 - L) h := by
    ext x
    change x - Ring.inverse h * L (h * x) = Ring.inverse h * (h * x - L (h * x))
    rw [mul_sub, ← mul_assoc, hL, one_mul]
  have hSL : (doobSim (markovResolvent L) h).comp (1 - doobSim L h) = 1 := by
    rw [hsub]
    ext x
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (h * x)) hleft
    change markovResolvent L ((1 - L) (h * x)) = h * x at h1
    change Ring.inverse h * markovResolvent L (h * (Ring.inverse h * (1 - L) (h * x))) = x
    rw [← mul_assoc, hR, one_mul, h1, ← mul_assoc, hL, one_mul]
  have hSR : (1 - doobSim L h).comp (doobSim (markovResolvent L) h) = 1 := by
    rw [hsub]
    ext x
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (h * x)) hright
    change (1 - L) (markovResolvent L (h * x)) = h * x at h1
    change Ring.inverse h * (1 - L) (h * (Ring.inverse h * markovResolvent L (h * x))) = x
    rw [← mul_assoc, hR, one_mul, h1, ← mul_assoc, hL, one_mul]
  symm
  unfold markovResolvent
  exact Ring.inverse_unit ⟨1 - doobSim L h, doobSim (markovResolvent L) h, hSR, hSL⟩

/-- Noncommutative Martin kernel `(ω (markovResolvent L x))⁻¹ • markovResolvent L x` normalized at
the basepoint state `ω : B.Alg →ₚ[ℂ] ℂ`. -/
noncomputable def martinKernel (ω : B.Alg →ₚ[ℂ] ℂ) (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  (ω (markovResolvent L x))⁻¹ • markovResolvent L x

/-- Basepoint normalization `ω (martinKernel ω L x) = 1` whenever `ω (markovResolvent L x) ≠ 0`. -/
theorem martinKernel_norm_basepoint (ω : B.Alg →ₚ[ℂ] ℂ) {L : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hne : ω (markovResolvent L x) ≠ 0) :
    ω (martinKernel ω L x) = 1 := by
  unfold martinKernel
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]

/-- Harmonic boundary equation `(1 - L) (martinKernel ω L x) = (ω (markovResolvent L x))⁻¹ • x`. -/
theorem martinKernel_harmonic_eq (ω : B.Alg →ₚ[ℂ] ℂ) {L : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hL : ‖L‖ < 1) :
    ((1 : B.Alg →L[ℂ] B.Alg) - L) (martinKernel ω L x) =
      (ω (markovResolvent L x))⁻¹ • x := by
  have hR := (markovResolvent_spec_of_norm_lt hL).2.1
  unfold martinKernel
  rw [map_smul]
  have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hR
  change ((1 : B.Alg →L[ℂ] B.Alg) - L) (markovResolvent L x) = x at h1
  rw [h1]

/-- Conservativity of the Martin-boundary Doob generator `doobGen L (martinKernel ω L x) 1 = 0`. -/
theorem doobGen_martinKernel_conservative (ω : B.Alg →ₚ[ℂ] ℂ) (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    doobGen L (martinKernel ω L x) 1 = 0 :=
  doobGen_one L (martinKernel ω L x)

end MartinKernel

section LevySubordinator

variable {B : BoundedSystem.{u}}

/-- Markov semigroup operator `NormedSpace.exp L` of a bounded generator `L`. -/
noncomputable def markovSemigroup (L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  NormedSpace.exp L

theorem markovSemigroup_zero : markovSemigroup (0 : B.Alg →L[ℂ] B.Alg) = 1 := by
  unfold markovSemigroup
  exact NormedSpace.exp_zero

/-- Chapman-Kolmogorov composition law for commuting bounded generators `L` and `M`. -/
theorem markovSemigroup_add {L M N : B.Alg →L[ℂ] B.Alg}
    (hN : N = L + M) (hcomm : L.comp M = M.comp L) (x : B.Alg) :
    markovSemigroup N x = markovSemigroup L (markovSemigroup M x) := by
  let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
  have hcm : Commute L M := hcomm
  have h : markovSemigroup (L + M) = (markovSemigroup L).comp (markovSemigroup M) := by
    unfold markovSemigroup; exact NormedSpace.exp_add_of_commute hcm
  rw [hN]; exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) h

/-- Conservativity `markovSemigroup L 1 = 1` for every conservative generator `L 1 = 0`. -/
theorem markovSemigroup_one {L : B.Alg →L[ℂ] B.Alg} (hcons : L 1 = 0) :
    markovSemigroup L 1 = 1 := by
  let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
  unfold markovSemigroup
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have heval : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (L ^ n)) (1 : B.Alg) =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • (L ^ n)) (1 : B.Alg) := by
    have hs : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (L ^ n)) := by
      simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) L
    exact ((ContinuousLinearMap.apply ℂ B.Alg (1 : B.Alg)).hasSum hs.hasSum).tsum_eq.symm
  rw [heval]
  have hterm : ∀ n : ℕ, (((n.factorial : ℂ)⁻¹) • (L ^ n)) (1 : B.Alg) =
      if n = 0 then (1 : B.Alg) else 0 := fun n ↦ by
    cases n with
    | zero => simp
    | succ k =>
      have hpow : (L ^ (k + 1)) (1 : B.Alg) = 0 := by
        rw [pow_succ]
        change (L ^ k) (L 1) = 0
        rw [hcons, map_zero]
      simp [hpow]
  simp_rw [hterm]
  simp [tsum_ite_eq]

/-- Doob similarity intertwining `doobSim (markovSemigroup L) h = markovSemigroup (doobSim L h)`. -/
theorem markovSemigroup_doobSim {L Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL' : Hinv.comp (leftMulCLM h) = 1) (hR' : (leftMulCLM h).comp Hinv = 1) :
    doobSim (markovSemigroup L) h = markovSemigroup (doobSim L h) := by
  rcases ml_ringInverse_eq_of_invOp hL' hR' with ⟨hinv, hgL, hgR⟩
  have hL : Ring.inverse h * h = 1 := by rw [hinv]; exact hgL
  have hR : h * Ring.inverse h = 1 := by rw [hinv]; exact hgR
  let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
  have hpow : ∀ n : ℕ, doobSim (L ^ n) h = (doobSim L h) ^ n := fun n ↦ by
    induction n with
    | zero =>
      ext x
      change Ring.inverse h * ((1 : B.Alg →L[ℂ] B.Alg) (h * x)) = x
      simp only [one_apply_eq_self, ← mul_assoc, hL, one_mul]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext x
      change Ring.inverse h * ((L ^ k) (L (h * x))) =
        Ring.inverse h * ((L ^ k) (h * (Ring.inverse h * L (h * x))))
      rw [← mul_assoc, hR, one_mul]
  let φ : (B.Alg →L[ℂ] B.Alg) →L[ℂ] (B.Alg →L[ℂ] B.Alg) :=
    (ContinuousLinearMap.compL ℂ B.Alg B.Alg B.Alg (leftMulCLM (Ring.inverse h))).comp
      ((ContinuousLinearMap.compL ℂ B.Alg B.Alg B.Alg).flip (leftMulCLM h))
  have hφ_apply : ∀ T : B.Alg →L[ℂ] B.Alg, φ T = doobSim T h := fun T ↦ by
    ext x
    rfl
  have hsL : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (L ^ n)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) L
  unfold markovSemigroup
  rw [← hφ_apply, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  rw [(φ.hasSum hsL.hasSum).tsum_eq.symm]
  congr 1
  ext n
  rw [map_smul, hφ_apply, hpow n]

/-- Phillips-Levy-Bernstein subordinated generator `L + L ∘ markovResolvent L`. -/
noncomputable def levySubordGen (L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  L + L.comp (markovResolvent L)

/-- Subordinated Markov semigroup `markovSemigroup (levySubordGen L)`. -/
noncomputable def levySubordSemigroup (L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  markovSemigroup (levySubordGen L)

/-- Conservativity of `levySubordGen L` when `L 1 = 0` and `‖L‖ < 1`. -/
theorem levySubordGen_one {L : B.Alg →L[ℂ] B.Alg} (hL : ‖L‖ < 1) (hcons : L 1 = 0) :
    levySubordGen L 1 = 0 := by
  change L 1 + L (markovResolvent L 1) = 0
  rw [markovResolvent_one hL hcons, hcons, add_zero]

/-- Conservativity of `levySubordSemigroup L`. -/
theorem levySubordSemigroup_one {L : B.Alg →L[ℂ] B.Alg} (hL : ‖L‖ < 1) (hcons : L 1 = 0) :
    levySubordSemigroup L 1 = 1 :=
  markovSemigroup_one (levySubordGen_one hL hcons)

/-- Doob similarity intertwining of `levySubordGen`. -/
theorem levySubordGen_doobSim {L Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL' : Hinv.comp (leftMulCLM h) = 1) (hR' : (leftMulCLM h).comp Hinv = 1) (hn : ‖L‖ < 1) :
    doobSim (levySubordGen L) h = levySubordGen (doobSim L h) := by
  rcases ml_ringInverse_eq_of_invOp hL' hR' with ⟨hinv, _, hgR⟩
  have hR : h * Ring.inverse h = 1 := by rw [hinv]; exact hgR
  unfold levySubordGen
  rw [← markovResolvent_doobSim hL' hR' hn]
  ext x
  change Ring.inverse h * (L (h * x) + L (markovResolvent L (h * x))) =
    Ring.inverse h * L (h * x) +
      Ring.inverse h * L (h * (Ring.inverse h * markovResolvent L (h * x)))
  rw [mul_add, ← mul_assoc, hR, one_mul]

/-- Doob similarity intertwining of `levySubordSemigroup`. -/
theorem levySubordSemigroup_doobSim {L Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL : Hinv.comp (leftMulCLM h) = 1) (hR : (leftMulCLM h).comp Hinv = 1) (hn : ‖L‖ < 1) :
    doobSim (levySubordSemigroup L) h = levySubordSemigroup (doobSim L h) := by
  unfold levySubordSemigroup
  rw [markovSemigroup_doobSim hL hR, levySubordGen_doobSim hL hR hn]

end LevySubordinator

section SchurSelfEnergy

variable {B : BoundedSystem.{u}}

/-- Schur-complement self-energy obtained by eliminating the hidden `(1 - E)` sector in resolvent
space. -/
noncomputable def dynSchurSelfEnergy (E L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  E.comp (L.comp ((1 - E).comp
    ((markovResolvent ((1 - E).comp (L.comp (1 - E)))).comp ((1 - E).comp (L.comp E)))))

/-- Visible generator `E ∘ L ∘ E + dynSchurSelfEnergy E L` on the kept subspace `E`. -/
noncomputable def dynSchurGen (E L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  E.comp (L.comp E) + dynSchurSelfEnergy E L

/-- Mori-Zwanzig memory kernel generated by hidden-sector evolution `(1 - E) ∘ L ∘ (1 - E)`. -/
noncomputable def moriZwanzigKernel (E L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  E.comp (L.comp ((1 - E).comp
    ((markovSemigroup ((1 - E).comp (L.comp (1 - E)))).comp ((1 - E).comp (L.comp E)))))

/-- A one-way causal cut (`E ∘ L ∘ (1 - E) = 0`) has vanishing Schur self-energy. -/
theorem dynSchurSelfEnergy_eq_zero_of_oneWayCut {E L : B.Alg →L[ℂ] B.Alg}
    (hcut : E.comp (L.comp (1 - E)) = 0) (x : B.Alg) :
    dynSchurSelfEnergy E L x = 0 := by
  have hcut' : ∀ y : B.Alg, E (L ((1 - E) y)) = 0 := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hcut
  exact hcut' _

/-- A one-way causal cut (`E ∘ L ∘ (1 - E) = 0`) has vanishing Mori-Zwanzig memory kernel. -/
theorem moriZwanzigKernel_eq_zero_of_oneWayCut {E L : B.Alg →L[ℂ] B.Alg}
    (hcut : E.comp (L.comp (1 - E)) = 0) (x : B.Alg) :
    moriZwanzigKernel E L x = 0 := by
  have hcut' : ∀ y : B.Alg, E (L ((1 - E) y)) = 0 := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hcut
  exact hcut' _

private theorem markovResolvent_comm_proj {E D : B.Alg →L[ℂ] B.Alg}
    (hD : ‖D‖ < 1) (hcomm : E.comp D = D.comp E) (y : B.Alg) :
    E (markovResolvent D y) = markovResolvent D (E y) := by
  have hL := (markovResolvent_spec_of_norm_lt hD).1
  have hR := (markovResolvent_spec_of_norm_lt hD).2.1
  have hcomm1 : E.comp ((1 : B.Alg →L[ℂ] B.Alg) - D) =
      ((1 : B.Alg →L[ℂ] B.Alg) - D).comp E := by
    ext z
    change E (z - D z) = E z - D (E z)
    have hc : E (D z) = D (E z) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T z) hcomm
    rw [map_sub, hc]
  have h1 : markovResolvent D ((1 - D) (E (markovResolvent D y))) =
      E (markovResolvent D y) :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (E (markovResolvent D y))) hL
  have h2 : (1 - D) (E (markovResolvent D y)) = E ((1 - D) (markovResolvent D y)) :=
    (congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent D y)) hcomm1).symm
  have h3 : (1 - D) (markovResolvent D y) = y :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hR
  rw [← h1, h2, h3]

/-- Compressing `markovResolvent L` onto the kept subspace `E` equals the resolvent of the visible
generator `dynSchurGen E L`. -/
theorem dynSchur_visible_resolvent_eq {E L : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0)
    (hL : ‖L‖ < 1)
    (hD : ‖(1 - E).comp (L.comp (1 - E))‖ < 1)
    (hS : ‖dynSchurGen E L‖ < 1) (x : B.Alg) :
    E (markovResolvent L (E x)) = E (markovResolvent (dynSchurGen E L) (E x)) := by
  have hE' : ∀ y : B.Alg, E (E y) = E y := fun y ↦ by
    have h0 : E (y - E y) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  have hQ' : ∀ y : B.Alg, (1 - E) ((1 - E) y) = (1 - E) y := fun y ↦ by
    simp only [sub_apply, one_apply_eq_self, map_sub, hE']
    abel
  have hQE : ∀ y : B.Alg, (1 - E) (E y) = 0 := fun y ↦ by
    simp only [sub_apply, one_apply_eq_self, hE', sub_self]
  let Q : B.Alg →L[ℂ] B.Alg := 1 - E
  let D : B.Alg →L[ℂ] B.Alg := Q.comp (L.comp Q)
  let R : B.Alg →L[ℂ] B.Alg := markovResolvent L
  let RD : B.Alg →L[ℂ] B.Alg := markovResolvent D
  let RS : B.Alg →L[ℂ] B.Alg := markovResolvent (dynSchurGen E L)
  let u : B.Alg := E (R (E x))
  let v : B.Alg := Q (R (E x))
  have hQv : Q v = v := hQ' (R (E x))
  have huv : u + v = R (E x) := by
    dsimp only [u, v, Q]
    simp only [sub_apply, one_apply_eq_self]
    abel
  have hR_apply : R (E x) - L (R (E x)) = E x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (E x)) (markovResolvent_spec_of_norm_lt hL).2.1
  have hQ_eq : (1 - D) v = Q (L u) := by
    have h1 := congrArg Q hR_apply
    rw [map_sub, hQE] at h1
    have h2 : v - Q (L (u + v)) = 0 := by rw [huv]; exact h1
    rw [map_add, map_add] at h2
    have hDv : D v = Q (L v) := by
      change Q (L (Q v)) = Q (L v)
      rw [hQv]
    change v - D v = Q (L u)
    rw [hDv]
    exact eq_of_sub_eq_zero (by rw [← h2]; abel)
  have hv_eq : v = RD (Q (L u)) := by
    have hRD_L := (markovResolvent_spec_of_norm_lt hD).1
    have h1 := congrArg RD hQ_eq
    have h2 : RD ((1 - D) v) = v := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T v) hRD_L
    rw [h2] at h1
    exact h1
  have hE_eq : (1 - dynSchurGen E L) u = E x := by
    have h1 := congrArg E hR_apply
    rw [map_sub, hE'] at h1
    have h2 : u - E (L (u + v)) = E x := by rw [huv]; exact h1
    rw [map_add, map_add] at h2
    have hEu : E u = u := hE' (R (E x))
    have hSEu : dynSchurSelfEnergy E L u = E (L v) := by
      change E (L (Q (RD (Q (L (E u)))))) = E (L v)
      rw [hEu, ← hv_eq, hQv]
    change u - (E (L (E u)) + dynSchurSelfEnergy E L u) = E x
    rw [hEu, hSEu, ← h2]
  have hRS_L := (markovResolvent_spec_of_norm_lt hS).1
  have hu_eq : u = RS (E x) := by
    have h1 := congrArg RS hE_eq
    have h2 : RS ((1 - dynSchurGen E L) u) = u :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T u) hRS_L
    rw [h2] at h1
    exact h1
  have hEu : E u = u := hE' (R (E x))
  change u = E (RS (E x))
  rw [← hu_eq, hEu]

/-- Exact one-way causal cut factorization of `markovResolvent L` whenever `E ∘ L ∘ (1 - E) = 0`. -/
theorem oneWayCut_resolvent_factor {E L : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0)
    (hcut : E.comp (L.comp (1 - E)) = 0)
    (hL : ‖L‖ < 1)
    (hELE : ‖E.comp (L.comp E)‖ < 1)
    (hQLQ : ‖(1 - E).comp (L.comp (1 - E))‖ < 1) (x : B.Alg) :
    markovResolvent L x =
      E (markovResolvent (E.comp (L.comp E)) (E x)) +
      (1 - E) (markovResolvent ((1 - E).comp (L.comp (1 - E))) ((1 - E) x)) +
      (1 - E) (markovResolvent ((1 - E).comp (L.comp (1 - E)))
        ((1 - E) (L (E (markovResolvent (E.comp (L.comp E)) (E x)))))) := by
  have hE' : ∀ y : B.Alg, E (E y) = E y := fun y ↦ by
    have h0 : E (y - E y) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  have hQ' : ∀ y : B.Alg, (1 - E) ((1 - E) y) = (1 - E) y := fun y ↦ by
    simp only [sub_apply, one_apply_eq_self, map_sub, hE']
    abel
  have hEQ : ∀ y : B.Alg, E ((1 - E) y) = 0 := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
  have hQE : ∀ y : B.Alg, (1 - E) (E y) = 0 := fun y ↦ by
    simp only [sub_apply, one_apply_eq_self, hE', sub_self]
  have hcut' : ∀ y : B.Alg, E (L ((1 - E) y)) = 0 := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hcut
  let Q : B.Alg →L[ℂ] B.Alg := 1 - E
  let A : B.Alg →L[ℂ] B.Alg := E.comp (L.comp E)
  let D : B.Alg →L[ℂ] B.Alg := Q.comp (L.comp Q)
  let RA : B.Alg →L[ℂ] B.Alg := markovResolvent A
  let RD : B.Alg →L[ℂ] B.Alg := markovResolvent D
  have hQ_comm_D : Q.comp D = D.comp Q := by
    ext y
    change Q (Q (L (Q y))) = Q (L (Q (Q y)))
    rw [hQ', hQ']
  have hQ_comm_RD : ∀ y : B.Alg, Q (RD y) = RD (Q y) := fun y ↦
    markovResolvent_comm_proj hQLQ hQ_comm_D y
  let u : B.Alg := E (RA (E x))
  let v : B.Alg := Q (RD (Q x)) + Q (RD (Q (L u)))
  have hEu : E u = u := hE' _
  have hQv : Q v = v := by
    dsimp only [v]; rw [map_add, hQ', hQ']
  have hQu : Q u = 0 := hQE _
  have hEv : E v = 0 := by
    dsimp only [v]; rw [map_add, hEQ, hEQ, add_zero]
  have hRA_R := (markovResolvent_spec_of_norm_lt hELE).2.1
  have hRD_R := (markovResolvent_spec_of_norm_lt hQLQ).2.1
  have hAu : u - E (L u) = E x := by
    have h1 : (1 - A) (RA (E x)) = E x := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (E x)) hRA_R
    have h2 : E ((1 - A) (RA (E x))) = E (E x) := congrArg E h1
    rw [hE'] at h2
    have h3 : E ((1 - A) (RA (E x))) = u - E (L u) := by
      change E (RA (E x) - E (L (E (RA (E x))))) = E (RA (E x)) - E (L (E (RA (E x))))
      rw [map_sub, hE']
    rw [← h3, h2]
  have hDv : v - Q (L v) = Q x + Q (L u) := by
    have h1 : (1 - D) (RD (Q x)) = Q x := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (Q x)) hRD_R
    have h2 : (1 - D) (RD (Q (L u))) = Q (L u) :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (Q (L u))) hRD_R
    have h3 : (1 - D) v = Q x + Q (L u) := by
      have hv' : v = RD (Q x) + RD (Q (L u)) := by
        dsimp only [v]; rw [hQ_comm_RD, hQ', hQ_comm_RD, hQ']
      rw [hv', map_add, h1, h2]
    have h4 : D v = Q (L v) := by
      change Q (L (Q v)) = Q (L v)
      rw [hQv]
    change v - D v = Q x + Q (L u) at h3
    rwa [h4] at h3
  have hsplit : (1 - L) (u + v) = x := by
    have hEuv : E (u + v) = u := by rw [map_add, hEu, hEv, add_zero]
    have hQuv : Q (u + v) = v := by rw [map_add, hQu, zero_add, hQv]
    have hEpart : E ((1 - L) (u + v)) = E x := by
      change E ((u + v) - L (u + v)) = E x
      rw [map_sub, hEuv, map_add, map_add]
      have hELv : E (L v) = 0 := by rw [← hQv]; exact hcut' v
      rw [hELv, add_zero]
      exact hAu
    have hQpart : Q ((1 - L) (u + v)) = Q x := by
      change Q ((u + v) - L (u + v)) = Q x
      rw [map_sub, hQuv, map_add, map_add]
      have hsub : v - (Q (L u) + Q (L v)) = (v - Q (L v)) - Q (L u) := by abel
      rw [hsub, hDv, add_sub_cancel_right]
    have hsum : E ((1 - L) (u + v)) + Q ((1 - L) (u + v)) = (1 - L) (u + v) := by
      dsimp only [Q]; simp only [sub_apply, one_apply_eq_self]; abel
    have hsumx : E x + Q x = x := by
      dsimp only [Q]; simp only [sub_apply, one_apply_eq_self]; abel
    rw [← hsum, hEpart, hQpart, hsumx]
  have hRL := (markovResolvent_spec_of_norm_lt hL).1
  have hres := congrArg (markovResolvent L) hsplit
  have hLcancel : markovResolvent L ((1 - L) (u + v)) = u + v :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (u + v)) hRL
  rw [hLcancel] at hres
  dsimp only [u, v, Q, A, D, RA, RD] at hres
  rw [← hres, add_assoc]

/-- On every `BoundedSystem`, eliminating the hidden `(1 - E)` sector before subordinating differs
from subordinating the full generator before eliminating `(1 - E)`. -/
theorem exists_schur_levy_noncomm_witness :
    ∃ (E L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      E.comp (1 - E) = 0 ∧
      ‖L‖ < 1 ∧
      ‖(1 - E).comp (L.comp (1 - E))‖ < 1 ∧
      ‖dynSchurGen E L‖ < 1 ∧
      levySubordGen (dynSchurGen E L) x ≠ dynSchurGen E (levySubordGen L) x := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, _⟩
  have h12 : star s₁ * s₂ = 0 := by
    have hsq : star (star s₁ * s₂) * (star s₁ * s₂) = 0 := by
      have hP1 : s₁ * star s₁ = 1 - s₂ * star s₂ := eq_sub_of_add_eq hsum
      calc star (star s₁ * s₂) * (star s₁ * s₂)
          = star s₂ * ((s₁ * star s₁) * s₂) := by
            rw [star_mul, star_star]; noncomm_ring
        _ = star s₂ * ((1 - s₂ * star s₂) * s₂) := by rw [hP1]
        _ = star s₂ * (s₂ - s₂ * (star s₂ * s₂)) := by noncomm_ring
        _ = 0 := by rw [h2, mul_one, sub_self, mul_zero]
    exact star_mul_self_eq_zero.mp hsq
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12
    simpa [star_mul] using h
  let P : B.Alg := s₁ * star s₁
  let Q : B.Alg := s₂ * star s₂
  let e : B.Alg := s₁ * star s₂
  let U : B.Alg := e + star e
  have hPQ : P + Q = 1 := hsum
  have hQ_eq : Q = 1 - P := eq_sub_of_add_eq' hPQ
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1' : star s₁ * (P * s₁) = 0 := by rw [h0, zero_mul, mul_zero]
    have h1'' : star s₁ * (P * s₁) = 1 := by
      dsimp only [P]
      calc star s₁ * (s₁ * star s₁ * s₁) = (star s₁ * s₁) * (star s₁ * s₁) := by noncomm_ring
        _ = 1 := by rw [h1, one_mul]
    exact one_ne_zero (h1''.symm.trans h1')
  have hPP : P * P = P := by
    dsimp only [P]
    calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by noncomm_ring
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  have hQQ : Q * Q = Q := by
    dsimp only [Q]
    calc s₂ * star s₂ * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by noncomm_ring
      _ = s₂ * star s₂ := by rw [h2, mul_one]
  have hPe : P * e = e := by
    dsimp only [P, e]
    calc s₁ * star s₁ * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by noncomm_ring
      _ = s₁ * star s₂ := by rw [h1, mul_one]
  have hPse : P * star e = 0 := by
    dsimp only [P, e]
    rw [star_mul, star_star]
    calc s₁ * star s₁ * (s₂ * star s₁) = s₁ * (star s₁ * s₂) * star s₁ := by noncomm_ring
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hQe : Q * e = 0 := by
    dsimp only [Q, e]
    calc s₂ * star s₂ * (s₁ * star s₂) = s₂ * (star s₂ * s₁) * star s₂ := by noncomm_ring
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hQse : Q * star e = star e := by
    dsimp only [Q, e]
    rw [star_mul, star_star]
    calc s₂ * star s₂ * (s₂ * star s₁) = s₂ * (star s₂ * s₂) * star s₁ := by noncomm_ring
      _ = s₂ * star s₁ := by rw [h2, mul_one]
  have heP : e * P = 0 := by
    dsimp only [P, e]
    calc s₁ * star s₂ * (s₁ * star s₁) = s₁ * (star s₂ * s₁) * star s₁ := by noncomm_ring
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hseP : star e * P = star e := by
    dsimp only [P, e]
    rw [star_mul, star_star]
    calc s₂ * star s₁ * (s₁ * star s₁) = s₂ * (star s₁ * s₁) * star s₁ := by noncomm_ring
      _ = s₂ * star s₁ := by rw [h1, mul_one]
  have hese : e * star e = P := by
    dsimp only [P, e]
    rw [star_mul, star_star]
    calc s₁ * star s₂ * (s₂ * star s₁) = s₁ * (star s₂ * s₂) * star s₁ := by noncomm_ring
      _ = s₁ * star s₁ := by rw [h2, mul_one]
  have hsee : star e * e = Q := by
    dsimp only [Q, e]
    rw [star_mul, star_star]
    calc s₂ * star s₁ * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by noncomm_ring
      _ = s₂ * star s₂ := by rw [h1, mul_one]
  have hee : e * e = 0 := by
    dsimp only [e]
    calc s₁ * star s₂ * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by noncomm_ring
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hsese : star e * star e = 0 := by
    have h := congrArg star hee
    simpa [star_mul] using h
  have hUU : U * U = 1 := by
    dsimp only [U]
    calc (e + star e) * (e + star e)
        = e * e + e * star e + star e * e + star e * star e := by noncomm_ring
      _ = 0 + P + Q + 0 := by rw [hee, hese, hsee, hsese]
      _ = 1 := by rw [zero_add, add_zero, hPQ]
  let E : B.Alg →L[ℂ] B.Alg := leftMulCLM P
  let LU : B.Alg →L[ℂ] B.Alg := leftMulCLM U
  have hE_idem : E.comp (1 - E) = 0 := by
    ext y
    change P * (y - P * y) = 0
    rw [mul_sub, ← mul_assoc, hPP, sub_self]
  have hQop : ∀ y : B.Alg, (1 - E) y = Q * y := fun y ↦ by
    change y - P * y = Q * y
    rw [hQ_eq, sub_mul, one_mul]
  have hQidem : ∀ y : B.Alg, (1 - E) ((1 - E) y) = (1 - E) y := fun y ↦ by
    rw [hQop, hQop, ← mul_assoc, hQQ]
  let c : ℝ := (4 * (‖LU‖ + ‖E‖ + 1))⁻¹
  have hdenom_pos : 0 < 4 * (‖LU‖ + ‖E‖ + 1) := by linarith [norm_nonneg LU, norm_nonneg E]
  have hc_pos : 0 < c := inv_pos.mpr hdenom_pos
  have hc_le : c ≤ 1 / 4 := by
    dsimp only [c]
    rw [one_div, inv_le_inv₀ hdenom_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [norm_nonneg LU, norm_nonneg E]
  have hc2_lt : c ^ 2 < 1 / 2 := by nlinarith
  have h1c2_pos : 0 < 1 - c ^ 2 := by linarith
  have h12c2_pos : 0 < 1 - 2 * c ^ 2 := by linarith
  let L : B.Alg →L[ℂ] B.Alg := (c : ℂ) • LU
  have hL_norm : ‖L‖ < 1 := by
    dsimp only [L]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    rw [inv_mul_lt_iff₀ hdenom_pos, mul_one]
    linarith [norm_nonneg LU, norm_nonneg E]
  have hELE0 : E.comp (L.comp E) = 0 := by
    ext y
    change P * ((c : ℂ) • (U * (P * y))) = 0
    have hPUP : P * U * P = 0 := by
      dsimp only [U]
      calc P * (e + star e) * P = (P * e + P * star e) * P := by noncomm_ring
        _ = e * P := by rw [hPe, hPse, add_zero]
        _ = 0 := heP
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hPUP, zero_mul, smul_zero]
  have hQLQ0 : (1 - E).comp (L.comp (1 - E)) = 0 := by
    ext y
    change (1 - E) (L ((1 - E) y)) = 0
    rw [hQop, hQop]
    change Q * ((c : ℂ) • (U * (Q * y))) = 0
    have hQUQ : Q * U * Q = 0 := by
      dsimp only [U]
      have hseQ : star e * Q = 0 := by
        rw [hQ_eq, mul_sub, mul_one, hseP, sub_self]
      calc Q * (e + star e) * Q = (Q * e + Q * star e) * Q := by noncomm_ring
        _ = star e * Q := by rw [hQe, hQse, zero_add]
        _ = 0 := hseQ
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hQUQ, zero_mul, smul_zero]
  have hQLQ_norm : ‖(1 - E).comp (L.comp (1 - E))‖ < 1 := by
    rw [hQLQ0, norm_zero]; exact zero_lt_one
  have hRD1 : markovResolvent ((1 - E).comp (L.comp (1 - E))) = 1 := by
    rw [hQLQ0]; unfold markovResolvent; rw [sub_zero]; exact Ring.inverse_one _
  have hSE_eq : dynSchurSelfEnergy E L = ((c ^ 2 : ℝ) : ℂ) • E := by
    ext y
    unfold dynSchurSelfEnergy
    rw [hRD1]
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, hQop]
    change P * ((c : ℂ) • (U * (Q * (Q * ((c : ℂ) • (U * (P * y))))))) =
      ((c ^ 2 : ℝ) : ℂ) • (P * y)
    have hPUQ : P * U * Q = e := by
      dsimp only [U]
      have heQ : e * Q = e := by rw [hQ_eq, mul_sub, mul_one, heP, sub_zero]
      calc P * (e + star e) * Q = (P * e + P * star e) * Q := by noncomm_ring
        _ = e * Q := by rw [hPe, hPse, add_zero]
        _ = e := heQ
    have hQUP : Q * U * P = star e := by
      dsimp only [U]
      calc Q * (e + star e) * P = (Q * e + Q * star e) * P := by noncomm_ring
        _ = star e * P := by rw [hQe, hQse, zero_add]
        _ = star e := hseP
    simp only [mul_smul_comm, smul_smul]
    have hc2 : (c : ℂ) * (c : ℂ) = ((c ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc2]
    congr 1
    calc P * (U * (Q * (Q * (U * (P * y)))))
        = (P * U * Q) * ((Q * U * P) * y) := by simp only [← mul_assoc]
      _ = e * (star e * y) := by rw [hPUQ, hQUP]
      _ = P * y := by rw [← mul_assoc, hese]
  have hS_eq : dynSchurGen E L = ((c ^ 2 : ℝ) : ℂ) • E := by
    unfold dynSchurGen; rw [hELE0, zero_add, hSE_eq]
  have hS_norm : ‖dynSchurGen E L‖ < 1 := by
    rw [hS_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]
    have hcE : c * ‖E‖ < 1 := by
      dsimp only [c]
      rw [inv_mul_lt_iff₀ hdenom_pos, mul_one]
      linarith [norm_nonneg LU, norm_nonneg E]
    nlinarith [norm_nonneg E]
  have hRL_eq : markovResolvent L =
      (((1 - c ^ 2)⁻¹ : ℝ) : ℂ) • ((1 : B.Alg →L[ℂ] B.Alg) + L) := by
    let invL : B.Alg →L[ℂ] B.Alg :=
      (((1 - c ^ 2)⁻¹ : ℝ) : ℂ) • ((1 : B.Alg →L[ℂ] B.Alg) + L)
    have hLL : L.comp L = ((c ^ 2 : ℝ) : ℂ) • (1 : B.Alg →L[ℂ] B.Alg) := by
      ext y
      change (c : ℂ) • (U * ((c : ℂ) • (U * y))) = ((c ^ 2 : ℝ) : ℂ) • y
      rw [mul_smul_comm, smul_smul, ← mul_assoc, hUU, one_mul]
      push_cast; ring_nf
    have hL1 : invL.comp (1 - L) = 1 := by
      ext y
      change (((1 - c ^ 2)⁻¹ : ℝ) : ℂ) • ((y - L y) + L (y - L y)) = y
      have hLLy : L (L y) = ((c ^ 2 : ℝ) : ℂ) • y :=
        congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hLL
      rw [map_sub, hLLy]
      have hsub : (y - L y) + (L y - ((c ^ 2 : ℝ) : ℂ) • y) =
          ((1 - c ^ 2 : ℝ) : ℂ) • y := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
      rw [hsub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h1c2_pos.ne',
        Complex.ofReal_one, one_smul]
    have hR1 : (1 - L).comp invL = 1 := by
      ext y
      change (((1 - c ^ 2)⁻¹ : ℝ) : ℂ) • (y + L y) -
          L ((((1 - c ^ 2)⁻¹ : ℝ) : ℂ) • (y + L y)) = y
      have hLLy : L (L y) = ((c ^ 2 : ℝ) : ℂ) • y :=
        congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hLL
      rw [map_smul, map_add, hLLy, ← smul_sub]
      have hsub : (y + L y) - (L y + ((c ^ 2 : ℝ) : ℂ) • y) =
          ((1 - c ^ 2 : ℝ) : ℂ) • y := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
      rw [hsub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h1c2_pos.ne',
        Complex.ofReal_one, one_smul]
    unfold markovResolvent
    exact Ring.inverse_unit ⟨1 - L, invL, hR1, hL1⟩
  let a : ℝ := (2 - c ^ 2) / (1 - c ^ 2)
  let b : ℝ := c ^ 2 / (1 - c ^ 2)
  have h1b_pos : 0 < 1 - b := by
    dsimp only [b]; rw [sub_pos, div_lt_one h1c2_pos]; linarith
  have hsubL : levySubordGen L = (a : ℂ) • L + (b : ℂ) • (1 : B.Alg →L[ℂ] B.Alg) := by
    ext y
    unfold levySubordGen
    rw [hRL_eq]
    have hLLy : L (L y) = ((c ^ 2 : ℝ) : ℂ) • y := by
      change (c : ℂ) • (U * ((c : ℂ) • (U * y))) = ((c ^ 2 : ℝ) : ℂ) • y
      rw [mul_smul_comm, smul_smul, ← mul_assoc, hUU, one_mul]
      push_cast; ring_nf
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
      map_smul, map_add, hLLy]
    have haR : 1 + (1 - c ^ 2)⁻¹ = a := by
      dsimp only [a]; field_simp [h1c2_pos.ne']; ring
    have ha : (1 : ℂ) + (((1 - c ^ 2)⁻¹ : ℝ) : ℂ) = (a : ℂ) := by exact_mod_cast haR
    have hb : (((1 - c ^ 2)⁻¹ : ℝ) : ℂ) * ((c ^ 2 : ℝ) : ℂ) = (b : ℂ) := by
      dsimp only [b]; push_cast; ring
    rw [smul_add, smul_smul, hb, ← add_assoc]
    congr 1
    calc L y + (((1 - c ^ 2)⁻¹ : ℝ) : ℂ) • L y
        = (1 : ℂ) • L y + (((1 - c ^ 2)⁻¹ : ℝ) : ℂ) • L y := by rw [one_smul]
      _ = ((1 : ℂ) + (((1 - c ^ 2)⁻¹ : ℝ) : ℂ)) • L y := (add_smul _ _ _).symm
      _ = (a : ℂ) • L y := by rw [ha]
  have hRS_P : markovResolvent (dynSchurGen E L) P = (((1 - c ^ 2)⁻¹ : ℝ) : ℂ) • P := by
    have hR := (markovResolvent_spec_of_norm_lt hS_norm).1
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T P) hR
    have hSP : dynSchurGen E L P = ((c ^ 2 : ℝ) : ℂ) • P := by
      rw [hS_eq]; change ((c ^ 2 : ℝ) : ℂ) • (P * P) = _; rw [hPP]
    change markovResolvent (dynSchurGen E L) (P - dynSchurGen E L P) = P at h1
    rw [hSP] at h1
    have hsub : P - ((c ^ 2 : ℝ) : ℂ) • P = ((1 - c ^ 2 : ℝ) : ℂ) • P := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hsub, map_smul] at h1
    have h2 := congrArg ((((1 - c ^ 2)⁻¹ : ℝ) : ℂ) • ·) h1
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h1c2_pos.ne',
      Complex.ofReal_one, one_smul] at h2
    exact h2
  have hlhs : levySubordGen (dynSchurGen E L) P = ((c ^ 2 + b : ℝ) : ℂ) • P := by
    unfold levySubordGen
    simp only [add_apply, ContinuousLinearMap.comp_apply, hRS_P]
    have hSP : dynSchurGen E L P = ((c ^ 2 : ℝ) : ℂ) • P := by
      rw [hS_eq]; change ((c ^ 2 : ℝ) : ℂ) • (P * P) = _; rw [hPP]
    rw [map_smul, hSP, smul_smul, ← add_smul]
    congr 1
    dsimp only [b]; push_cast; ring
  have hQsubQ : (1 - E).comp ((levySubordGen L).comp (1 - E)) = (b : ℂ) • (1 - E) := by
    ext y
    change (1 - E) (levySubordGen L ((1 - E) y)) = (b : ℂ) • (1 - E) y
    rw [hsubL]
    have h0 : (1 - E) (L ((1 - E) y)) = 0 :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hQLQ0
    simp only [add_apply, smul_apply, one_apply_eq_self, map_add, map_smul,
      h0, smul_zero, zero_add, hQidem]
  have hRQb_inv : markovResolvent ((1 - E).comp ((levySubordGen L).comp (1 - E))) =
      (1 : B.Alg →L[ℂ] B.Alg) + ((b / (1 - b) : ℝ) : ℂ) • (1 - E) := by
    rw [hQsubQ]
    let invQ : B.Alg →L[ℂ] B.Alg :=
      (1 : B.Alg →L[ℂ] B.Alg) + ((b / (1 - b) : ℝ) : ℂ) • (1 - E)
    have hcoeffR : b / (1 - b) - b - (b / (1 - b)) * b = 0 := by
      field_simp [h1b_pos.ne']; ring
    have hcoeff : ((b / (1 - b) : ℝ) : ℂ) - (b : ℂ) -
        ((b / (1 - b) : ℝ) : ℂ) * (b : ℂ) = 0 := by exact_mod_cast hcoeffR
    have hL1 : invQ.comp (1 - (b : ℂ) • (1 - E)) = 1 := by
      ext y
      change (y - (b : ℂ) • (1 - E) y) +
          ((b / (1 - b) : ℝ) : ℂ) • (1 - E) (y - (b : ℂ) • (1 - E) y) = y
      rw [map_sub, map_smul, hQidem]
      calc (y - (b : ℂ) • (1 - E) y) +
            ((b / (1 - b) : ℝ) : ℂ) • ((1 - E) y - (b : ℂ) • (1 - E) y)
          = y + (((b / (1 - b) : ℝ) : ℂ) - (b : ℂ) -
              ((b / (1 - b) : ℝ) : ℂ) * (b : ℂ)) • (1 - E) y := by
            rw [smul_sub, smul_smul, sub_smul, sub_smul]; abel
        _ = y := by rw [hcoeff, zero_smul, add_zero]
    have hR1 : (1 - (b : ℂ) • (1 - E)).comp invQ = 1 := by
      ext y
      change (y + ((b / (1 - b) : ℝ) : ℂ) • (1 - E) y) -
          (b : ℂ) • (1 - E) (y + ((b / (1 - b) : ℝ) : ℂ) • (1 - E) y) = y
      rw [map_add, map_smul, hQidem]
      calc (y + ((b / (1 - b) : ℝ) : ℂ) • (1 - E) y) -
            (b : ℂ) • ((1 - E) y + ((b / (1 - b) : ℝ) : ℂ) • (1 - E) y)
          = y + (((b / (1 - b) : ℝ) : ℂ) - (b : ℂ) -
              ((b / (1 - b) : ℝ) : ℂ) * (b : ℂ)) • (1 - E) y := by
            rw [smul_add, smul_smul, mul_comm (b : ℂ), sub_smul, sub_smul]; abel
        _ = y := by rw [hcoeff, zero_smul, add_zero]
    unfold markovResolvent
    exact Ring.inverse_unit ⟨1 - (b : ℂ) • (1 - E), invQ, hR1, hL1⟩
  have hrhs : dynSchurGen E (levySubordGen L) P =
      ((b + a ^ 2 * c ^ 2 / (1 - b) : ℝ) : ℂ) • P := by
    have hEsubE : E (levySubordGen L (E P)) = (b : ℂ) • P := by
      rw [hsubL]
      have h0 : E (L (E P)) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T P) hELE0
      have hEP : E P = P := by change P * P = P; exact hPP
      change E ((a : ℂ) • L (E P) + (b : ℂ) • E P) = (b : ℂ) • P
      rw [map_add, map_smul, map_smul, h0, smul_zero, zero_add, hEP, hEP]
    have hQsubEP : (1 - E) (levySubordGen L (E P)) = ((a * c : ℝ) : ℂ) • star e := by
      rw [hsubL]
      have hEP : E P = P := by change P * P = P; exact hPP
      have hQP : (1 - E) P = 0 := by rw [hQop, hQ_eq, sub_mul, one_mul, hPP, sub_self]
      have hQUP : (1 - E) (L P) = (c : ℂ) • star e := by
        rw [hQop]; change Q * ((c : ℂ) • (U * P)) = (c : ℂ) • star e
        rw [mul_smul_comm]
        congr 1
        dsimp only [U]
        calc Q * ((e + star e) * P) = Q * (e * P + star e * P) := by noncomm_ring
          _ = Q * star e := by rw [heP, hseP, zero_add]
          _ = star e := hQse
      simp only [hEP, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul,
        hQP, smul_zero, add_zero, hQUP, smul_smul]
      push_cast; rfl
    have hQse' : (1 - E) (star e) = star e := by rw [hQop]; exact hQse
    have hRQb_se : markovResolvent ((1 - E).comp ((levySubordGen L).comp (1 - E))) (star e) =
        (((1 - b)⁻¹ : ℝ) : ℂ) • star e := by
      rw [hRQb_inv]
      simp only [add_apply, smul_apply, one_apply_eq_self, hQse']
      have h1bR : 1 + b / (1 - b) = (1 - b)⁻¹ := by field_simp [h1b_pos.ne']; ring
      have h1bC : (1 : ℂ) + ((b / (1 - b) : ℝ) : ℂ) = (((1 - b)⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast h1bR
      calc star e + ((b / (1 - b) : ℝ) : ℂ) • star e
          = (1 : ℂ) • star e + ((b / (1 - b) : ℝ) : ℂ) • star e := by rw [one_smul]
        _ = ((1 : ℂ) + ((b / (1 - b) : ℝ) : ℂ)) • star e := (add_smul _ _ _).symm
        _ = (((1 - b)⁻¹ : ℝ) : ℂ) • star e := by rw [h1bC]
    have hEsubQse : E (levySubordGen L ((1 - E) (star e))) = ((a * c : ℝ) : ℂ) • P := by
      rw [hQse', hsubL]
      have hEse : E (star e) = 0 := by change P * star e = 0; exact hPse
      have hELse : E (L (star e)) = (c : ℂ) • P := by
        change P * ((c : ℂ) • (U * star e)) = (c : ℂ) • P
        rw [mul_smul_comm]
        congr 1
        dsimp only [U]
        calc P * ((e + star e) * star e) = P * (e * star e + star e * star e) := by noncomm_ring
          _ = P * P := by rw [hese, hsese, add_zero]
          _ = P := hPP
      simp only [add_apply, smul_apply, one_apply_eq_self, map_add, map_smul,
        hEse, smul_zero, add_zero, hELse, smul_smul]
      push_cast; rfl
    unfold dynSchurGen dynSchurSelfEnergy
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      hEsubE, hQsubEP, map_smul, hRQb_se, hEsubQse, smul_smul]
    rw [← add_smul]
    congr 1
    push_cast; ring
  refine ⟨E, L, P, hE_idem, hL_norm, hQLQ_norm, hS_norm, ?_⟩
  rw [hlhs, hrhs]
  intro heq
  have hsub : (((b + a ^ 2 * c ^ 2 / (1 - b) - (c ^ 2 + b) : ℝ)) : ℂ) • P = 0 := by
    rw [Complex.ofReal_sub, sub_smul, heq, sub_self]
  have hcoef : (b + a ^ 2 * c ^ 2 / (1 - b) - (c ^ 2 + b) : ℝ) ≠ 0 := by
    have ha_gt : 1 < a := by
      dsimp only [a]; rw [one_lt_div h1c2_pos]; linarith
    have h1b_lt : 1 - b < 1 := by
      have hb_pos : 0 < b := div_pos (sq_pos_of_pos hc_pos) h1c2_pos
      linarith
    have hlt : c ^ 2 < a ^ 2 * c ^ 2 / (1 - b) := by
      rw [lt_div_iff₀ h1b_pos]
      have ha2 : 1 < a ^ 2 := by nlinarith
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
      nlinarith
    linarith
  have hcoefC : (((b + a ^ 2 * c ^ 2 / (1 - b) - (c ^ 2 + b) : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hcoef
  exact hP_ne ((smul_eq_zero.mp hsub).resolve_left hcoefC)

end SchurSelfEnergy

section RieszDecomposition

variable {B : BoundedSystem.{u}}

/-- If `G (h - T h)` solves the Poisson defect equation `(1 - T) (G (h - T h)) = h - T h`, then `h`
splits into the Green potential `G (h - T h)` plus a `T`-harmonic boundary part
`h - G (h - T h)`. -/
theorem riesz_potential_harmonic_decomp {T G : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hG : ((1 : B.Alg →L[ℂ] B.Alg) - T) (G (h - T h)) = h - T h) :
    h = G (h - T h) + (h - G (h - T h)) ∧
      T (h - G (h - T h)) = h - G (h - T h) := by
  refine ⟨by abel, ?_⟩
  change G (h - T h) - T (G (h - T h)) = h - T h at hG
  have h1 : T (h - G (h - T h)) - (h - G (h - T h)) =
      (G (h - T h) - T (G (h - T h))) - (h - T h) := by
    rw [map_sub]; abel
  exact eq_of_sub_eq_zero (by rw [h1, hG, sub_self])

/-- For any `T`-superharmonic element (`T h ≤ h`) and positive potential map `G`, the Riesz Green
potential `G (h - T h)` is positive. -/
theorem riesz_potential_nonneg {T : B.Alg →L[ℂ] B.Alg} (G : B.Alg →ₚ[ℂ] B.Alg) {h : B.Alg}
    (hsuper : T h ≤ h) :
    (0 : B.Alg) ≤ G (h - T h) :=
  G.map_nonneg (sub_nonneg.mpr hsuper)

/-- Every `BoundedSystem` admits positive operators `T, G` and a `T`-superharmonic element `h` whose
Riesz potential-harmonic decomposition has both a nonzero positive Green potential `G (h - T h)` and
a nonzero positive `T`-harmonic boundary part `h - G (h - T h)`. -/
theorem exists_nontrivial_riesz_decomp_witness :
    ∃ (T G : B.Alg →ₚ[ℂ] B.Alg) (h : B.Alg),
      T h ≤ h ∧
      (0 : B.Alg) ≤ G (h - T h) ∧ G (h - T h) ≠ 0 ∧
      (0 : B.Alg) ≤ h - G (h - T h) ∧ h - G (h - T h) ≠ 0 ∧
      G (h - T h) - T (G (h - T h)) = h - T h ∧
      T (h - G (h - T h)) = h - G (h - T h) := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, _⟩
  let P : B.Alg := s₁ * star s₁
  let Q : B.Alg := s₂ * star s₂
  have hPQ : P + Q = 1 := hsum
  have hP_nn : (0 : B.Alg) ≤ P := by
    dsimp only [P]; simp
  have hQ_nn : (0 : B.Alg) ≤ Q := by
    dsimp only [Q]; simp
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1' : star s₁ * (P * s₁) = 0 := by rw [h0, zero_mul, mul_zero]
    have h1'' : star s₁ * (P * s₁) = 1 := by
      dsimp only [P]
      calc star s₁ * (s₁ * star s₁ * s₁) = (star s₁ * s₁) * (star s₁ * s₁) := by noncomm_ring
        _ = 1 := by rw [h1, one_mul]
    exact one_ne_zero (h1''.symm.trans h1')
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h2' : star s₂ * (Q * s₂) = 0 := by rw [h0, zero_mul, mul_zero]
    have h2'' : star s₂ * (Q * s₂) = 1 := by
      dsimp only [Q]
      calc star s₂ * (s₂ * star s₂ * s₂) = (star s₂ * s₂) * (star s₂ * s₂) := by noncomm_ring
        _ = 1 := by rw [h2, one_mul]
    exact one_ne_zero (h2''.symm.trans h2')
  have h12 : star s₁ * s₂ = 0 := by
    have hsq : star (star s₁ * s₂) * (star s₁ * s₂) = 0 := by
      have hP1 : s₁ * star s₁ = 1 - s₂ * star s₂ := eq_sub_of_add_eq hsum
      calc star (star s₁ * s₂) * (star s₁ * s₂)
          = star s₂ * ((s₁ * star s₁) * s₂) := by
            rw [star_mul, star_star]; noncomm_ring
        _ = star s₂ * ((1 - s₂ * star s₂) * s₂) := by rw [hP1]
        _ = star s₂ * (s₂ - s₂ * (star s₂ * s₂)) := by noncomm_ring
        _ = 0 := by rw [h2, mul_one, sub_self, mul_zero]
    exact star_mul_self_eq_zero.mp hsq
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12
    simpa [star_mul] using h
  have hPP : P * P = P := by
    dsimp only [P]
    calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by noncomm_ring
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  have hQQ : Q * Q = Q := by
    dsimp only [Q]
    calc s₂ * star s₂ * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by noncomm_ring
      _ = s₂ * star s₂ := by rw [h2, mul_one]
  have hPQ0 : P * Q = 0 := by
    dsimp only [P, Q]
    calc s₁ * star s₁ * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by noncomm_ring
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hQP0 : Q * P = 0 := by
    dsimp only [P, Q]
    calc s₂ * star s₂ * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by noncomm_ring
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hPsa : star P = P := by dsimp only [P]; rw [star_mul, star_star]
  have hQsa : star Q = Q := by dsimp only [Q]; rw [star_mul, star_star]
  have hconj : ∀ {a z : B.Alg}, (0 : B.Alg) ≤ z → (0 : B.Alg) ≤ star a * z * a := by
    intro a z hz
    rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz with ⟨r, rfl⟩
    have heq : star a * (star r * r) * a = star (r * a) * (r * a) := by
      rw [star_mul]; noncomm_ring
    rw [heq]; exact star_mul_self_nonneg (r * a)
  have hhalf_pos : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) := by
    rw [Complex.nonneg_iff]; exact ⟨by norm_num, by simp⟩
  have htwo_pos : (0 : ℂ) ≤ ((2 : ℝ) : ℂ) := by
    rw [Complex.nonneg_iff]; exact ⟨by norm_num, by simp⟩
  let T : B.Alg →ₚ[ℂ] B.Alg :=
    { toFun := fun x ↦ P * x * P + ((2⁻¹ : ℝ) : ℂ) • (Q * x * Q)
      map_add' := fun x y ↦ by simp only [mul_add, add_mul, smul_add]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add, smul_comm c]
      monotone' := fun x y hxy ↦ by
        have hdiff : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have h1' : (0 : B.Alg) ≤ star P * (y - x) * P := hconj hdiff
        have h2' : (0 : B.Alg) ≤ star Q * (y - x) * Q := hconj hdiff
        rw [hPsa] at h1'; rw [hQsa] at h2'
        have h3' : (0 : B.Alg) ≤ P * (y - x) * P + ((2⁻¹ : ℝ) : ℂ) • (Q * (y - x) * Q) :=
          add_nonneg h1' (smul_nonneg hhalf_pos h2')
        have heq : P * (y - x) * P + ((2⁻¹ : ℝ) : ℂ) • (Q * (y - x) * Q) =
            (P * y * P + ((2⁻¹ : ℝ) : ℂ) • (Q * y * Q)) -
            (P * x * P + ((2⁻¹ : ℝ) : ℂ) • (Q * x * Q)) := by
          simp only [mul_sub, sub_mul, smul_sub]; abel
        rw [heq, sub_nonneg] at h3'
        exact h3' }
  let G : B.Alg →ₚ[ℂ] B.Alg :=
    { toFun := fun x ↦ ((2 : ℝ) : ℂ) • (Q * x * Q)
      map_add' := fun x y ↦ by simp only [mul_add, add_mul, smul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_comm c]
      monotone' := fun x y hxy ↦ by
        have hdiff : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have h2' : (0 : B.Alg) ≤ star Q * (y - x) * Q := hconj hdiff
        rw [hQsa] at h2'
        have h3' : (0 : B.Alg) ≤ ((2 : ℝ) : ℂ) • (Q * (y - x) * Q) := smul_nonneg htwo_pos h2'
        have heq : ((2 : ℝ) : ℂ) • (Q * (y - x) * Q) =
            ((2 : ℝ) : ℂ) • (Q * y * Q) - ((2 : ℝ) : ℂ) • (Q * x * Q) := by
          simp only [mul_sub, sub_mul, smul_sub]
        rw [heq, sub_nonneg] at h3'
        exact h3' }
  have hT1 : T 1 = P + ((2⁻¹ : ℝ) : ℂ) • Q := by
    change P * 1 * P + ((2⁻¹ : ℝ) : ℂ) • (Q * 1 * Q) = _
    rw [mul_one, mul_one, hPP, hQQ]
  have hQhalf : Q - ((2⁻¹ : ℝ) : ℂ) • Q = ((2⁻¹ : ℝ) : ℂ) • Q := by
    calc Q - ((2⁻¹ : ℝ) : ℂ) • Q
        = (1 : ℂ) • Q - ((2⁻¹ : ℝ) : ℂ) • Q := by rw [one_smul]
      _ = ((1 : ℂ) - ((2⁻¹ : ℝ) : ℂ)) • Q := (sub_smul _ _ _).symm
      _ = ((2⁻¹ : ℝ) : ℂ) • Q := by congr 1; norm_num
  have hdef : (1 : B.Alg) - T 1 = ((2⁻¹ : ℝ) : ℂ) • Q := by
    rw [hT1, ← hPQ]
    calc (P + Q) - (P + ((2⁻¹ : ℝ) : ℂ) • Q) = Q - ((2⁻¹ : ℝ) : ℂ) • Q := by abel
      _ = ((2⁻¹ : ℝ) : ℂ) • Q := hQhalf
  have hsuper : T 1 ≤ 1 := by
    rw [← sub_nonneg, hdef]
    exact smul_nonneg hhalf_pos hQ_nn
  have hGdef : G (1 - T 1) = Q := by
    rw [hdef]
    change ((2 : ℝ) : ℂ) • (Q * (((2⁻¹ : ℝ) : ℂ) • Q) * Q) = Q
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, hQQ, hQQ]
    have h2inv : ((2 : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) = 1 := by norm_num
    rw [h2inv, one_smul]
  have hharm_eq : (1 : B.Alg) - G (1 - T 1) = P := by
    rw [hGdef, ← hPQ]; abel
  have hTQ : T Q = ((2⁻¹ : ℝ) : ℂ) • Q := by
    change P * Q * P + ((2⁻¹ : ℝ) : ℂ) • (Q * Q * Q) = _
    rw [hPQ0, zero_mul, zero_add, hQQ, hQQ]
  have hTP : T P = P := by
    change P * P * P + ((2⁻¹ : ℝ) : ℂ) • (Q * P * Q) = _
    rw [hPP, hPP, hQP0, zero_mul, smul_zero, add_zero]
  refine ⟨T, G, 1, hsuper, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGdef]; exact hQ_nn
  · rw [hGdef]; exact hQ_ne
  · rw [hharm_eq]; exact hP_nn
  · rw [hharm_eq]; exact hP_ne
  · rw [hGdef, hTQ, hdef]; exact hQhalf
  · rw [hharm_eq]; exact hTP

end RieszDecomposition

section GaugeCovariantSubordination

variable {B : BoundedSystem.{u}}

/-- Gauge-covariant subordinated generator `δ + levySubordGen L` combining a commuting gauge
derivation `δ` with Phillips-Levy-Bernstein subordination of `L`. -/
noncomputable def gaugeCovSubordGen (L δ : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  δ + levySubordGen L

/-- Gauge-covariant subordinated semigroup `markovSemigroup (gaugeCovSubordGen L δ)`. -/
noncomputable def gaugeCovSubordSemigroup (L δ : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  markovSemigroup (gaugeCovSubordGen L δ)

/-- When `L` and `δ` commute and `‖L‖ < 1`, the gauge-covariant subordinated semigroup factors as
`markovSemigroup δ (levySubordSemigroup L x)`. -/
theorem gaugeCovSubordSemigroup_factor {L δ : B.Alg →L[ℂ] B.Alg}
    (hL : ‖L‖ < 1) (hcomm : L.comp δ = δ.comp L) (x : B.Alg) :
    gaugeCovSubordSemigroup L δ x = markovSemigroup δ (levySubordSemigroup L x) := by
  have hcomm_res : δ.comp (markovResolvent L) = (markovResolvent L).comp δ := by
    ext y
    exact markovResolvent_comm_proj hL hcomm.symm y
  have hcomm_sub : δ.comp (levySubordGen L) = (levySubordGen L).comp δ := by
    ext y
    change δ (L y + L (markovResolvent L y)) = L (δ y) + L (markovResolvent L (δ y))
    have hcL : ∀ z : B.Alg, δ (L z) = L (δ z) := fun z ↦
      (congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T z) hcomm).symm
    have hcR : ∀ z : B.Alg, δ (markovResolvent L z) = markovResolvent L (δ z) := fun z ↦
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T z) hcomm_res
    rw [map_add, hcL, hcL, hcR]
  unfold gaugeCovSubordSemigroup gaugeCovSubordGen levySubordSemigroup
  exact markovSemigroup_add rfl hcomm_sub x

/-- On any neutral mode (`L x = 0`, `‖L‖ < 1`), the gauge-covariant subordinated semigroup reduces
to pure gauge evolution `markovSemigroup δ x`. -/
theorem gaugeCovSubordSemigroup_neutral_mode {L δ : B.Alg →L[ℂ] B.Alg}
    (hL : ‖L‖ < 1) (hcomm : L.comp δ = δ.comp L) {x : B.Alg} (hLx : L x = 0) :
    gaugeCovSubordSemigroup L δ x = markovSemigroup δ x := by
  rw [gaugeCovSubordSemigroup_factor hL hcomm x]
  have hRx : markovResolvent L x = x := by
    have hleft := (markovResolvent_spec_of_norm_lt hL).1
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hleft
    change markovResolvent L (x - L x) = x at h1
    rwa [hLx, sub_zero] at h1
  have hsubx : levySubordGen L x = 0 := by
    change L x + L (markovResolvent L x) = 0
    rw [hRx, hLx, add_zero]
  have hsemix : levySubordSemigroup L x = x := by
    let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
    let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
      NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
    unfold levySubordSemigroup markovSemigroup
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hs : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • ((levySubordGen L) ^ n)) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℂ) (levySubordGen L)
    have heval : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((levySubordGen L) ^ n)) x =
        ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • ((levySubordGen L) ^ n)) x :=
      ((ContinuousLinearMap.apply ℂ B.Alg x).hasSum hs.hasSum).tsum_eq.symm
    rw [heval]
    have hterm : ∀ n : ℕ, (((n.factorial : ℂ)⁻¹) • ((levySubordGen L) ^ n)) x =
        if n = 0 then x else 0 := fun n ↦ by
      cases n with
      | zero => simp
      | succ k =>
        have hpow : ((levySubordGen L) ^ (k + 1)) x = 0 := by
          rw [pow_succ]
          change ((levySubordGen L) ^ k) (levySubordGen L x) = 0
          rw [hsubx, map_zero]
        simp [hpow]
    simp_rw [hterm]
    simp [tsum_ite_eq]
  rw [hsemix]

end GaugeCovariantSubordination

section Witness

variable {B : BoundedSystem.{u}}

/-- Every `BoundedSystem` admits a faithful state `ω`, a conservative generator `L` with `‖L‖ < 1`,
and an element `x` with normalized Martin kernel `ω (martinKernel ω L x) = 1`, conservative
Martin-boundary Doob generator, conservative Levy subordination, and nontrivial subordination
deformation `levySubordGen L ≠ L`. -/
theorem exists_martin_levy_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      ‖L‖ < 1 ∧ L 1 = 0 ∧
      ω (markovResolvent L x) ≠ 0 ∧
      ω (martinKernel ω L x) = 1 ∧
      doobGen L (martinKernel ω L x) 1 = 0 ∧
      levySubordGen L 1 = 0 ∧
      levySubordSemigroup L 1 = 1 ∧
      levySubordGen L ≠ L := by
  obtain ⟨ω, _P, L₀, x₀, hω1, hfaith, _, _, _, _, hL₀1, _, _, _, hmetric_pos, _, _⟩ :=
    B.exists_doob_diffMetric_witness
  have hnorm_pos : 0 < ‖L₀‖ + 1 := by linarith [norm_nonneg L₀]
  let c : ℝ := (2 * (‖L₀‖ + 1))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by linarith)
  let L : B.Alg →L[ℂ] B.Alg := (c : ℂ) • L₀
  have hL_norm : ‖L‖ < 1 := by
    dsimp only [L]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    rw [inv_mul_lt_iff₀ (by linarith : 0 < 2 * (‖L₀‖ + 1)), mul_one]
    linarith [norm_nonneg L₀]
  have hL1 : L 1 = 0 := by
    dsimp only [L]
    rw [smul_apply, hL₀1, smul_zero]
  have hres1 : markovResolvent L 1 = 1 := markovResolvent_one hL_norm hL1
  have hω_res1 : ω (markovResolvent L 1) ≠ 0 := by
    rw [hres1, hω1]
    exact one_ne_zero
  have hL_ne_zero : L ≠ 0 := by
    intro h0
    have hL₀_zero : L₀ = 0 := by
      have h1 := congrArg (((2 * (‖L₀‖ + 1) : ℝ) : ℂ) • ·) h0
      dsimp only [L, c] at h1
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith),
        Complex.ofReal_one, one_smul, smul_zero] at h1
      exact h1
    have hL₀x : L₀ x₀ = 0 := by rw [hL₀_zero]; rfl
    have hL₀sx : L₀ (star x₀) = 0 := by rw [hL₀_zero]; rfl
    have hL₀xx : L₀ (star x₀ * x₀) = 0 := by rw [hL₀_zero]; rfl
    have hdm : diffMetric ω L₀ x₀ = 0 := by
      unfold diffMetric genCarreDuChamp
      rw [hL₀xx, hL₀x, hL₀sx, mul_zero, zero_mul, sub_zero, sub_zero, map_zero]
    rw [hdm, Complex.zero_re] at hmetric_pos
    exact lt_irrefl 0 hmetric_pos
  exact ⟨ω, L, 1, hω1, hfaith, hL_norm, hL1, hω_res1,
    martinKernel_norm_basepoint ω hω_res1,
    doobGen_martinKernel_conservative ω L 1,
    levySubordGen_one hL_norm hL1,
    levySubordSemigroup_one hL_norm hL1,
    by
      intro heq
      have hcomp : L.comp (markovResolvent L) = 0 := by
        have h1 : L + L.comp (markovResolvent L) = L + 0 := by simpa [levySubordGen] using heq
        exact add_left_cancel h1
      have hR := (markovResolvent_spec_of_norm_lt hL_norm).1
      have hL0 : L = 0 := by
        ext y
        have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ L (T y)) hR
        change L (markovResolvent L ((1 - L) y)) = L ((1 : B.Alg →L[ℂ] B.Alg) y) at h1
        rw [one_apply_eq_self] at h1
        have h2 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T ((1 - L) y)) hcomp
        change L (markovResolvent L ((1 - L) y)) = 0 at h2
        rw [← h1, h2]; rfl
      exact hL_ne_zero hL0⟩

end Witness

end BoundedSystem
