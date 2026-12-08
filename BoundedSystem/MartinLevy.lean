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
