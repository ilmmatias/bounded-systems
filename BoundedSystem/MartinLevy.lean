module

public import BoundedSystem.DoobSchur
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
This module develops noncommutative Martin kernels, Phillips-Levy-Bernstein subordination,
Schur-complement self-energy, and Riesz decomposition for any `BoundedSystem`:

- Resolvent `markovResolvent S L = (S - L)⁻¹` for an invertible shift operator
  `S : B.Alg →L[ℂ] B.Alg` and linear operator `L`, with Neumann-series existence for
  `‖S⁻¹ ∘ L‖ < 1`, conservativity, and Doob similarity intertwining.
- Martin kernel `opMartinKernel S L x = (markovResolvent S L (S 1))⁻¹ * markovResolvent S L (S x)`,
  satisfying unit normalization, the harmonic boundary equation
  `(S - L) (opMartinKernel S L x) = S x`, and conservativity of `doobGen L (opMartinKernel S L x)`.
- Markov semigroup `markovSemigroup L = NormedSpace.exp L`, Bernstein subordinated operator
  `levySubordGen S L = L ∘ (S - L)⁻¹ ∘ S`, and subordinated semigroup
  `levySubordSemigroup S L = markovSemigroup (levySubordGen S L)`.
- Schur-complement self-energy `dynSchurSelfEnergy E S L`, visible operator `dynSchurGen E S L`,
  Mori-Zwanzig memory kernel `moriZwanzigKernel E T L` at arbitrary evolution operator `T`, visible
  resolvent reduction (`dynSchur_visible_resolvent_eq`), one-way causal cut factorization
  (`oneWayCut_resolvent_factor`), and non-commutation with Levy subordination
  (`exists_schur_levy_noncomm_witness`).
- Neumann-series Riesz potential-harmonic decomposition (`riesz_potential_harmonic_decomp`,
  `riesz_harmonic_unique`, `exists_nontrivial_riesz_decomp_witness`).
- Gauge-covariant subordination `gaugeCovSubordGen S δ L = levySubordGen (S - δ) L`, and witness
  `exists_martin_levy_witness`.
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

/-- Resolvent `Ring.inverse (S - L)` for a shift operator `S` and linear operator `L`. -/
noncomputable def markovResolvent (S L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  Ring.inverse (S - L)

/-- Neumann-series existence and norm bound for `markovResolvent S L` whenever `S` is invertible
with inverse `Sinv` and `‖Sinv ∘ L‖ < 1`. -/
theorem markovResolvent_spec_of_norm_lt {S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1) :
    (markovResolvent S L).comp (S - L) = 1 ∧
    (S - L).comp (markovResolvent S L) = 1 ∧
    ‖markovResolvent S L‖ ≤ (1 - ‖Sinv.comp L‖)⁻¹ * ‖Sinv‖ := by
  let A : B.Alg →L[ℂ] B.Alg := Sinv.comp L
  have hA : ‖A‖ < 1 := hL
  have hgeom : Summable (fun n : ℕ ↦ ‖A‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg A) hA
  have hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ ‖A‖ ^ n := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg A))
  have hns : Summable (fun n : ℕ ↦ ‖A ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow hgeom
  have hs : Summable (fun n : ℕ ↦ A ^ n) := Summable.of_norm_bounded hgeom hpow
  let M : B.Alg →L[ℂ] B.Alg := ∑' n : ℕ, A ^ n
  have hMnorm : ‖M‖ ≤ (1 - ‖A‖)⁻¹ := by
    calc ‖∑' n : ℕ, A ^ n‖ ≤ ∑' n : ℕ, ‖A ^ n‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' n : ℕ, ‖A‖ ^ n := hns.tsum_le_tsum hpow hgeom
      _ = (1 - ‖A‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg A) hA
  have hMR : (1 - A).comp M = 1 := by
    have hs1 : HasSum (fun n : ℕ ↦ A * A ^ n) (A * M) :=
      (ContinuousLinearMap.compL ℂ B.Alg B.Alg B.Alg A).hasSum hs.hasSum
    have hshift : ∀ n : ℕ, A * A ^ n = A ^ (n + 1) := fun n ↦ by rw [pow_succ']
    have hsplit : M = A ^ 0 + ∑' n : ℕ, A ^ (n + 1) := hs.tsum_eq_zero_add
    have hsum_eq : A * M = ∑' n : ℕ, A ^ (n + 1) := by
      rw [← hs1.tsum_eq]; simp_rw [hshift]
    rw [pow_zero, ← hsum_eq] at hsplit
    change (1 - A) * M = 1
    rw [sub_mul, one_mul]
    calc M - A * M = (1 + A * M) - A * M := by rw [← hsplit]
      _ = 1 := add_sub_cancel_right _ _
  have hML : M.comp (1 - A) = 1 := by
    have hs1 : HasSum (fun n : ℕ ↦ A ^ n * A) (M * A) :=
      ((ContinuousLinearMap.compL ℂ B.Alg B.Alg B.Alg).flip A).hasSum hs.hasSum
    have hshift : ∀ n : ℕ, A ^ n * A = A ^ (n + 1) := fun n ↦ by rw [pow_succ]
    have hsplit : M = A ^ 0 + ∑' n : ℕ, A ^ (n + 1) := hs.tsum_eq_zero_add
    have hsum_eq : M * A = ∑' n : ℕ, A ^ (n + 1) := by
      rw [← hs1.tsum_eq]; simp_rw [hshift]
    rw [pow_zero, ← hsum_eq] at hsplit
    change M * (1 - A) = 1
    rw [mul_sub, mul_one]
    calc M - M * A = (1 + M * A) - M * A := by rw [← hsplit]
      _ = 1 := add_sub_cancel_right _ _
  let R : B.Alg →L[ℂ] B.Alg := M.comp Sinv
  have hfact : S - L = S.comp ((1 : B.Alg →L[ℂ] B.Alg) - Sinv.comp L) := by
    ext x
    have hS : S (Sinv (L x)) = L x := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (L x)) hSR
    change S x - L x = S (x - Sinv (L x))
    rw [map_sub, hS]
  have hRL : R.comp (S - L) = 1 := by
    rw [hfact]
    dsimp only [R]
    calc (M.comp Sinv).comp (S.comp (1 - Sinv.comp L))
        = M.comp ((Sinv.comp S).comp (1 - Sinv.comp L)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = M.comp (1 - Sinv.comp L) := by rw [hSL]; ext x; rfl
      _ = 1 := hML
  have hRR : (S - L).comp R = 1 := by
    rw [hfact]
    dsimp only [R]
    calc (S.comp (1 - Sinv.comp L)).comp (M.comp Sinv)
        = S.comp (((1 - Sinv.comp L).comp M).comp Sinv) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = S.comp Sinv := by rw [hMR]; ext x; rfl
      _ = 1 := hSR
  have hReq : markovResolvent S L = R := by
    unfold markovResolvent
    exact Ring.inverse_unit ⟨S - L, R, hRR, hRL⟩
  rw [hReq]
  refine ⟨hRL, hRR, ?_⟩
  exact (ContinuousLinearMap.opNorm_comp_le M Sinv).trans
    (mul_le_mul_of_nonneg_right hMnorm (norm_nonneg Sinv))

/-- A conservative operator `L 1 = 0` satisfies `markovResolvent S L (S 1) = 1`. -/
theorem markovResolvent_one {S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hcons : L 1 = 0) :
    markovResolvent S L (S 1) = 1 := by
  have hleft := (markovResolvent_spec_of_norm_lt hSL hSR hL).1
  have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) hleft
  change markovResolvent S L (S 1 - L 1) = 1 at h1
  rwa [hcons, sub_zero] at h1

/-- Resolvent intertwining with Doob similarity
`doobSim (markovResolvent S L) h = markovResolvent (doobSim S h) (doobSim L h)`. -/
theorem markovResolvent_doobSim {S Sinv L Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL' : Hinv.comp (leftMulCLM h) = 1) (hR' : (leftMulCLM h).comp Hinv = 1)
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hn : ‖Sinv.comp L‖ < 1) :
    doobSim (markovResolvent S L) h = markovResolvent (doobSim S h) (doobSim L h) := by
  rcases ml_ringInverse_eq_of_invOp hL' hR' with ⟨hinv, hgL, hgR⟩
  have hL : Ring.inverse h * h = 1 := by rw [hinv]; exact hgL
  have hR : h * Ring.inverse h = 1 := by rw [hinv]; exact hgR
  have hleft := (markovResolvent_spec_of_norm_lt hSL hSR hn).1
  have hright := (markovResolvent_spec_of_norm_lt hSL hSR hn).2.1
  have hsub : doobSim S h - doobSim L h = doobSim (S - L) h := by
    ext x
    change Ring.inverse h * S (h * x) - Ring.inverse h * L (h * x) =
      Ring.inverse h * (S (h * x) - L (h * x))
    rw [mul_sub]
  have hDL : (doobSim (markovResolvent S L) h).comp (doobSim S h - doobSim L h) = 1 := by
    rw [hsub]
    ext x
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (h * x)) hleft
    change markovResolvent S L ((S - L) (h * x)) = h * x at h1
    change Ring.inverse h * markovResolvent S L (h * (Ring.inverse h * (S - L) (h * x))) = x
    rw [← mul_assoc, hR, one_mul, h1, ← mul_assoc, hL, one_mul]
  have hDR : (doobSim S h - doobSim L h).comp (doobSim (markovResolvent S L) h) = 1 := by
    rw [hsub]
    ext x
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (h * x)) hright
    change (S - L) (markovResolvent S L (h * x)) = h * x at h1
    change Ring.inverse h * (S - L) (h * (Ring.inverse h * markovResolvent S L (h * x))) = x
    rw [← mul_assoc, hR, one_mul, h1, ← mul_assoc, hL, one_mul]
  symm
  unfold markovResolvent
  exact Ring.inverse_unit ⟨doobSim S h - doobSim L h, doobSim (markovResolvent S L) h, hDR, hDL⟩

/-- Martin kernel `Ring.inverse (markovResolvent S L (S 1)) * markovResolvent S L (S x)`. -/
noncomputable def opMartinKernel (S L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  Ring.inverse (markovResolvent S L (S 1)) * markovResolvent S L (S x)

/-- Unit normalization `opMartinKernel S L 1 = 1` for a conservative operator `L`. -/
theorem opMartinKernel_one {S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hcons : L 1 = 0) :
    opMartinKernel S L 1 = 1 := by
  unfold opMartinKernel
  rw [markovResolvent_one hSL hSR hL hcons, Ring.inverse_one, mul_one]

/-- Harmonic boundary equation `(S - L) (opMartinKernel S L x) = S x` when `L 1 = 0`. -/
theorem opMartinKernel_harmonic_eq {S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hcons : L 1 = 0) (x : B.Alg) :
    (S - L) (opMartinKernel S L x) = S x := by
  unfold opMartinKernel
  rw [markovResolvent_one hSL hSR hL hcons, Ring.inverse_one, one_mul]
  have hR := (markovResolvent_spec_of_norm_lt hSL hSR hL).2.1
  exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (S x)) hR

/-- Conservativity of the Martin-boundary Doob operator `doobGen L (opMartinKernel S L x) 1 = 0`. -/
theorem doobGen_opMartinKernel_conservative (S L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    doobGen L (opMartinKernel S L x) 1 = 0 :=
  doobGen_one L (opMartinKernel S L x)

end MartinKernel

section LevySubordinator

variable {B : BoundedSystem.{u}}

/-- Markov semigroup `NormedSpace.exp L` of a linear operator `L`. -/
noncomputable def markovSemigroup (L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  NormedSpace.exp L

theorem markovSemigroup_zero : markovSemigroup (0 : B.Alg →L[ℂ] B.Alg) = 1 := by
  unfold markovSemigroup
  exact NormedSpace.exp_zero

/-- Chapman-Kolmogorov composition law for commuting linear operators `L` and `M`. -/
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

/-- Conservativity `markovSemigroup L 1 = 1` for every conservative operator `L 1 = 0`. -/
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
  let conjOp : (B.Alg →L[ℂ] B.Alg) →L[ℂ] (B.Alg →L[ℂ] B.Alg) :=
    (ContinuousLinearMap.compL ℂ B.Alg B.Alg B.Alg (leftMulCLM (Ring.inverse h))).comp
      ((ContinuousLinearMap.compL ℂ B.Alg B.Alg B.Alg).flip (leftMulCLM h))
  have hconj : ∀ T : B.Alg →L[ℂ] B.Alg, conjOp T = doobSim T h := fun T ↦ rfl
  have hsL : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (L ^ n)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) L
  have hmap : conjOp (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (L ^ n)) =
      ∑' n : ℕ, conjOp (((n.factorial : ℂ)⁻¹) • (L ^ n)) :=
    (conjOp.hasSum hsL.hasSum).tsum_eq.symm
  unfold markovSemigroup
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  rw [← hconj, hmap]
  congr 1
  ext n
  rw [map_smul, hconj, hpow]

/-- Operator-shifted Bernstein subordinated operator `L ∘ (S - L)⁻¹ ∘ S`. -/
noncomputable def levySubordGen (S L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  L.comp ((markovResolvent S L).comp S)

/-- Subordinated Markov semigroup `markovSemigroup (levySubordGen S L)`. -/
noncomputable def levySubordSemigroup (S L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  markovSemigroup (levySubordGen S L)

/-- Conservativity `levySubordGen S L 1 = 0` for every conservative operator `L`. -/
theorem levySubordGen_one {S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hcons : L 1 = 0) :
    levySubordGen S L 1 = 0 := by
  change L (markovResolvent S L (S 1)) = 0
  rw [markovResolvent_one hSL hSR hL hcons, hcons]

/-- Conservativity `levySubordSemigroup S L 1 = 1` for every conservative operator `L`. -/
theorem levySubordSemigroup_one {S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hcons : L 1 = 0) :
    levySubordSemigroup S L 1 = 1 :=
  markovSemigroup_one (levySubordGen_one hSL hSR hL hcons)

/-- Doob similarity intertwining for `levySubordGen`. -/
theorem levySubordGen_doobSim {S Sinv L Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL' : Hinv.comp (leftMulCLM h) = 1) (hR' : (leftMulCLM h).comp Hinv = 1)
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hn : ‖Sinv.comp L‖ < 1) :
    doobSim (levySubordGen S L) h = levySubordGen (doobSim S h) (doobSim L h) := by
  rcases ml_ringInverse_eq_of_invOp hL' hR' with ⟨hinv, _, hgR⟩
  have hR : h * Ring.inverse h = 1 := by rw [hinv]; exact hgR
  unfold levySubordGen
  rw [← markovResolvent_doobSim hL' hR' hSL hSR hn]
  ext x
  change Ring.inverse h * L (markovResolvent S L (S (h * x))) =
    Ring.inverse h * L (h * (Ring.inverse h * markovResolvent S L
      (h * (Ring.inverse h * S (h * x)))))
  rw [← mul_assoc, hR, one_mul, ← mul_assoc, hR, one_mul]

/-- Doob similarity intertwining for `levySubordSemigroup`. -/
theorem levySubordSemigroup_doobSim {S Sinv L Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL' : Hinv.comp (leftMulCLM h) = 1) (hR' : (leftMulCLM h).comp Hinv = 1)
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hn : ‖Sinv.comp L‖ < 1) :
    doobSim (levySubordSemigroup S L) h = levySubordSemigroup (doobSim S h) (doobSim L h) := by
  unfold levySubordSemigroup
  rw [markovSemigroup_doobSim hL' hR', levySubordGen_doobSim hL' hR' hSL hSR hn]

end LevySubordinator

section SchurSelfEnergy

variable {B : BoundedSystem.{u}}

/-- Schur-complement self-energy operator
`E ∘ L ∘ (1 - E) ∘ (S - (1 - E) L (1 - E))⁻¹ ∘ (1 - E) ∘ L ∘ E`. -/
noncomputable def dynSchurSelfEnergy (E S L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  E.comp (L.comp ((1 - E).comp
    ((markovResolvent S ((1 - E).comp (L.comp (1 - E)))).comp ((1 - E).comp (L.comp E)))))

/-- Schur-complement visible operator `E ∘ L ∘ E + dynSchurSelfEnergy E S L`. -/
noncomputable def dynSchurGen (E S L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  E.comp (L.comp E) + dynSchurSelfEnergy E S L

/-- Mori-Zwanzig memory kernel
`E ∘ L ∘ (1 - E) ∘ exp((1 - E) ∘ T ∘ (1 - E)) ∘ (1 - E) ∘ L ∘ E` at arbitrary evolution operator
`T`. -/
noncomputable def moriZwanzigKernel (E T L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  E.comp (L.comp ((1 - E).comp
    ((markovSemigroup ((1 - E).comp (T.comp (1 - E)))).comp ((1 - E).comp (L.comp E)))))

/-- If an operator `P` commutes with both `S` and `L`, then `P` commutes with
`markovResolvent S L`. -/
theorem markovResolvent_comm_proj {S Sinv L P : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hPS : P.comp S = S.comp P) (hPL : P.comp L = L.comp P) (x : B.Alg) :
    P (markovResolvent S L x) = markovResolvent S L (P x) := by
  have hleft := (markovResolvent_spec_of_norm_lt hSL hSR hL).1
  have hright := (markovResolvent_spec_of_norm_lt hSL hSR hL).2.1
  have hPsub : P.comp (S - L) = (S - L).comp P := by
    ext y
    have h1 : P (S y) = S (P y) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hPS
    have h2 : P (L y) = L (P y) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hPL
    change P (S y - L y) = S (P y) - L (P y)
    rw [map_sub, h1, h2]
  have hcomm : P.comp (markovResolvent S L) = (markovResolvent S L).comp P := by
    calc P.comp (markovResolvent S L)
        = (1 : B.Alg →L[ℂ] B.Alg).comp (P.comp (markovResolvent S L)) := by ext y; rfl
      _ = ((markovResolvent S L).comp (S - L)).comp (P.comp (markovResolvent S L)) := by rw [hleft]
      _ = (markovResolvent S L).comp (((S - L).comp P).comp (markovResolvent S L)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (markovResolvent S L).comp ((P.comp (S - L)).comp (markovResolvent S L)) := by rw [hPsub]
      _ = ((markovResolvent S L).comp P).comp ((S - L).comp (markovResolvent S L)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = ((markovResolvent S L).comp P).comp 1 := by rw [hright]
      _ = (markovResolvent S L).comp P := by ext y; rfl
  exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hcomm

/-- For any idempotent `E` (`E ∘ (1 - E) = 0`) and invertible shift `S` commuting with `E`, the
visible-sector resolvent `E ∘ (S - L)⁻¹ ∘ E` equals the visible-sector resolvent of
`dynSchurGen E S L`. -/
theorem dynSchur_visible_resolvent_eq {E S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0)
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hES : E.comp S = S.comp E)
    (hL : ‖Sinv.comp L‖ < 1)
    (hD : ‖Sinv.comp ((1 - E).comp (L.comp (1 - E)))‖ < 1)
    (hS : ‖Sinv.comp (dynSchurGen E S L)‖ < 1) (x : B.Alg) :
    E (markovResolvent S L (E x)) =
      E (markovResolvent S (dynSchurGen E S L) (E x)) := by
  let Q : B.Alg →L[ℂ] B.Alg := (1 : B.Alg →L[ℂ] B.Alg) - E
  have hEE : ∀ y : B.Alg, E (E y) = E y := fun y ↦ by
    have h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
    change E (y - E y) = 0 at h
    rw [map_sub] at h
    exact (sub_eq_zero.mp h).symm
  have hEQ : ∀ y : B.Alg, E (Q y) = 0 := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
  have hQE : ∀ y : B.Alg, Q (E y) = 0 := fun y ↦ by
    change E y - E (E y) = 0
    rw [hEE, sub_self]
  have hQQ : ∀ y : B.Alg, Q (Q y) = Q y := fun y ↦ by
    change Q y - E (Q y) = Q y
    rw [hEQ, sub_zero]
  have hES' : ∀ y : B.Alg, E (S y) = S (E y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hES
  have hQS : Q.comp S = S.comp Q := by
    ext y
    change S y - E (S y) = S (y - E y)
    rw [map_sub, hES']
  have hQS' : ∀ y : B.Alg, Q (S y) = S (Q y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hQS
  let D : B.Alg →L[ℂ] B.Alg := Q.comp (L.comp Q)
  let RD : B.Alg →L[ℂ] B.Alg := markovResolvent S D
  let Seff : B.Alg →L[ℂ] B.Alg := dynSchurGen E S L
  let RS : B.Alg →L[ℂ] B.Alg := markovResolvent S Seff
  have hQD : Q.comp D = D.comp Q := by
    ext y; change Q (Q (L (Q y))) = Q (L (Q (Q y))); rw [hQQ, hQQ]
  have hRD_Q : ∀ y : B.Alg, Q (RD y) = RD (Q y) :=
    markovResolvent_comm_proj hSL hSR hD hQS hQD
  have hESeff : E.comp Seff = Seff.comp E := by
    ext y
    change E (E (L (E y)) + E (L (Q (RD (Q (L (E y))))))) =
      E (L (E (E y))) + E (L (Q (RD (Q (L (E (E y)))))))
    rw [map_add, hEE, hEE, hEE]
  have hRS_E : ∀ y : B.Alg, E (RS y) = RS (E y) :=
    markovResolvent_comm_proj hSL hSR hS hES hESeff
  let u : B.Alg := E (RS (E x))
  let v : B.Alg := Q (RD (Q (L u)))
  have hEu : E u = u := hEE _
  have hQu : Q u = 0 := hQE _
  have hQv : Q v = v := hQQ _
  have hEv : E v = 0 := hEQ _
  have hRD_R : ∀ y : B.Alg, (S - D) (RD y) = y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) (markovResolvent_spec_of_norm_lt hSL hSR hD).2.1
  have hRS_R : ∀ y : B.Alg, (S - Seff) (RS y) = y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) (markovResolvent_spec_of_norm_lt hSL hSR hS).2.1
  have hQeq : Q ((S - L) (u + v)) = 0 := by
    have hRDv : S v - Q (L v) = Q (L u) := by
      have h1 := hRD_R (Q (L u))
      change S (RD (Q (L u))) - Q (L (Q (RD (Q (L u))))) = Q (L u) at h1
      have h2 : RD (Q (L u)) = v := by dsimp only [v]; rw [hRD_Q, hQQ]
      rw [h2, hQv] at h1
      exact h1
    change Q (S (u + v) - L (u + v)) = 0
    rw [map_sub, map_add, map_add, map_add, map_add, hQS', hQS', hQu, map_zero, zero_add, hQv]
    calc S v - (Q (L u) + Q (L v)) = (S v - Q (L v)) - Q (L u) := by abel
      _ = 0 := by rw [hRDv, sub_self]
  have hEeq : E ((S - L) (u + v)) = E x := by
    have hRSx : S u - Seff u = E x := by
      have h1 := hRS_R (E x)
      change S (RS (E x)) - Seff (RS (E x)) = E x at h1
      have h2 : RS (E x) = u := by dsimp only [u]; rw [hRS_E, hEE]
      rwa [h2] at h1
    have hSeff_u : Seff u = E (L u) + E (L v) := by
      change E (L (E u)) + E (L (Q (RD (Q (L (E u)))))) = E (L u) + E (L v)
      rw [hEu]
    change E (S (u + v) - L (u + v)) = E x
    rw [map_sub, map_add S u v, map_add L u v, map_add E, map_add E, hES', hES', hEu, hEv,
      map_zero, add_zero]
    rw [← hRSx, hSeff_u]
  have hfull : (S - L) (u + v) = E x := by
    have hsum : E ((S - L) (u + v)) + Q ((S - L) (u + v)) = (S - L) (u + v) := by
      dsimp only [Q]; simp only [sub_apply, one_apply_eq_self]; abel
    rw [← hsum, hEeq, hQeq, add_zero]
  have hRL := (markovResolvent_spec_of_norm_lt hSL hSR hL).1
  have hres := congrArg (markovResolvent S L) hfull
  have hLcancel : markovResolvent S L ((S - L) (u + v)) = u + v :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (u + v)) hRL
  rw [hLcancel] at hres
  have hEres := congrArg E hres
  rw [map_add, hEu, hEv, add_zero] at hEres
  exact hEres.symm

/-- When `(1 - E) ∘ L ∘ E = 0` and `S` commutes with `E`, the full resolvent splits into the visible
block, the hidden block, and the one-way coupling. -/
theorem oneWayCut_resolvent_factor {E S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0)
    (hcut : (1 - E).comp (L.comp E) = 0)
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hES : E.comp S = S.comp E)
    (hL : ‖Sinv.comp L‖ < 1)
    (hA : ‖Sinv.comp (E.comp (L.comp E))‖ < 1)
    (hD : ‖Sinv.comp ((1 - E).comp (L.comp (1 - E)))‖ < 1) (x : B.Alg) :
    markovResolvent S L x =
      markovResolvent S (E.comp (L.comp E)) (E x) +
      markovResolvent S ((1 - E).comp (L.comp (1 - E))) ((1 - E) x) +
      markovResolvent S (E.comp (L.comp E))
        (E (L (markovResolvent S ((1 - E).comp (L.comp (1 - E))) ((1 - E) x)))) := by
  let Q : B.Alg →L[ℂ] B.Alg := (1 : B.Alg →L[ℂ] B.Alg) - E
  have hEE : ∀ y : B.Alg, E (E y) = E y := fun y ↦ by
    have h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
    change E (y - E y) = 0 at h
    rw [map_sub] at h
    exact (sub_eq_zero.mp h).symm
  have hEQ : ∀ y : B.Alg, E (Q y) = 0 := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
  have hQE : ∀ y : B.Alg, Q (E y) = 0 := fun y ↦ by
    change E y - E (E y) = 0; rw [hEE, sub_self]
  have hQQ : ∀ y : B.Alg, Q (Q y) = Q y := fun y ↦ by
    change Q y - E (Q y) = Q y; rw [hEQ, sub_zero]
  have hES' : ∀ y : B.Alg, E (S y) = S (E y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hES
  have hQS : Q.comp S = S.comp Q := by
    ext y; change S y - E (S y) = S (y - E y); rw [map_sub, hES']
  have hQS' : ∀ y : B.Alg, Q (S y) = S (Q y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hQS
  have hQLE : ∀ y : B.Alg, Q (L (E y)) = 0 := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hcut
  let A : B.Alg →L[ℂ] B.Alg := E.comp (L.comp E)
  let D : B.Alg →L[ℂ] B.Alg := Q.comp (L.comp Q)
  let RA : B.Alg →L[ℂ] B.Alg := markovResolvent S A
  let RD : B.Alg →L[ℂ] B.Alg := markovResolvent S D
  have hEA : E.comp A = A.comp E := by
    ext y; change E (E (L (E y))) = E (L (E (E y))); rw [hEE, hEE]
  have hQD : Q.comp D = D.comp Q := by
    ext y; change Q (Q (L (Q y))) = Q (L (Q (Q y))); rw [hQQ, hQQ]
  have hRA_E : ∀ y : B.Alg, E (RA y) = RA (E y) :=
    markovResolvent_comm_proj hSL hSR hA hES hEA
  have hRD_Q : ∀ y : B.Alg, Q (RD y) = RD (Q y) :=
    markovResolvent_comm_proj hSL hSR hD hQS hQD
  have hRA_R : ∀ y : B.Alg, (S - A) (RA y) = y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) (markovResolvent_spec_of_norm_lt hSL hSR hA).2.1
  have hRD_R : ∀ y : B.Alg, (S - D) (RD y) = y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) (markovResolvent_spec_of_norm_lt hSL hSR hD).2.1
  let v : B.Alg := RD (Q x)
  let u : B.Alg := RA (E x) + RA (E (L v))
  have hQv : Q v = v := by dsimp only [v]; rw [hRD_Q, hQQ]
  have hEv : E v = 0 := by rw [← hQv, hEQ]
  have hEu : E u = u := by dsimp only [u]; rw [map_add, hRA_E, hRA_E, hEE, hEE]
  have hQu : Q u = 0 := by rw [← hEu, hQE]
  have hQpart : Q ((S - L) (u + v)) = Q x := by
    have hQLu : Q (L u) = 0 := by rw [← hEu, hQLE]
    have hRDv : S v - Q (L v) = Q x := by
      have h1 := hRD_R (Q x)
      change S v - Q (L (Q v)) = Q x at h1
      rwa [hQv] at h1
    change Q (S (u + v) - L (u + v)) = Q x
    rw [map_sub, map_add S u v, map_add L u v, map_add Q, map_add Q, hQS', hQS', hQu, map_zero,
      zero_add, hQv, hQLu, zero_add]
    exact hRDv
  have hEpart : E ((S - L) (u + v)) = E x := by
    have hRAu : S u - E (L u) = E x + E (L v) := by
      have h1 := hRA_R (E x)
      have h2 := hRA_R (E (L v))
      have hsum : (S - A) u = E x + E (L v) := by
        dsimp only [u]; rw [map_add, h1, h2]
      change S u - E (L (E u)) = E x + E (L v) at hsum
      rwa [hEu] at hsum
    change E (S (u + v) - L (u + v)) = E x
    rw [map_sub, map_add S u v, map_add L u v, map_add E, map_add E, hES', hES', hEu, hEv,
      map_zero, add_zero]
    calc S u - (E (L u) + E (L v)) = (S u - E (L u)) - E (L v) := by abel
      _ = E x := by rw [hRAu, add_sub_cancel_right]
  have hsplit : (S - L) (u + v) = x := by
    have hsum : E ((S - L) (u + v)) + Q ((S - L) (u + v)) = (S - L) (u + v) := by
      dsimp only [Q]; simp only [sub_apply, one_apply_eq_self]; abel
    have hsumx : E x + Q x = x := by
      dsimp only [Q]; simp only [sub_apply, one_apply_eq_self]; abel
    rw [← hsum, hEpart, hQpart, hsumx]
  have hRL := (markovResolvent_spec_of_norm_lt hSL hSR hL).1
  have hres := congrArg (markovResolvent S L) hsplit
  have hLcancel : markovResolvent S L ((S - L) (u + v)) = u + v :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (u + v)) hRL
  rw [hLcancel] at hres
  dsimp only [u, v, Q, A, D, RA, RD] at hres
  rw [← hres]
  abel

private theorem exists_involutive_aut_odd_sa (B : BoundedSystem.{u}) :
    ∃ (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (x : B.Alg),
      Φ.symm = Φ ∧ IsSelfAdjoint x ∧ x ≠ 0 ∧ Φ x = -x := by
  rcases B.exists_cuntz_gauge_flip_aut with ⟨Φ, hΦne, hΦinv⟩
  have hΦsymm : Φ.symm = Φ :=
    StarAlgEquiv.ext fun y ↦ (Φ.symm_apply_eq).mpr (hΦinv y).symm
  have hex : ∃ a : B.Alg, Φ a ≠ a := by
    by_contra h
    push Not at h
    exact hΦne (StarAlgEquiv.ext h)
  rcases hex with ⟨a, ha⟩
  let u : B.Alg := a - Φ a
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr ha.symm
  have hΦu : Φ u = -u := by
    dsimp only [u]; rw [map_sub, hΦinv]; abel
  by_cases hre : u + star u = 0
  · let x : B.Alg := Complex.I • (u - star u)
    have hI_star : star (Complex.I : ℂ) = -Complex.I := by
      rw [Complex.star_def, Complex.conj_I]
    have hx_sa : IsSelfAdjoint x := by
      change star (Complex.I • (u - star u)) = Complex.I • (u - star u)
      rw [star_smul, hI_star, star_sub, star_star, neg_smul, ← smul_neg, neg_sub]
    have hx_ne : x ≠ 0 := by
      intro h0
      have hdiff0 : u - star u = 0 := (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
      have h2u : (2 : ℂ) • u = 0 := by
        rw [two_smul]
        calc u + u = (u + star u) + (u - star u) := by abel
          _ = 0 := by rw [hre, hdiff0, add_zero]
      exact hu_ne ((smul_eq_zero.mp h2u).resolve_left (by norm_num))
    have hΦx : Φ x = -x := by
      dsimp only [x]
      rw [map_smul, map_sub, map_star, hΦu, star_neg, ← smul_neg]
      congr 1; abel
    exact ⟨Φ, x, hΦsymm, hx_sa, hx_ne, hΦx⟩
  · let x : B.Alg := u + star u
    have hx_sa : IsSelfAdjoint x := by
      change star (u + star u) = u + star u
      rw [star_add, star_star, add_comm]
    have hΦx : Φ x = -x := by
      dsimp only [x]
      rw [map_add, map_star, hΦu, star_neg]
      abel
    exact ⟨Φ, x, hΦsymm, hx_sa, hre, hΦx⟩

/-- On every `BoundedSystem`, eliminating the hidden `(1 - E)` sector before subordinating differs
from subordinating the full operator before eliminating `(1 - E)`, witnessed using a visible
projection `E` and `Φ`-odd multiplication operator `L`. -/
theorem exists_schur_levy_noncomm_witness :
    ∃ (E S L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      E.comp (1 - E) = 0 ∧
      ‖L‖ < 1 ∧
      ‖(1 - E).comp (L.comp (1 - E))‖ < 1 ∧
      ‖dynSchurGen E S L‖ < 1 ∧
      levySubordGen S (dynSchurGen E S L) x ≠ dynSchurGen E S (levySubordGen S L) x := by
  rcases exists_involutive_aut_odd_sa B with ⟨Φ, u, hΦsymm, hu_sa, hu_ne, hΦu⟩
  have hΦinv : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by
    simpa [hΦsymm] using Φ.apply_symm_apply y
  let E : B.Alg →L[ℂ] B.Alg :=
    ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom)
  have hE_idem : E.comp (1 - E) = 0 := by
    ext y
    have h1 : E (E y) = E y := by
      change ((2 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • (y + Φ y) + Φ (((2 : ℂ)⁻¹) • (y + Φ y))) =
        ((2 : ℂ)⁻¹) • (y + Φ y)
      rw [map_smul, map_add, hΦinv, add_comm (Φ y) y, ← two_smul ℂ, smul_smul, smul_smul]
      congr 1; norm_num
    change E (y - E y) = 0
    rw [map_sub, h1, sub_self]
  have hE_apply : ∀ y : B.Alg, E y = ((2 : ℂ)⁻¹) • (y + Φ y) := fun _ ↦ rfl
  have hQ_apply : ∀ y : B.Alg, ((1 : B.Alg →L[ℂ] B.Alg) - E) y = ((2 : ℂ)⁻¹) • (y - Φ y) := by
    intro y
    change y - ((2 : ℂ)⁻¹) • (y + Φ y) = ((2 : ℂ)⁻¹) • (y - Φ y)
    rw [smul_add, smul_sub]
    have hy : y - ((2 : ℂ)⁻¹) • y = ((2 : ℂ)⁻¹) • y := by
      calc y - ((2 : ℂ)⁻¹) • y = (1 : ℂ) • y - ((2 : ℂ)⁻¹) • y := by rw [one_smul]
        _ = ((1 : ℂ) - ((2 : ℂ)⁻¹)) • y := (sub_smul _ _ _).symm
        _ = ((2 : ℂ)⁻¹) • y := by congr 1; norm_num
    calc y - (((2 : ℂ)⁻¹) • y + ((2 : ℂ)⁻¹) • Φ y)
        = (y - ((2 : ℂ)⁻¹) • y) - ((2 : ℂ)⁻¹) • Φ y := by abel
      _ = ((2 : ℂ)⁻¹) • y - ((2 : ℂ)⁻¹) • Φ y := by rw [hy]
  have hE1 : E 1 = 1 := by
    rw [hE_apply, map_one, ← two_smul ℂ (1 : B.Alg), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hEu : E u = 0 := by
    rw [hE_apply, hΦu, add_neg_cancel, smul_zero]
  have hQu : ((1 : B.Alg →L[ℂ] B.Alg) - E) u = u := by
    change u - E u = u; rw [hEu, sub_zero]
  have hu2_ne : u * u ≠ 0 := by
    intro h0
    have hstar : star u * u = 0 := by rwa [hu_sa.star_eq]
    exact hu_ne (star_mul_self_eq_zero.mp hstar)
  have hΦu2 : Φ (u * u) = u * u := by rw [map_mul, hΦu, neg_mul_neg]
  let Lu : B.Alg →L[ℂ] B.Alg := leftMulCLM u
  let c : ℝ := (4 * (‖Lu‖ + ‖E‖ + 1))⁻¹
  have hdenom_pos : 0 < 4 * (‖Lu‖ + ‖E‖ + 1) := by linarith [norm_nonneg Lu, norm_nonneg E]
  have hc_pos : 0 < c := inv_pos.mpr hdenom_pos
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  let L : B.Alg →L[ℂ] B.Alg := (c : ℂ) • Lu
  have hL_norm : ‖L‖ < 1 := by
    dsimp only [L]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    rw [inv_mul_lt_iff₀ hdenom_pos, mul_one]
    linarith [norm_nonneg Lu, norm_nonneg E]
  have hL_norm_quarter : ‖L‖ < 1 / 4 := by
    dsimp only [L]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    rw [inv_mul_lt_iff₀ hdenom_pos]
    linarith [norm_nonneg Lu, norm_nonneg E]
  have hL2_norm : ‖L.comp L‖ < 1 / 4 := by
    calc ‖L.comp L‖ ≤ ‖L‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le L L
      _ < (1 / 4) * (1 / 4) := mul_lt_mul'' hL_norm_quarter hL_norm_quarter
          (norm_nonneg L) (norm_nonneg L)
      _ < 1 / 4 := by norm_num
  have hELE0 : E.comp (L.comp E) = 0 := by
    ext y
    have hΦEy : Φ (E y) = E y := by
      rw [hE_apply, map_smul, map_add, hΦinv, add_comm]
    change E ((c : ℂ) • (u * E y)) = 0
    rw [hE_apply, map_smul, map_mul, hΦu, hΦEy, neg_mul, smul_neg, add_neg_cancel, smul_zero]
  have hQLQ0 : (1 - E).comp (L.comp (1 - E)) = 0 := by
    ext y
    have hΦQy : Φ (((1 : B.Alg →L[ℂ] B.Alg) - E) y) = -(((1 : B.Alg →L[ℂ] B.Alg) - E) y) := by
      rw [hQ_apply, map_smul, map_sub, hΦinv, ← smul_neg]; congr 1; abel
    change ((1 : B.Alg →L[ℂ] B.Alg) - E) ((c : ℂ) • (u * ((1 : B.Alg →L[ℂ] B.Alg) - E) y)) = 0
    rw [hQ_apply, map_smul, map_mul, hΦu, hΦQy, neg_mul_neg, sub_self, smul_zero]
  have hQLQ_norm : ‖(1 - E).comp (L.comp (1 - E))‖ < 1 := by
    rw [hQLQ0, norm_zero]; exact zero_lt_one
  have hRD1 : markovResolvent (1 : B.Alg →L[ℂ] B.Alg) ((1 - E).comp (L.comp (1 - E))) = 1 := by
    rw [hQLQ0]; unfold markovResolvent; rw [sub_zero]; exact Ring.inverse_one _
  have hLE_Q : ∀ y : B.Alg, ((1 : B.Alg →L[ℂ] B.Alg) - E) (L (E y)) = L (E y) := fun y ↦ by
    change L (E y) - E (L (E y)) = L (E y)
    have h0 : E (L (E y)) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hELE0
    rw [h0, sub_zero]
  have hLQ_E : ∀ y : B.Alg, E (L (((1 : B.Alg →L[ℂ] B.Alg) - E) y)) =
      L (((1 : B.Alg →L[ℂ] B.Alg) - E) y) := fun y ↦ by
    have h0 : ((1 : B.Alg →L[ℂ] B.Alg) - E) (L (((1 : B.Alg →L[ℂ] B.Alg) - E) y)) = 0 :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hQLQ0
    change L (((1 : B.Alg →L[ℂ] B.Alg) - E) y) - E (L (((1 : B.Alg →L[ℂ] B.Alg) - E) y)) = 0 at h0
    exact (sub_eq_zero.mp h0).symm
  have hSeff_eq : dynSchurGen E 1 L = (L.comp L).comp E := by
    ext y
    unfold dynSchurGen dynSchurSelfEnergy
    rw [hELE0, zero_add, hRD1]
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, hLE_Q]
    have h1 := hLQ_E (L (E y))
    rw [hLE_Q] at h1
    exact h1
  have hS_norm : ‖dynSchurGen E 1 L‖ < 1 := by
    rw [hSeff_eq]
    have hEnorm : ‖E‖ ≤ 1 := by
      dsimp only [E]
      have hΦnorm : ‖starAlgHomCLM Φ.toStarAlgHom‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
          rw [starAlgHomCLM_apply]
          simpa using NonUnitalStarAlgHom.norm_apply_le Φ.toStarAlgHom.toNonUnitalStarAlgHom y
      calc ‖((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom)‖
          = (2 : ℝ)⁻¹ * ‖(1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom‖ := by
            rw [norm_smul, norm_inv, Complex.norm_ofNat]
        _ ≤ (2 : ℝ)⁻¹ * (‖(1 : B.Alg →L[ℂ] B.Alg)‖ + ‖starAlgHomCLM Φ.toStarAlgHom‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by
            gcongr; exact ContinuousLinearMap.norm_id_le
        _ = 1 := by norm_num
    calc ‖(L.comp L).comp E‖ ≤ ‖L.comp L‖ * ‖E‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L.comp L‖ * 1 := mul_le_mul_of_nonneg_left hEnorm (norm_nonneg _)
      _ = ‖L.comp L‖ := mul_one _
      _ < 1 := by linarith
  let A : B.Alg →L[ℂ] B.Alg := L.comp L
  have hA_norm : ‖A‖ < 1 := by linarith
  have h1SL : (1 : B.Alg →L[ℂ] B.Alg).comp (1 : B.Alg →L[ℂ] B.Alg) = 1 := by ext y; rfl
  have h1_L : ‖(1 : B.Alg →L[ℂ] B.Alg).comp L‖ < 1 := by
    rwa [show (1 : B.Alg →L[ℂ] B.Alg).comp L = L from by ext z; rfl]
  have h1_A : ‖(1 : B.Alg →L[ℂ] B.Alg).comp A‖ < 1 := by
    rwa [show (1 : B.Alg →L[ℂ] B.Alg).comp A = A from by ext z; rfl]
  have h1_S : ‖(1 : B.Alg →L[ℂ] B.Alg).comp (dynSchurGen E 1 L)‖ < 1 := by
    rwa [show (1 : B.Alg →L[ℂ] B.Alg).comp (dynSchurGen E 1 L) = dynSchurGen E 1 L from by
      ext z; rfl]
  have hRA_spec := markovResolvent_spec_of_norm_lt h1SL h1SL h1_A
  have hRL_spec := markovResolvent_spec_of_norm_lt h1SL h1SL h1_L
  have hRS_spec := markovResolvent_spec_of_norm_lt h1SL h1SL h1_S
  have hEA_comm : E.comp A = A.comp E := by
    ext y
    have hΦu2y : Φ (u * (u * y)) = u * (u * Φ y) := by
      rw [map_mul, map_mul, hΦu, neg_mul, neg_mul, mul_neg, neg_neg]
    change E ((c : ℂ) • (u * ((c : ℂ) • (u * y)))) =
      (c : ℂ) • (u * ((c : ℂ) • (u * E y)))
    simp only [mul_smul_comm, smul_smul, hE_apply, map_smul, hΦu2y, mul_add]
    rw [← smul_add, smul_smul]; congr 1; ring
  have hQA_comm : ((1 : B.Alg →L[ℂ] B.Alg) - E).comp A = A.comp (1 - E) := by
    ext y
    have h : E (A y) = A (E y) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hEA_comm
    change A y - E (A y) = A (y - E y)
    rw [map_sub, h]
  have hRA_E : ∀ y : B.Alg, E (markovResolvent 1 A y) = markovResolvent 1 A (E y) :=
    markovResolvent_comm_proj h1SL h1SL h1_A (by ext y; rfl) hEA_comm
  have hRA_Q : ∀ y : B.Alg, ((1 : B.Alg →L[ℂ] B.Alg) - E) (markovResolvent 1 A y) =
      markovResolvent 1 A (((1 : B.Alg →L[ℂ] B.Alg) - E) y) :=
    markovResolvent_comm_proj h1SL h1SL h1_A (by ext y; rfl) hQA_comm
  have hRL_eq : markovResolvent 1 L = ((1 : B.Alg →L[ℂ] B.Alg) + L).comp (markovResolvent 1 A) := by
    have hfactL : (1 - L).comp ((1 + L).comp (markovResolvent 1 A)) = 1 := by
      have hdiff : (1 - L).comp (1 + L) = 1 - A := by
        ext y; change (y + L y) - L (y + L y) = y - L (L y); rw [map_add]; abel
      rw [← ContinuousLinearMap.comp_assoc, hdiff, hRA_spec.2.1]
    have hfactR : ((1 + L).comp (markovResolvent 1 A)).comp (1 - L) = 1 := by
      have hcommLA : L.comp A = A.comp L := by ext y; rfl
      have hRA_L : L.comp (markovResolvent 1 A) = (markovResolvent 1 A).comp L := by
        ext y; exact markovResolvent_comm_proj h1SL h1SL h1_A (by ext z; rfl) hcommLA y
      have hdiff : (1 + L).comp (1 - L) = 1 - A := by
        ext y; change (y - L y) + L (y - L y) = y - L (L y); rw [map_sub]; abel
      calc ((1 + L).comp (markovResolvent 1 A)).comp (1 - L)
          = (1 + L).comp ((markovResolvent 1 A).comp (1 - L)) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = (1 + L).comp ((1 - L).comp (markovResolvent 1 A)) := by
            congr 1; ext y
            have h1 : L (markovResolvent 1 A y) = markovResolvent 1 A (L y) :=
              congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hRA_L
            change markovResolvent 1 A (y - L y) = markovResolvent 1 A y - L (markovResolvent 1 A y)
            rw [map_sub, h1]
        _ = ((1 + L).comp (1 - L)).comp (markovResolvent 1 A) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = (1 - A).comp (markovResolvent 1 A) := by rw [hdiff]
        _ = 1 := hRA_spec.2.1
    unfold markovResolvent
    exact Ring.inverse_unit ⟨1 - L, (1 + L).comp (markovResolvent 1 A), hfactL, hfactR⟩
  have hSubL : levySubordGen 1 L = (L + A).comp (markovResolvent 1 A) := by
    unfold levySubordGen
    rw [hRL_eq]
    ext y
    change L (markovResolvent 1 A y + L (markovResolvent 1 A y)) =
      L (markovResolvent 1 A y) + L (L (markovResolvent 1 A y))
    rw [map_add]
  have hLHS : levySubordGen 1 (dynSchurGen E 1 L) 1 = A (markovResolvent 1 A 1) := by
    have hRS1 : markovResolvent 1 (dynSchurGen E 1 L) 1 = markovResolvent 1 A 1 := by
      have h1 : (1 - dynSchurGen E 1 L) (markovResolvent 1 A 1) = 1 := by
        rw [hSeff_eq]
        change markovResolvent 1 A 1 - A (E (markovResolvent 1 A 1)) = 1
        rw [hRA_E, hE1]
        exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) hRA_spec.2.1
      have h2 := congrArg (markovResolvent 1 (dynSchurGen E 1 L)) h1
      have hcancel : markovResolvent 1 (dynSchurGen E 1 L)
          ((1 - dynSchurGen E 1 L) (markovResolvent 1 A 1)) = markovResolvent 1 A 1 :=
        congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent 1 A 1)) hRS_spec.1
      rw [hcancel] at h2
      exact h2.symm
    change dynSchurGen E 1 L (markovResolvent 1 (dynSchurGen E 1 L) 1) = A (markovResolvent 1 A 1)
    rw [hRS1, hSeff_eq]
    change A (E (markovResolvent 1 A 1)) = A (markovResolvent 1 A 1)
    rw [hRA_E, hE1]
  let Bop : B.Alg →L[ℂ] B.Alg := A.comp (markovResolvent 1 A)
  have hBop_norm : ‖Bop‖ < 1 := by
    calc ‖A.comp (markovResolvent 1 A)‖
        ≤ ‖A‖ * ‖markovResolvent 1 A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A‖ * ((1 - ‖(1 : B.Alg →L[ℂ] B.Alg).comp A‖)⁻¹ * ‖(1 : B.Alg →L[ℂ] B.Alg)‖) := by
          gcongr; exact hRA_spec.2.2
      _ ≤ ‖A‖ * ((1 - ‖A‖)⁻¹ * 1) := by
          rw [show (1 : B.Alg →L[ℂ] B.Alg).comp A = A from by ext z; rfl]
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ < 1 := by
          rw [mul_one, ← div_eq_mul_inv, div_lt_one (by linarith)]
          linarith
  have hSubL_E : ∀ y : B.Alg, E (levySubordGen 1 L (E y)) = Bop (E y) := fun y ↦ by
    rw [hSubL]
    change E (L (markovResolvent 1 A (E y)) + A (markovResolvent 1 A (E y))) =
      A (markovResolvent 1 A (E y))
    rw [map_add, ← hRA_E]
    have h0 : E (L (E (markovResolvent 1 A y))) = 0 :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent 1 A y)) hELE0
    have hEA' : E (A (E (markovResolvent 1 A y))) = A (E (markovResolvent 1 A y)) := by
      have h1 : E (A (E (markovResolvent 1 A y))) = A (E (E (markovResolvent 1 A y))) :=
        congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (E (markovResolvent 1 A y))) hEA_comm
      have hEE' : E (E (markovResolvent 1 A y)) = E (markovResolvent 1 A y) := by
        have h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent 1 A y)) hE_idem
        change E (markovResolvent 1 A y - E (markovResolvent 1 A y)) = 0 at h
        rw [map_sub] at h; exact (sub_eq_zero.mp h).symm
      rw [h1, hEE']
    rw [h0, zero_add, hEA', hRA_E]
  have hSubL_Q : ∀ y : B.Alg, ((1 : B.Alg →L[ℂ] B.Alg) - E)
      (levySubordGen 1 L (((1 : B.Alg →L[ℂ] B.Alg) - E) y)) =
      Bop (((1 : B.Alg →L[ℂ] B.Alg) - E) y) := fun y ↦ by
    rw [hSubL]
    change ((1 : B.Alg →L[ℂ] B.Alg) - E)
        (L (markovResolvent 1 A (((1 : B.Alg →L[ℂ] B.Alg) - E) y)) +
         A (markovResolvent 1 A (((1 : B.Alg →L[ℂ] B.Alg) - E) y))) =
      A (markovResolvent 1 A (((1 : B.Alg →L[ℂ] B.Alg) - E) y))
    rw [map_add, ← hRA_Q]
    have h0 : ((1 : B.Alg →L[ℂ] B.Alg) - E) (L (((1 : B.Alg →L[ℂ] B.Alg) - E)
        (markovResolvent 1 A y))) = 0 :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent 1 A y)) hQLQ0
    have hQQ' : ((1 : B.Alg →L[ℂ] B.Alg) - E) (((1 : B.Alg →L[ℂ] B.Alg) - E)
        (markovResolvent 1 A y)) = ((1 : B.Alg →L[ℂ] B.Alg) - E) (markovResolvent 1 A y) := by
      have h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent 1 A y)) hE_idem
      change ((1 : B.Alg →L[ℂ] B.Alg) - E) (markovResolvent 1 A y) -
        E (((1 : B.Alg →L[ℂ] B.Alg) - E) (markovResolvent 1 A y)) = _
      change E (((1 : B.Alg →L[ℂ] B.Alg) - E) (markovResolvent 1 A y)) = 0 at h
      rw [h, sub_zero]
    have hQA' : ((1 : B.Alg →L[ℂ] B.Alg) - E)
        (A (((1 : B.Alg →L[ℂ] B.Alg) - E) (markovResolvent 1 A y))) =
        A (((1 : B.Alg →L[ℂ] B.Alg) - E) (markovResolvent 1 A y)) := by
      have h1 : ((1 : B.Alg →L[ℂ] B.Alg) - E) (A (((1 : B.Alg →L[ℂ] B.Alg) - E)
          (markovResolvent 1 A y))) = A (((1 : B.Alg →L[ℂ] B.Alg) - E)
          (((1 : B.Alg →L[ℂ] B.Alg) - E) (markovResolvent 1 A y))) :=
        congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦
          T (((1 : B.Alg →L[ℂ] B.Alg) - E) (markovResolvent 1 A y))) hQA_comm
      rw [h1, hQQ']
    rw [h0, zero_add, hQA', hRA_Q]
  have hSubL_QE : ((1 : B.Alg →L[ℂ] B.Alg) - E) (levySubordGen 1 L (E 1)) =
      L (markovResolvent 1 A 1) := by
    rw [hSubL, hE1]
    change ((1 : B.Alg →L[ℂ] B.Alg) - E) (L (markovResolvent 1 A 1) + A (markovResolvent 1 A 1)) = _
    rw [map_add]
    have h1 : ((1 : B.Alg →L[ℂ] B.Alg) - E) (L (markovResolvent 1 A 1)) =
        L (markovResolvent 1 A 1) := by
      have h := hLE_Q (markovResolvent 1 A 1)
      rwa [hRA_E, hE1] at h
    have h2 : ((1 : B.Alg →L[ℂ] B.Alg) - E) (A (markovResolvent 1 A 1)) = 0 := by
      have h : ((1 : B.Alg →L[ℂ] B.Alg) - E) (A (markovResolvent 1 A 1)) =
          A (((1 : B.Alg →L[ℂ] B.Alg) - E) (markovResolvent 1 A 1)) :=
        congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent 1 A 1)) hQA_comm
      rw [h, hRA_Q]
      change A (markovResolvent 1 A (1 - E 1)) = 0
      rw [hE1, sub_self, map_zero, map_zero]
    rw [h1, h2, add_zero]
  refine ⟨E, 1, L, 1, hE_idem, hL_norm, hQLQ_norm, hS_norm, ?_⟩
  intro heq
  rw [hLHS] at heq
  unfold dynSchurGen at heq
  have hdiag : (E.comp ((levySubordGen 1 L).comp E)) 1 = Bop 1 := by
    change E (levySubordGen 1 L (E 1)) = Bop 1
    rw [hSubL_E 1, hE1]
  have hse0 : dynSchurSelfEnergy E 1 (levySubordGen 1 L) 1 = 0 := by
    change Bop 1 = (E.comp ((levySubordGen 1 L).comp E)) 1 +
      dynSchurSelfEnergy E 1 (levySubordGen 1 L) 1 at heq
    rw [hdiag] at heq
    exact add_left_cancel (heq.symm.trans (add_zero _).symm)
  let Dsub : B.Alg →L[ℂ] B.Alg := (1 - E).comp ((levySubordGen 1 L).comp (1 - E))
  have hDsub_eq : Dsub = Bop.comp (1 - E) := by ext y; exact hSubL_Q y
  have hDsub_norm : ‖(1 : B.Alg →L[ℂ] B.Alg).comp Dsub‖ < 1 := by
    have hQnorm : ‖(1 : B.Alg →L[ℂ] B.Alg) - E‖ ≤ 1 := by
      have hΦnorm : ‖starAlgHomCLM Φ.toStarAlgHom‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
          rw [starAlgHomCLM_apply]
          simpa using NonUnitalStarAlgHom.norm_apply_le Φ.toStarAlgHom.toNonUnitalStarAlgHom y
      have hQeq : (1 : B.Alg →L[ℂ] B.Alg) - E =
          ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) - starAlgHomCLM Φ.toStarAlgHom) := by
        ext y; exact hQ_apply y
      rw [hQeq]
      calc ‖((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) - starAlgHomCLM Φ.toStarAlgHom)‖
          = (2 : ℝ)⁻¹ * ‖(1 : B.Alg →L[ℂ] B.Alg) - starAlgHomCLM Φ.toStarAlgHom‖ := by
            rw [norm_smul, norm_inv, Complex.norm_ofNat]
        _ ≤ (2 : ℝ)⁻¹ * (‖(1 : B.Alg →L[ℂ] B.Alg)‖ + ‖starAlgHomCLM Φ.toStarAlgHom‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by
            gcongr; exact ContinuousLinearMap.norm_id_le
        _ = 1 := by norm_num
    rw [show (1 : B.Alg →L[ℂ] B.Alg).comp Dsub = Dsub from by ext z; rfl, hDsub_eq]
    exact (ContinuousLinearMap.opNorm_comp_le Bop (1 - E)).trans_lt
      (by calc ‖Bop‖ * ‖(1 : B.Alg →L[ℂ] B.Alg) - E‖ ≤ ‖Bop‖ * 1 :=
            mul_le_mul_of_nonneg_left hQnorm (norm_nonneg _)
          _ < 1 := by linarith)
  have hRDsub_spec := markovResolvent_spec_of_norm_lt h1SL h1SL hDsub_norm
  let w : B.Alg := markovResolvent 1 Dsub (L (markovResolvent 1 A 1))
  have hQw : ((1 : B.Alg →L[ℂ] B.Alg) - E) w = w := by
    have hQDsub : ((1 : B.Alg →L[ℂ] B.Alg) - E).comp Dsub = Dsub.comp (1 - E) := by
      ext y
      rw [hDsub_eq]
      change ((1 : B.Alg →L[ℂ] B.Alg) - E)
        (A (markovResolvent 1 A (((1 : B.Alg →L[ℂ] B.Alg) - E) y))) =
        A (markovResolvent 1 A (((1 : B.Alg →L[ℂ] B.Alg) - E) (((1 : B.Alg →L[ℂ] B.Alg) - E) y)))
      have hQQ' : ∀ z : B.Alg, ((1 : B.Alg →L[ℂ] B.Alg) - E)
          (((1 : B.Alg →L[ℂ] B.Alg) - E) z) = ((1 : B.Alg →L[ℂ] B.Alg) - E) z := fun z ↦ by
        have h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T z) hE_idem
        change ((1 : B.Alg →L[ℂ] B.Alg) - E) z - E (((1 : B.Alg →L[ℂ] B.Alg) - E) z) = _
        change E (((1 : B.Alg →L[ℂ] B.Alg) - E) z) = 0 at h
        rw [h, sub_zero]
      have hQA' : ((1 : B.Alg →L[ℂ] B.Alg) - E) (A (markovResolvent 1 A
          (((1 : B.Alg →L[ℂ] B.Alg) - E) y))) = A (((1 : B.Alg →L[ℂ] B.Alg) - E)
          (markovResolvent 1 A (((1 : B.Alg →L[ℂ] B.Alg) - E) y))) :=
        congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦
          T (markovResolvent 1 A (((1 : B.Alg →L[ℂ] B.Alg) - E) y))) hQA_comm
      rw [hQA', hRA_Q, hQQ']
    have h := markovResolvent_comm_proj h1SL h1SL hDsub_norm (by ext z; rfl) hQDsub
      (L (markovResolvent 1 A 1))
    dsimp only [w]
    rw [h]
    congr 1
    have h1 := hLE_Q (markovResolvent 1 A 1)
    rwa [hRA_E, hE1] at h1
  have hse_val : dynSchurSelfEnergy E 1 (levySubordGen 1 L) 1 = L (markovResolvent 1 A w) := by
    unfold dynSchurSelfEnergy
    simp only [ContinuousLinearMap.comp_apply, hSubL_QE]
    change E (levySubordGen 1 L (((1 : B.Alg →L[ℂ] B.Alg) - E) w)) = L (markovResolvent 1 A w)
    rw [hQw, hSubL]
    change E (L (markovResolvent 1 A w) + A (markovResolvent 1 A w)) = L (markovResolvent 1 A w)
    rw [map_add]
    have h1 : E (L (markovResolvent 1 A w)) = L (markovResolvent 1 A w) := by
      have h := hLQ_E (markovResolvent 1 A w)
      rwa [hRA_Q, hQw] at h
    have h2 : E (A (markovResolvent 1 A w)) = 0 := by
      have h : E (A (markovResolvent 1 A w)) = A (E (markovResolvent 1 A w)) :=
        congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (markovResolvent 1 A w)) hEA_comm
      rw [h, hRA_E]
      have hEw : E w = 0 := by
        rw [← hQw]; exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T w) hE_idem
      rw [hEw, map_zero, map_zero]
    rw [h1, h2, add_zero]
  rw [hse_val] at hse0
  have hLw0 : L w = 0 := by
    have hcommLA : L.comp A = A.comp L := by ext y; rfl
    have hRA_L := markovResolvent_comm_proj h1SL h1SL h1_A (by ext z; rfl) hcommLA w
    rw [hRA_L] at hse0
    have h1 := congrArg ((1 : B.Alg →L[ℂ] B.Alg) - A) hse0
    rw [map_zero] at h1
    have hcancel : (1 - A) (markovResolvent 1 A (L w)) = L w :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (L w)) hRA_spec.2.1
    rw [hcancel] at h1
    exact h1
  have hA_RA1_0 : A (markovResolvent 1 A 1) = 0 := by
    have h1 : (1 - Dsub) w = L (markovResolvent 1 A 1) :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (L (markovResolvent 1 A 1))) hRDsub_spec.2.1
    have h2 := congrArg L h1
    change L (w - Dsub w) = A (markovResolvent 1 A 1) at h2
    rw [map_sub, hLw0, zero_sub] at h2
    have hLDsub : L (Dsub w) = 0 := by
      rw [hDsub_eq]
      change L (A (markovResolvent 1 A (((1 : B.Alg →L[ℂ] B.Alg) - E) w))) = 0
      rw [hQw]
      have hcommLA : L.comp A = A.comp L := by ext y; rfl
      have hRA_L := markovResolvent_comm_proj h1SL h1SL h1_A (by ext z; rfl) hcommLA w
      have h3 : L (A (markovResolvent 1 A w)) = A (L (markovResolvent 1 A w)) := rfl
      rw [h3, hRA_L, hLw0, map_zero, map_zero]
    rw [hLDsub, neg_zero] at h2
    exact h2.symm
  have hA1_0 : A 1 = 0 := by
    have hcommAA : A.comp A = A.comp A := rfl
    have hRA_A := markovResolvent_comm_proj h1SL h1SL h1_A (by ext z; rfl) hcommAA 1
    rw [hRA_A] at hA_RA1_0
    have h1 := congrArg ((1 : B.Alg →L[ℂ] B.Alg) - A) hA_RA1_0
    rw [map_zero] at h1
    have hcancel : (1 - A) (markovResolvent 1 A (A 1)) = A 1 :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (A 1)) hRA_spec.2.1
    rw [hcancel] at h1
    exact h1
  have hA1_val : A 1 = ((c : ℂ) * (c : ℂ)) • (u * u) := by
    change (c : ℂ) • (u * ((c : ℂ) • (u * 1))) = _
    rw [mul_one, mul_smul_comm, smul_smul]
  rw [hA1_val] at hA1_0
  exact hu2_ne ((smul_eq_zero.mp hA1_0).resolve_left (mul_ne_zero hc_ne hc_ne))

end SchurSelfEnergy

section RieszDecomposition

variable {B : BoundedSystem.{u}}

/-- If `E` is an idempotent harmonic projection (`E ∘ (1 - E) = 0`, `T ∘ E = E`, `E ∘ T = E`) with
`‖T - E‖ < 1`, then the Green potential `G = markovResolvent 1 (T - E)` solves the Poisson defect
equation `(1 - T) (G (h - T h)) = h - T h`, recovers the transient component
`G (h - T h) = (1 - E) h`, and leaves the `T`-harmonic boundary component
`h - G (h - T h) = E h`. -/
theorem riesz_potential_harmonic_decomp {T E : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0) (hTE : T.comp E = E) (hET : E.comp T = E)
    (hK : ‖T - E‖ < 1) (h : B.Alg) :
    ((1 : B.Alg →L[ℂ] B.Alg) - T) (markovResolvent 1 (T - E) (h - T h)) = h - T h ∧
      markovResolvent 1 (T - E) (h - T h) = ((1 : B.Alg →L[ℂ] B.Alg) - E) h ∧
      h - markovResolvent 1 (T - E) (h - T h) = E h ∧
      T (h - markovResolvent 1 (T - E) (h - T h)) = h - markovResolvent 1 (T - E) (h - T h) := by
  have h1SL : (1 : B.Alg →L[ℂ] B.Alg).comp (1 : B.Alg →L[ℂ] B.Alg) = 1 := by ext y; rfl
  have h1K : ‖(1 : B.Alg →L[ℂ] B.Alg).comp (T - E)‖ < 1 := by
    rwa [show (1 : B.Alg →L[ℂ] B.Alg).comp (T - E) = T - E from by ext z; rfl]
  have hspec := markovResolvent_spec_of_norm_lt h1SL h1SL h1K
  have hEE : ∀ y : B.Alg, E (E y) = E y := fun y ↦ by
    have h1 := congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U y) hE
    change E (y - E y) = 0 at h1
    rw [map_sub] at h1
    exact (sub_eq_zero.mp h1).symm
  have hTE' : ∀ y : B.Alg, T (E y) = E y := fun y ↦
    congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U y) hTE
  have hET' : ∀ y : B.Alg, E (T y) = E y := fun y ↦
    congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U y) hET
  have hdef : ((1 : B.Alg →L[ℂ] B.Alg) - (T - E)) (((1 : B.Alg →L[ℂ] B.Alg) - E) h) = h - T h := by
    change (h - E h) - (T (h - E h) - E (h - E h)) = h - T h
    rw [map_sub, map_sub, hTE', hEE, sub_self, sub_zero]
    abel
  have hGeq : markovResolvent 1 (T - E) (h - T h) = ((1 : B.Alg →L[ℂ] B.Alg) - E) h := by
    rw [← hdef]
    exact congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U (((1 : B.Alg →L[ℂ] B.Alg) - E) h)) hspec.1
  have hrem : h - markovResolvent 1 (T - E) (h - T h) = E h := by
    rw [hGeq]; change h - (h - E h) = E h; abel
  refine ⟨?_, hGeq, hrem, ?_⟩
  · rw [hGeq]
    change (h - E h) - T (h - E h) = h - T h
    rw [map_sub, hTE']; abel
  · rw [hrem, hTE']

/-- Every `T`-harmonic element `u` (`T u = u`) lies in the image of the harmonic projection `E`. -/
theorem riesz_harmonic_unique {T E : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0) (hTE : T.comp E = E) (hK : ‖T - E‖ < 1) {u : B.Alg} (hu : T u = u) :
    u = E u := by
  have h1SL : (1 : B.Alg →L[ℂ] B.Alg).comp (1 : B.Alg →L[ℂ] B.Alg) = 1 := by ext y; rfl
  have h1K : ‖(1 : B.Alg →L[ℂ] B.Alg).comp (T - E)‖ < 1 := by
    rwa [show (1 : B.Alg →L[ℂ] B.Alg).comp (T - E) = T - E from by ext z; rfl]
  have hspec := markovResolvent_spec_of_norm_lt h1SL h1SL h1K
  have hTE' : T (E u) = E u := congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U u) hTE
  have hEu0 : E (u - E u) = 0 := congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U u) hE
  have h0 : ((1 : B.Alg →L[ℂ] B.Alg) - (T - E)) (u - E u) = 0 := by
    change (u - E u) - (T (u - E u) - E (u - E u)) = 0
    rw [map_sub, hu, hTE', hEu0, sub_zero, sub_self]
  have h1 := congrArg (markovResolvent 1 (T - E)) h0
  rw [map_zero] at h1
  have hcancel : markovResolvent 1 (T - E) ((1 - (T - E)) (u - E u)) = u - E u :=
    congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U (u - E u)) hspec.1
  rw [hcancel] at h1
  exact sub_eq_zero.mp h1

/-- Every `BoundedSystem` admits an operator `T = E + (1/2)(1 - E)` with harmonic projection `E`,
`‖T - E‖ < 1`, and an element `h` whose Riesz decomposition has both a nonzero Green potential
`markovResolvent 1 (T - E) (h - T h)` and a nonzero `T`-harmonic boundary component
`h - markovResolvent 1 (T - E) (h - T h)`. -/
theorem exists_nontrivial_riesz_decomp_witness :
    ∃ (T E : B.Alg →L[ℂ] B.Alg) (h : B.Alg),
      E.comp (1 - E) = 0 ∧
      T.comp E = E ∧
      E.comp T = E ∧
      ‖T - E‖ < 1 ∧
      markovResolvent 1 (T - E) (h - T h) ≠ 0 ∧
      h - markovResolvent 1 (T - E) (h - T h) ≠ 0 ∧
      ((1 : B.Alg →L[ℂ] B.Alg) - T) (markovResolvent 1 (T - E) (h - T h)) = h - T h ∧
      T (h - markovResolvent 1 (T - E) (h - T h)) = h - markovResolvent 1 (T - E) (h - T h) := by
  rcases exists_involutive_aut_odd_sa B with ⟨Φ, x, hΦsymm, _, hx_ne, hΦx⟩
  have hΦinv : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by
    simpa [hΦsymm] using Φ.apply_symm_apply y
  let E : B.Alg →L[ℂ] B.Alg :=
    ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom)
  have hEE : ∀ y : B.Alg, E (E y) = E y := fun y ↦ by
    change ((2 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • (y + Φ y) + Φ (((2 : ℂ)⁻¹) • (y + Φ y))) =
      ((2 : ℂ)⁻¹) • (y + Φ y)
    rw [map_smul, map_add, hΦinv, add_comm (Φ y) y, ← two_smul ℂ, smul_smul, smul_smul]
    congr 1; norm_num
  have hE_idem : E.comp (1 - E) = 0 := by
    ext y; change E (y - E y) = 0; rw [map_sub, hEE, sub_self]
  let T : B.Alg →L[ℂ] B.Alg := E + ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) - E)
  have hTE : T.comp E = E := by
    ext y
    change E (E y) + ((2 : ℂ)⁻¹) • (E y - E (E y)) = E y
    rw [hEE, sub_self, smul_zero, add_zero]
  have hET : E.comp T = E := by
    ext y
    change E (E y + ((2 : ℂ)⁻¹) • (y - E y)) = E y
    rw [map_add, map_smul, map_sub, hEE, sub_self, smul_zero, add_zero]
  have hTsubE : T - E = ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) - E) := by
    dsimp only [T]; abel
  have hQ_apply : ∀ y : B.Alg, ((1 : B.Alg →L[ℂ] B.Alg) - E) y = ((2 : ℂ)⁻¹) • (y - Φ y) := by
    intro y
    change y - ((2 : ℂ)⁻¹) • (y + Φ y) = ((2 : ℂ)⁻¹) • (y - Φ y)
    rw [smul_add, smul_sub]
    have hy : y - ((2 : ℂ)⁻¹) • y = ((2 : ℂ)⁻¹) • y := by
      calc y - ((2 : ℂ)⁻¹) • y = (1 : ℂ) • y - ((2 : ℂ)⁻¹) • y := by rw [one_smul]
        _ = ((1 : ℂ) - ((2 : ℂ)⁻¹)) • y := (sub_smul _ _ _).symm
        _ = ((2 : ℂ)⁻¹) • y := by congr 1; norm_num
    calc y - (((2 : ℂ)⁻¹) • y + ((2 : ℂ)⁻¹) • Φ y)
        = (y - ((2 : ℂ)⁻¹) • y) - ((2 : ℂ)⁻¹) • Φ y := by abel
      _ = ((2 : ℂ)⁻¹) • y - ((2 : ℂ)⁻¹) • Φ y := by rw [hy]
  have hQnorm : ‖(1 : B.Alg →L[ℂ] B.Alg) - E‖ ≤ 1 := by
    have hΦnorm : ‖starAlgHomCLM Φ.toStarAlgHom‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
        rw [starAlgHomCLM_apply]
        simpa using NonUnitalStarAlgHom.norm_apply_le Φ.toStarAlgHom.toNonUnitalStarAlgHom y
    have hQeq : (1 : B.Alg →L[ℂ] B.Alg) - E =
        ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) - starAlgHomCLM Φ.toStarAlgHom) := by
      ext y; exact hQ_apply y
    rw [hQeq]
    calc ‖((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) - starAlgHomCLM Φ.toStarAlgHom)‖
        = (2 : ℝ)⁻¹ * ‖(1 : B.Alg →L[ℂ] B.Alg) - starAlgHomCLM Φ.toStarAlgHom‖ := by
          rw [norm_smul, norm_inv, Complex.norm_ofNat]
      _ ≤ (2 : ℝ)⁻¹ * (‖(1 : B.Alg →L[ℂ] B.Alg)‖ + ‖starAlgHomCLM Φ.toStarAlgHom‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by
          gcongr; exact ContinuousLinearMap.norm_id_le
      _ = 1 := by norm_num
  have hK : ‖T - E‖ < 1 := by
    rw [hTsubE, norm_smul, norm_inv, Complex.norm_ofNat]
    calc (2 : ℝ)⁻¹ * ‖(1 : B.Alg →L[ℂ] B.Alg) - E‖ ≤ (2 : ℝ)⁻¹ * 1 := by gcongr
      _ < 1 := by norm_num
  let h : B.Alg := 1 + x
  have hE1 : E 1 = 1 := by
    change ((2 : ℂ)⁻¹) • ((1 : B.Alg) + Φ 1) = 1
    rw [map_one, ← two_smul ℂ (1 : B.Alg), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hEx : E x = 0 := by
    change ((2 : ℂ)⁻¹) • (x + Φ x) = 0
    rw [hΦx, add_neg_cancel, smul_zero]
  have hEh : E h = 1 := by dsimp only [h]; rw [map_add, hE1, hEx, add_zero]
  have hQh : ((1 : B.Alg →L[ℂ] B.Alg) - E) h = x := by
    change (1 + x) - E (1 + x) = x
    rw [show E (1 + x) = 1 from hEh]; abel
  rcases riesz_potential_harmonic_decomp hE_idem hTE hET hK h with ⟨hPois, hGeq, hRem, hHarm⟩
  refine ⟨T, E, h, hE_idem, hTE, hET, hK, ?_, ?_, hPois, hHarm⟩
  · rw [hGeq, hQh]; exact hx_ne
  · rw [hRem, hEh]; exact one_ne_zero

end RieszDecomposition

section GaugeCovariantSubordination

variable {B : BoundedSystem.{u}}

/-- Gauge-covariant subordinated operator
`levySubordGen (S - δ) L = L ∘ (S - δ - L)⁻¹ ∘ (S - δ)`. -/
noncomputable def gaugeCovSubordGen (S δ L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  levySubordGen (S - δ) L

/-- Gauge-covariant subordinated semigroup `markovSemigroup (gaugeCovSubordGen S δ L)`. -/
noncomputable def gaugeCovSubordSemigroup (S δ L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  markovSemigroup (gaugeCovSubordGen S δ L)

theorem gaugeCovSubordGen_zero_shift (S L : B.Alg →L[ℂ] B.Alg) :
    gaugeCovSubordGen S 0 L = levySubordGen S L := by
  unfold gaugeCovSubordGen
  rw [sub_zero]

/-- Conservativity `gaugeCovSubordGen S δ L 1 = 0` holds for any conservative `L` and invertible
shifted operator `S - δ`. -/
theorem gaugeCovSubordGen_one {S δ Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp (S - δ) = 1) (hSR : (S - δ).comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hcons : L 1 = 0) :
    gaugeCovSubordGen S δ L 1 = 0 :=
  levySubordGen_one hSL hSR hL hcons

/-- Conservativity `gaugeCovSubordSemigroup S δ L 1 = 1`. -/
theorem gaugeCovSubordSemigroup_one {S δ Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp (S - δ) = 1) (hSR : (S - δ).comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hcons : L 1 = 0) :
    gaugeCovSubordSemigroup S δ L 1 = 1 :=
  markovSemigroup_one (gaugeCovSubordGen_one hSL hSR hL hcons)

/-- Doob similarity intertwining for `gaugeCovSubordGen`. -/
theorem gaugeCovSubordGen_doobSim {S δ Sinv L Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL' : Hinv.comp (leftMulCLM h) = 1) (hR' : (leftMulCLM h).comp Hinv = 1)
    (hSL : Sinv.comp (S - δ) = 1) (hSR : (S - δ).comp Sinv = 1) (hn : ‖Sinv.comp L‖ < 1) :
    doobSim (gaugeCovSubordGen S δ L) h =
      gaugeCovSubordGen (doobSim S h) (doobSim δ h) (doobSim L h) := by
  have hsub : doobSim (S - δ) h = doobSim S h - doobSim δ h := by
    ext x
    change Ring.inverse h * (S (h * x) - δ (h * x)) =
      Ring.inverse h * S (h * x) - Ring.inverse h * δ (h * x)
    rw [mul_sub]
  unfold gaugeCovSubordGen
  rw [levySubordGen_doobSim hL' hR' hSL hSR hn, hsub]

/-- On any neutral mode (`L x = 0`), `gaugeCovSubordGen S δ L` annihilates `x` and
`gaugeCovSubordSemigroup S δ L` fixes `x`. -/
theorem gaugeCovSubordGen_neutral_mode {S δ Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp (S - δ) = 1) (hSR : (S - δ).comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    {x : B.Alg} (hLx : L x = 0) :
    gaugeCovSubordGen S δ L x = 0 ∧ gaugeCovSubordSemigroup S δ L x = x := by
  have hleft := (markovResolvent_spec_of_norm_lt hSL hSR hL).1
  have hRx : markovResolvent (S - δ) L ((S - δ) x) = x := by
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hleft
    change markovResolvent (S - δ) L ((S - δ) x - L x) = x at h1
    rwa [hLx, sub_zero] at h1
  have hgen : gaugeCovSubordGen S δ L x = 0 := by
    change L (markovResolvent (S - δ) L ((S - δ) x)) = 0
    rw [hRx, hLx]
  refine ⟨hgen, ?_⟩
  let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
  unfold gaugeCovSubordSemigroup markovSemigroup
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hs : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • ((gaugeCovSubordGen S δ L) ^ n)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℂ) (gaugeCovSubordGen S δ L)
  have heval : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((gaugeCovSubordGen S δ L) ^ n)) x =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • ((gaugeCovSubordGen S δ L) ^ n)) x :=
    ((ContinuousLinearMap.apply ℂ B.Alg x).hasSum hs.hasSum).tsum_eq.symm
  rw [heval]
  have hterm : ∀ n : ℕ, (((n.factorial : ℂ)⁻¹) • ((gaugeCovSubordGen S δ L) ^ n)) x =
      if n = 0 then x else 0 := fun n ↦ by
    cases n with
    | zero => simp
    | succ k =>
      have hpow : ((gaugeCovSubordGen S δ L) ^ (k + 1)) x = 0 := by
        rw [pow_succ]
        change ((gaugeCovSubordGen S δ L) ^ k) (gaugeCovSubordGen S δ L x) = 0
        rw [hgen, map_zero]
      simp [hpow]
  simp_rw [hterm]
  simp [tsum_ite_eq]

end GaugeCovariantSubordination

section Witness

variable {B : BoundedSystem.{u}}

/-- Every `BoundedSystem` admits a shift operator `S`, a conservative gauge shift `δ` (`δ 1 = 0`)
failing to commute with both `S` and `L`, a conservative operator `L` (`L 1 = 0`), and a non-scalar
element `x` (`x ≠ 0`, `x ≠ 1`) with unit-normalized Martin kernel `opMartinKernel S L 1 = 1`, Martin
boundary kernel `opMartinKernel S L x ∉ {0, 1, x}`, Levy subordination, and gauge-covariant
subordination `gaugeCovSubordGen S δ L ≠ levySubordGen S L`. -/
theorem exists_martin_levy_witness :
    ∃ (S δ L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      S.comp δ ≠ δ.comp S ∧
      δ.comp L ≠ L.comp δ ∧
      δ 1 = 0 ∧ L 1 = 0 ∧
      x ≠ 0 ∧ x ≠ 1 ∧
      opMartinKernel S L 1 = 1 ∧
      opMartinKernel S L x ≠ 0 ∧
      opMartinKernel S L x ≠ 1 ∧
      opMartinKernel S L x ≠ x ∧
      doobGen L (opMartinKernel S L x) 1 = 0 ∧
      levySubordGen S L 1 = 0 ∧
      levySubordSemigroup S L 1 = 1 ∧
      levySubordGen S L ≠ L ∧
      gaugeCovSubordGen S δ L 1 = 0 ∧
      gaugeCovSubordGen S δ L ≠ levySubordGen S L := by
  rcases B.exists_signAut_odd_step with ⟨Φ, e, hΦsymm, he_ne, hinv, hmul, hΦe⟩
  have hΦinv : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by
    simpa [hΦsymm] using Φ.apply_symm_apply y
  have hee : e * e = 0 := by
    rw [hinv, sub_mul, one_mul, mul_add, mul_one] at hmul
    have h1 : (1 : B.Alg) - e * e = 1 := by
      have h2 : (1 : B.Alg) + e - (e + e * e) = 1 - e * e := by abel
      rwa [h2] at hmul
    exact sub_eq_self.mp h1
  have hse_sq : star e * star e = 0 := by
    have h := congrArg star hee
    simpa only [star_mul, star_zero] using h
  have hΦse : Φ (star e) = -star e := by rw [map_star, hΦe, star_neg]
  let P : B.Alg →L[ℂ] B.Alg :=
    ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom)
  let Q : B.Alg →L[ℂ] B.Alg :=
    ((2 : ℂ)⁻¹) • ((1 : B.Alg →L[ℂ] B.Alg) - starAlgHomCLM Φ.toStarAlgHom)
  have hPP : P.comp P = P := by
    ext y
    change ((2 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • (y + Φ y) + Φ (((2 : ℂ)⁻¹) • (y + Φ y))) =
      ((2 : ℂ)⁻¹) • (y + Φ y)
    rw [map_smul, map_add, hΦinv, add_comm (Φ y) y, ← smul_add, ← two_smul ℂ (y + Φ y),
      smul_smul, smul_smul]
    congr 1; norm_num
  have hQQ : Q.comp Q = Q := by
    ext y
    change ((2 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • (y - Φ y) - Φ (((2 : ℂ)⁻¹) • (y - Φ y))) =
      ((2 : ℂ)⁻¹) • (y - Φ y)
    rw [map_smul, map_sub, hΦinv, ← smul_sub]
    have h1 : (y - Φ y) - (Φ y - y) = (2 : ℂ) • (y - Φ y) := by rw [two_smul]; abel
    rw [h1, smul_smul, smul_smul]
    congr 1; norm_num
  have hPQ : P.comp Q = 0 := by
    ext y
    change ((2 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • (y - Φ y) + Φ (((2 : ℂ)⁻¹) • (y - Φ y))) = 0
    rw [map_smul, map_sub, hΦinv, ← smul_add]
    have h1 : (y - Φ y) + (Φ y - y) = 0 := by abel
    rw [h1, smul_zero, smul_zero]
  have hQP : Q.comp P = 0 := by
    ext y
    change ((2 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • (y + Φ y) - Φ (((2 : ℂ)⁻¹) • (y + Φ y))) = 0
    rw [map_smul, map_add, hΦinv, add_comm (Φ y) y, sub_self, smul_zero]
  have hPaddQ : P + Q = 1 := by
    ext y
    change ((2 : ℂ)⁻¹) • (y + Φ y) + ((2 : ℂ)⁻¹) • (y - Φ y) = y
    rw [← smul_add]
    have h1 : (y + Φ y) + (y - Φ y) = (2 : ℂ) • y := by rw [two_smul]; abel
    rw [h1, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  let S : B.Alg →L[ℂ] B.Alg := (4 : ℂ) • P + (3 : ℂ) • Q
  let Sinv : B.Alg →L[ℂ] B.Alg := ((4 : ℂ)⁻¹) • P + ((3 : ℂ)⁻¹) • Q
  have hSL : Sinv.comp S = 1 := by
    dsimp only [S, Sinv]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hPP, hQQ, hPQ, hQP,
      smul_zero, add_zero, zero_add, smul_smul]
    rw [mul_inv_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), mul_inv_cancel₀ (by norm_num : (3 : ℂ) ≠ 0),
      one_smul, one_smul, hPaddQ]
  have hSR : S.comp Sinv = 1 := by
    dsimp only [S, Sinv]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hPP, hQQ, hPQ, hQP,
      smul_zero, add_zero, zero_add, smul_smul]
    rw [inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0),
      one_smul, one_smul, hPaddQ]
  let L : B.Alg →L[ℂ] B.Alg := (-(4 : ℂ)⁻¹) • Q
  let c : ℂ := ((8 : ℂ) * (((‖e‖ : ℝ) : ℂ) + 1))⁻¹
  have hc_pos : (0 : ℝ) < 8 * (‖e‖ + 1) := by positivity
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hden : (8 : ℂ) * (((‖e‖ : ℝ) : ℂ) + 1) = ((8 * (‖e‖ + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hden]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne')
  let δ : B.Alg →L[ℂ] B.Alg := c • adOp (star e)
  have hΦnorm : ‖starAlgHomCLM Φ.toStarAlgHom‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [starAlgHomCLM_apply]
      simpa using NonUnitalStarAlgHom.norm_apply_le Φ.toStarAlgHom.toNonUnitalStarAlgHom y
  have hPnorm : ‖P‖ ≤ 1 := by
    dsimp only [P]
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    calc (2 : ℝ)⁻¹ * ‖(1 : B.Alg →L[ℂ] B.Alg) + starAlgHomCLM Φ.toStarAlgHom‖
        ≤ (2 : ℝ)⁻¹ * (‖(1 : B.Alg →L[ℂ] B.Alg)‖ + ‖starAlgHomCLM Φ.toStarAlgHom‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = 1 := by norm_num
  have hQnorm : ‖Q‖ ≤ 1 := by
    dsimp only [Q]
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    calc (2 : ℝ)⁻¹ * ‖(1 : B.Alg →L[ℂ] B.Alg) - starAlgHomCLM Φ.toStarAlgHom‖
        ≤ (2 : ℝ)⁻¹ * (‖(1 : B.Alg →L[ℂ] B.Alg)‖ + ‖starAlgHomCLM Φ.toStarAlgHom‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = 1 := by norm_num
  have hSinv_norm : ‖Sinv‖ ≤ (7 / 12 : ℝ) := by
    dsimp only [Sinv]
    calc ‖((4 : ℂ)⁻¹) • P + ((3 : ℂ)⁻¹) • Q‖
        ≤ ‖((4 : ℂ)⁻¹) • P‖ + ‖((3 : ℂ)⁻¹) • Q‖ := norm_add_le _ _
      _ = (4 : ℝ)⁻¹ * ‖P‖ + (3 : ℝ)⁻¹ * ‖Q‖ := by
          rw [norm_smul ((4 : ℂ)⁻¹) P, norm_smul ((3 : ℂ)⁻¹) Q, norm_inv, norm_inv,
            Complex.norm_ofNat, Complex.norm_ofNat]
      _ ≤ (4 : ℝ)⁻¹ * 1 + (3 : ℝ)⁻¹ * 1 := by gcongr
      _ = 7 / 12 := by norm_num
  have hLnorm : ‖L‖ ≤ (4 : ℝ)⁻¹ := by
    dsimp only [L]
    rw [norm_smul, norm_neg, norm_inv, Complex.norm_ofNat]
    calc (4 : ℝ)⁻¹ * ‖Q‖ ≤ (4 : ℝ)⁻¹ * 1 := by gcongr
      _ = (4 : ℝ)⁻¹ := mul_one _
  have hδnorm : ‖δ‖ ≤ (4 : ℝ)⁻¹ := by
    have had_norm : ‖adOp (star e)‖ ≤ 2 * ‖e‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      change ‖star e * y - y * star e‖ ≤ 2 * ‖e‖ * ‖y‖
      calc ‖star e * y - y * star e‖
          ≤ ‖star e * y‖ + ‖y * star e‖ := norm_sub_le _ _
        _ ≤ ‖star e‖ * ‖y‖ + ‖y‖ * ‖star e‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖e‖ * ‖y‖ := by rw [norm_star]; ring
    have hc_norm : ‖c‖ = (8 * (‖e‖ + 1))⁻¹ := by
      dsimp only [c]
      have hden : (8 : ℂ) * (((‖e‖ : ℝ) : ℂ) + 1) = ((8 * (‖e‖ + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [hden, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    dsimp only [δ]
    rw [norm_smul, hc_norm]
    calc (8 * (‖e‖ + 1))⁻¹ * ‖adOp (star e)‖
        ≤ (8 * (‖e‖ + 1))⁻¹ * (2 * ‖e‖) := by gcongr
      _ ≤ (8 * (‖e‖ + 1))⁻¹ * (2 * (‖e‖ + 1)) := by gcongr; linarith
      _ = (4 : ℝ)⁻¹ := by field_simp [show ‖e‖ + 1 ≠ 0 by positivity]; ring
  have hSinvL : ‖Sinv.comp L‖ < 1 := by
    calc ‖Sinv.comp L‖ ≤ ‖Sinv‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (7 / 12 : ℝ) * (4 : ℝ)⁻¹ := by gcongr
      _ < 1 := by norm_num
  have hSinvδ : ‖Sinv.comp δ‖ < 1 := by
    calc ‖Sinv.comp δ‖ ≤ ‖Sinv‖ * ‖δ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (7 / 12 : ℝ) * (4 : ℝ)⁻¹ := by gcongr
      _ < 1 := by norm_num
  have hSδ_inv_spec := markovResolvent_spec_of_norm_lt hSL hSR hSinvδ
  let Sδinv : B.Alg →L[ℂ] B.Alg := markovResolvent S δ
  have hSδL : Sδinv.comp (S - δ) = 1 := hSδ_inv_spec.1
  have hSδR : (S - δ).comp Sδinv = 1 := hSδ_inv_spec.2.1
  have hSδinv_norm : ‖Sδinv‖ ≤ (1 : ℝ) := by
    have hsub : Sδinv = Sinv + Sδinv.comp (δ.comp Sinv) := by
      calc Sδinv = Sδinv.comp (1 : B.Alg →L[ℂ] B.Alg) := by ext y; rfl
        _ = Sδinv.comp (S.comp Sinv) := by rw [hSR]
        _ = Sδinv.comp (((S - δ) + δ).comp Sinv) := by
            congr 2; ext y; change S y = (S y - δ y) + δ y; abel
        _ = (Sδinv.comp (S - δ)).comp Sinv + Sδinv.comp (δ.comp Sinv) := by
            simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
              ContinuousLinearMap.comp_assoc]
        _ = Sinv + Sδinv.comp (δ.comp Sinv) := by rw [hSδL]; ext y; rfl
    have hδSinv : ‖δ.comp Sinv‖ ≤ (7 / 48 : ℝ) := by
      calc ‖δ.comp Sinv‖ ≤ ‖δ‖ * ‖Sinv‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (4 : ℝ)⁻¹ * (7 / 12 : ℝ) := by gcongr
        _ = 7 / 48 := by norm_num
    have hle : ‖Sδinv‖ ≤ (7 / 12 : ℝ) + ‖Sδinv‖ * (7 / 48 : ℝ) := by
      calc ‖Sδinv‖ = ‖Sinv + Sδinv.comp (δ.comp Sinv)‖ := congrArg norm hsub
        _ ≤ ‖Sinv‖ + ‖Sδinv.comp (δ.comp Sinv)‖ := norm_add_le _ _
        _ ≤ ‖Sinv‖ + ‖Sδinv‖ * ‖δ.comp Sinv‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (7 / 12 : ℝ) + ‖Sδinv‖ * (7 / 48 : ℝ) := by gcongr
    linarith
  have hSδinvL : ‖Sδinv.comp L‖ < 1 := by
    calc ‖Sδinv.comp L‖ ≤ ‖Sδinv‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (4 : ℝ)⁻¹ := by gcongr
      _ < 1 := by norm_num
  have hL1 : L 1 = 0 := by
    change (-(4 : ℂ)⁻¹) • (((2 : ℂ)⁻¹) • ((1 : B.Alg) - Φ 1)) = 0
    rw [map_one, sub_self, smul_zero, smul_zero]
  have hδ1 : δ 1 = 0 := by
    change c • (star e * 1 - 1 * star e) = 0
    rw [mul_one, one_mul, sub_self, smul_zero]
  have he_ne_1 : e ≠ 1 := by
    intro h1
    have h := hΦe
    rw [h1, map_one] at h
    have h2 : (2 : ℂ) • (1 : B.Alg) = 0 := by
      rw [two_smul]
      calc (1 : B.Alg) + 1 = 1 - (-1) := by abel
        _ = 1 - 1 := by rw [← h]
        _ = 0 := sub_self _
    exact one_ne_zero ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  let w : B.Alg := star e * e - e * star e
  let t : B.Alg := star e * e * star e
  have hΦw : Φ w = w := by
    dsimp only [w]; rw [map_sub, map_mul, map_mul, hΦe, hΦse, neg_mul_neg, neg_mul_neg]
  have hΦt : Φ t = -t := by
    dsimp only [t]; rw [map_mul, map_mul, hΦse, hΦe, neg_mul_neg, mul_neg]
  have hPe : P e = 0 := by change ((2 : ℂ)⁻¹) • (e + Φ e) = 0; rw [hΦe, add_neg_cancel, smul_zero]
  have hQe : Q e = e := by
    change ((2 : ℂ)⁻¹) • (e - Φ e) = e
    rw [hΦe, sub_neg_eq_add, ← two_smul ℂ e, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hPw : P w = w := by
    change ((2 : ℂ)⁻¹) • (w + Φ w) = w
    rw [hΦw, ← two_smul ℂ w, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hQw : Q w = 0 := by change ((2 : ℂ)⁻¹) • (w - Φ w) = 0; rw [hΦw, sub_self, smul_zero]
  have hPt : P t = 0 := by change ((2 : ℂ)⁻¹) • (t + Φ t) = 0; rw [hΦt, add_neg_cancel, smul_zero]
  have hQt : Q t = t := by
    change ((2 : ℂ)⁻¹) • (t - Φ t) = t
    rw [hΦt, sub_neg_eq_add, ← two_smul ℂ t, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hSe : S e = (3 : ℂ) • e := by change (4 : ℂ) • P e + (3 : ℂ) • Q e = _; rw [hPe, hQe]; simp
  have hSw : S w = (4 : ℂ) • w := by change (4 : ℂ) • P w + (3 : ℂ) • Q w = _; rw [hPw, hQw]; simp
  have hSt : S t = (3 : ℂ) • t := by change (4 : ℂ) • P t + (3 : ℂ) • Q t = _; rw [hPt, hQt]; simp
  have hLe : L e = (-(4 : ℂ)⁻¹) • e := by change (-(4 : ℂ)⁻¹) • Q e = _; rw [hQe]
  have hLw : L w = 0 := by change (-(4 : ℂ)⁻¹) • Q w = 0; rw [hQw, smul_zero]
  have hLt : L t = (-(4 : ℂ)⁻¹) • t := by change (-(4 : ℂ)⁻¹) • Q t = _; rw [hQt]
  have hδe : δ e = c • w := rfl
  have hδw : δ w = ((-2 : ℂ) * c) • t := by
    change c • (star e * (star e * e - e * star e) - (star e * e - e * star e) * star e) = _
    rw [mul_sub, sub_mul, ← mul_assoc (star e) (star e) e, hse_sq, zero_mul, zero_sub,
      mul_assoc e (star e) (star e), hse_sq, mul_zero, sub_zero, ← mul_assoc (star e) e (star e)]
    have h1 : -(star e * e * star e) - star e * e * star e = (-2 : ℂ) • t := by
      dsimp only [t]; rw [neg_smul, two_smul]; abel
    rw [h1, smul_smul, mul_comm c (-2 : ℂ)]
  have hδt : δ t = 0 := by
    change c • (star e * (star e * e * star e) - (star e * e * star e) * star e) = 0
    have h1 : star e * (star e * e * star e) = 0 := by
      calc star e * (star e * e * star e) = ((star e * star e) * e) * star e := by
            simp only [mul_assoc]
        _ = 0 := by rw [hse_sq, zero_mul, zero_mul]
    have h2 : (star e * e * star e) * star e = 0 := by
      calc (star e * e * star e) * star e = (star e * e) * (star e * star e) := by
            simp only [mul_assoc]
        _ = 0 := by rw [hse_sq, mul_zero]
    rw [h1, h2, sub_self, smul_zero]
  have ht_ne : t ≠ 0 := by
    intro h0
    have hprod : (e * star e) * (e * star e) = 0 := by
      calc (e * star e) * (e * star e) = e * t := by dsimp only [t]; simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
    have hsa : IsSelfAdjoint (e * star e) := by
      change star (e * star e) = e * star e; rw [star_mul, star_star]
    have hes0 : e * star e = 0 := star_mul_self_eq_zero.mp (by rwa [hsa.star_eq])
    exact he_ne (star_eq_zero.mp (star_mul_self_eq_zero.mp (by rwa [star_star])))
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 : star e * w = 0 := by rw [h0, mul_zero]
    have hsw : star e * w = -t := by
      dsimp only [w, t]
      rw [mul_sub, ← mul_assoc (star e) (star e) e, hse_sq, zero_mul, zero_sub,
        ← mul_assoc (star e) e (star e)]
    rw [hsw, neg_eq_zero] at h1
    exact ht_ne h1
  have hSδ_ne : S.comp δ ≠ δ.comp S := by
    intro heq
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T e) heq
    change S (δ e) = δ (S e) at h1
    rw [hδe, map_smul, hSw, hSe, map_smul, hδe, smul_smul, smul_smul] at h1
    have h0 : c • w = 0 := by
      calc c • w = (c * 4 - 3 * c) • w := by congr 1; ring
        _ = (c * 4) • w - (3 * c) • w := sub_smul _ _ _
        _ = 0 := by rw [h1, sub_self]
    exact hw_ne ((smul_eq_zero.mp h0).resolve_left hc_ne)
  have hδL_ne : δ.comp L ≠ L.comp δ := by
    intro heq
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T e) heq
    change δ (L e) = L (δ e) at h1
    rw [hLe, map_smul, hδe, map_smul, hLw, smul_zero, smul_smul] at h1
    exact hw_ne ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hc_ne))
  have hSL_e : (S - L) e = ((13 / 4 : ℂ)) • e := by
    change S e - L e = _; rw [hSe, hLe, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; norm_num
  have hSL_w : (S - L) w = (4 : ℂ) • w := by
    change S w - L w = _; rw [hSw, hLw, sub_zero]
  have hSL_t : (S - L) t = ((13 / 4 : ℂ)) • t := by
    change S t - L t = _; rw [hSt, hLt, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; norm_num
  have hRS_e : markovResolvent S L e = ((4 / 13 : ℂ)) • e := by
    have hleft := (markovResolvent_spec_of_norm_lt hSL hSR hSinvL).1
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T e) hleft
    change markovResolvent S L ((S - L) e) = e at h1
    rw [hSL_e, map_smul] at h1
    have h2 := congrArg (((4 / 13 : ℂ)) • ·) h1
    rw [smul_smul, show (4 / 13 : ℂ) * (13 / 4 : ℂ) = 1 by norm_num, one_smul] at h2
    exact h2
  have hMK_e : opMartinKernel S L e = ((12 / 13 : ℂ)) • e := by
    unfold opMartinKernel
    rw [markovResolvent_one hSL hSR hSinvL hL1, Ring.inverse_one, one_mul, hSe, map_smul, hRS_e,
      smul_smul]
    congr 1; norm_num
  have hMK_ne_0 : opMartinKernel S L e ≠ 0 := by
    rw [hMK_e]; intro h0
    exact he_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hMK_ne_1 : opMartinKernel S L e ≠ 1 := by
    rw [hMK_e]; intro h1
    have hΦ1 := congrArg Φ h1
    rw [map_smul, hΦe, map_one, smul_neg, h1] at hΦ1
    have h2 : (2 : ℂ) • (1 : B.Alg) = 0 := by
      rw [two_smul]
      calc (1 : B.Alg) + 1 = 1 + (-1) := by rw [hΦ1]
        _ = 0 := add_neg_cancel _
    exact one_ne_zero ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hMK_ne_e : opMartinKernel S L e ≠ e := by
    rw [hMK_e]; intro heq
    have hdiff : ((-1 / 13 : ℂ)) • e = 0 := by
      calc ((-1 / 13 : ℂ)) • e = ((12 / 13 : ℂ)) • e - (1 : ℂ) • e := by
            rw [← sub_smul]; congr 1; norm_num
        _ = 0 := by rw [one_smul, heq, sub_self]
    exact he_ne ((smul_eq_zero.mp hdiff).resolve_left (by norm_num))
  have hSub_e : levySubordGen S L e = ((-3 / 13 : ℂ)) • e := by
    change L (markovResolvent S L (S e)) = _
    rw [hSe, map_smul, hRS_e, map_smul, map_smul, hLe, smul_smul, smul_smul]
    congr 1; norm_num
  have hSub_ne_L : levySubordGen S L ≠ L := by
    intro heq
    have hx := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T e) heq
    rw [hSub_e, hLe] at hx
    have hdiff : ((1 / 52 : ℂ)) • e = 0 := by
      calc ((1 / 52 : ℂ)) • e = ((-3 / 13 : ℂ)) • e - (-(4 : ℂ)⁻¹) • e := by
            rw [← sub_smul]; congr 1; norm_num
        _ = 0 := by rw [hx, sub_self]
    exact he_ne ((smul_eq_zero.mp hdiff).resolve_left (by norm_num))
  have hRSδ_spec := markovResolvent_spec_of_norm_lt hSδL hSδR hSδinvL
  let u : B.Alg := ((4 / 13 : ℂ)) • e + (c / 13) • w + ((-(8 : ℂ) * c * c) / 169) • t
  have hSδLu : ((S - δ) - L) u = e := by
    have hsplit : ((S - δ) - L) u = (S - L) u - δ u := by
      change (S u - δ u) - L u = (S u - L u) - δ u; abel
    rw [hsplit]
    dsimp only [u]
    simp only [map_add, map_smul, hSL_e, hSL_w, hSL_t, hδe, hδw, hδt, smul_zero, add_zero,
      smul_smul]
    have he_c : (4 / 13 : ℂ) * (13 / 4 : ℂ) = 1 := by norm_num
    have hw_c : (c / 13) * 4 - (4 / 13 : ℂ) * c = 0 := by ring
    have ht_c : (-(8 : ℂ) * c * c / 169) * (13 / 4 : ℂ) - (c / 13) * ((-2 : ℂ) * c) = 0 := by
      ring
    calc ((4 / 13 : ℂ) * (13 / 4 : ℂ)) • e + ((c / 13) * 4) • w +
            ((-(8 : ℂ) * c * c / 169) * (13 / 4 : ℂ)) • t -
          (((4 / 13 : ℂ) * c) • w + ((c / 13) * ((-2 : ℂ) * c)) • t)
        = ((4 / 13 : ℂ) * (13 / 4 : ℂ)) • e + ((c / 13) * 4 - (4 / 13 : ℂ) * c) • w +
            ((-(8 : ℂ) * c * c / 169) * (13 / 4 : ℂ) - (c / 13) * ((-2 : ℂ) * c)) • t := by
          rw [sub_smul, sub_smul]; abel
      _ = e := by rw [he_c, hw_c, ht_c, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  let v : B.Alg := ((4 : ℂ)⁻¹) • w + ((-(2 : ℂ) * c) / 13) • t
  have hSδLv : ((S - δ) - L) v = w := by
    have hsplit : ((S - δ) - L) v = (S - L) v - δ v := by
      change (S v - δ v) - L v = (S v - L v) - δ v; abel
    rw [hsplit]
    dsimp only [v]
    simp only [map_add, map_smul, hSL_w, hSL_t, hδw, hδt, smul_zero, add_zero, smul_smul]
    have hw_c : (4 : ℂ)⁻¹ * 4 = 1 := by norm_num
    have ht_c : (-(2 : ℂ) * c / 13) * (13 / 4 : ℂ) - (4 : ℂ)⁻¹ * ((-2 : ℂ) * c) = 0 := by ring
    calc ((4 : ℂ)⁻¹ * 4) • w + ((-(2 : ℂ) * c / 13) * (13 / 4 : ℂ)) • t -
          ((4 : ℂ)⁻¹ * ((-2 : ℂ) * c)) • t
        = ((4 : ℂ)⁻¹ * 4) • w +
            ((-(2 : ℂ) * c / 13) * (13 / 4 : ℂ) - (4 : ℂ)⁻¹ * ((-2 : ℂ) * c)) • t := by
          rw [sub_smul]; abel
      _ = w := by rw [hw_c, ht_c, one_smul, zero_smul, add_zero]
  have hRSδ_e : markovResolvent (S - δ) L e = u := by
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T u) hRSδ_spec.1
    change markovResolvent (S - δ) L (((S - δ) - L) u) = u at h1
    rwa [hSδLu] at h1
  have hRSδ_w : markovResolvent (S - δ) L w = v := by
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T v) hRSδ_spec.1
    change markovResolvent (S - δ) L (((S - δ) - L) v) = v at h1
    rwa [hSδLv] at h1
  have hGC_e : gaugeCovSubordGen S δ L e =
      ((-3 / 13 : ℂ)) • e + ((-(c * c)) / 338) • t := by
    have hSδ_e : (S - δ) e = (3 : ℂ) • e - c • w := by change S e - δ e = _; rw [hSe, hδe]
    change L (markovResolvent (S - δ) L ((S - δ) e)) = _
    rw [hSδ_e, map_sub, map_smul, map_smul, hRSδ_e, hRSδ_w]
    dsimp only [u, v]
    simp only [map_sub, map_add, map_smul, hLe, hLw, hLt, smul_zero, add_zero, zero_add,
      smul_add, smul_smul]
    have he_c : (3 : ℂ) * (4 / 13 : ℂ) * -(4 : ℂ)⁻¹ = (-3 / 13 : ℂ) := by norm_num
    have ht_c : (3 : ℂ) * (-(8 : ℂ) * c * c / 169) * -(4 : ℂ)⁻¹ -
        c * (-(2 : ℂ) * c / 13) * -(4 : ℂ)⁻¹ = -(c * c) / 338 := by ring
    calc ((3 : ℂ) * (4 / 13 : ℂ) * -(4 : ℂ)⁻¹) • e +
            ((3 : ℂ) * (-(8 : ℂ) * c * c / 169) * -(4 : ℂ)⁻¹) • t -
          (c * (-(2 : ℂ) * c / 13) * -(4 : ℂ)⁻¹) • t
        = ((3 : ℂ) * (4 / 13 : ℂ) * -(4 : ℂ)⁻¹) • e +
            ((3 : ℂ) * (-(8 : ℂ) * c * c / 169) * -(4 : ℂ)⁻¹ -
              c * (-(2 : ℂ) * c / 13) * -(4 : ℂ)⁻¹) • t := by
          rw [sub_smul]; abel
      _ = ((-3 / 13 : ℂ)) • e + (-(c * c) / 338) • t := by rw [he_c, ht_c]
  have hGC_ne : gaugeCovSubordGen S δ L ≠ levySubordGen S L := by
    intro heq
    have hx := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T e) heq
    rw [hGC_e, hSub_e] at hx
    have h0 : (-(c * c) / 338) • t = 0 := add_left_cancel (hx.trans (add_zero _).symm)
    have hcoeff : -(c * c) / 338 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc_ne hc_ne)) (by norm_num)
    exact ht_ne ((smul_eq_zero.mp h0).resolve_left hcoeff)
  exact ⟨S, δ, L, e, hSδ_ne, hδL_ne, hδ1, hL1, he_ne, he_ne_1,
    opMartinKernel_one hSL hSR hSinvL hL1,
    hMK_ne_0, hMK_ne_1, hMK_ne_e,
    doobGen_opMartinKernel_conservative S L e,
    levySubordGen_one hSL hSR hSinvL hL1,
    levySubordSemigroup_one hSL hSR hSinvL hL1,
    hSub_ne_L,
    gaugeCovSubordGen_one hSδL hSδR hSδinvL hL1,
    hGC_ne⟩

end Witness

end BoundedSystem
