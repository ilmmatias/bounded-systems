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
  Mori-Zwanzig memory kernel `moriZwanzigKernel E T L`, visible resolvent reduction
  (`dynSchur_visible_resolvent_eq`), and one-way causal cut factorization
  (`oneWayCut_resolvent_factor`).
- Neumann-series Riesz potential-harmonic decomposition (`riesz_potential_harmonic_decomp`,
  `riesz_harmonic_unique`) and gauge-covariant subordination
  `gaugeCovSubordGen S δ L = levySubordGen (S - δ) L`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

section MartinKernel

variable {B : BoundedSystem.{u}}

private theorem ml_ringInverse_holoEvol {B : BoundedSystem.{u}} (V : B.Alg) :
    Ring.inverse (holoEvol V) * holoEvol V = 1 ∧ holoEvol V * Ring.inverse (holoEvol V) = 1 := by
  have hmul : holoEvol V * holoEvol (-V) = 1 := by
    have h := holoEvol_add_of_commute (1 : B.Alg →L[ℂ] B.Alg) (-1 : B.Alg →L[ℂ] B.Alg)
      ((Commute.refl V).neg_right)
    change holoEvol (V + -V) = holoEvol V * holoEvol (-V) at h
    rw [add_neg_cancel, holoEvol_zero] at h
    exact h.symm
  have hneg : holoEvol (-V) * holoEvol V = 1 := by
    have h := holoEvol_add_of_commute (-1 : B.Alg →L[ℂ] B.Alg) (1 : B.Alg →L[ℂ] B.Alg)
      ((Commute.refl V).neg_left)
    change holoEvol (-V + V) = holoEvol (-V) * holoEvol V at h
    rw [neg_add_cancel, holoEvol_zero] at h
    exact h.symm
  have hinv : Ring.inverse (holoEvol V) = holoEvol (-V) :=
    Ring.inverse_unit ⟨holoEvol V, holoEvol (-V), hmul, hneg⟩
  rw [hinv]
  exact ⟨hneg, hmul⟩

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
theorem markovResolvent_doobSim {S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hn : ‖Sinv.comp L‖ < 1) (V : B.Alg) :
    doobSim (markovResolvent S L) (holoEvol V) =
      markovResolvent (doobSim S (holoEvol V)) (doobSim L (holoEvol V)) := by
  set h : B.Alg := holoEvol V
  rcases ml_ringInverse_holoEvol V with ⟨hL, hR⟩
  change Ring.inverse h * h = 1 at hL
  change h * Ring.inverse h = 1 at hR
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
theorem markovSemigroup_doobSim (L : B.Alg →L[ℂ] B.Alg) (V : B.Alg) :
    doobSim (markovSemigroup L) (holoEvol V) = markovSemigroup (doobSim L (holoEvol V)) := by
  set h : B.Alg := holoEvol V
  rcases ml_ringInverse_holoEvol V with ⟨hL, hR⟩
  change Ring.inverse h * h = 1 at hL
  change h * Ring.inverse h = 1 at hR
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

/-- Bernstein subordinated operator `L ∘ (S - L)⁻¹ ∘ S`. -/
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
theorem levySubordGen_doobSim {S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hn : ‖Sinv.comp L‖ < 1) (V : B.Alg) :
    doobSim (levySubordGen S L) (holoEvol V) =
      levySubordGen (doobSim S (holoEvol V)) (doobSim L (holoEvol V)) := by
  set h : B.Alg := holoEvol V
  rcases ml_ringInverse_holoEvol V with ⟨_, hR⟩
  change h * Ring.inverse h = 1 at hR
  unfold levySubordGen
  rw [← markovResolvent_doobSim hSL hSR hn V]
  ext x
  change Ring.inverse h * L (markovResolvent S L (S (h * x))) =
    Ring.inverse h * L (h * (Ring.inverse h * markovResolvent S L
      (h * (Ring.inverse h * S (h * x)))))
  rw [← mul_assoc, hR, one_mul, ← mul_assoc, hR, one_mul]

/-- Doob similarity intertwining for `levySubordSemigroup`. -/
theorem levySubordSemigroup_doobSim {S Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hn : ‖Sinv.comp L‖ < 1) (V : B.Alg) :
    doobSim (levySubordSemigroup S L) (holoEvol V) =
      levySubordSemigroup (doobSim S (holoEvol V)) (doobSim L (holoEvol V)) := by
  unfold levySubordSemigroup
  rw [markovSemigroup_doobSim, levySubordGen_doobSim hSL hSR hn V]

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

/-- Under a one-way causal cut `E ∘ L ∘ (1 - E) = 0`, the Mori-Zwanzig memory kernel vanishes. -/
theorem moriZwanzigKernel_oneWayCut {E T L : B.Alg →L[ℂ] B.Alg}
    (hcut : E.comp (L.comp (1 - E)) = 0) (x : B.Alg) :
    moriZwanzigKernel E T L x = 0 := by
  unfold moriZwanzigKernel
  exact congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦
    U (markovSemigroup ((1 - E).comp (T.comp (1 - E))) ((1 - E) (L (E x))))) hcut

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

/-- An element is `T`-harmonic (`T u = u`) if and only if it lies in the image of the harmonic
projection `E` (`u = E u`). -/
theorem riesz_harmonic_unique {T E : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0) (hTE : T.comp E = E) (hK : ‖T - E‖ < 1) (u : B.Alg) :
    T u = u ↔ u = E u := by
  constructor
  · intro hu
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
  · intro hu
    have hTE' : T (E u) = E u := congrArg (fun U : B.Alg →L[ℂ] B.Alg ↦ U u) hTE
    rw [hu, hTE']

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
theorem gaugeCovSubordGen_doobSim {S δ Sinv L : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp (S - δ) = 1) (hSR : (S - δ).comp Sinv = 1) (hn : ‖Sinv.comp L‖ < 1)
    (V : B.Alg) :
    doobSim (gaugeCovSubordGen S δ L) (holoEvol V) =
      gaugeCovSubordGen (doobSim S (holoEvol V)) (doobSim δ (holoEvol V))
        (doobSim L (holoEvol V)) := by
  set h : B.Alg := holoEvol V
  have hsub : doobSim (S - δ) h = doobSim S h - doobSim δ h := by
    ext x
    change Ring.inverse h * (S (h * x) - δ (h * x)) =
      Ring.inverse h * S (h * x) - Ring.inverse h * δ (h * x)
    rw [mul_sub]
  unfold gaugeCovSubordGen
  rw [levySubordGen_doobSim hSL hSR hn V, hsub]

/-- On the range of any neutral-mode projection `E` (`L ∘ E = 0`), `gaugeCovSubordGen S δ L`
annihilates `E x` and `gaugeCovSubordSemigroup S δ L` fixes `E x`. -/
theorem gaugeCovSubordGen_neutral_mode {S δ Sinv L E : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp (S - δ) = 1) (hSR : (S - δ).comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hLE : L.comp E = 0) (x : B.Alg) :
    gaugeCovSubordGen S δ L (E x) = 0 ∧ gaugeCovSubordSemigroup S δ L (E x) = E x := by
  have hLx : L (E x) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hLE
  have hleft := (markovResolvent_spec_of_norm_lt hSL hSR hL).1
  have hRx : markovResolvent (S - δ) L ((S - δ) (E x)) = E x := by
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (E x)) hleft
    change markovResolvent (S - δ) L ((S - δ) (E x) - L (E x)) = E x at h1
    rwa [hLx, sub_zero] at h1
  have hgen : gaugeCovSubordGen S δ L (E x) = 0 := by
    change L (markovResolvent (S - δ) L ((S - δ) (E x))) = 0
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
  have heval : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((gaugeCovSubordGen S δ L) ^ n)) (E x) =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • ((gaugeCovSubordGen S δ L) ^ n)) (E x) :=
    ((ContinuousLinearMap.apply ℂ B.Alg (E x)).hasSum hs.hasSum).tsum_eq.symm
  rw [heval]
  have hterm : ∀ n : ℕ, (((n.factorial : ℂ)⁻¹) • ((gaugeCovSubordGen S δ L) ^ n)) (E x) =
      if n = 0 then E x else 0 := fun n ↦ by
    cases n with
    | zero => simp
    | succ k =>
      have hpow : ((gaugeCovSubordGen S δ L) ^ (k + 1)) (E x) = 0 := by
        rw [pow_succ]
        change ((gaugeCovSubordGen S δ L) ^ k) (gaugeCovSubordGen S δ L (E x)) = 0
        rw [hgen, map_zero]
      simp [hpow]
  simp_rw [hterm]
  simp [tsum_ite_eq]

/-- Covariance of `markovResolvent` under any unital `*-endomorphism` `Φ` intertwining `(S, S')`
and `(L, L')`. -/
theorem markovResolvent_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {S Sinv L S' Sinv' L' : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hSL' : Sinv'.comp S' = 1) (hSR' : S'.comp Sinv' = 1) (hL' : ‖Sinv'.comp L'‖ < 1)
    (hΦS : S'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp S)
    (hΦL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    markovResolvent S' L' (Φ x) = Φ (markovResolvent S L x) := by
  have hR := markovResolvent_spec_of_norm_lt hSL hSR hL
  have hR' := markovResolvent_spec_of_norm_lt hSL' hSR' hL'
  have hint : ∀ y : B.Alg, (S' - L') (Φ y) = Φ ((S - L) y) := fun y ↦ by
    have hSy : S' (Φ y) = Φ (S y) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hΦS
    have hLy : L' (Φ y) = Φ (L y) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hΦL
    change S' (Φ y) - L' (Φ y) = Φ (S y - L y)
    rw [hSy, hLy, map_sub]
  have h1 : (S - L) (markovResolvent S L x) = x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hR.2.1
  have h2 : markovResolvent S' L' ((S' - L') (Φ (markovResolvent S L x))) =
      Φ (markovResolvent S L x) :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (Φ (markovResolvent S L x))) hR'.1
  calc markovResolvent S' L' (Φ x)
      = markovResolvent S' L' (Φ ((S - L) (markovResolvent S L x))) := by rw [h1]
    _ = markovResolvent S' L' ((S' - L') (Φ (markovResolvent S L x))) := by rw [← hint]
    _ = Φ (markovResolvent S L x) := h2

/-- Covariance of `dynSchurGen` under any unital `*-endomorphism` `Φ` intertwining `(E, E')`,
`(S, S')`, and `(L, L')`. -/
theorem dynSchurGen_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {E S Sinv L E' S' Sinv' L' : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hD : ‖Sinv.comp ((1 - E).comp (L.comp (1 - E)))‖ < 1)
    (hSL' : Sinv'.comp S' = 1) (hSR' : S'.comp Sinv' = 1)
    (hD' : ‖Sinv'.comp ((1 - E').comp (L'.comp (1 - E')))‖ < 1)
    (hΦE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E)
    (hΦS : S'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp S)
    (hΦL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    dynSchurGen E' S' L' (Φ x) = Φ (dynSchurGen E S L x) := by
  have h1E : ((1 : B.Alg →L[ℂ] B.Alg) - E').comp (starAlgHomCLM Φ) =
      (starAlgHomCLM Φ).comp ((1 : B.Alg →L[ℂ] B.Alg) - E) := by
    ext y
    have hEy : E' (Φ y) = Φ (E y) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hΦE
    change Φ y - E' (Φ y) = Φ (y - E y)
    rw [hEy, map_sub]
  have hΦD : ((1 - E').comp (L'.comp (1 - E'))).comp (starAlgHomCLM Φ) =
      (starAlgHomCLM Φ).comp ((1 - E).comp (L.comp (1 - E))) := by
    calc ((1 - E').comp (L'.comp (1 - E'))).comp (starAlgHomCLM Φ)
        = (1 - E').comp (L'.comp (((1 - E').comp (starAlgHomCLM Φ)))) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (1 - E').comp ((L'.comp (starAlgHomCLM Φ)).comp (1 - E)) := by
          rw [h1E]; simp only [ContinuousLinearMap.comp_assoc]
      _ = ((1 - E').comp (starAlgHomCLM Φ)).comp (L.comp (1 - E)) := by
          rw [hΦL]; simp only [ContinuousLinearMap.comp_assoc]
      _ = (starAlgHomCLM Φ).comp ((1 - E).comp (L.comp (1 - E))) := by
          rw [h1E]; simp only [ContinuousLinearMap.comp_assoc]
  have hE' : ∀ y : B.Alg, E' (Φ y) = Φ (E y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hΦE
  have hL' : ∀ y : B.Alg, L' (Φ y) = Φ (L y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hΦL
  have h1E' : ∀ y : B.Alg, ((1 : B.Alg →L[ℂ] B.Alg) - E') (Φ y) =
      Φ (((1 : B.Alg →L[ℂ] B.Alg) - E) y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) h1E
  have hR' : ∀ y : B.Alg, markovResolvent S' ((1 - E').comp (L'.comp (1 - E'))) (Φ y) =
      Φ (markovResolvent S ((1 - E).comp (L.comp (1 - E))) y) :=
    markovResolvent_starAlgHom hSL hSR hD hSL' hSR' hD' hΦS hΦD
  change E' (L' (E' (Φ x))) + E' (L' (((1 : B.Alg →L[ℂ] B.Alg) - E')
      (markovResolvent S' ((1 - E').comp (L'.comp (1 - E')))
        (((1 : B.Alg →L[ℂ] B.Alg) - E') (L' (E' (Φ x))))))) =
    Φ (E (L (E x)) + E (L (((1 : B.Alg →L[ℂ] B.Alg) - E)
      (markovResolvent S ((1 - E).comp (L.comp (1 - E)))
        (((1 : B.Alg →L[ℂ] B.Alg) - E) (L (E x)))))))
  rw [hE', hL', h1E', hR', h1E', hL', hE', hE', map_add]

/-- Covariance of `levySubordGen` under any unital `*-endomorphism` `Φ` intertwining `(S, S')` and
`(L, L')`. -/
theorem levySubordGen_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {S Sinv L S' Sinv' L' : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hSL' : Sinv'.comp S' = 1) (hSR' : S'.comp Sinv' = 1) (hL' : ‖Sinv'.comp L'‖ < 1)
    (hΦS : S'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp S)
    (hΦL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    levySubordGen S' L' (Φ x) = Φ (levySubordGen S L x) := by
  have hS_eval : ∀ y : B.Alg, S' (Φ y) = Φ (S y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hΦS
  have hL_eval : ∀ y : B.Alg, L' (Φ y) = Φ (L y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hΦL
  have hR' := markovResolvent_starAlgHom hSL hSR hL hSL' hSR' hL' hΦS hΦL
  change L' (markovResolvent S' L' (S' (Φ x))) = Φ (L (markovResolvent S L (S x)))
  rw [hS_eval, hR', hL_eval]

/-- Covariance of `gaugeCovSubordGen` under any unital `*-endomorphism` `Φ` intertwining `(S, S')`,
`(δ, δ')`, and `(L, L')`. -/
theorem gaugeCovSubordGen_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {S δ Sinv L S' δ' Sinv' L' : B.Alg →L[ℂ] B.Alg}
    (hSL : Sinv.comp (S - δ) = 1) (hSR : (S - δ).comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1)
    (hSL' : Sinv'.comp (S' - δ') = 1) (hSR' : (S' - δ').comp Sinv' = 1) (hL' : ‖Sinv'.comp L'‖ < 1)
    (hΦS : S'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp S)
    (hΦδ : δ'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp δ)
    (hΦL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    gaugeCovSubordGen S' δ' L' (Φ x) = Φ (gaugeCovSubordGen S δ L x) := by
  have hΦSδ : (S' - δ').comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp (S - δ) := by
    ext y
    have hSy : S' (Φ y) = Φ (S y) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hΦS
    have hδy : δ' (Φ y) = Φ (δ y) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hΦδ
    change S' (Φ y) - δ' (Φ y) = Φ (S y - δ y)
    rw [hSy, hδy, map_sub]
  exact levySubordGen_starAlgHom hSL hSR hL hSL' hSR' hL' hΦSδ hΦL x

end GaugeCovariantSubordination

end BoundedSystem
