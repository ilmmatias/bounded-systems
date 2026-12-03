module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet
public import BoundedSystem.CausalGrowth

/-!
This module proves algebraic causal cutoffs, orthogonal-projection locality, and signal-cone
vanishing:

- Adjoint commutator operator `adOp H X = H * X - X * H`, iterated norm bounds, automorphism
  covariance (`aut_adOp`), and nilpotent commutator cutoff `(adOp x ^ (2 * d - 1)) y = 0`.
- Observables localized on orthogonal projections (`P * Q = 0`) have vanishing commutators at all
  orders and remain invariant under localized Heisenberg dynamics.
- Signal-cone vanishing for corner observables and truncated propagators when `P * c ^ r * Q = 0`,
  together with unique minimal causal coupling step (`existsUnique_min_causal_step`) for any
  nilpotent operator `c ^ d = 0`.
- Existence of `n`-step directed causal-cutoff chains on every `BoundedSystem`.
-/

@[expose] public section

universe u

section AdjointDerivationBounds

variable {B : BoundedSystem.{u}}

def adOp (H : B.Alg) : B.Alg →ₗ[ℂ] B.Alg where
  toFun X := H * X - X * H
  map_add' X Y := by
    rw [mul_add, add_mul]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

@[simp]
theorem adOp_apply (H X : B.Alg) : adOp H X = H * X - X * H :=
  rfl

theorem norm_adOp_le (H X : B.Alg) : ‖adOp H X‖ ≤ 2 * ‖H‖ * ‖X‖ := by
  calc
    ‖H * X - X * H‖ ≤ ‖H * X‖ + ‖X * H‖ := norm_sub_le _ _
    _ ≤ ‖H‖ * ‖X‖ + ‖X‖ * ‖H‖ := add_le_add (norm_mul_le H X) (norm_mul_le X H)
    _ = 2 * ‖H‖ * ‖X‖ := by ring

theorem norm_adOp_pow_le (H X : B.Alg) (k : ℕ) :
    ‖(adOp H ^ k) X‖ ≤ (2 * ‖H‖) ^ k * ‖X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc
      ‖adOp H ((adOp H ^ k) X)‖ ≤ 2 * ‖H‖ * ‖(adOp H ^ k) X‖ := norm_adOp_le H _
      _ ≤ 2 * ‖H‖ * ((2 * ‖H‖) ^ k * ‖X‖) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * ‖H‖) ^ (k + 1) * ‖X‖ := by rw [pow_succ']; ring

theorem adOp_pow_eq_zero_of_commute {H X : B.Alg} (hcomm : Commute H X) (k : ℕ) :
    (adOp H ^ (k + 1)) X = 0 := by
  induction k with
  | zero =>
    rw [pow_one, adOp_apply, hcomm.eq, sub_self]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_zero]

private theorem adOp_pow_mem_span (x y : B.Alg) (k : ℕ) :
    (adOp x ^ k) y ∈ Submodule.span ℂ { z : B.Alg | ∃ i j :
      ℕ, i + j = k ∧ z = x ^ i * y * x ^ j } := by
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact Submodule.subset_span ⟨0, 0, rfl, by simp⟩
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine Submodule.span_induction (p := fun w _ ↦
      adOp x w ∈ Submodule.span ℂ { z : B.Alg | ∃ i j : ℕ, i + j = k + 1 ∧ z = x ^ i * y * x ^ j })
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) ih
    rintro z ⟨i, j, hij, rfl⟩
    rw [adOp_apply]
    refine Submodule.sub_mem _ ?_ ?_
    · refine Submodule.subset_span ⟨i + 1, j, by omega, ?_⟩
      rw [pow_succ']; simp only [mul_assoc]
    · refine Submodule.subset_span ⟨i, j + 1, by omega, ?_⟩
      rw [pow_succ, mul_assoc]

theorem adOp_pow_eq_zero_of_pow_eq_zero {x : B.Alg} {d : ℕ} (hd : x ^ d = 0) (y : B.Alg) :
    (adOp x ^ (2 * d - 1)) y = 0 := by
  have hmem := adOp_pow_mem_span x y (2 * d - 1)
  have hbot : Submodule.span ℂ
      { z : B.Alg | ∃ i j : ℕ, i + j = 2 * d - 1 ∧ z = x ^ i * y * x ^ j } = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro z ⟨i, j, hij, rfl⟩
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp only [pow_zero] at hd
      have h0 : y = 0 := by rw [← one_mul y, hd, zero_mul]
      simp [h0]
    · by_cases hi : d ≤ i
      · have hxi : x ^ i = 0 := by
          rw [← Nat.add_sub_of_le hi, pow_add, hd, zero_mul]
        rw [hxi, zero_mul, zero_mul]
      · have hj : d ≤ j := by omega
        have hxj : x ^ j = 0 := by
          rw [← Nat.add_sub_of_le hj, pow_add, hd, zero_mul]
        rw [hxj, mul_zero]
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

end AdjointDerivationBounds

section GeneralCausalCutoff

variable {B : BoundedSystem.{u}}

/-- Automorphism covariance of `adOp`. -/
theorem aut_adOp (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (H X : B.Alg) :
    Φ (adOp H X) = adOp (Φ H) (Φ X) := by
  simp only [adOp_apply, map_sub, map_mul]

/-- Observables localized on orthogonal projections (`P * Q = 0`) have vanishing commutators at all
orders. -/
theorem adOp_pow_eq_zero_of_orthogonal_proj {P Q : B.Alg} (hP : IsProjection P) (hQ :
    IsProjection Q)
    (horth : P * Q = 0) {H X : B.Alg} (hH : H ∈ localizedSubalgebra P hP)
    (hX : X ∈ localizedSubalgebra Q hQ) (n : ℕ) :
    (adOp H ^ (n + 1)) X = 0 :=
  adOp_pow_eq_zero_of_commute (localizedSubalgebra_subset_algComplement hP hQ horth hH X hX).symm n

/-- Any self-adjoint Hamiltonian localized in `localizedSubalgebra P hP` leaves every observable in
an orthogonal `localizedSubalgebra Q hQ` (`P * Q = 0`) invariant. -/
theorem heisenbergEvol_eq_of_orthogonal_proj {P Q : B.Alg} (hP : IsProjection P) (hQ :
    IsProjection Q)
    (horth : P * Q = 0) {H X : B.Alg} (hH : IsSelfAdjoint H) (hHmem : H ∈ localizedSubalgebra P hP)
    (hXmem : X ∈ localizedSubalgebra Q hQ) (s : ℝ) :
    heisenbergEvol H hH s X = X :=
  heisenbergEvol_eq_of_commute hH
    (localizedSubalgebra_subset_algComplement hP hQ horth hHmem X hXmem).symm s

/-- Whenever `P * c ^ r * Q = 0`, every corner observable on `P` has zero `r`-step coupling to every
corner observable on `Q`. -/
theorem corner_mul_pow_mul_eq_zero_of_uncoupled {P Q c : B.Alg} {r : ℕ}
    (h0 : P * c ^ r * Q = 0) (x y : B.Alg) :
    (P * x * P) * c ^ r * (Q * y * Q) = 0 := by
  calc
    (P * x * P) * c ^ r * (Q * y * Q)
      = (P * x) * (P * c ^ r * Q) * (y * Q) := by simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- Whenever `P * c ^ r * Q = 0` for all `r < N`, the truncated propagator `dirPropagator c N z`
decouples `P` from `Q`. -/
theorem proj_mul_dirPropagator_eq_zero_of_uncoupled {P Q c : B.Alg} {N : ℕ}
    (h0 : ∀ r < N, P * c ^ r * Q = 0) (z : ℂ) :
    P * dirPropagator c N z * Q = 0 := by
  rw [dirPropagator_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, h0 r (Finset.mem_range.mp hr), smul_zero]

/-- For any nilpotent operator `c ^ d = 0` and projections `P, Q`, there is a unique minimal causal
step `s ≤ d` coupling `Q` to `P` (with `s = d` when `P * c ^ r * Q = 0` for all `r`). -/
theorem existsUnique_min_causal_step {P Q c : B.Alg} {d : ℕ} (hc : c ^ d = 0) :
    ∃! s : ℕ,
      (s = d ∧ ∀ r : ℕ, P * c ^ r * Q = 0) ∨
      (s < d ∧ P * c ^ s * Q ≠ 0 ∧ ∀ r < s, P * c ^ r * Q = 0) := by
  classical
  have hge0 : ∀ r : ℕ, d ≤ r → P * c ^ r * Q = 0 := fun r hr ↦ by
    have hpow : c ^ r = 0 := by
      rw [← Nat.add_sub_of_le hr, pow_add, hc, zero_mul]
    rw [hpow, mul_zero, zero_mul]
  by_cases h : ∃ r : ℕ, P * c ^ r * Q ≠ 0
  · let s : ℕ := Nat.find h
    have hs_spec : P * c ^ s * Q ≠ 0 := Nat.find_spec h
    have hs_min : ∀ r < s, P * c ^ r * Q = 0 := fun r hr ↦ not_not.mp (Nat.find_min h hr)
    have hs_lt : s < d := by
      by_contra hge
      exact hs_spec (hge0 s (by omega))
    refine ⟨s, Or.inr ⟨hs_lt, hs_spec, hs_min⟩, ?_⟩
    rintro s' (⟨_, hnone⟩ | ⟨_, hs', hmin'⟩)
    · exact absurd (hnone s) hs_spec
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hs' (hs_min s' hlt)
      · exact hs_spec (hmin' s hgt)
  · refine ⟨d, Or.inl ⟨rfl, fun r ↦ not_not.mp fun hr ↦ h ⟨r, hr⟩⟩, ?_⟩
    rintro s' (⟨rfl, _⟩ | ⟨_, hs', _⟩)
    · rfl
    · exact absurd ⟨s', hs'⟩ h

end GeneralCausalCutoff

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- For every `n ≥ 1`, `B` admits an orthogonal projection partition `P` of size `n` and a directed
nilpotent chain `C ∈ B.Dir` with commutator cutoff `(adOp C ^ (2 * n - 1)) X = 0` that couples cell
`i + r` to cell `i` at step `r` and vanishes on all off-step pairs. -/
theorem exists_causal_cutoff_chain (n : ℕ) (hn : 1 ≤ n) :
    ∃ (P : ℕ → B.Alg) (C : B.Alg),
      (∀ i < n, IsProjection (P i)) ∧
      (∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0) ∧
      ∑ i ∈ Finset.range n, P i = 1 ∧
      C ∈ B.Dir ∧ C ^ n = 0 ∧
      (∀ X : B.Alg, (adOp C ^ (2 * n - 1)) X = 0) ∧
      (∀ i < n, ∀ j < n, ∀ r : ℕ, 1 ≤ r → j ≠ i + r → P i * C ^ r * P j = 0) ∧
      (∀ i < n, ∀ r : ℕ, 1 ≤ r → i + r < n → P i * C ^ r * P (i + r) ≠ 0) := by
  rcases B.exists_k_fold_hierarchy n hn with ⟨_, V, _, hV1, hV2, hVsum, _, hdir, _⟩
  let v : ℕ → B.Alg := V 1
  have hv1 : ∀ i < n, star (v i) * v i = 1 := fun i hi ↦ hV1 1 i (by simpa using hi)
  have hv2 : ∀ i < n, ∀ j < n, i ≠ j → star (v i) * v j = 0 :=
    fun i hi j hj hne ↦ hV2 1 i (by simpa using hi) j (by simpa using hj) hne
  let P : ℕ → B.Alg := fun i ↦ v i * star (v i)
  let C : B.Alg := nilpotentChain v n
  have hP : ∀ i < n, IsProjection (P i) := fun i hi ↦
    ⟨by
      change (v i * star (v i)) * (v i * star (v i)) = v i * star (v i)
      calc
        (v i * star (v i)) * (v i * star (v i))
          = v i * (star (v i) * v i) * star (v i) := by simp only [mul_assoc]
        _ = v i * star (v i) := by rw [hv1 i hi, mul_one],
     by change star (v i * star (v i)) = v i * star (v i); rw [star_mul, star_star]⟩
  have horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0 := fun i hi j hj hne ↦ by
    change (v i * star (v i)) * (v j * star (v j)) = 0
    calc
      (v i * star (v i)) * (v j * star (v j))
        = v i * (star (v i) * v j) * star (v j) := by simp only [mul_assoc]
      _ = 0 := by rw [hv2 i hi j hj hne, mul_zero, zero_mul]
  have hsum : ∑ i ∈ Finset.range n, P i = 1 := by
    have h := hVsum 1
    simpa [P, v] using h
  have hC_dir : C ∈ B.Dir :=
    B.Dir.sum_mem fun i hi ↦
      hdir 1 i (by have := Finset.mem_range.mp hi; simpa using (by omega : i < n)) (i + 1)
        (by have := Finset.mem_range.mp hi; simpa using (by omega : i + 1 < n))
        (Nat.lt_succ_self i)
  have hC_nil : C ^ n = 0 := nilpotentChain_pow_nilpotent hn hv1 hv2
  refine ⟨P, C, hP, horth, hsum, hC_dir, hC_nil,
    fun X ↦ adOp_pow_eq_zero_of_pow_eq_zero hC_nil X,
    fun i hi j hj r hr hne ↦ proj_mul_nilpotentChain_pow_mul_proj_eq_zero hv1 hv2 hi hj hr hne, ?_⟩
  intro i hi r hr hir h0
  have hpow := nilpotentChain_pow hv1 hv2 hr (by omega)
  have hstep : P i * C ^ r * P (i + r) = v i * star (v (i + r)) := by
    change (v i * star (v i)) * (nilpotentChain v n ^ r) * (v (i + r) * star (v (i + r))) = _
    rw [hpow, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
    · calc
        v i * star (v i) * (v i * star (v (i + r))) * (v (i + r) * star (v (i + r)))
          = v i * (star (v i) * v i) * (star (v (i + r)) * v (i + r)) * star (v (i + r)) := by
              simp only [mul_assoc]
        _ = v i * star (v (i + r)) := by rw [hv1 i hi, hv1 (i + r) hir, mul_one, mul_one]
    · intro l hl hli
      have hl_lt : l < n - r := Finset.mem_range.mp hl
      calc
        v i * star (v i) * (v l * star (v (l + r))) * (v (i + r) * star (v (i + r)))
          = v i * (star (v i) * v l) * star (v (l + r)) * (v (i + r) * star (v (i + r))) := by
              simp only [mul_assoc]
        _ = 0 := by rw [hv2 i hi l (by omega) hli.symm, mul_zero, zero_mul, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hstep] at h0
  have h1 := congrArg (fun u : B.Alg ↦ star (v i) * u * v (i + r)) h0
  simp only [mul_zero, zero_mul] at h1
  have hl : star (v i) * (v i * star (v (i + r))) * v (i + r) = 1 := by
    calc
      star (v i) * (v i * star (v (i + r))) * v (i + r)
        = (star (v i) * v i) * (star (v (i + r)) * v (i + r)) := by simp only [mul_assoc]
      _ = 1 := by rw [hv1 i hi, hv1 (i + r) hir, mul_one]
  rw [hl] at h1
  exact one_ne_zero h1

end BoundedSystem
