module

public import BoundedSystem.FiniteOperators
public import Mathlib.Algebra.Ring.GeomSum

/-!
This module constructs the uniform `n`-node causal chain `chainModel n : BoundedSystem.{0}` for
every `n ≥ 1` on `FinOp n`, proving non-vacuity of Axioms 1–5 at arbitrary causal depth:

- `chainOp n`: the uniform forward shift `∑_{i+1 < n} E_{i, i+1}` on `ℂⁿ`.
- `chainModel n`: satisfies all `BoundedSystem` axioms (`flipAut` via index reversal, `signAut`
  via alternating signs, `uniform_scale`, `power_scaled_partial_isometry`, `trivial_center`,
  `generated`, and `acyclic`).
- `chainModel_causalDepth`: `(chainModel n).causalDepth = n` for every `n ≥ 1`, yielding explicit
  nontrivial witnesses at `n = 2` (`qubitModel`), `n = 5` (`chain5Model`), and `n = 6`
  (`chain6Model`).
-/

@[expose] public section

open scoped ComplexOrder

namespace BoundedSystem

/-- Uniform `n`-node forward shift `J_n = ∑_{i+1 < n} E_{i, i+1}` in `FinOp n`. -/
noncomputable def chainOp (n : ℕ) : FinOp n :=
  ∑ i : Fin n, if h : i.val + 1 < n then matUnit n i ⟨i.val + 1, h⟩ else 0

theorem chainOp_basis (n : ℕ) (k : Fin n) :
    chainOp n (stdBasis n k) =
      if h : 0 < k.val then stdBasis n ⟨k.val - 1, by omega⟩ else 0 := by
  rw [chainOp]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  by_cases hk : 0 < k.val
  · simp only [hk, ↓reduceDIte]
    let i0 : Fin n := ⟨k.val - 1, by omega⟩
    rw [Finset.sum_eq_single i0]
    · have hi0 : i0.val + 1 < n := by simp only [i0]; omega
      simp only [hi0, ↓reduceDIte, matUnit_basis]
      have heq : (⟨i0.val + 1, hi0⟩ : Fin n) = k := by
        ext
        simp only [i0]
        omega
      simp [heq, i0]
    · intro i _ hne
      split_ifs with hi
      · rw [matUnit_basis]
        have hne' : (⟨i.val + 1, hi⟩ : Fin n) ≠ k := by
          intro heq
          apply hne
          ext
          have := congrArg Fin.val heq
          simp only [i0] at this ⊢
          omega
        simp [hne']
      · rfl
    · intro hmem
      exact absurd (Finset.mem_univ i0) hmem
  · simp only [hk, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · rw [matUnit_basis]
      have hne' : (⟨i.val + 1, hi⟩ : Fin n) ≠ k := by
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      simp [hne']
    · rfl

theorem chainOp_pow_basis (n m : ℕ) (k : Fin n) :
    (chainOp n ^ m) (stdBasis n k) =
      if h : m ≤ k.val then stdBasis n ⟨k.val - m, by omega⟩ else 0 := by
  induction m generalizing k with
  | zero =>
      simp
  | succ m ih =>
      rw [pow_succ]
      change (chainOp n ^ m) (chainOp n (stdBasis n k)) = _
      rw [chainOp_basis]
      by_cases hk : 0 < k.val
      · simp only [hk, ↓reduceDIte]
        rw [ih ⟨k.val - 1, by omega⟩]
        by_cases hm : m + 1 ≤ k.val
        · have hm' : m ≤ k.val - 1 := by omega
          simp only [hm, hm', ↓reduceDIte]
          congr 1
          ext
          dsimp
          omega
        · have hm' : ¬ m ≤ k.val - 1 := by omega
          simp [hm, hm']
      · have hm : ¬ m + 1 ≤ k.val := by omega
        simp [hk, hm]

theorem star_chainOp_basis (n : ℕ) (k : Fin n) :
    star (chainOp n) (stdBasis n k) =
      if h : k.val + 1 < n then stdBasis n ⟨k.val + 1, h⟩ else 0 := by
  rw [chainOp, star_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · split_ifs with hk
    · rw [star_matUnit, matUnit_basis]
      simp
    · simp
  · intro i _ hne
    split_ifs with hi
    · rw [star_matUnit, matUnit_basis]
      simp [hne]
    · simp
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

theorem star_chainOp_pow_basis (n m : ℕ) (k : Fin n) :
    (star (chainOp n) ^ m) (stdBasis n k) =
      if h : k.val + m < n then stdBasis n ⟨k.val + m, h⟩ else 0 := by
  induction m generalizing k with
  | zero =>
      simp
  | succ m ih =>
      rw [pow_succ]
      change (star (chainOp n) ^ m) (star (chainOp n) (stdBasis n k)) = _
      rw [star_chainOp_basis]
      by_cases hk : k.val + 1 < n
      · simp only [hk, ↓reduceDIte]
        rw [ih ⟨k.val + 1, hk⟩]
        by_cases hm : k.val + (m + 1) < n
        · have hm' : k.val + 1 + m < n := by omega
          simp only [hm, hm', ↓reduceDIte]
          congr 1
          ext
          dsimp
          omega
        · have hm' : ¬ k.val + 1 + m < n := by omega
          simp [hm, hm']
      · have hm : ¬ k.val + (m + 1) < n := by omega
        simp [hk, hm]

theorem chainOp_pow_eq_zero (n : ℕ) : chainOp n ^ n = 0 := by
  apply finOp_ext_basis
  intro k
  rw [chainOp_pow_basis]
  have h : ¬ n ≤ k.val := by omega
  simp [h]

theorem chainOp_pow_ne_zero {n m : ℕ} (hm : m < n) : chainOp n ^ m ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : FinOp n ↦ f (stdBasis n ⟨m, hm⟩)) h
  rw [chainOp_pow_basis] at h1
  simp only [le_refl, ↓reduceDIte, zero_apply] at h1
  exact stdBasis_ne_zero n ⟨m - m, by omega⟩ h1

theorem chainOp_pow_partial_isometry (n m : ℕ) :
    chainOp n ^ m * star (chainOp n ^ m) * chainOp n ^ m = chainOp n ^ m := by
  apply finOp_ext_basis
  intro k
  rw [star_pow]
  change (chainOp n ^ m) ((star (chainOp n) ^ m) ((chainOp n ^ m) (stdBasis n k))) =
    (chainOp n ^ m) (stdBasis n k)
  rw [chainOp_pow_basis]
  split_ifs with hk
  · rw [star_chainOp_pow_basis]
    have hlt : k.val - m + m < n := by omega
    simp only [hlt, ↓reduceDIte]
    have heq : (⟨k.val - m + m, hlt⟩ : Fin n) = k := by ext; dsimp; omega
    rw [heq, chainOp_pow_basis]
    simp [hk]
  · simp

theorem norm_chainOp_pow {n m : ℕ} (hm : m < n) : ‖chainOp n ^ m‖ = 1 :=
  norm_eq_one_of_partial_isometry (chainOp_pow_partial_isometry n m) (chainOp_pow_ne_zero hm)

/-- Index-reversal unitary involution `U_T : e_k ↦ e_{n-1-k}`. -/
noncomputable def revUnitary (n : ℕ) : FinOp n :=
  ∑ i : Fin n, matUnit n i.rev i

theorem revUnitary_basis (n : ℕ) (k : Fin n) :
    revUnitary n (stdBasis n k) = stdBasis n k.rev := by
  rw [revUnitary]
  simp only [FunLike.coe_sum, Finset.sum_apply, matUnit_basis]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hne
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem revUnitary_mul_self (n : ℕ) : revUnitary n * revUnitary n = 1 := by
  apply finOp_ext_basis
  intro k
  change revUnitary n (revUnitary n (stdBasis n k)) = stdBasis n k
  rw [revUnitary_basis, revUnitary_basis, Fin.rev_rev]

theorem star_revUnitary (n : ℕ) : star (revUnitary n) = revUnitary n := by
  apply finOp_ext_basis
  intro k
  rw [revUnitary, star_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, star_matUnit, matUnit_basis]
  rw [Finset.sum_eq_single k.rev]
  · simp
  · intro i _ hne
    have hne' : i.rev ≠ k := by
      intro heq
      apply hne
      rw [← heq, Fin.rev_rev]
    simp [hne']
  · intro hk
    exact absurd (Finset.mem_univ k.rev) hk

theorem revUnitary_conj_chainOp (n : ℕ) :
    revUnitary n * chainOp n * revUnitary n = star (chainOp n) := by
  apply finOp_ext_basis
  intro k
  change revUnitary n (chainOp n (revUnitary n (stdBasis n k))) = star (chainOp n) (stdBasis n k)
  rw [revUnitary_basis, chainOp_basis, star_chainOp_basis]
  by_cases hk : k.val + 1 < n
  · have hrev : 0 < k.rev.val := by simp [Fin.val_rev]; omega
    simp only [hk, hrev, ↓reduceDIte]
    rw [revUnitary_basis]
    congr 1
    ext
    simp [Fin.val_rev]
    omega
  · have hrev : ¬ 0 < k.rev.val := by simp [Fin.val_rev]; omega
    simp [hk]

/-- Alternating-sign unitary involution `U_C : e_k ↦ (-1)^k • e_k`. -/
noncomputable def signUnitary (n : ℕ) : FinOp n :=
  ∑ i : Fin n, ((-1 : ℂ) ^ i.val) • matUnit n i i

theorem signUnitary_basis (n : ℕ) (k : Fin n) :
    signUnitary n (stdBasis n k) = ((-1 : ℂ) ^ k.val) • stdBasis n k := by
  rw [signUnitary]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, matUnit_basis]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hne
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem signUnitary_mul_self (n : ℕ) : signUnitary n * signUnitary n = 1 := by
  apply finOp_ext_basis
  intro k
  change signUnitary n (signUnitary n (stdBasis n k)) = stdBasis n k
  rw [signUnitary_basis, map_smul, signUnitary_basis, smul_smul, ← mul_pow]
  simp

theorem star_signUnitary (n : ℕ) : star (signUnitary n) = signUnitary n := by
  rw [signUnitary, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_smul, star_matUnit, star_pow]
  simp

theorem signUnitary_conj_chainOp (n : ℕ) :
    signUnitary n * chainOp n * signUnitary n = -chainOp n := by
  apply finOp_ext_basis
  intro k
  change signUnitary n (chainOp n (signUnitary n (stdBasis n k))) = -(chainOp n (stdBasis n k))
  rw [signUnitary_basis, map_smul, chainOp_basis]
  by_cases hk : 0 < k.val
  · simp only [hk, ↓reduceDIte]
    rw [map_smul, signUnitary_basis, smul_smul, ← pow_add]
    have hadd : k.val + (k.val - 1) = 2 * (k.val - 1) + 1 := by omega
    rw [hadd, pow_succ, pow_mul]
    simp
  · simp [hk]

/-- Every matrix unit `E_{ij}` is generated as `(J_n*)^i * J_n^(n-1) * (J_n*)^(n-1-j)`. -/
theorem matUnit_eq_chainOp_word {n : ℕ} [NeZero n] (i j : Fin n) :
    matUnit n i j =
      star (chainOp n) ^ i.val * chainOp n ^ (n - 1) * star (chainOp n) ^ (n - 1 - j.val) := by
  apply finOp_ext_basis
  intro k
  change matUnit n i j (stdBasis n k) =
    (star (chainOp n) ^ i.val)
      ((chainOp n ^ (n - 1)) ((star (chainOp n) ^ (n - 1 - j.val)) (stdBasis n k)))
  rw [matUnit_basis, star_chainOp_pow_basis]
  by_cases hjk : j = k
  · subst hjk
    have h1 : j.val + (n - 1 - j.val) < n := by omega
    simp only [↓reduceIte, h1, ↓reduceDIte]
    rw [chainOp_pow_basis]
    have h2 : n - 1 ≤ j.val + (n - 1 - j.val) := by omega
    simp only [h2, ↓reduceDIte]
    rw [star_chainOp_pow_basis]
    have h3 : j.val + (n - 1 - j.val) - (n - 1) + i.val < n := by omega
    simp only [h3, ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega
  · simp only [hjk, ↓reduceIte]
    by_cases h1 : k.val + (n - 1 - j.val) < n
    · simp only [h1, ↓reduceDIte]
      rw [chainOp_pow_basis]
      have h2 : ¬ n - 1 ≤ k.val + (n - 1 - j.val) := by
        intro hle
        apply hjk
        ext
        omega
      simp [h2]
    · simp [h1]

/-- `chainOp n` generates all of `FinOp n` as a unital C⋆-algebra. -/
theorem elemental_chainOp_eq_top (n : ℕ) [NeZero n] :
    StarAlgebra.elemental ℂ (chainOp n) = ⊤ := by
  apply top_unique
  intro T _
  rw [finOp_eq_sum_matUnit T]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦
    (StarAlgebra.elemental ℂ (chainOp n)).smul_mem ?_ _
  rw [matUnit_eq_chainOp_word i j]
  have hmem : chainOp n ∈ StarAlgebra.elemental ℂ (chainOp n) :=
    StarAlgebra.elemental.self_mem ℂ (chainOp n)
  have hstar : star (chainOp n) ∈ StarAlgebra.elemental ℂ (chainOp n) :=
    star_mem hmem
  exact mul_mem (mul_mem (pow_mem hstar i.val) (pow_mem hmem (n - 1)))
    (pow_mem hstar (n - 1 - j.val))

/-- The uniform `n`-node causal chain `BoundedSystem` on `FinOp n` for every `n ≥ 1`. -/
noncomputable def chainModel (n : ℕ) [NeZero n] : BoundedSystem.{0} where
  Alg := FinOp n
  cstar := inferInstance
  partialOrder := CStarAlgebra.spectralOrder (FinOp n)
  starOrdered := CStarAlgebra.spectralOrderedRing (FinOp n)
  nontrivial := finOp_nontrivial n
  fwd := chainOp n
  flipAut := conjStarAlgEquiv (revUnitary n) (revUnitary_mul_self n) (star_revUnitary n)
  flipAut_involutive x := by
    change revUnitary n * (revUnitary n * x * revUnitary n) * revUnitary n = x
    calc
      revUnitary n * (revUnitary n * x * revUnitary n) * revUnitary n
        = (revUnitary n * revUnitary n) * x * (revUnitary n * revUnitary n) := by
            simp only [mul_assoc]
      _ = x := by rw [revUnitary_mul_self, one_mul, mul_one]
  flipAut_fwd := revUnitary_conj_chainOp n
  signAut := conjStarAlgEquiv (signUnitary n) (signUnitary_mul_self n) (star_signUnitary n)
  signAut_involutive x := by
    change signUnitary n * (signUnitary n * x * signUnitary n) * signUnitary n = x
    calc
      signUnitary n * (signUnitary n * x * signUnitary n) * signUnitary n
        = (signUnitary n * signUnitary n) * x * (signUnitary n * signUnitary n) := by
            simp only [mul_assoc]
      _ = x := by rw [signUnitary_mul_self, one_mul, mul_one]
  signAut_fwd := signUnitary_conj_chainOp n
  uniform_scale := ⟨1, zero_lt_one, fun k hk ↦ by
    have hlt : k < n := by
      by_contra hge
      push Not at hge
      have hadd : n + (k - n) = k := Nat.add_sub_of_le hge
      apply hk
      rw [← hadd, pow_add, chainOp_pow_eq_zero, zero_mul]
    rw [norm_chainOp_pow hlt, one_pow]⟩
  power_scaled_partial_isometry k := by
    by_cases hlt : k < n
    · rw [norm_chainOp_pow hlt, chainOp_pow_partial_isometry]
      simp
    · push Not at hlt
      have hadd : n + (k - n) = k := Nat.add_sub_of_le hlt
      have h0 : chainOp n ^ k = 0 := by rw [← hadd, pow_add, chainOp_pow_eq_zero, zero_mul]
      rw [h0]
      simp
  trivial_center := finOp_trivial_center
  generated := elemental_chainOp_eq_top n
  acyclic z := by
    let inv : FinOp n := ∑ k ∈ Finset.range n, (z • chainOp n) ^ k
    have hnil : (z • chainOp n) ^ n = 0 := by rw [smul_pow, chainOp_pow_eq_zero, smul_zero]
    have h1 : (1 - z • chainOp n) * inv = 1 := by
      have h := mul_neg_geom_sum (z • chainOp n) n
      rwa [hnil, sub_zero] at h
    have h2 : inv * (1 - z • chainOp n) = 1 := by
      have h := geom_sum_mul_neg (z • chainOp n) n
      rwa [hnil, sub_zero] at h
    exact ⟨⟨1 - z • chainOp n, inv, h1, h2⟩, rfl⟩

/-- Exact causal depth of `chainModel n`: `(chainModel n).causalDepth = n`. -/
theorem chainModel_causalDepth (n : ℕ) [NeZero n] : (chainModel n).causalDepth = n := by
  apply le_antisymm
  · have h0 : (chainModel n).fwd ^ n = 0 := chainOp_pow_eq_zero n
    exact @Nat.find_min' (fun d ↦ (chainModel n).fwd ^ d = 0) (Classical.decPred _)
      (chainModel n).isNilpotent_fwd n h0
  · by_contra hlt
    push Not at hlt
    have h0 : chainOp n ^ (chainModel n).causalDepth = 0 := (chainModel n).fwd_pow_causalDepth
    exact chainOp_pow_ne_zero hlt h0

theorem chainModel_fwd_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (chainModel n).fwd ≠ 0 := by
  have h1 : 1 < n := by omega
  have h := chainOp_pow_ne_zero h1
  rw [pow_one] at h
  exact h

/-- Concrete 2-node qubit `BoundedSystem` (`causalDepth = 2`). -/
noncomputable abbrev qubitModel : BoundedSystem.{0} := chainModel 2

/-- Concrete 5-node `BoundedSystem` (`causalDepth = 5`). -/
noncomputable abbrev chain5Model : BoundedSystem.{0} := chainModel 5

/-- Concrete 6-node `BoundedSystem` (`causalDepth = 6`). -/
noncomputable abbrev chain6Model : BoundedSystem.{0} := chainModel 6

theorem qubitModel_causalDepth : qubitModel.causalDepth = 2 := chainModel_causalDepth 2
theorem chain5Model_causalDepth : chain5Model.causalDepth = 5 := chainModel_causalDepth 5
theorem chain6Model_causalDepth : chain6Model.causalDepth = 6 := chainModel_causalDepth 6

end BoundedSystem
