module

public import BoundedSystem.Projections
public import BoundedSystem.CausalFiltration

/-!
This module develops algebraic causal complements (commutants), causal completions (bicommutants),
`k`-ary region projections, and projection-localized `StarSubalgebra`s:

- `algComplement S = Set.centralizer S` and `algCompletion S = (S')'`, with Galois closure
  properties and `*-automorphism` covariance.
- Region projections `kAryRegionProj k t m I` for finite cell sets `I : Finset ℕ`, forming an
  orthogonal Boolean algebra of projections inside `kAryCore k t` with weight
  `(I ∩ range (k^m)).card * k⁻ᵐ` in `k`-fold invariant states.
- Projection-localized causal-diamond subalgebras `localizedSubalgebra P hP`, with isotony,
  orthogonality-implies-commutativity (`algComplement`), and `*-automorphism` covariance.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section AlgebraicCausalComplement

variable {A : Type*} [Monoid A]

def algComplement (S : Set A) : Set A :=
  Set.centralizer S

def algCompletion (S : Set A) : Set A :=
  algComplement (algComplement S)

theorem subset_algCompletion (S : Set A) : S ⊆ algCompletion S := by
  intro x hx y hy
  exact (hy x hx).symm

theorem algComplement_antitone {S₁ S₂ : Set A} (h : S₁ ⊆ S₂) :
    algComplement S₂ ⊆ algComplement S₁ :=
  fun _ hx y hy ↦ hx y (h hy)

theorem algCompletion_mono {S₁ S₂ : Set A} (h : S₁ ⊆ S₂) :
    algCompletion S₁ ⊆ algCompletion S₂ :=
  algComplement_antitone (algComplement_antitone h)

@[simp]
theorem algComplement_algCompletion (S : Set A) :
    algComplement (algCompletion S) = algComplement S :=
  Set.Subset.antisymm (algComplement_antitone (subset_algCompletion S))
    (subset_algCompletion (algComplement S))

@[simp]
theorem algCompletion_algCompletion (S : Set A) :
    algCompletion (algCompletion S) = algCompletion S := by
  rw [algCompletion, algComplement_algCompletion]
  rfl

theorem commute_of_mem_algCompletion_of_mem_algComplement {S : Set A} {x y : A}
    (hx : x ∈ algCompletion S) (hy : y ∈ algComplement S) : Commute x y :=
  (hx y hy).symm

end AlgebraicCausalComplement

theorem algComplement_image_equiv {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (Φ : A ≃⋆ₐ[ℂ] A) (S : Set A) :
    algComplement (Φ '' S) = Φ '' (algComplement S) := by
  ext x
  constructor
  · intro hx
    refine ⟨Φ.symm x, fun y hy ↦ ?_, Φ.apply_symm_apply x⟩
    have h := hx (Φ y) ⟨y, hy, rfl⟩
    have h2 := congrArg Φ.symm h
    simpa [map_mul, Φ.symm_apply_apply] using h2
  · rintro ⟨y, hy, rfl⟩ z ⟨w, hw, rfl⟩
    rw [← map_mul, ← map_mul, hy w hw]

theorem algCompletion_image_equiv {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (Φ : A ≃⋆ₐ[ℂ] A) (S : Set A) :
    algCompletion (Φ '' S) = Φ '' (algCompletion S) := by
  rw [algCompletion, algComplement_image_equiv, algComplement_image_equiv]
  rfl

section GeneralLocalizedSubalgebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The unital `StarSubalgebra` of observables localized on an orthogonal projection `P`, consisting
of elements acting as a scalar multiple of `1 - P` on the complementary subspace on both sides. -/
def localizedSubalgebra (P : A) (hP : IsProjection P) : StarSubalgebra ℂ A where
  carrier := { a : A | ∃ c : ℂ, (1 - P) * a = c • (1 - P) ∧ a * (1 - P) = c • (1 - P) }
  mul_mem' := by
    rintro a b ⟨ca, hla, hra⟩ ⟨cb, hlb, hrb⟩
    refine ⟨ca * cb, ?_, ?_⟩
    · rw [← mul_assoc, hla, smul_mul_assoc, hlb, smul_smul]
    · rw [mul_assoc, hrb, mul_smul_comm, hra, smul_smul, mul_comm cb ca]
  one_mem' := ⟨1, by rw [mul_one, one_smul], by rw [one_mul, one_smul]⟩
  add_mem' := by
    rintro a b ⟨ca, hla, hra⟩ ⟨cb, hlb, hrb⟩
    exact ⟨ca + cb, by rw [mul_add, hla, hlb, add_smul], by rw [add_mul, hra, hrb, add_smul]⟩
  zero_mem' := ⟨0, by rw [mul_zero, zero_smul], by rw [zero_mul, zero_smul]⟩
  algebraMap_mem' c :=
    ⟨c, by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one],
      by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]⟩
  star_mem' := by
    rintro a ⟨c, hla, hra⟩
    have hPc : star (1 - P) = 1 - P := hP.complement.2.star_eq
    refine ⟨star c, ?_, ?_⟩
    · have h := congrArg star hra
      rwa [star_mul, star_smul, hPc] at h
    · have h := congrArg star hla
      rwa [star_mul, star_smul, hPc] at h

theorem self_mem_localizedSubalgebra {P : A} (hP : IsProjection P) :
    P ∈ localizedSubalgebra P hP :=
  ⟨0, by rw [hP.complement_mul, zero_smul], by rw [hP.mul_complement, zero_smul]⟩

theorem corner_mem_localizedSubalgebra {P : A} (hP : IsProjection P) (x : A) :
    P * x * P ∈ localizedSubalgebra P hP := by
  refine ⟨0, ?_, ?_⟩
  · rw [zero_smul, ← mul_assoc, ← mul_assoc, hP.complement_mul, zero_mul, zero_mul]
  · rw [zero_smul, mul_assoc, hP.mul_complement, mul_zero]

/-- Isotony of localized subalgebras under projection order `P * Q = P`. -/
theorem localizedSubalgebra_mono {P Q : A} (hP : IsProjection P) (hQ : IsProjection Q)
    (hPQ : P * Q = P) :
    localizedSubalgebra P hP ≤ localizedSubalgebra Q hQ := by
  have hQP : Q * P = P := by
    have h := congrArg star hPQ
    rwa [star_mul, hP.2.star_eq, hQ.2.star_eq] at h
  have hL : (1 - Q) * (1 - P) = 1 - Q := by
    calc
      (1 - Q) * (1 - P) = 1 - P - Q + Q * P := by noncomm_ring
      _ = 1 - P - Q + P := by rw [hQP]
      _ = 1 - Q := by abel
  have hR : (1 - P) * (1 - Q) = 1 - Q := by
    calc
      (1 - P) * (1 - Q) = 1 - Q - P + P * Q := by noncomm_ring
      _ = 1 - Q - P + P := by rw [hPQ]
      _ = 1 - Q := by abel
  rintro a ⟨c, hla, hra⟩
  refine ⟨c, ?_, ?_⟩
  · calc
      (1 - Q) * a = ((1 - Q) * (1 - P)) * a := by rw [hL]
      _ = (1 - Q) * ((1 - P) * a) := mul_assoc _ _ _
      _ = (1 - Q) * (c • (1 - P)) := by rw [hla]
      _ = c • ((1 - Q) * (1 - P)) := mul_smul_comm _ _ _
      _ = c • (1 - Q) := by rw [hL]
  · calc
      a * (1 - Q) = a * ((1 - P) * (1 - Q)) := by rw [hR]
      _ = (a * (1 - P)) * (1 - Q) := (mul_assoc _ _ _).symm
      _ = (c • (1 - P)) * (1 - Q) := by rw [hra]
      _ = c • ((1 - P) * (1 - Q)) := smul_mul_assoc _ _ _
      _ = c • (1 - Q) := by rw [hR]

/-- If `P * Q = 0`, every observable localized on `P` lies in the algebraic causal complement of the
subalgebra localized on `Q`. -/
theorem localizedSubalgebra_subset_algComplement {P Q : A}
    (hP : IsProjection P) (hQ : IsProjection Q) (hPQ : P * Q = 0) :
    (localizedSubalgebra P hP : Set A) ⊆ algComplement (localizedSubalgebra Q hQ : Set A) := by
  have hQP : Q * P = 0 := by
    have h := congrArg star hPQ
    rwa [star_mul, hP.2.star_eq, hQ.2.star_eq, star_zero] at h
  rintro a ⟨ca, hla, hra⟩ b ⟨cb, hlb, hrb⟩
  let a₀ : A := a - ca • (1 : A)
  let b₀ : A := b - cb • (1 : A)
  have ha : a = ca • (1 : A) + a₀ := by simp [a₀]
  have hb : b = cb • (1 : A) + b₀ := by simp [b₀]
  have haP : a₀ * P = a₀ := by
    have h : a₀ * (1 - P) = 0 := by
      rw [sub_mul, hra, smul_mul_assoc, one_mul, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have hPa : P * a₀ = a₀ := by
    have h : (1 - P) * a₀ = 0 := by
      rw [mul_sub, hla, mul_smul_comm, mul_one, sub_self]
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  have hbQ : b₀ * Q = b₀ := by
    have h : b₀ * (1 - Q) = 0 := by
      rw [sub_mul, hrb, smul_mul_assoc, one_mul, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have hQb : Q * b₀ = b₀ := by
    have h : (1 - Q) * b₀ = 0 := by
      rw [mul_sub, hlb, mul_smul_comm, mul_one, sub_self]
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  have hab0 : a₀ * b₀ = 0 := by
    calc
      a₀ * b₀ = (a₀ * P) * (Q * b₀) := by rw [haP, hQb]
      _ = a₀ * (P * Q) * b₀ := by simp only [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero, zero_mul]
  have hba0 : b₀ * a₀ = 0 := by
    calc
      b₀ * a₀ = (b₀ * Q) * (P * a₀) := by rw [hbQ, hPa]
      _ = b₀ * (Q * P) * a₀ := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero, zero_mul]
  calc
    b * a = (cb • (1 : A) + b₀) * (ca • (1 : A) + a₀) := by rw [← ha, ← hb]
    _ = (cb * ca) • (1 : A) + cb • a₀ + (ca • b₀ + b₀ * a₀) := by
          rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one,
            smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    _ = (ca * cb) • (1 : A) + ca • b₀ + (cb • a₀ + a₀ * b₀) := by
          rw [hba0, hab0, mul_comm cb ca]; abel
    _ = (ca • (1 : A) + a₀) * (cb • (1 : A) + b₀) := by
          rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one,
            smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    _ = a * b := by rw [← ha, ← hb]

theorem localizedSubalgebra_zero :
    localizedSubalgebra (0 : A) isProjection_zero = ⊥ := by
  apply le_antisymm
  · rintro a ⟨c, hla, _⟩
    rw [sub_zero, one_mul] at hla
    rw [hla, ← Algebra.algebraMap_eq_smul_one]
    exact (⊥ : StarSubalgebra ℂ A).algebraMap_mem' c
  · exact bot_le

theorem localizedSubalgebra_one :
    localizedSubalgebra (1 : A) isProjection_one = ⊤ := by
  apply top_unique
  intro a _
  exact ⟨0, by rw [sub_self, zero_mul, smul_zero], by rw [sub_self, mul_zero, smul_zero]⟩

theorem localizedSubalgebra_congr {P Q : A} (hP : IsProjection P) (hQ : IsProjection Q)
    (h : P = Q) : localizedSubalgebra P hP = localizedSubalgebra Q hQ := by
  subst h; rfl

theorem localizedSubalgebra_map_equiv (Φ : A ≃⋆ₐ[ℂ] A) {P : A} (hP : IsProjection P)
    (hFP : IsProjection (Φ P)) :
    (localizedSubalgebra P hP).map Φ.toStarAlgHom = localizedSubalgebra (Φ P) hFP := by
  ext x
  simp only [StarSubalgebra.mem_map]
  constructor
  · rintro ⟨a, ⟨c, hla, hra⟩, rfl⟩
    refine ⟨c, ?_, ?_⟩
    · have h := congrArg Φ hla
      simpa [map_mul, map_sub, map_one, map_smul] using h
    · have h := congrArg Φ hra
      simpa [map_mul, map_sub, map_one, map_smul] using h
  · rintro ⟨c, hlx, hrx⟩
    refine ⟨Φ.symm x, ⟨c, ?_, ?_⟩, Φ.apply_symm_apply x⟩
    · have h := congrArg Φ.symm hlx
      simpa [map_mul, map_sub, map_one, map_smul, Φ.symm_apply_apply] using h
    · have h := congrArg Φ.symm hrx
      simpa [map_mul, map_sub, map_one, map_smul, Φ.symm_apply_apply] using h

end GeneralLocalizedSubalgebra

section GeneralKAryRegions

variable {A : Type*} [CStarAlgebra A]

/-- Projection onto the `k`-ary cells `I ∩ range (k ^ m)` at resolution level `m`. -/
def kAryRegionProj (k : ℕ) (t : ℕ → A) (m : ℕ) (I : Finset ℕ) : A :=
  ∑ i ∈ I ∩ Finset.range (k ^ m), kAryProj k t m i

/-- Reversed cell index set at level `m` under `i ↦ k ^ m - 1 - i`. -/
def kAryFlipSet (k m : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (I ∩ Finset.range (k ^ m)).image (fun i ↦ k ^ m - 1 - i)

@[simp]
theorem kAryRegionProj_empty (k : ℕ) (t : ℕ → A) (m : ℕ) : kAryRegionProj k t m ∅ = 0 := by
  simp [kAryRegionProj]

theorem kAryRegionProj_singleton {k m i : ℕ} (t : ℕ → A) (hi : i < k ^ m) :
    kAryRegionProj k t m {i} = kAryProj k t m i := by
  unfold kAryRegionProj
  have h : ({i} : Finset ℕ) ∩ Finset.range (k ^ m) = {i} := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_range]
    constructor
    · exact fun hj ↦ hj.1
    · rintro rfl; exact ⟨rfl, hi⟩
  rw [h, Finset.sum_singleton]

theorem kAryRegionProj_range {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    kAryRegionProj k t m (Finset.range (k ^ m)) = 1 := by
  rw [kAryRegionProj, Finset.inter_self, kAryProj_sum ht]

theorem kAryRegionProj_mem_kAryCore (k : ℕ) (t : ℕ → A) (m : ℕ) (I : Finset ℕ) :
    kAryRegionProj k t m I ∈ kAryCore k t :=
  sum_mem fun i hi ↦
    kAryProj_mem_kAryCore k t m i (Finset.mem_range.mp (Finset.mem_inter.mp hi).2)

theorem star_kAryRegionProj {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) (I : Finset ℕ) :
    star (kAryRegionProj k t m I) = kAryRegionProj k t m I := by
  rw [kAryRegionProj, star_sum]
  exact Finset.sum_congr rfl fun i hi ↦
    (isProjection_kAryProj ht m i (Finset.mem_range.mp (Finset.mem_inter.mp hi).2)).2.star_eq

theorem kAryRegionProj_mul {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) (I J : Finset ℕ) :
    kAryRegionProj k t m I * kAryRegionProj k t m J = kAryRegionProj k t m (I ∩ J) := by
  unfold kAryRegionProj
  rw [Finset.sum_mul]
  trans (∑ i ∈ I ∩ Finset.range (k ^ m), if i ∈ J then kAryProj k t m i else 0)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < k ^ m := Finset.mem_range.mp (Finset.mem_inter.mp hi).2
    rw [Finset.mul_sum]
    by_cases hiJ : i ∈ J
    · rw [ite_eq_left hiJ, Finset.sum_eq_single i]
      · exact (isProjection_kAryProj ht m i hi_lt).1
      · intro j hj hne
        have hj_lt : j < k ^ m := Finset.mem_range.mp (Finset.mem_inter.mp hj).2
        exact kAryProj_mul_of_ne ht hi_lt hj_lt hne.symm
      · intro hnot
        exact absurd (Finset.mem_inter.mpr ⟨hiJ, Finset.mem_range.mpr hi_lt⟩) hnot
    · rw [ite_eq_right hiJ]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < k ^ m := Finset.mem_range.mp (Finset.mem_inter.mp hj).2
      have hjJ : j ∈ J := (Finset.mem_inter.mp hj).1
      exact kAryProj_mul_of_ne ht hi_lt hj_lt (fun h ↦ hiJ (h ▸ hjJ))
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto

theorem isProjection_kAryRegionProj {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m : ℕ) (I : Finset ℕ) : IsProjection (kAryRegionProj k t m I) :=
  ⟨by rw [kAryRegionProj_mul ht, Finset.inter_self], star_kAryRegionProj ht m I⟩

theorem kAryRegionProj_mul_of_subset {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m : ℕ) {I J : Finset ℕ} (h : I ⊆ J) :
    kAryRegionProj k t m I * kAryRegionProj k t m J = kAryRegionProj k t m I := by
  rw [kAryRegionProj_mul ht, Finset.inter_eq_left.mpr h]

theorem kAryRegionProj_mul_of_disjoint {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m : ℕ) {I J : Finset ℕ} (h : Disjoint I J) :
    kAryRegionProj k t m I * kAryRegionProj k t m J = 0 := by
  rw [kAryRegionProj_mul ht, Finset.disjoint_iff_inter_eq_empty.mp h, kAryRegionProj_empty]

end GeneralKAryRegions

section KAryRegionStates

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
/-- Expectation of a `k`-ary region projection in any `k`-fold invariant normalized state equals
its normalized cell count. -/
theorem kFold_kAryRegionProj {k : ℕ} {t : ℕ → A} {ω : A →ₚ[ℂ] ℂ}
    (ht : IsCuntzTuple k t) (h1 : ω 1 = 1) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    (m : ℕ) (I : Finset ℕ) :
    ω (kAryRegionProj k t m I) = ((I ∩ Finset.range (k ^ m)).card : ℂ) * ((k : ℂ) ^ m)⁻¹ := by
  rw [kAryRegionProj, map_sum]
  have hterm : ∀ i ∈ I ∩ Finset.range (k ^ m), ω (kAryProj k t m i) = ((k : ℂ) ^ m)⁻¹ :=
    fun i hi ↦ kFold_kAryProj ht h1 hω m i (Finset.mem_range.mp (Finset.mem_inter.mp hi).2)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

end KAryRegionStates

namespace BoundedSystem

variable {B : BoundedSystem.{u}} {s₁ s₂ : B.Alg}

theorem signAut_kAryRegionProj_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂)
    (m : ℕ) (I : Finset ℕ) :
    B.signAut (kAryRegionProj 2 (pairTuple s₁ s₂) m I) =
      kAryRegionProj 2 (pairTuple s₁ s₂) m I :=
  signAut_eq_self_of_mem_kAryCore_pairTuple hs
    (kAryRegionProj_mem_kAryCore 2 (pairTuple s₁ s₂) m I)

theorem flipAut_kAryRegionProj_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂)
    (m : ℕ) (I : Finset ℕ) :
    B.flipAut (kAryRegionProj 2 (pairTuple s₁ s₂) m I) =
      kAryRegionProj 2 (pairTuple s₁ s₂) m (kAryFlipSet 2 m I) := by
  unfold kAryRegionProj kAryFlipSet
  have hsub : (I ∩ Finset.range (2 ^ m)).image (fun i ↦ 2 ^ m - 1 - i) ∩ Finset.range (2 ^ m) =
      (I ∩ Finset.range (2 ^ m)).image (fun i ↦ 2 ^ m - 1 - i) := by
    refine Finset.inter_eq_left.mpr ?_
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi_lt : i < 2 ^ m := Finset.mem_range.mp (Finset.mem_inter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  rw [hsub, map_sum, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact flipAut_kAryProj_pairTuple hs m i (Finset.mem_range.mp (Finset.mem_inter.mp hi).2)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ < 2 ^ m := Finset.mem_range.mp (Finset.mem_inter.mp hi₁).2
    have h2 : i₂ < 2 ^ m := Finset.mem_range.mp (Finset.mem_inter.mp hi₂).2
    dsimp only at heq
    omega

end BoundedSystem
