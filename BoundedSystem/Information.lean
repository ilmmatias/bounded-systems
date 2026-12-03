module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet

/-!
This module develops compressed Heisenberg channels, two-Kraus decompositions, decoherence defects,
and `k`-ary pinching channels:

- Compressed Heisenberg map `compressedHeisenberg P U X = P * (star U * X * U) * P`, its two-Kraus
  decomposition for observables commuting with `P`, and positive decoherence defect.
- Specialization to `kAryNet ht m` observables.
- Unital, positive, idempotent level-`m` pinching channel
  `kAryPinch k t m x = ∑ i < k^m, P_{m,i} * x * P_{m,i}` fixing the commutant of the level-`m`
  slices, preserving states whose centralizer contains those slices, annihilating positive powers
  of `kAryChain k t m`, and collapsing `nilpotentPropagator (z • kAryChain k t m) N` to `1`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section KrausAndDecoherence

variable {A : Type*} [Ring A] [StarRing A]

def compressedHeisenberg (P U X : A) : A :=
  P * (star U * X * U) * P

theorem compressedHeisenberg_two_kraus {P U X : A} (hP : IsProjection P) (hcomm : Commute P X) :
    compressedHeisenberg P U X =
      star (P * U * P) * X * (P * U * P) +
        star ((1 - P) * U * P) * X * ((1 - P) * U * P) := by
  have hPc := hP.complement
  have h1 : star (P * U * P) * X * (P * U * P) = P * star U * (P * X) * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc P X, hcomm.eq, mul_assoc X P (P * (U * P)), ← mul_assoc P P, hP.1,
        ← mul_assoc X P, ← hcomm.eq, mul_assoc]
  have h2 : star ((1 - P) * U * P) * X * ((1 - P) * U * P) =
      P * star U * ((1 - P) * X) * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq, hPc.2.star_eq]
    have hcommc : Commute (1 - P) X := (Commute.one_left X).sub_left hcomm
    simp only [mul_assoc]
    rw [← mul_assoc (1 - P) X, hcommc.eq, mul_assoc X (1 - P) ((1 - P) * (U * P)),
        ← mul_assoc (1 - P) (1 - P), hPc.1, ← mul_assoc X (1 - P), ← hcommc.eq, mul_assoc]
  rw [h1, h2, compressedHeisenberg]
  noncomm_ring

theorem compressedHeisenberg_decoherence_defect {P U X : A}
    (hP : IsProjection P) (hU : U * star U = 1) :
    compressedHeisenberg P U (star X * X) -
        star (compressedHeisenberg P U X) * compressedHeisenberg P U X =
      star ((1 - P) * star U * X * U * P) * ((1 - P) * star U * X * U * P) := by
  have hPc := hP.complement
  have hlhs1 : compressedHeisenberg P U (star X * X) =
      P * star U * star X * (U * star U) * X * U * P := by
    rw [hU, mul_one, compressedHeisenberg]
    simp only [mul_assoc]
  have hlhs2 : star (compressedHeisenberg P U X) * compressedHeisenberg P U X =
      P * star U * star X * U * P * star U * X * U * P := by
    rw [compressedHeisenberg, star_mul, star_mul, star_mul, star_mul, star_star, hP.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc P P, hP.1]
  have hrhs : star ((1 - P) * star U * X * U * P) * ((1 - P) * star U * X * U * P) =
      P * star U * star X * U * (1 - P) * star U * X * U * P := by
    rw [star_mul, star_mul, star_mul, star_mul, star_star, hP.2.star_eq, hPc.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc (1 - P) (1 - P), hPc.1]
  rw [hlhs1, hlhs2, hrhs]
  noncomm_ring

theorem compressedHeisenberg_decoherence_zero_of_commute {P U X : A}
    (hP : IsProjection P) (hU1 : U * star U = 1) (hU2 : star U * U = 1)
    (hPU : Commute P U) (hPX : Commute P X) :
    compressedHeisenberg P U (star X * X) -
      star (compressedHeisenberg P U X) * compressedHeisenberg P U X = 0 := by
  rw [compressedHeisenberg_decoherence_defect hP hU1]
  have hPsU : P * star U = star U * P := by
    calc
      P * star U = (star U * U) * P * star U := by rw [hU2, one_mul]
      _ = star U * (U * P) * star U := by simp only [mul_assoc]
      _ = star U * (P * U) * star U := by rw [hPU.eq]
      _ = star U * P * (U * star U) := by simp only [mul_assoc]
      _ = star U * P := by rw [hU1, mul_one]
  have hcU : (1 - P) * star U = star U * (1 - P) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hPsU]
  have hcX : (1 - P) * X = X * (1 - P) := ((Commute.one_left X).sub_left hPX).eq
  have hU' : (1 - P) * U = U * (1 - P) := ((Commute.one_left U).sub_left hPU).eq
  have hD : (1 - P) * star U * X * U * P = 0 := by
    calc
      (1 - P) * star U * X * U * P
        = star U * ((1 - P) * X) * U * P := by rw [hcU]; simp only [mul_assoc]
      _ = star U * X * ((1 - P) * U) * P := by rw [hcX]; simp only [mul_assoc]
      _ = star U * X * U * ((1 - P) * P) := by rw [hU']; simp only [mul_assoc]
      _ = 0 := by rw [hP.complement_mul, mul_zero]
  rw [hD, star_zero, zero_mul]

theorem monotone_of_nonneg_star_mul_self_end {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [StarOrderedRing A] [Module ℂ A] (f : A →ₗ[ℂ] A)
    (hpos : ∀ s : A, (0 : A) ≤ f (star s * s)) : Monotone f := by
  intro x y hxy
  rw [StarOrderedRing.le_iff] at hxy
  rcases hxy with ⟨p, hp, rfl⟩
  rw [map_add]
  have hfp : (0 : A) ≤ f p := by
    have hmem : ∀ z ∈ AddSubmonoid.closure (Set.range fun s : A ↦ star s * s),
        (0 : A) ≤ f z := by
      intro z hz
      induction hz using AddSubmonoid.closure_induction with
      | mem _ hs =>
        rcases hs with ⟨s, rfl⟩
        exact hpos s
      | zero =>
        rw [map_zero]
      | add _ _ _ _ ha hb =>
        rw [map_add]
        exact add_nonneg ha hb
    exact hmem p hp
  exact le_add_of_nonneg_right hfp

theorem commute_of_mem_localizedSubalgebra [Algebra ℂ A] [StarModule ℂ A]
    {P : A} (hP : IsProjection P) {x : A} (hx : x ∈ localizedSubalgebra P hP) :
    Commute P x := by
  rcases hx with ⟨c, hla, hra⟩
  have hl : x - P * x = c • (1 - P) := by rw [← hla, sub_mul, one_mul]
  have hr : x - x * P = c • (1 - P) := by rw [← hra, mul_sub, mul_one]
  exact sub_right_inj.mp (hl.trans hr.symm)

end KrausAndDecoherence

section KAryPinching

variable {A : Type*} [CStarAlgebra A]

theorem kAryRegion_two_kraus {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) (I : Finset ℕ)
    (U : A) {X : A} (hX : X ∈ (kAryNet ht m).region I) :
    compressedHeisenberg (kAryRegionProj k t m I) U X =
      star (kAryRegionProj k t m I * U * kAryRegionProj k t m I) * X *
          (kAryRegionProj k t m I * U * kAryRegionProj k t m I) +
        star ((1 - kAryRegionProj k t m I) * U * kAryRegionProj k t m I) * X *
          ((1 - kAryRegionProj k t m I) * U * kAryRegionProj k t m I) :=
  compressedHeisenberg_two_kraus (isProjection_kAryRegionProj ht m I)
    (commute_of_mem_localizedSubalgebra (isProjection_kAryRegionProj ht m I) hX)

/-- Level-`m` `k`-ary pinching channel `E_m(x) = ∑ i < k^m, P_{m,i} * x * P_{m,i}`. -/
def kAryPinch (k : ℕ) (t : ℕ → A) (m : ℕ) (x : A) : A :=
  ∑ i ∈ Finset.range (k ^ m), kAryProj k t m i * x * kAryProj k t m i

@[simp]
theorem kAryPinch_zero (k : ℕ) (t : ℕ → A) (m : ℕ) : kAryPinch k t m 0 = 0 := by
  simp [kAryPinch]

theorem kAryPinch_one {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    kAryPinch k t m 1 = 1 := by
  unfold kAryPinch
  have hterm : ∀ i ∈ Finset.range (k ^ m),
      kAryProj k t m i * (1 : A) * kAryProj k t m i = kAryProj k t m i := fun i hi ↦ by
    rw [mul_one, (isProjection_kAryProj ht m i (Finset.mem_range.mp hi)).1]
  rw [Finset.sum_congr rfl hterm, kAryProj_sum ht]

theorem kAryPinch_add (k : ℕ) (t : ℕ → A) (m : ℕ) (x y : A) :
    kAryPinch k t m (x + y) = kAryPinch k t m x + kAryPinch k t m y := by
  unfold kAryPinch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_add, add_mul]

theorem kAryPinch_smul (k : ℕ) (t : ℕ → A) (m : ℕ) (c : ℂ) (x : A) :
    kAryPinch k t m (c • x) = c • kAryPinch k t m x := by
  unfold kAryPinch
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc]

theorem kAryPinch_star {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) (x : A) :
    kAryPinch k t m (star x) = star (kAryPinch k t m x) := by
  unfold kAryPinch
  rw [star_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [star_mul, star_mul,
    (isProjection_kAryProj ht m i (Finset.mem_range.mp hi)).2.star_eq, mul_assoc]

theorem isSelfAdjoint_kAryPinch {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) {m : ℕ} {x : A}
    (hx : IsSelfAdjoint x) : IsSelfAdjoint (kAryPinch k t m x) := by
  change star (kAryPinch k t m x) = kAryPinch k t m x
  rw [← kAryPinch_star ht, hx.star_eq]

theorem kAryPinch_mem_kAryCore {k m : ℕ} {t : ℕ → A} {x : A} (hx : x ∈ kAryCore k t) :
    kAryPinch k t m x ∈ kAryCore k t :=
  sum_mem fun i hi ↦
    mul_mem (mul_mem (kAryProj_mem_kAryCore k t m i (Finset.mem_range.mp hi)) hx)
      (kAryProj_mem_kAryCore k t m i (Finset.mem_range.mp hi))

theorem kAryProj_mul_kAryPinch {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) {m i : ℕ}
    (hi : i < k ^ m) (x : A) :
    kAryProj k t m i * kAryPinch k t m x = kAryProj k t m i * x * kAryProj k t m i := by
  unfold kAryPinch
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, (isProjection_kAryProj ht m i hi).1]
  · intro j hj hne
    rw [← mul_assoc, ← mul_assoc,
      kAryProj_mul_of_ne ht hi (Finset.mem_range.mp hj) hne.symm, zero_mul, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

theorem kAryPinch_mul_kAryProj {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) {m i : ℕ}
    (hi : i < k ^ m) (x : A) :
    kAryPinch k t m x * kAryProj k t m i = kAryProj k t m i * x * kAryProj k t m i := by
  unfold kAryPinch
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [mul_assoc, (isProjection_kAryProj ht m i hi).1]
  · intro j hj hne
    rw [mul_assoc, kAryProj_mul_of_ne ht (Finset.mem_range.mp hj) hi hne, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

theorem commute_kAryProj_kAryPinch {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) {m i : ℕ}
    (hi : i < k ^ m) (x : A) :
    Commute (kAryProj k t m i) (kAryPinch k t m x) := by
  rw [Commute, SemiconjBy, kAryProj_mul_kAryPinch ht hi, kAryPinch_mul_kAryProj ht hi]

theorem kAryPinch_idem {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) (x : A) :
    kAryPinch k t m (kAryPinch k t m x) = kAryPinch k t m x := by
  change ∑ i ∈ Finset.range (k ^ m), kAryProj k t m i * kAryPinch k t m x * kAryProj k t m i =
    ∑ i ∈ Finset.range (k ^ m), kAryProj k t m i * x * kAryProj k t m i
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [kAryProj_mul_kAryPinch ht hi', mul_assoc, (isProjection_kAryProj ht m i hi').1]

theorem kAryPinch_eq_self_iff_commute {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) (x : A) :
    kAryPinch k t m x = x ↔ ∀ i < k ^ m, Commute (kAryProj k t m i) x := by
  constructor
  · intro h i hi
    rw [← h]
    exact commute_kAryProj_kAryPinch ht hi x
  · intro hcomm
    unfold kAryPinch
    have hterm : ∀ i ∈ Finset.range (k ^ m),
        kAryProj k t m i * x * kAryProj k t m i = kAryProj k t m i * x := fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      rw [mul_assoc, ← (hcomm i hi').eq, ← mul_assoc, (isProjection_kAryProj ht m i hi').1]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, kAryProj_sum ht, one_mul]

/-- Level-`m` `k`-ary pinching annihilates every positive power of `kAryChain k t m`. -/
theorem kAryPinch_kAryChain_pow_succ {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m n : ℕ) :
    kAryPinch k t m (kAryChain k t m ^ (n + 1)) = 0 := by
  by_cases hlt : n + 1 < k ^ m
  · rw [kAryChain_pow ht m (n + 1) (Nat.succ_pos n) hlt]
    unfold kAryPinch
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    by_cases hri : r = i
    · subst hri
      calc
        kAryProj k t m r * (kAryIsom k t m r * star (kAryIsom k t m (r + (n + 1)))) *
            kAryProj k t m r
          = kAryProj k t m r * kAryIsom k t m r *
              (star (kAryIsom k t m (r + (n + 1))) * kAryIsom k t m r) *
              star (kAryIsom k t m r) := by simp only [kAryProj, mul_assoc]
        _ = 0 := by
              rw [kAryIsom_star_mul_of_ne ht m (r + (n + 1)) r (by omega) hr' (by omega),
                mul_zero, zero_mul]
    · calc
        kAryProj k t m r * (kAryIsom k t m i * star (kAryIsom k t m (i + (n + 1)))) *
            kAryProj k t m r
          = kAryIsom k t m r * (star (kAryIsom k t m r) * kAryIsom k t m i) *
              star (kAryIsom k t m (i + (n + 1))) * kAryProj k t m r := by
                simp only [kAryProj, mul_assoc]
        _ = 0 := by
              rw [kAryIsom_star_mul_of_ne ht m r i hr' (by omega) hri, mul_zero, zero_mul,
                zero_mul]
  · have hge : k ^ m ≤ n + 1 := by omega
    have hpow : kAryChain k t m ^ (n + 1) = 0 := by
      rw [← Nat.add_sub_of_le hge, pow_add, kAryChain_pow_nilpotent ht, zero_mul]
    rw [hpow, kAryPinch_zero]

theorem kAryPinch_kAryChain {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    kAryPinch k t m (kAryChain k t m) = 0 := by
  simpa [pow_one] using kAryPinch_kAryChain_pow_succ ht m 0

/-- Level-`m` `k`-ary pinching collapses the directed chain propagator to `1` for every `N ≥ 1`. -/
theorem kAryPinch_nilpotentPropagator_kAryChain {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t)
    (m : ℕ) {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    kAryPinch k t m (nilpotentPropagator (z • kAryChain k t m) N) = 1 := by
  have hlin : ∀ (s : Finset ℕ) (f : ℕ → A),
      kAryPinch k t m (∑ r ∈ s, f r) = ∑ r ∈ s, kAryPinch k t m (f r) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [kAryPinch_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, kAryPinch_add, ih]
  rw [nilpotentPropagator, hlin, Finset.sum_eq_single 0]
  · rw [pow_zero, kAryPinch_one ht]
  · intro r _ hr0
    rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨n, rfl⟩
    rw [smul_pow, kAryPinch_smul, kAryPinch_kAryChain_pow_succ ht, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

end KAryPinching

section KAryPinchingStates

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `kAryPinch k t m` bundled as a positive linear map `A →ₚ[ℂ] A`. -/
def kAryPinchPosMap {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) : A →ₚ[ℂ] A where
  toLinearMap :=
    { toFun := kAryPinch k t m
      map_add' := kAryPinch_add k t m
      map_smul' := fun c x ↦ kAryPinch_smul k t m c x }
  monotone' := monotone_of_nonneg_star_mul_self_end
    { toFun := kAryPinch k t m
      map_add' := kAryPinch_add k t m
      map_smul' := fun c x ↦ kAryPinch_smul k t m c x }
    fun s ↦ by
      change (0 : A) ≤ kAryPinch k t m (star s * s)
      unfold kAryPinch
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have heq : kAryProj k t m i * (star s * s) * kAryProj k t m i =
          star (s * kAryProj k t m i) * (s * kAryProj k t m i) := by
        rw [star_mul, (isProjection_kAryProj ht m i (Finset.mem_range.mp hi)).2.star_eq]
        simp only [mul_assoc]
      rw [heq]
      exact star_mul_self_nonneg (s * kAryProj k t m i)

@[simp]
theorem kAryPinchPosMap_apply {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) (x : A) :
    kAryPinchPosMap ht m x = kAryPinch k t m x :=
  rfl

/-- `kAryPinch k t m` preserves every state `ω` whose centralizer contains the level-`m` slices. -/
theorem posMap_kAryPinch {k : ℕ} {t : ℕ → A} {ω : A →ₚ[ℂ] ℂ}
    (ht : IsCuntzTuple k t) (m : ℕ)
    (hcent : ∀ i < k ^ m, kAryProj k t m i ∈ stateCentralizer ω) (x : A) :
    ω (kAryPinch k t m x) = ω x := by
  unfold kAryPinch
  rw [map_sum]
  have hterm : ∀ i ∈ Finset.range (k ^ m),
      ω (kAryProj k t m i * x * kAryProj k t m i) = ω (kAryProj k t m i * x) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← (hcent i hi') _, ← mul_assoc, (isProjection_kAryProj ht m i hi').1]
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.sum_mul, kAryProj_sum ht, one_mul]

/-- Hilbert–Schmidt self-adjointness of `kAryPinch k t m` in every state `ω` whose centralizer
contains the level-`m` slices. -/
theorem posMap_star_mul_kAryPinch {k : ℕ} {t : ℕ → A} {ω : A →ₚ[ℂ] ℂ}
    (ht : IsCuntzTuple k t) (m : ℕ)
    (hcent : ∀ i < k ^ m, kAryProj k t m i ∈ stateCentralizer ω) (x y : A) :
    ω (star x * kAryPinch k t m y) = ω (star (kAryPinch k t m x) * y) := by
  unfold kAryPinch
  rw [Finset.mul_sum, star_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hP := hcent i hi'
  have hPs : star (kAryProj k t m i) = kAryProj k t m i :=
    (isProjection_kAryProj ht m i hi').2.star_eq
  calc
    ω (star x * (kAryProj k t m i * y * kAryProj k t m i))
      = ω ((star x * kAryProj k t m i * y) * kAryProj k t m i) := by simp only [mul_assoc]
    _ = ω (kAryProj k t m i * (star x * kAryProj k t m i * y)) := (hP _).symm
    _ = ω (star (kAryProj k t m i * x * kAryProj k t m i) * y) := by
        rw [star_mul, star_mul, hPs]
        simp only [mul_assoc]

end KAryPinchingStates

namespace BoundedSystem

variable {B : BoundedSystem.{u}} {s₁ s₂ : B.Alg}

theorem flipAut_kAryPinch_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) (m : ℕ) (x : B.Alg) :
    B.flipAut (kAryPinch 2 (pairTuple s₁ s₂) m x) =
      kAryPinch 2 (pairTuple s₁ s₂) m (B.flipAut x) := by
  unfold kAryPinch
  rw [map_sum]
  refine Finset.sum_bij (fun i _ ↦ 2 ^ m - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.mp hi₁
    have h2 := Finset.mem_range.mp hi₂
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨2 ^ m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [map_mul, map_mul, flipAut_kAryProj_pairTuple hs m i hi']

theorem signAut_kAryPinch_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) (m : ℕ) (x : B.Alg) :
    B.signAut (kAryPinch 2 (pairTuple s₁ s₂) m x) =
      kAryPinch 2 (pairTuple s₁ s₂) m (B.signAut x) := by
  unfold kAryPinch
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, signAut_kAryProj_pairTuple hs]

end BoundedSystem
