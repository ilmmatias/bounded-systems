module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet

/-!
This module develops compressed Heisenberg channels, two-Kraus decompositions, decoherence defects,
and dyadic pinching channels on `B.Alg`:

- Compressed Heisenberg map `compressedHeisenberg P U X = P * (star U * X * U) * P`, its two-Kraus
  decomposition for observables commuting with `P`, and positive decoherence defect.
- Specialization to `B.dyadicNet k` observables.
- Unital, positive, idempotent, vacuum-preserving, Klein-4-covariant scale-`k` pinching channel
  `B.dyadicPinch k x = ∑ i < 2^k, P_{k,i} * x * P_{k,i}`, which fixes precisely the commutant of the
  scale-`k` slices, annihilates every positive power of `B.dyadicChain k`, and collapses
  `B.dirPropagator (B.dyadicChain k) N z` to `1`.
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

end KrausAndDecoherence

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem commute_of_mem_localizedSubalgebra {P : B.Alg} (hP : IsProjection P) {x : B.Alg}
    (hx : x ∈ B.localizedSubalgebra P hP) : Commute P x := by
  rcases hx with ⟨c, hla, hra⟩
  have hl : x - P * x = c • (1 - P) := by rw [← hla, sub_mul, one_mul]
  have hr : x - x * P = c • (1 - P) := by rw [← hra, mul_sub, mul_one]
  exact sub_right_inj.mp (hl.trans hr.symm)

theorem dyadicRegion_two_kraus (k : ℕ) (I : Finset ℕ) (U : B.Alg) {X : B.Alg}
    (hX : X ∈ (B.dyadicNet k).region I) :
    compressedHeisenberg (B.dyadicRegionProj k I) U X =
      star (B.dyadicRegionProj k I * U * B.dyadicRegionProj k I) * X *
          (B.dyadicRegionProj k I * U * B.dyadicRegionProj k I) +
        star ((1 - B.dyadicRegionProj k I) * U * B.dyadicRegionProj k I) * X *
          ((1 - B.dyadicRegionProj k I) * U * B.dyadicRegionProj k I) :=
  compressedHeisenberg_two_kraus (B.isProjection_dyadicRegionProj k I)
    (B.commute_of_mem_localizedSubalgebra (B.isProjection_dyadicRegionProj k I) hX)

theorem vacuum_heisenbergEvol_eq_of_commute
    {H P : B.Alg} (hH : IsSelfAdjoint H) (hcomm : Commute H P) (t : ℝ) :
    B.vacuum (B.heisenbergEvol H hH t P) = B.vacuum P := by
  rw [B.heisenbergEvol_eq_of_commute hH hcomm t]

/-- Scale-`k` dyadic pinching channel `E_k(x) = ∑ i < 2^k, P_{k,i} * x * P_{k,i}`. -/
noncomputable def dyadicPinch (k : ℕ) (x : B.Alg) : B.Alg :=
  ∑ i ∈ Finset.range (2 ^ k), B.dyadicProj k i * x * B.dyadicProj k i

@[simp]
theorem dyadicPinch_zero (k : ℕ) : B.dyadicPinch k 0 = 0 := by
  simp [dyadicPinch]

@[simp]
theorem dyadicPinch_one (k : ℕ) : B.dyadicPinch k 1 = 1 := by
  unfold dyadicPinch
  have hterm : ∀ i ∈ Finset.range (2 ^ k),
      B.dyadicProj k i * (1 : B.Alg) * B.dyadicProj k i = B.dyadicProj k i := fun i _ ↦ by
    rw [mul_one, (B.isProjection_dyadicProj k i).1]
  rw [Finset.sum_congr rfl hterm, B.dyadicProj_sum]

theorem dyadicPinch_add (k : ℕ) (x y : B.Alg) :
    B.dyadicPinch k (x + y) = B.dyadicPinch k x + B.dyadicPinch k y := by
  unfold dyadicPinch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_add, add_mul]

theorem dyadicPinch_smul (k : ℕ) (c : ℂ) (x : B.Alg) :
    B.dyadicPinch k (c • x) = c • B.dyadicPinch k x := by
  unfold dyadicPinch
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc]

theorem dyadicPinch_star (k : ℕ) (x : B.Alg) :
    B.dyadicPinch k (star x) = star (B.dyadicPinch k x) := by
  unfold dyadicPinch
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul, star_mul, (B.isProjection_dyadicProj k i).2.star_eq, mul_assoc]

theorem isSelfAdjoint_dyadicPinch {k : ℕ} {x : B.Alg} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (B.dyadicPinch k x) := by
  change star (B.dyadicPinch k x) = B.dyadicPinch k x
  rw [← B.dyadicPinch_star, hx.star_eq]

theorem dyadicPinch_mem_dyadicCore {k : ℕ} {x : B.Alg} (hx : x ∈ B.dyadicCore) :
    B.dyadicPinch k x ∈ B.dyadicCore :=
  sum_mem fun i hi ↦
    mul_mem (mul_mem (B.dyadicProj_mem_dyadicCore k i (Finset.mem_range.mp hi)) hx)
      (B.dyadicProj_mem_dyadicCore k i (Finset.mem_range.mp hi))

/-- `B.flipAut` commutes with `B.dyadicPinch k`. -/
theorem flipAut_dyadicPinch (k : ℕ) (x : B.Alg) :
    B.flipAut (B.dyadicPinch k x) = B.dyadicPinch k (B.flipAut x) := by
  unfold dyadicPinch
  rw [map_sum]
  refine Finset.sum_bij (fun i _ ↦ 2 ^ k - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.mp hi₁
    have h2 := Finset.mem_range.mp hi₂
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨2 ^ k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [map_mul, map_mul, B.flipAut_dyadicProj k i hi']

/-- `B.signAut` commutes with `B.dyadicPinch k`. -/
theorem signAut_dyadicPinch (k : ℕ) (x : B.Alg) :
    B.signAut (B.dyadicPinch k x) = B.dyadicPinch k (B.signAut x) := by
  unfold dyadicPinch
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, B.signAut_dyadicProj]

/-- `B.dyadicPinch k` bundled as a positive linear map `B.Alg →ₚ[ℂ] B.Alg`. -/
noncomputable def dyadicPinchPosMap (k : ℕ) : B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap :=
    { toFun := B.dyadicPinch k
      map_add' := B.dyadicPinch_add k
      map_smul' := fun c x ↦ B.dyadicPinch_smul k c x }
  monotone' := monotone_of_nonneg_star_mul_self_end
    { toFun := B.dyadicPinch k
      map_add' := B.dyadicPinch_add k
      map_smul' := fun c x ↦ B.dyadicPinch_smul k c x }
    fun s ↦ by
      change (0 : B.Alg) ≤ B.dyadicPinch k (star s * s)
      unfold dyadicPinch
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have heq : B.dyadicProj k i * (star s * s) * B.dyadicProj k i =
          star (s * B.dyadicProj k i) * (s * B.dyadicProj k i) := by
        rw [star_mul, (B.isProjection_dyadicProj k i).2.star_eq]
        simp only [mul_assoc]
      rw [heq]
      exact star_mul_self_nonneg (s * B.dyadicProj k i)

@[simp]
theorem dyadicPinchPosMap_apply (k : ℕ) (x : B.Alg) :
    B.dyadicPinchPosMap k x = B.dyadicPinch k x :=
  rfl

theorem dyadicProj_mul_dyadicPinch {k i : ℕ} (hi : i < 2 ^ k) (x : B.Alg) :
    B.dyadicProj k i * B.dyadicPinch k x = B.dyadicProj k i * x * B.dyadicProj k i := by
  unfold dyadicPinch
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, (B.isProjection_dyadicProj k i).1]
  · intro j hj hne
    rw [← mul_assoc, ← mul_assoc,
      B.dyadicProj_mul_of_ne hi (Finset.mem_range.mp hj) hne.symm, zero_mul, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

theorem dyadicPinch_mul_dyadicProj {k i : ℕ} (hi : i < 2 ^ k) (x : B.Alg) :
    B.dyadicPinch k x * B.dyadicProj k i = B.dyadicProj k i * x * B.dyadicProj k i := by
  unfold dyadicPinch
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [mul_assoc, (B.isProjection_dyadicProj k i).1]
  · intro j hj hne
    rw [mul_assoc, B.dyadicProj_mul_of_ne (Finset.mem_range.mp hj) hi hne, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

theorem commute_dyadicProj_dyadicPinch {k i : ℕ} (hi : i < 2 ^ k) (x : B.Alg) :
    Commute (B.dyadicProj k i) (B.dyadicPinch k x) := by
  rw [Commute, SemiconjBy, B.dyadicProj_mul_dyadicPinch hi, B.dyadicPinch_mul_dyadicProj hi]

@[simp]
theorem dyadicPinch_idem (k : ℕ) (x : B.Alg) :
    B.dyadicPinch k (B.dyadicPinch k x) = B.dyadicPinch k x := by
  change ∑ i ∈ Finset.range (2 ^ k), B.dyadicProj k i * B.dyadicPinch k x * B.dyadicProj k i =
    ∑ i ∈ Finset.range (2 ^ k), B.dyadicProj k i * x * B.dyadicProj k i
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [B.dyadicProj_mul_dyadicPinch (Finset.mem_range.mp hi), mul_assoc,
    (B.isProjection_dyadicProj k i).1]

theorem dyadicPinch_eq_self_iff_commute (k : ℕ) (x : B.Alg) :
    B.dyadicPinch k x = x ↔ ∀ i < 2 ^ k, Commute (B.dyadicProj k i) x := by
  constructor
  · intro h i hi
    rw [← h]
    exact B.commute_dyadicProj_dyadicPinch hi x
  · intro hcomm
    unfold dyadicPinch
    have hterm : ∀ i ∈ Finset.range (2 ^ k),
        B.dyadicProj k i * x * B.dyadicProj k i = B.dyadicProj k i * x := fun i hi ↦ by
      rw [mul_assoc, ← (hcomm i (Finset.mem_range.mp hi)).eq, ← mul_assoc,
        (B.isProjection_dyadicProj k i).1]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, B.dyadicProj_sum, one_mul]

/-- `B.dyadicPinch k` preserves the vacuum state `B.vacuum`. -/
theorem vacuum_dyadicPinch (k : ℕ) (x : B.Alg) :
    B.vacuum (B.dyadicPinch k x) = B.vacuum x := by
  unfold dyadicPinch
  rw [map_sum]
  have hterm : ∀ i ∈ Finset.range (2 ^ k),
      B.vacuum (B.dyadicProj k i * x * B.dyadicProj k i) = B.vacuum (B.dyadicProj k i * x) := by
    intro i hi
    rw [← B.vacuum_mul_comm_of_mem_dyadicCore
        (B.dyadicProj_mem_dyadicCore k i (Finset.mem_range.mp hi)),
      ← mul_assoc, (B.isProjection_dyadicProj k i).1]
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.sum_mul, B.dyadicProj_sum, one_mul]

/-- Hilbert–Schmidt self-adjointness of `B.dyadicPinch k` in `B.vacuum` for all `x, y : B.Alg`. -/
theorem vacuum_star_mul_dyadicPinch (k : ℕ) (x y : B.Alg) :
    B.vacuum (star x * B.dyadicPinch k y) = B.vacuum (star (B.dyadicPinch k x) * y) := by
  unfold dyadicPinch
  rw [Finset.mul_sum, star_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hP := B.dyadicProj_mem_dyadicCore k i hi'
  have hPs : star (B.dyadicProj k i) = B.dyadicProj k i := (B.isProjection_dyadicProj k i).2.star_eq
  calc
    B.vacuum (star x * (B.dyadicProj k i * y * B.dyadicProj k i))
      = B.vacuum ((star x * B.dyadicProj k i * y) * B.dyadicProj k i) := by simp only [mul_assoc]
    _ = B.vacuum (B.dyadicProj k i * (star x * B.dyadicProj k i * y)) :=
        (B.vacuum_mul_comm_of_mem_dyadicCore hP _).symm
    _ = B.vacuum (star (B.dyadicProj k i * x * B.dyadicProj k i) * y) := by
        rw [star_mul, star_mul, hPs]
        simp only [mul_assoc]

/-- Scale-`k` pinching annihilates every positive power of `B.dyadicChain k`. -/
@[simp]
theorem dyadicPinch_dyadicChain_pow_succ (k n : ℕ) :
    B.dyadicPinch k (B.dyadicChain k ^ (n + 1)) = 0 := by
  by_cases hlt : n + 1 < 2 ^ k
  · rw [B.dyadicChain_pow k (n + 1) (Nat.succ_pos n) hlt]
    unfold dyadicPinch
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    by_cases hri : r = i
    · subst hri
      calc
        B.dyadicProj k r * (B.dyadicIsom k r * star (B.dyadicIsom k (r + (n + 1)))) *
            B.dyadicProj k r
          = B.dyadicProj k r * B.dyadicIsom k r *
              (star (B.dyadicIsom k (r + (n + 1))) * B.dyadicIsom k r) *
              star (B.dyadicIsom k r) := by simp only [dyadicProj, mul_assoc]
        _ = 0 := by
              rw [B.dyadicIsom_star_mul_of_ne k (r + (n + 1)) r (by omega) hr' (by omega),
                mul_zero, zero_mul]
    · calc
        B.dyadicProj k r * (B.dyadicIsom k i * star (B.dyadicIsom k (i + (n + 1)))) *
            B.dyadicProj k r
          = B.dyadicIsom k r * (star (B.dyadicIsom k r) * B.dyadicIsom k i) *
              star (B.dyadicIsom k (i + (n + 1))) * B.dyadicProj k r := by
                simp only [dyadicProj, mul_assoc]
        _ = 0 := by
              rw [B.dyadicIsom_star_mul_of_ne k r i hr' (by omega) hri, mul_zero, zero_mul,
                zero_mul]
  · have hge : 2 ^ k ≤ n + 1 := by omega
    have hpow : B.dyadicChain k ^ (n + 1) = 0 := by
      rw [← Nat.add_sub_of_le hge, pow_add, B.dyadicChain_pow_nilpotent, zero_mul]
    rw [hpow, B.dyadicPinch_zero]

@[simp]
theorem dyadicPinch_dyadicChain (k : ℕ) : B.dyadicPinch k (B.dyadicChain k) = 0 := by
  simpa [pow_one] using B.dyadicPinch_dyadicChain_pow_succ k 0

@[simp]
theorem dyadicPinch_symGenOf_dyadicChain (k : ℕ) :
    B.dyadicPinch k (B.symGenOf (B.dyadicChain k)) = 0 := by
  rw [symGenOf, B.dyadicPinch_add, B.dyadicPinch_dyadicChain, B.dyadicPinch_star,
    B.dyadicPinch_dyadicChain, star_zero, add_zero]

@[simp]
theorem dyadicPinch_fluxGenOf_dyadicChain (k : ℕ) :
    B.dyadicPinch k (B.fluxGenOf (B.dyadicChain k)) = 0 := by
  rw [fluxGenOf, B.dyadicPinch_smul, sub_eq_add_neg, B.dyadicPinch_add, B.dyadicPinch_dyadicChain,
    ← neg_one_smul ℂ (star (B.dyadicChain k)), B.dyadicPinch_smul, B.dyadicPinch_star,
    B.dyadicPinch_dyadicChain, star_zero, smul_zero, add_zero, smul_zero]

/-- Scale-`k` pinching collapses the directed chain propagator to `1` for every `N ≥ 1`. -/
@[simp]
theorem dyadicPinch_dirPropagator_dyadicChain (k : ℕ) {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    B.dyadicPinch k (B.dirPropagator (B.dyadicChain k) N z) = 1 := by
  rw [B.dirPropagator_eq_sum]
  have hsum : B.dyadicPinch k (∑ m ∈ Finset.range N, z ^ m • B.dyadicChain k ^ m) =
      ∑ m ∈ Finset.range N, B.dyadicPinch k (z ^ m • B.dyadicChain k ^ m) := by
    change B.dyadicPinchPosMap k (∑ m ∈ Finset.range N, z ^ m • B.dyadicChain k ^ m) = _
    rw [map_sum]
    rfl
  rw [hsum, Finset.sum_eq_single 0]
  · rw [pow_zero, pow_zero, one_smul, B.dyadicPinch_one]
  · intro m _ hm0
    rcases Nat.exists_eq_succ_of_ne_zero hm0 with ⟨n, rfl⟩
    rw [B.dyadicPinch_smul, B.dyadicPinch_dyadicChain_pow_succ, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

end BoundedSystem
