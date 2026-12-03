module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet

/-!
This module develops compressed Heisenberg channels, two-Kraus decompositions, decoherence defects,
and projection-partition pinching channels:

- Compressed Heisenberg map `compressedHeisenberg P U X = P * (star U * X * U) * P`, its two-Kraus
  decomposition for observables commuting with `P` (including `localizedSubalgebra P hP`), and
  positive decoherence defect.
- Unital, positive, idempotent pinching channel `projPinch P n x = ∑ i < n, P i * x * P i` for any
  orthogonal projection partition `P : ℕ → A` of `1` of size `n`, fixing the commutant of the
  partition, preserving states whose centralizer contains the partition, annihilating positive
  powers of `nilpotentChain V n`, and collapsing off-diagonal nilpotent propagators to `1`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section KrausAndDecoherence

variable {B : BoundedSystem.{u}}

def compressedHeisenberg (P U X : B.Alg) : B.Alg :=
  P * (star U * X * U) * P

theorem compressedHeisenberg_two_kraus {P U X : B.Alg} (hP : IsProjection P) (hcomm : Commute P X) :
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

theorem compressedHeisenberg_decoherence_defect {P U X : B.Alg}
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

theorem compressedHeisenberg_decoherence_zero_of_commute {P U X : B.Alg}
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

/-- Any observable in `localizedSubalgebra P hP` admits the two-Kraus compression formula. -/
theorem localizedSubalgebra_two_kraus
    {P U X : B.Alg} (hP : IsProjection P) (hX : X ∈ localizedSubalgebra P hP) :
    compressedHeisenberg P U X =
      star (P * U * P) * X * (P * U * P) +
        star ((1 - P) * U * P) * X * ((1 - P) * U * P) :=
  compressedHeisenberg_two_kraus hP (commute_of_mem_localizedSubalgebra hP hX).symm

end KrausAndDecoherence

section ProjPinchingRing

variable {B : BoundedSystem.{u}}

/-- Pinching channel `x ↦ ∑ i < n, P i * x * P i` associated with a partition `P` of size `n`. -/
def projPinch (P : ℕ → B.Alg) (n : ℕ) (x : B.Alg) : B.Alg :=
  ∑ i ∈ Finset.range n, P i * x * P i

@[simp]
theorem projPinch_zero (P : ℕ → B.Alg) (n : ℕ) : projPinch P n 0 = 0 := by
  simp [projPinch]

theorem projPinch_add (P : ℕ → B.Alg) (n : ℕ) (x y : B.Alg) :
    projPinch P n (x + y) = projPinch P n x + projPinch P n y := by
  unfold projPinch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_add, add_mul]

theorem projPinch_smul (P : ℕ → B.Alg) (n : ℕ) (c : ℂ) (x : B.Alg) :
    projPinch P n (c • x) = c • projPinch P n x := by
  unfold projPinch
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc]

end ProjPinchingRing

section ProjPinchingStar

variable {B : BoundedSystem.{u}}

theorem projPinch_one {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (hsum : ∑ i ∈ Finset.range n, P i = 1) :
    projPinch P n 1 = 1 := by
  unfold projPinch
  have hterm : ∀ i ∈ Finset.range n, P i * (1 : B.Alg) * P i = P i := fun i hi ↦ by
    rw [mul_one, (hP i (Finset.mem_range.mp hi)).1]
  rw [Finset.sum_congr rfl hterm, hsum]

theorem projPinch_star {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i)) (x : B.Alg) :
    projPinch P n (star x) = star (projPinch P n x) := by
  unfold projPinch
  rw [star_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [star_mul, star_mul, (hP i (Finset.mem_range.mp hi)).2.star_eq, mul_assoc]

theorem isSelfAdjoint_projPinch {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i)) {x : B.Alg} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (projPinch P n x) := by
  change star (projPinch P n x) = projPinch P n x
  rw [← projPinch_star hP, hx.star_eq]

theorem proj_mul_projPinch {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0)
    {i : ℕ} (hi : i < n) (x : B.Alg) :
    P i * projPinch P n x = P i * x * P i := by
  unfold projPinch
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, (hP i hi).1]
  · intro j hj hne
    rw [← mul_assoc, ← mul_assoc, horth i hi j (Finset.mem_range.mp hj) hne.symm,
      zero_mul, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

theorem projPinch_mul_proj {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0)
    {i : ℕ} (hi : i < n) (x : B.Alg) :
    projPinch P n x * P i = P i * x * P i := by
  unfold projPinch
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [mul_assoc, (hP i hi).1]
  · intro j hj hne
    rw [mul_assoc, horth j (Finset.mem_range.mp hj) i hi hne, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

theorem commute_proj_projPinch {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0)
    {i : ℕ} (hi : i < n) (x : B.Alg) :
    Commute (P i) (projPinch P n x) := by
  rw [Commute, SemiconjBy, proj_mul_projPinch hP horth hi, projPinch_mul_proj hP horth hi]

theorem projPinch_idem {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0) (x : B.Alg) :
    projPinch P n (projPinch P n x) = projPinch P n x := by
  change ∑ i ∈ Finset.range n, P i * projPinch P n x * P i =
    ∑ i ∈ Finset.range n, P i * x * P i
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [proj_mul_projPinch hP horth hi', mul_assoc, (hP i hi').1]

theorem projPinch_eq_self_iff_commute {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (horth : ∀ i < n, ∀ j < n, i ≠ j → P i * P j = 0)
    (hsum : ∑ i ∈ Finset.range n, P i = 1) (x : B.Alg) :
    projPinch P n x = x ↔ ∀ i < n, Commute (P i) x := by
  constructor
  · intro h i hi
    rw [← h]
    exact commute_proj_projPinch hP horth hi x
  · intro hcomm
    unfold projPinch
    have hterm : ∀ i ∈ Finset.range n, P i * x * P i = P i * x := fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      rw [mul_assoc, ← (hcomm i hi').eq, ← mul_assoc, (hP i hi').1]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum, one_mul]

/-- Pinching annihilates every positive power of `nilpotentChain V n` relative to its cell
projections `P i = V i * star (V i)`. -/
theorem projPinch_nilpotentChain_pow_succ {V : ℕ → B.Alg} {n : ℕ}
    (h1 : ∀ i < n, star (V i) * V i = 1)
    (h2 : ∀ i < n, ∀ j < n, i ≠ j → star (V i) * V j = 0) (r : ℕ) :
    projPinch (fun i ↦ V i * star (V i)) n (nilpotentChain V n ^ (r + 1)) = 0 := by
  unfold projPinch
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  exact proj_mul_nilpotentChain_pow_mul_proj_eq_zero h1 h2 hi' hi' (Nat.succ_pos r) (by omega)

/-- Any operator `c` whose positive powers vanish under `projPinch P n` has its nilpotent
propagator collapsed to `1` for every `N ≥ 1`. -/
theorem projPinch_nilpotentPropagator_eq_one {P : ℕ → B.Alg} {n : ℕ}
    (hP : ∀ i < n, IsProjection (P i))
    (hsum : ∑ i ∈ Finset.range n, P i = 1)
    {c : B.Alg} (hoff : ∀ r : ℕ, 1 ≤ r → projPinch P n (c ^ r) = 0)
    {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    projPinch P n (nilpotentPropagator (z • c) N) = 1 := by
  have hlin : ∀ (s : Finset ℕ) (f : ℕ → B.Alg),
      projPinch P n (∑ r ∈ s, f r) = ∑ r ∈ s, projPinch P n (f r) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [projPinch_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, projPinch_add, ih]
  rw [nilpotentPropagator, hlin, Finset.sum_eq_single 0]
  · rw [pow_zero, projPinch_one hP hsum]
  · intro r _ hr0
    rw [smul_pow, projPinch_smul, hoff r (Nat.pos_of_ne_zero hr0), smul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Automorphism covariance of `projPinch P n` when `Φ` fixes each projection in the partition. -/
theorem aut_projPinch_of_fixed (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P : ℕ → B.Alg} {n : ℕ}
    (hfix : ∀ i < n, Φ (P i) = P i) (x : B.Alg) :
    Φ (projPinch P n x) = projPinch P n (Φ x) := by
  unfold projPinch
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_mul, map_mul, hfix i (Finset.mem_range.mp hi)]

end ProjPinchingStar

section ProjPinchingStates

variable {B : BoundedSystem.{u}}

/-- `projPinch P n` bundled as a positive linear map `A →ₚ[ℂ] A`. -/
def projPinchPosMap {P : ℕ → B.Alg} {n : ℕ} (hP : ∀ i < n, IsProjection (P i)) :
    B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap :=
    { toFun := projPinch P n
      map_add' := projPinch_add P n
      map_smul' := fun c x ↦ projPinch_smul P n c x }
  monotone' := by
    intro x y hxy
    rw [StarOrderedRing.le_iff] at hxy
    rcases hxy with ⟨p, hp, rfl⟩
    change projPinch P n x ≤ projPinch P n (x + p)
    rw [projPinch_add]
    have hfp : (0 : B.Alg) ≤ projPinch P n p := by
      have hmem : ∀ z ∈ AddSubmonoid.closure (Set.range fun s : B.Alg ↦ star s * s),
          (0 : B.Alg) ≤ projPinch P n z := by
        intro z hz
        induction hz using AddSubmonoid.closure_induction with
        | mem _ hs =>
          rcases hs with ⟨s, rfl⟩
          unfold projPinch
          refine Finset.sum_nonneg fun i hi ↦ ?_
          have heq : P i * (star s * s) * P i = star (s * P i) * (s * P i) := by
            rw [star_mul, (hP i (Finset.mem_range.mp hi)).2.star_eq]
            simp only [mul_assoc]
          rw [heq]
          exact star_mul_self_nonneg (s * P i)
        | zero =>
          rw [projPinch_zero]
        | add _ _ _ _ ha hb =>
          rw [projPinch_add]
          exact add_nonneg ha hb
      exact hmem p hp
    exact le_add_of_nonneg_right hfp

@[simp]
theorem projPinchPosMap_apply {P : ℕ → B.Alg} {n : ℕ} (hP : ∀ i < n, IsProjection (P i)) (x :
    B.Alg) :
    projPinchPosMap hP x = projPinch P n x :=
  rfl

/-- `projPinch P n` preserves every state `ω` whose centralizer contains the partition. -/
theorem posMap_projPinch {P : ℕ → B.Alg} {n : ℕ} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hP : ∀ i < n, IsProjection (P i))
    (hsum : ∑ i ∈ Finset.range n, P i = 1)
    (hcent : ∀ i < n, P i ∈ stateCentralizer ω) (x : B.Alg) :
    ω (projPinch P n x) = ω x := by
  unfold projPinch
  rw [map_sum]
  have hterm : ∀ i ∈ Finset.range n, ω (P i * x * P i) = ω (P i * x) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← (hcent i hi') _, ← mul_assoc, (hP i hi').1]
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.sum_mul, hsum, one_mul]

/-- Hilbert–Schmidt self-adjointness of `projPinch P n` in every state `ω` whose centralizer
contains the partition. -/
theorem posMap_star_mul_projPinch {P : ℕ → B.Alg} {n : ℕ} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hP : ∀ i < n, IsProjection (P i))
    (hcent : ∀ i < n, P i ∈ stateCentralizer ω) (x y : B.Alg) :
    ω (star x * projPinch P n y) = ω (star (projPinch P n x) * y) := by
  unfold projPinch
  rw [Finset.mul_sum, star_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hPi := hcent i hi'
  have hPs : star (P i) = P i := (hP i hi').2.star_eq
  calc
    ω (star x * (P i * y * P i))
      = ω ((star x * P i * y) * P i) := by simp only [mul_assoc]
    _ = ω (P i * (star x * P i * y)) := (hPi _).symm
    _ = ω (star (P i * x * P i) * y) := by
        rw [star_mul, star_mul, hPs]
        simp only [mul_assoc]

end ProjPinchingStates
