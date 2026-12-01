module

public import BoundedSystem.LocalNet

/-!
This module develops compressed Heisenberg channels, two-Kraus decompositions, decoherence defects,
and canonical causal-layer pinching channels on `B.Alg`:

- Compressed Heisenberg map `compressedHeisenberg P U X = P * (star U * X * U) * P`, its two-Kraus
  decomposition for observables commuting with `P`, and positive decoherence defect.
- Specialization to `B.pastLayerNet` and `B.futureLayerNet` observables.
- Unital, positive, idempotent, trace-preserving layer-pinching channels `B.pastPinch` and
  `B.futurePinch` (`B.pastPinch x = x` iff `x` commutes with every `B.pastLayerProj k`), which
  annihilate every positive power `B.fwd ^ (n + 1)`, `B.symGen`, and `B.fluxGen` and collapse
  `B.fwdPropagator z` to `1`.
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

theorem pastRegion_two_kraus (I : Finset ℕ) (U : B.Alg) {X : B.Alg}
    (hX : X ∈ B.pastLayerNet.region I) :
    compressedHeisenberg (B.pastRegionProj I) U X =
      star (B.pastRegionProj I * U * B.pastRegionProj I) * X *
          (B.pastRegionProj I * U * B.pastRegionProj I) +
        star ((1 - B.pastRegionProj I) * U * B.pastRegionProj I) * X *
          ((1 - B.pastRegionProj I) * U * B.pastRegionProj I) :=
  compressedHeisenberg_two_kraus (B.isProjection_pastRegionProj I)
    (B.commute_of_mem_localizedSubalgebra (B.isProjection_pastRegionProj I) hX)

theorem futureRegion_two_kraus (I : Finset ℕ) (U : B.Alg) {X : B.Alg}
    (hX : X ∈ B.futureLayerNet.region I) :
    compressedHeisenberg (B.futureRegionProj I) U X =
      star (B.futureRegionProj I * U * B.futureRegionProj I) * X *
          (B.futureRegionProj I * U * B.futureRegionProj I) +
        star ((1 - B.futureRegionProj I) * U * B.futureRegionProj I) * X *
          ((1 - B.futureRegionProj I) * U * B.futureRegionProj I) :=
  compressedHeisenberg_two_kraus (B.isProjection_futureRegionProj I)
    (B.commute_of_mem_localizedSubalgebra (B.isProjection_futureRegionProj I) hX)

theorem tracial_heisenbergEvol_eq_of_commute
    {H P : B.Alg} (hH : IsSelfAdjoint H) (hcomm : Commute H P) (t : ℝ) :
    B.tracial (B.heisenbergEvol H hH t P) = B.tracial P := by
  rw [B.heisenbergEvol_eq_of_commute hH hcomm t]

end BoundedSystem

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Past causal-layer pinching channel `E_past(x) = ∑ k < causalDepth, Π^past_k * x * Π^past_k`. -/
noncomputable def pastPinch (x : B.Alg) : B.Alg :=
  ∑ k ∈ Finset.range B.causalDepth, B.pastLayerProj k * x * B.pastLayerProj k

/-- Future causal-layer pinching channel `E_fut(x) = ∑ k < causalDepth, Π^fut_k * x * Π^fut_k`. -/
noncomputable def futurePinch (x : B.Alg) : B.Alg :=
  ∑ k ∈ Finset.range B.causalDepth, B.futureLayerProj k * x * B.futureLayerProj k

@[simp]
theorem pastPinch_zero : B.pastPinch 0 = 0 := by
  simp [pastPinch]

@[simp]
theorem futurePinch_zero : B.futurePinch 0 = 0 := by
  simp [futurePinch]

@[simp]
theorem pastPinch_one : B.pastPinch 1 = 1 := by
  unfold pastPinch
  have hterm : ∀ k ∈ Finset.range B.causalDepth,
      B.pastLayerProj k * (1 : B.Alg) * B.pastLayerProj k = B.pastLayerProj k := by
    intro k _
    rw [mul_one, B.pastLayerProj_mul_self]
  rw [Finset.sum_congr rfl hterm, B.sum_pastLayerProj]

@[simp]
theorem futurePinch_one : B.futurePinch 1 = 1 := by
  unfold futurePinch
  have hterm : ∀ k ∈ Finset.range B.causalDepth,
      B.futureLayerProj k * (1 : B.Alg) * B.futureLayerProj k = B.futureLayerProj k := by
    intro k _
    rw [mul_one, B.futureLayerProj_mul_self]
  rw [Finset.sum_congr rfl hterm, B.sum_futureLayerProj]

theorem pastPinch_add (x y : B.Alg) :
    B.pastPinch (x + y) = B.pastPinch x + B.pastPinch y := by
  unfold pastPinch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, add_mul]

theorem pastPinch_smul (c : ℂ) (x : B.Alg) :
    B.pastPinch (c • x) = c • B.pastPinch x := by
  unfold pastPinch
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc]

theorem pastPinch_star (x : B.Alg) : B.pastPinch (star x) = star (B.pastPinch x) := by
  unfold pastPinch
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul, star_mul, B.star_pastLayerProj, mul_assoc]

theorem isSelfAdjoint_pastPinch {x : B.Alg} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (B.pastPinch x) := by
  change star (B.pastPinch x) = B.pastPinch x
  rw [← B.pastPinch_star, hx.star_eq]

/-- `flipAut` intertwines `pastPinch` and `futurePinch`. -/
theorem flipAut_pastPinch (x : B.Alg) :
    B.flipAut (B.pastPinch x) = B.futurePinch (B.flipAut x) := by
  unfold pastPinch futurePinch
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, B.flipAut_pastLayerProj]

theorem flipAut_futurePinch (x : B.Alg) :
    B.flipAut (B.futurePinch x) = B.pastPinch (B.flipAut x) := by
  have h := congrArg B.flipAut (B.flipAut_pastPinch (B.flipAut x))
  rw [B.flipAut_flipAut, B.flipAut_flipAut] at h
  exact h.symm

/-- `signAut` commutes with `pastPinch`. -/
theorem signAut_pastPinch (x : B.Alg) :
    B.signAut (B.pastPinch x) = B.pastPinch (B.signAut x) := by
  unfold pastPinch
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, B.signAut_pastLayerProj]

theorem signAut_futurePinch (x : B.Alg) :
    B.signAut (B.futurePinch x) = B.futurePinch (B.signAut x) := by
  unfold futurePinch
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, B.signAut_futureLayerProj]



/-- `B.pastPinch` bundled as a positive linear map `B.Alg →ₚ[ℂ] B.Alg`. -/
noncomputable def pastPinchPosMap : B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap :=
    { toFun := B.pastPinch
      map_add' := B.pastPinch_add
      map_smul' := fun c x ↦ by exact B.pastPinch_smul c x }
  monotone' := monotone_of_nonneg_star_mul_self_end
    { toFun := B.pastPinch
      map_add' := B.pastPinch_add
      map_smul' := fun c x ↦ by exact B.pastPinch_smul c x }
    fun s ↦ by
      change (0 : B.Alg) ≤ B.pastPinch (star s * s)
      unfold pastPinch
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have heq : B.pastLayerProj k * (star s * s) * B.pastLayerProj k =
          star (s * B.pastLayerProj k) * (s * B.pastLayerProj k) := by
        rw [star_mul, B.star_pastLayerProj]
        simp only [mul_assoc]
      rw [heq]
      exact star_mul_self_nonneg (s * B.pastLayerProj k)

@[simp]
theorem pastPinchPosMap_apply (x : B.Alg) : B.pastPinchPosMap x = B.pastPinch x :=
  rfl

theorem pastLayerProj_mul_pastPinch_of_lt {k : ℕ} (hk : k < B.causalDepth) (x : B.Alg) :
    B.pastLayerProj k * B.pastPinch x = B.pastLayerProj k * x * B.pastLayerProj k := by
  unfold pastPinch
  rw [Finset.mul_sum, Finset.sum_eq_single k]
  · rw [← mul_assoc, ← mul_assoc, B.pastLayerProj_mul_self]
  · intro j _ hne
    rw [← mul_assoc, ← mul_assoc, B.pastLayerProj_mul_of_ne hne.symm, zero_mul, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_range.mpr hk) hmem

theorem pastPinch_mul_pastLayerProj_of_lt {k : ℕ} (hk : k < B.causalDepth) (x : B.Alg) :
    B.pastPinch x * B.pastLayerProj k = B.pastLayerProj k * x * B.pastLayerProj k := by
  unfold pastPinch
  rw [Finset.sum_mul, Finset.sum_eq_single k]
  · rw [mul_assoc, B.pastLayerProj_mul_self]
  · intro j _ hne
    rw [mul_assoc, B.pastLayerProj_mul_of_ne hne, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr hk) hmem

theorem pastLayerProj_eq_zero_of_causalDepth_le {k : ℕ} (hk : B.causalDepth ≤ k) :
    B.pastLayerProj k = 0 := by
  rw [pastLayerProj, B.sourceProj_eq_zero_of_causalDepth_le hk,
    B.sourceProj_eq_zero_of_causalDepth_le (Nat.le_succ_of_le hk), sub_zero]

/-- `B.pastPinch x` commutes with every past layer projection `B.pastLayerProj k`. -/
theorem commute_pastLayerProj_pastPinch (k : ℕ) (x : B.Alg) :
    Commute (B.pastLayerProj k) (B.pastPinch x) := by
  by_cases hk : k < B.causalDepth
  · rw [Commute, SemiconjBy, B.pastLayerProj_mul_pastPinch_of_lt hk,
      B.pastPinch_mul_pastLayerProj_of_lt hk]
  · have h0 : B.pastLayerProj k = 0 := B.pastLayerProj_eq_zero_of_causalDepth_le (by omega)
    rw [h0]
    exact Commute.zero_left _

/-- Measuring causal layers twice equals measuring once. -/
@[simp]
theorem pastPinch_idem (x : B.Alg) : B.pastPinch (B.pastPinch x) = B.pastPinch x := by
  change ∑ k ∈ Finset.range B.causalDepth,
      B.pastLayerProj k * B.pastPinch x * B.pastLayerProj k =
    ∑ k ∈ Finset.range B.causalDepth, B.pastLayerProj k * x * B.pastLayerProj k
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [B.pastLayerProj_mul_pastPinch_of_lt (Finset.mem_range.mp hk), mul_assoc,
    B.pastLayerProj_mul_self]

/-- `x` is fixed by `B.pastPinch` if and only if `x` commutes with every `B.pastLayerProj k`. -/
theorem pastPinch_eq_self_iff_commute (x : B.Alg) :
    B.pastPinch x = x ↔ ∀ k : ℕ, Commute (B.pastLayerProj k) x := by
  constructor
  · intro h k
    rw [← h]
    exact B.commute_pastLayerProj_pastPinch k x
  · intro hcomm
    unfold pastPinch
    have hterm : ∀ k ∈ Finset.range B.causalDepth,
        B.pastLayerProj k * x * B.pastLayerProj k = B.pastLayerProj k * x := by
      intro k _
      rw [mul_assoc, ← (hcomm k).eq, ← mul_assoc, B.pastLayerProj_mul_self]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, B.sum_pastLayerProj, one_mul]

/-- Conditional-expectation left-module property for layer-diagonal observables. -/
theorem pastPinch_mul_of_commute {a : B.Alg} (ha : ∀ k : ℕ, Commute (B.pastLayerProj k) a)
    (x : B.Alg) : B.pastPinch (a * x) = a * B.pastPinch x := by
  unfold pastPinch
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    B.pastLayerProj k * (a * x) * B.pastLayerProj k
      = (B.pastLayerProj k * a) * x * B.pastLayerProj k := by simp only [mul_assoc]
    _ = (a * B.pastLayerProj k) * x * B.pastLayerProj k := by rw [(ha k).eq]
    _ = a * (B.pastLayerProj k * x * B.pastLayerProj k) := by simp only [mul_assoc]

/-- Conditional-expectation right-module property for layer-diagonal observables. -/
theorem mul_pastPinch_of_commute {a : B.Alg} (ha : ∀ k : ℕ, Commute (B.pastLayerProj k) a)
    (x : B.Alg) : B.pastPinch (x * a) = B.pastPinch x * a := by
  unfold pastPinch
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    B.pastLayerProj k * (x * a) * B.pastLayerProj k
      = B.pastLayerProj k * x * (a * B.pastLayerProj k) := by simp only [mul_assoc]
    _ = B.pastLayerProj k * x * (B.pastLayerProj k * a) := by rw [← (ha k).eq]
    _ = B.pastLayerProj k * x * B.pastLayerProj k * a := by simp only [mul_assoc]

@[simp]
theorem pastPinch_pastLayerProj (k : ℕ) : B.pastPinch (B.pastLayerProj k) = B.pastLayerProj k := by
  rw [B.pastPinch_eq_self_iff_commute]
  intro j
  by_cases hjk : j = k
  · subst hjk; exact Commute.refl _
  · rw [Commute, SemiconjBy, B.pastLayerProj_mul_of_ne hjk, B.pastLayerProj_mul_of_ne (Ne.symm hjk)]

@[simp]
theorem pastPinch_pastRegionProj (I : Finset ℕ) :
    B.pastPinch (B.pastRegionProj I) = B.pastRegionProj I := by
  unfold pastRegionProj
  induction I using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    rw [Finset.sum_insert hks, B.pastPinch_add, B.pastPinch_pastLayerProj, ih]

/-- `B.pastPinch` preserves every `B.FaithfulTracialState`. -/
theorem tracial_pastPinch (x : B.Alg) :
    B.tracial (B.pastPinch x) = B.tracial x := by
  unfold pastPinch
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range B.causalDepth,
      B.tracial (B.pastLayerProj k * x * B.pastLayerProj k) =
        B.tracial (B.pastLayerProj k * x) := by
    intro k _
    rw [B.tracial_mul_comm, ← mul_assoc, B.pastLayerProj_mul_self]
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.sum_mul, B.sum_pastLayerProj, one_mul]

/-- Hilbert–Schmidt self-adjointness of `B.pastPinch` in any `B.FaithfulTracialState`. -/
theorem tracial_star_mul_pastPinch (x y : B.Alg) :
    B.tracial (star x * B.pastPinch y) = B.tracial (star (B.pastPinch x) * y) := by
  rw [← B.tracial_pastPinch (star x * B.pastPinch y),
    B.mul_pastPinch_of_commute (fun k ↦ B.commute_pastLayerProj_pastPinch k y),
    B.pastPinch_star, ← B.tracial_pastPinch (star (B.pastPinch x) * y),
    B.pastPinch_mul_of_commute]
  intro k
  have h := B.commute_pastLayerProj_pastPinch k x
  have hs := congrArg star h.eq
  rw [star_mul, star_mul, B.star_pastLayerProj] at hs
  exact hs.symm

theorem fwd_pow_add_succ_mul_pastLayerProj (k n : ℕ) :
    B.fwd ^ (k + (n + 1)) * B.pastLayerProj k = 0 := by
  have h1 : B.fwd ^ (k + (n + 1)) * B.sourceProj k = B.fwd ^ (k + (n + 1)) := by
    calc
      B.fwd ^ (k + (n + 1)) * B.sourceProj k
        = (B.fwd ^ (k + (n + 1)) * B.sourceProj (k + (n + 1))) * B.sourceProj k := by
            rw [B.fwd_pow_mul_sourceProj]
      _ = B.fwd ^ (k + (n + 1)) * (B.sourceProj (k + (n + 1)) * B.sourceProj k) := by
            rw [mul_assoc]
      _ = B.fwd ^ (k + (n + 1)) * B.sourceProj (k + (n + 1)) := by
            rw [B.sourceProj_mul_of_ge (by omega)]
      _ = B.fwd ^ (k + (n + 1)) := B.fwd_pow_mul_sourceProj _
  have h2 : B.fwd ^ (k + (n + 1)) * B.sourceProj (k + 1) = B.fwd ^ (k + (n + 1)) := by
    calc
      B.fwd ^ (k + (n + 1)) * B.sourceProj (k + 1)
        = (B.fwd ^ (k + (n + 1)) * B.sourceProj (k + (n + 1))) * B.sourceProj (k + 1) := by
            rw [B.fwd_pow_mul_sourceProj]
      _ = B.fwd ^ (k + (n + 1)) * (B.sourceProj (k + (n + 1)) * B.sourceProj (k + 1)) := by
            rw [mul_assoc]
      _ = B.fwd ^ (k + (n + 1)) * B.sourceProj (k + (n + 1)) := by
            rw [B.sourceProj_mul_of_ge (by omega)]
      _ = B.fwd ^ (k + (n + 1)) := B.fwd_pow_mul_sourceProj _
  rw [pastLayerProj, mul_sub, h1, h2, sub_self]

theorem sourceProj_mul_fwd_pow_succ_mul_pastLayerProj (k n : ℕ) :
    B.sourceProj k * B.fwd ^ (n + 1) * B.pastLayerProj k = 0 := by
  rw [sourceProj, smul_mul_assoc, smul_mul_assoc, mul_assoc (B.bwd ^ k),
    mul_assoc (B.bwd ^ k), ← pow_add,
    B.fwd_pow_add_succ_mul_pastLayerProj k n, mul_zero, smul_zero]

/-- Every positive forward power is strictly off-diagonal with respect to the past causal layers
(`Π^past_k * W^(n + 1) * Π^past_k = 0`). -/
theorem pastLayerProj_mul_fwd_pow_succ_mul_pastLayerProj (k n : ℕ) :
    B.pastLayerProj k * B.fwd ^ (n + 1) * B.pastLayerProj k = 0 := by
  have hps : B.pastLayerProj k * B.sourceProj k = B.pastLayerProj k := by
    rw [pastLayerProj, sub_mul, B.sourceProj_mul_self, B.sourceProj_mul_of_ge (Nat.le_succ k)]
  calc
    B.pastLayerProj k * B.fwd ^ (n + 1) * B.pastLayerProj k
      = (B.pastLayerProj k * B.sourceProj k) * B.fwd ^ (n + 1) * B.pastLayerProj k := by
          rw [hps]
    _ = B.pastLayerProj k * (B.sourceProj k * B.fwd ^ (n + 1) * B.pastLayerProj k) := by
          simp only [mul_assoc]
    _ = 0 := by rw [B.sourceProj_mul_fwd_pow_succ_mul_pastLayerProj, mul_zero]

/-- Causal-layer pinching annihilates every positive power of `B.fwd`. -/
@[simp]
theorem pastPinch_fwd_pow_succ (n : ℕ) : B.pastPinch (B.fwd ^ (n + 1)) = 0 := by
  unfold pastPinch
  exact Finset.sum_eq_zero fun k _ ↦ B.pastLayerProj_mul_fwd_pow_succ_mul_pastLayerProj k n

@[simp]
theorem pastPinch_fwd : B.pastPinch B.fwd = 0 := by
  simpa [pow_one] using B.pastPinch_fwd_pow_succ 0

@[simp]
theorem pastPinch_bwd : B.pastPinch B.bwd = 0 := by
  rw [← star_fwd, B.pastPinch_star, B.pastPinch_fwd, star_zero B.Alg]

@[simp]
theorem pastPinch_symGen : B.pastPinch B.symGen = 0 := by
  rw [symGen, B.pastPinch_add, B.pastPinch_fwd, B.pastPinch_bwd, add_zero]

@[simp]
theorem pastPinch_fluxGen : B.pastPinch B.fluxGen = 0 := by
  rw [fluxGen, B.pastPinch_smul, sub_eq_add_neg, B.pastPinch_add, B.pastPinch_fwd,
    ← neg_one_smul ℂ B.bwd, B.pastPinch_smul, B.pastPinch_bwd, smul_zero, add_zero, smul_zero]

/-- Causal-layer pinching collapses the forward propagator `G_fwd(z)` to `1`. -/
@[simp]
theorem pastPinch_fwdPropagator (z : ℂ) : B.pastPinch (B.fwdPropagator z) = 1 := by
  have hd : 1 ≤ B.causalDepth := by
    by_contra hlt
    have h0 : B.causalDepth = 0 := by omega
    have hpow : B.fwd ^ 0 = 0 := by
      rw [← h0]
      exact B.fwd_pow_causalDepth
    rw [pow_zero] at hpow
    exact one_ne_zero hpow
  rw [B.fwdPropagator_eq_sum_of_pow_eq_zero B.fwd_pow_causalDepth z]
  have hsum : B.pastPinch (∑ k ∈ Finset.range B.causalDepth, z ^ k • B.fwd ^ k) =
      ∑ k ∈ Finset.range B.causalDepth, B.pastPinch (z ^ k • B.fwd ^ k) := by
    change B.pastPinchPosMap (∑ k ∈ Finset.range B.causalDepth, z ^ k • B.fwd ^ k) = _
    rw [map_sum]
    rfl
  rw [hsum, Finset.sum_eq_single 0]
  · rw [pow_zero, pow_zero, one_smul, B.pastPinch_one]
  · intro k _ hk0
    rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨n, rfl⟩
    rw [B.pastPinch_smul, B.pastPinch_fwd_pow_succ, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

@[simp]
theorem futurePinch_fwd : B.futurePinch B.fwd = 0 := by
  have h := B.flipAut_pastPinch B.bwd
  rw [B.pastPinch_bwd, map_zero, B.flipAut_bwd] at h
  exact h.symm

@[simp]
theorem futurePinch_bwd : B.futurePinch B.bwd = 0 := by
  have h := B.flipAut_pastPinch B.fwd
  rw [B.pastPinch_fwd, map_zero, B.flipAut_fwd, star_fwd] at h
  exact h.symm

@[simp]
theorem futurePinch_symGen : B.futurePinch B.symGen = 0 := by
  have h := B.flipAut_pastPinch B.symGen
  rw [B.pastPinch_symGen, map_zero, B.flipAut_symGen] at h
  exact h.symm

@[simp]
theorem futurePinch_fluxGen : B.futurePinch B.fluxGen = 0 := by
  have h := B.flipAut_pastPinch B.fluxGen
  rw [B.pastPinch_fluxGen, map_zero, B.flipAut_fluxGen,
    ← neg_one_smul ℂ B.fluxGen] at h
  have hlin : B.futurePinch ((-1 : ℂ) • B.fluxGen) = (-1 : ℂ) • B.futurePinch B.fluxGen := by
    unfold futurePinch
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
  rw [hlin, neg_one_smul] at h
  exact neg_eq_zero.mp h.symm

end BoundedSystem
