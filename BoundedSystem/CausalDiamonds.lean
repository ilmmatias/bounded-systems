module

public import BoundedSystem.Projections
public import BoundedSystem.CausalFiltration

/-!
This module develops algebraic causal complements (commutants), causal completions (bicommutants),
dyadic region projections, and projection-localized `StarSubalgebra`s on `B.Alg`:

- `algComplement S = Set.centralizer S` and `algCompletion S = (S')'`, with Galois closure
  properties and `*-automorphism` covariance.
- Region projections `B.dyadicRegionProj k I` for finite cell sets `I : Finset ℕ`, forming an
  orthogonal Boolean algebra of projections inside `B.dyadicCore` with vacuum weight
  `(I ∩ range (2^k)).card * 2⁻ᵏ`.
- Projection-localized causal-diamond subalgebras `B.localizedSubalgebra P hP`, with isotony,
  orthogonality-implies-commutativity (`algComplement`), and `B.flipAut` covariance.
-/

@[expose] public section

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

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Projection onto the dyadic cells `I ∩ range (2 ^ k)` at resolution scale `k`. -/
noncomputable def dyadicRegionProj (k : ℕ) (I : Finset ℕ) : B.Alg :=
  ∑ i ∈ I ∩ Finset.range (2 ^ k), B.dyadicProj k i

/-- Reversed cell index set at scale `k` under `i ↦ 2 ^ k - 1 - i`. -/
def dyadicFlipSet (k : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (I ∩ Finset.range (2 ^ k)).image (fun i ↦ 2 ^ k - 1 - i)

@[simp]
theorem dyadicRegionProj_empty (k : ℕ) : B.dyadicRegionProj k ∅ = 0 := by
  simp [dyadicRegionProj]

theorem dyadicRegionProj_singleton {k i : ℕ} (hi : i < 2 ^ k) :
    B.dyadicRegionProj k {i} = B.dyadicProj k i := by
  unfold dyadicRegionProj
  have h : ({i} : Finset ℕ) ∩ Finset.range (2 ^ k) = {i} := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_range]
    constructor
    · exact fun hj ↦ hj.1
    · rintro rfl; exact ⟨rfl, hi⟩
  rw [h, Finset.sum_singleton]

@[simp]
theorem dyadicRegionProj_range (k : ℕ) :
    B.dyadicRegionProj k (Finset.range (2 ^ k)) = 1 := by
  rw [dyadicRegionProj, Finset.inter_self, B.dyadicProj_sum]

theorem dyadicRegionProj_mem_dyadicCore (k : ℕ) (I : Finset ℕ) :
    B.dyadicRegionProj k I ∈ B.dyadicCore :=
  sum_mem fun i hi ↦
    B.dyadicProj_mem_dyadicCore k i (Finset.mem_range.mp (Finset.mem_inter.mp hi).2)

@[simp]
theorem star_dyadicRegionProj (k : ℕ) (I : Finset ℕ) :
    star (B.dyadicRegionProj k I) = B.dyadicRegionProj k I := by
  rw [dyadicRegionProj, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (B.isProjection_dyadicProj k i).2.star_eq

@[simp]
theorem signAut_dyadicRegionProj (k : ℕ) (I : Finset ℕ) :
    B.signAut (B.dyadicRegionProj k I) = B.dyadicRegionProj k I :=
  B.signAut_eq_self_of_mem_dyadicCore (B.dyadicRegionProj_mem_dyadicCore k I)

theorem flipAut_dyadicRegionProj (k : ℕ) (I : Finset ℕ) :
    B.flipAut (B.dyadicRegionProj k I) = B.dyadicRegionProj k (dyadicFlipSet k I) := by
  unfold dyadicRegionProj dyadicFlipSet
  have hsub : (I ∩ Finset.range (2 ^ k)).image (fun i ↦ 2 ^ k - 1 - i) ∩ Finset.range (2 ^ k) =
      (I ∩ Finset.range (2 ^ k)).image (fun i ↦ 2 ^ k - 1 - i) := by
    refine Finset.inter_eq_left.mpr ?_
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi_lt : i < 2 ^ k := Finset.mem_range.mp (Finset.mem_inter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  rw [hsub, map_sum, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact B.flipAut_dyadicProj k i (Finset.mem_range.mp (Finset.mem_inter.mp hi).2)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ < 2 ^ k := Finset.mem_range.mp (Finset.mem_inter.mp hi₁).2
    have h2 : i₂ < 2 ^ k := Finset.mem_range.mp (Finset.mem_inter.mp hi₂).2
    dsimp only at heq
    omega

theorem dyadicRegionProj_mul (k : ℕ) (I J : Finset ℕ) :
    B.dyadicRegionProj k I * B.dyadicRegionProj k J = B.dyadicRegionProj k (I ∩ J) := by
  unfold dyadicRegionProj
  rw [Finset.sum_mul]
  trans (∑ i ∈ I ∩ Finset.range (2 ^ k), if i ∈ J then B.dyadicProj k i else 0)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < 2 ^ k := Finset.mem_range.mp (Finset.mem_inter.mp hi).2
    rw [Finset.mul_sum]
    by_cases hiJ : i ∈ J
    · rw [ite_eq_left hiJ, Finset.sum_eq_single i]
      · exact (B.isProjection_dyadicProj k i).1
      · intro j hj hne
        have hj_lt : j < 2 ^ k := Finset.mem_range.mp (Finset.mem_inter.mp hj).2
        exact B.dyadicProj_mul_of_ne hi_lt hj_lt hne.symm
      · intro hnot
        exact absurd (Finset.mem_inter.mpr ⟨hiJ, Finset.mem_range.mpr hi_lt⟩) hnot
    · rw [ite_eq_right hiJ]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < 2 ^ k := Finset.mem_range.mp (Finset.mem_inter.mp hj).2
      have hjJ : j ∈ J := (Finset.mem_inter.mp hj).1
      exact B.dyadicProj_mul_of_ne hi_lt hj_lt (fun h ↦ hiJ (h ▸ hjJ))
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto

@[simp]
theorem dyadicRegionProj_mul_self (k : ℕ) (I : Finset ℕ) :
    B.dyadicRegionProj k I * B.dyadicRegionProj k I = B.dyadicRegionProj k I := by
  rw [B.dyadicRegionProj_mul, Finset.inter_self]

theorem isProjection_dyadicRegionProj (k : ℕ) (I : Finset ℕ) :
    IsProjection (B.dyadicRegionProj k I) :=
  ⟨B.dyadicRegionProj_mul_self k I, B.star_dyadicRegionProj k I⟩

theorem dyadicRegionProj_mul_of_subset (k : ℕ) {I J : Finset ℕ} (h : I ⊆ J) :
    B.dyadicRegionProj k I * B.dyadicRegionProj k J = B.dyadicRegionProj k I := by
  rw [B.dyadicRegionProj_mul, Finset.inter_eq_left.mpr h]

theorem dyadicRegionProj_mul_of_disjoint (k : ℕ) {I J : Finset ℕ} (h : Disjoint I J) :
    B.dyadicRegionProj k I * B.dyadicRegionProj k J = 0 := by
  rw [B.dyadicRegionProj_mul, Finset.disjoint_iff_inter_eq_empty.mp h, B.dyadicRegionProj_empty]

/-- Vacuum expectation of a dyadic region projection equals its normalized cell count. -/
theorem vacuum_dyadicRegionProj (k : ℕ) (I : Finset ℕ) :
    B.vacuum (B.dyadicRegionProj k I) =
      ((I ∩ Finset.range (2 ^ k)).card : ℂ) * ((2 : ℂ) ^ k)⁻¹ := by
  rw [dyadicRegionProj, map_sum]
  have hterm : ∀ i ∈ I ∩ Finset.range (2 ^ k), B.vacuum (B.dyadicProj k i) = ((2 : ℂ) ^ k)⁻¹ :=
    fun i hi ↦ B.vacuum_dyadicProj k i (Finset.mem_range.mp (Finset.mem_inter.mp hi).2)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- The unital `StarSubalgebra` of observables localized on an orthogonal projection `P`, consisting
of elements `a ∈ B.Alg` acting as a scalar multiple of `1 - P` on the complementary subspace on both
sides. -/
def localizedSubalgebra (P : B.Alg) (hP : IsProjection P) : StarSubalgebra ℂ B.Alg where
  carrier := { a : B.Alg | ∃ c : ℂ, (1 - P) * a = c • (1 - P) ∧ a * (1 - P) = c • (1 - P) }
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

theorem self_mem_localizedSubalgebra {P : B.Alg} (hP : IsProjection P) :
    P ∈ B.localizedSubalgebra P hP :=
  ⟨0, by rw [hP.complement_mul, zero_smul], by rw [hP.mul_complement, zero_smul]⟩

theorem corner_mem_localizedSubalgebra {P : B.Alg} (hP : IsProjection P) (x : B.Alg) :
    P * x * P ∈ B.localizedSubalgebra P hP := by
  refine ⟨0, ?_, ?_⟩
  · rw [zero_smul, ← mul_assoc, ← mul_assoc, hP.complement_mul, zero_mul, zero_mul]
  · rw [zero_smul, mul_assoc, hP.mul_complement, mul_zero]

/-- Isotony of localized subalgebras under projection order `P * Q = P`. -/
theorem localizedSubalgebra_mono {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hPQ : P * Q = P) :
    B.localizedSubalgebra P hP ≤ B.localizedSubalgebra Q hQ := by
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
theorem localizedSubalgebra_subset_algComplement {P Q : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (hPQ : P * Q = 0) :
    (B.localizedSubalgebra P hP : Set B.Alg) ⊆
      algComplement (B.localizedSubalgebra Q hQ : Set B.Alg) := by
  have hQP : Q * P = 0 := by
    have h := congrArg star hPQ
    rwa [star_mul, hP.2.star_eq, hQ.2.star_eq, star_zero] at h
  rintro a ⟨ca, hla, hra⟩ b ⟨cb, hlb, hrb⟩
  let a₀ : B.Alg := a - ca • (1 : B.Alg)
  let b₀ : B.Alg := b - cb • (1 : B.Alg)
  have ha : a = ca • (1 : B.Alg) + a₀ := by simp [a₀]
  have hb : b = cb • (1 : B.Alg) + b₀ := by simp [b₀]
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
    b * a = (cb • (1 : B.Alg) + b₀) * (ca • (1 : B.Alg) + a₀) := by rw [← ha, ← hb]
    _ = (cb * ca) • (1 : B.Alg) + cb • a₀ + (ca • b₀ + b₀ * a₀) := by
          rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one,
            smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    _ = (ca * cb) • (1 : B.Alg) + ca • b₀ + (cb • a₀ + a₀ * b₀) := by
          rw [hba0, hab0, mul_comm cb ca]; abel
    _ = (ca • (1 : B.Alg) + a₀) * (cb • (1 : B.Alg) + b₀) := by
          rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one,
            smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    _ = a * b := by rw [← ha, ← hb]

theorem localizedSubalgebra_zero :
    B.localizedSubalgebra 0 isProjection_zero = ⊥ := by
  apply le_antisymm
  · rintro a ⟨c, hla, _⟩
    rw [sub_zero, one_mul] at hla
    rw [hla, ← Algebra.algebraMap_eq_smul_one]
    exact (⊥ : StarSubalgebra ℂ B.Alg).algebraMap_mem' c
  · exact bot_le

theorem localizedSubalgebra_one :
    B.localizedSubalgebra 1 isProjection_one = ⊤ := by
  apply top_unique
  intro a _
  exact ⟨0, by rw [sub_self, zero_mul, smul_zero], by rw [sub_self, mul_zero, smul_zero]⟩

theorem localizedSubalgebra_congr {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (h : P = Q) : B.localizedSubalgebra P hP = B.localizedSubalgebra Q hQ := by
  subst h; rfl

theorem localizedSubalgebra_map_flipAut {P : B.Alg} (hP : IsProjection P)
    (hFP : IsProjection (B.flipAut P)) :
    (B.localizedSubalgebra P hP).map B.flipAut.toStarAlgHom =
      B.localizedSubalgebra (B.flipAut P) hFP := by
  ext x
  simp only [StarSubalgebra.mem_map]
  constructor
  · rintro ⟨a, ⟨c, hla, hra⟩, rfl⟩
    refine ⟨c, ?_, ?_⟩
    · have h := congrArg B.flipAut hla
      simpa [map_mul, map_sub, map_one, map_smul] using h
    · have h := congrArg B.flipAut hra
      simpa [map_mul, map_sub, map_one, map_smul] using h
  · rintro ⟨c, hlx, hrx⟩
    refine ⟨B.flipAut x, ⟨c, ?_, ?_⟩, B.flipAut_flipAut x⟩
    · have h := congrArg B.flipAut hlx
      simpa [map_mul, map_sub, map_one, map_smul, B.flipAut_flipAut] using h
    · have h := congrArg B.flipAut hrx
      simpa [map_mul, map_sub, map_one, map_smul, B.flipAut_flipAut] using h

end BoundedSystem
