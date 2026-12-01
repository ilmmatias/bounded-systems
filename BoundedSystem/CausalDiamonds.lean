module

public import BoundedSystem.Projections
public import BoundedSystem.CausalFiltration

/-!
This module develops algebraic causal complements (commutants), causal completions (bicommutants),
causal-filtration region projections, and projection-localized `StarSubalgebra`s on `B.Alg`:

- `algComplement S = Set.centralizer S` and `algCompletion S = (S')'`, with Galois closure
  properties and `B.flipAut` covariance.
- Filtration projections `B.sourceProj k`, `B.targetProj k`, `B.pastLayerProj k`, and
  `B.futureLayerProj k` satisfy `IsProjection`, mutually commute within the past or future
  filtration, and fail to lie in each other's `algComplement` whenever `sourceProj k` and
  `targetProj k` do not commute (as in Level-2 quantum-mixing models).
- Region projections `B.pastRegionProj I` and `B.futureRegionProj I` for finite layer sets
  `I : Finset ℕ`, forming an orthogonal Boolean algebra of projections swapped by `B.flipAut`.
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

theorem isProjection_sourceProj (k : ℕ) : IsProjection (B.sourceProj k) :=
  ⟨B.sourceProj_mul_self k, B.isSelfAdjoint_sourceProj k⟩

theorem isProjection_targetProj (k : ℕ) : IsProjection (B.targetProj k) :=
  ⟨B.targetProj_mul_self k, B.isSelfAdjoint_targetProj k⟩

theorem isProjection_pastLayerProj (k : ℕ) : IsProjection (B.pastLayerProj k) :=
  ⟨B.pastLayerProj_mul_self k, B.star_pastLayerProj k⟩

theorem isProjection_futureLayerProj (k : ℕ) : IsProjection (B.futureLayerProj k) :=
  ⟨B.futureLayerProj_mul_self k, B.star_futureLayerProj k⟩

theorem sourceProj_mem_algComplement_sourceProj (j k : ℕ) :
    B.sourceProj j ∈ algComplement ({B.sourceProj k} : Set B.Alg) := by
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact (B.commute_sourceProj k j).eq

theorem targetProj_mem_algComplement_targetProj (j k : ℕ) :
    B.targetProj j ∈ algComplement ({B.targetProj k} : Set B.Alg) := by
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact (B.commute_targetProj k j).eq

theorem pastLayerProj_mem_algComplement_pastLayerProj (j k : ℕ) :
    B.pastLayerProj j ∈ algComplement ({B.pastLayerProj k} : Set B.Alg) := by
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  by_cases h : k = j
  · subst h; rfl
  · rw [B.pastLayerProj_mul_of_ne h, B.pastLayerProj_mul_of_ne (Ne.symm h)]

theorem futureLayerProj_mem_algComplement_futureLayerProj (j k : ℕ) :
    B.futureLayerProj j ∈ algComplement ({B.futureLayerProj k} : Set B.Alg) := by
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  by_cases h : k = j
  · subst h; rfl
  · rw [B.futureLayerProj_mul_of_ne h, B.futureLayerProj_mul_of_ne (Ne.symm h)]

/-- In any Level-2 quantum-mixing system where `sourceProj k` and `targetProj k` fail to commute,
the past projection lies outside the algebraic causal complement of the future projection. -/
theorem sourceProj_not_mem_algComplement_targetProj {k : ℕ}
    (hnc : ¬ Commute (B.sourceProj k) (B.targetProj k)) :
    B.sourceProj k ∉ algComplement ({B.targetProj k} : Set B.Alg) := by
  intro hmem
  exact hnc (hmem (B.targetProj k) (Set.mem_singleton _)).symm

/-- Projection onto a finite set `I : Finset ℕ` of past causal rank layers. -/
noncomputable def pastRegionProj (I : Finset ℕ) : B.Alg :=
  ∑ k ∈ I, B.pastLayerProj k

/-- Projection onto a finite set `I : Finset ℕ` of future causal rank layers. -/
noncomputable def futureRegionProj (I : Finset ℕ) : B.Alg :=
  ∑ k ∈ I, B.futureLayerProj k

@[simp]
theorem pastRegionProj_empty : B.pastRegionProj ∅ = 0 := by
  simp [pastRegionProj]

@[simp]
theorem futureRegionProj_empty : B.futureRegionProj ∅ = 0 := by
  simp [futureRegionProj]

@[simp]
theorem pastRegionProj_singleton (k : ℕ) : B.pastRegionProj {k} = B.pastLayerProj k := by
  simp [pastRegionProj]

@[simp]
theorem futureRegionProj_singleton (k : ℕ) : B.futureRegionProj {k} = B.futureLayerProj k := by
  simp [futureRegionProj]

@[simp]
theorem pastRegionProj_range_causalDepth : B.pastRegionProj (Finset.range B.causalDepth) = 1 :=
  B.sum_pastLayerProj

@[simp]
theorem futureRegionProj_range_causalDepth :
    B.futureRegionProj (Finset.range B.causalDepth) = 1 :=
  B.sum_futureLayerProj

@[simp]
theorem star_pastRegionProj (I : Finset ℕ) : star (B.pastRegionProj I) = B.pastRegionProj I := by
  rw [pastRegionProj, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ B.star_pastLayerProj k

@[simp]
theorem star_futureRegionProj (I : Finset ℕ) :
    star (B.futureRegionProj I) = B.futureRegionProj I := by
  rw [futureRegionProj, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ B.star_futureLayerProj k

@[simp]
theorem flipAut_pastRegionProj (I : Finset ℕ) :
    B.flipAut (B.pastRegionProj I) = B.futureRegionProj I := by
  rw [pastRegionProj, futureRegionProj, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ B.flipAut_pastLayerProj k

@[simp]
theorem flipAut_futureRegionProj (I : Finset ℕ) :
    B.flipAut (B.futureRegionProj I) = B.pastRegionProj I := by
  rw [futureRegionProj, pastRegionProj, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ B.flipAut_futureLayerProj k

@[simp]
theorem signAut_pastRegionProj (I : Finset ℕ) :
    B.signAut (B.pastRegionProj I) = B.pastRegionProj I := by
  rw [pastRegionProj, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ B.signAut_pastLayerProj k

@[simp]
theorem signAut_futureRegionProj (I : Finset ℕ) :
    B.signAut (B.futureRegionProj I) = B.futureRegionProj I := by
  rw [futureRegionProj, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ B.signAut_futureLayerProj k

theorem pastRegionProj_mul_pastRegionProj (I J : Finset ℕ) :
    B.pastRegionProj I * B.pastRegionProj J = B.pastRegionProj (I ∩ J) := by
  rw [pastRegionProj, pastRegionProj, pastRegionProj, Finset.sum_mul]
  trans (∑ i ∈ I, if i ∈ J then B.pastLayerProj i else 0)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · exact B.pastLayerProj_mul_self i
      · intro j _ hji
        exact B.pastLayerProj_mul_of_ne hji.symm
      · intro hmem
        exact absurd hi hmem
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact B.pastLayerProj_mul_of_ne (fun h ↦ hi (h ▸ hj))
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp [Finset.mem_inter]

theorem futureRegionProj_mul_futureRegionProj (I J : Finset ℕ) :
    B.futureRegionProj I * B.futureRegionProj J = B.futureRegionProj (I ∩ J) := by
  have h := congrArg B.flipAut (B.pastRegionProj_mul_pastRegionProj I J)
  simpa [map_mul] using h

@[simp]
theorem pastRegionProj_mul_self (I : Finset ℕ) :
    B.pastRegionProj I * B.pastRegionProj I = B.pastRegionProj I := by
  rw [B.pastRegionProj_mul_pastRegionProj, Finset.inter_self]

@[simp]
theorem futureRegionProj_mul_self (I : Finset ℕ) :
    B.futureRegionProj I * B.futureRegionProj I = B.futureRegionProj I := by
  rw [B.futureRegionProj_mul_futureRegionProj, Finset.inter_self]

theorem isProjection_pastRegionProj (I : Finset ℕ) : IsProjection (B.pastRegionProj I) :=
  ⟨B.pastRegionProj_mul_self I, B.star_pastRegionProj I⟩

theorem isProjection_futureRegionProj (I : Finset ℕ) : IsProjection (B.futureRegionProj I) :=
  ⟨B.futureRegionProj_mul_self I, B.star_futureRegionProj I⟩

theorem pastRegionProj_mul_of_subset {I J : Finset ℕ} (h : I ⊆ J) :
    B.pastRegionProj I * B.pastRegionProj J = B.pastRegionProj I := by
  rw [B.pastRegionProj_mul_pastRegionProj, Finset.inter_eq_left.mpr h]

theorem futureRegionProj_mul_of_subset {I J : Finset ℕ} (h : I ⊆ J) :
    B.futureRegionProj I * B.futureRegionProj J = B.futureRegionProj I := by
  rw [B.futureRegionProj_mul_futureRegionProj, Finset.inter_eq_left.mpr h]

theorem pastRegionProj_mul_of_disjoint {I J : Finset ℕ} (h : Disjoint I J) :
    B.pastRegionProj I * B.pastRegionProj J = 0 := by
  rw [B.pastRegionProj_mul_pastRegionProj, Finset.disjoint_iff_inter_eq_empty.mp h,
    B.pastRegionProj_empty]

theorem futureRegionProj_mul_of_disjoint {I J : Finset ℕ} (h : Disjoint I J) :
    B.futureRegionProj I * B.futureRegionProj J = 0 := by
  rw [B.futureRegionProj_mul_futureRegionProj, Finset.disjoint_iff_inter_eq_empty.mp h,
    B.futureRegionProj_empty]

/-- The unital `StarSubalgebra` of observables localized on an orthogonal projection `P`:
elements `a ∈ B.Alg` that act as a scalar multiple of `1 - P` on the complementary subspace
on both sides. -/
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

theorem isProjection_zero : IsProjection (0 : B.Alg) :=
  ⟨mul_zero 0, by change star (0 : B.Alg) = 0; exact star_zero B.Alg⟩

theorem isProjection_one : IsProjection (1 : B.Alg) :=
  ⟨mul_one 1, by change star (1 : B.Alg) = 1; exact star_one B.Alg⟩

theorem localizedSubalgebra_zero :
    B.localizedSubalgebra 0 B.isProjection_zero = ⊥ := by
  apply le_antisymm
  · rintro a ⟨c, hla, _⟩
    rw [sub_zero, one_mul] at hla
    rw [hla, ← Algebra.algebraMap_eq_smul_one]
    exact (⊥ : StarSubalgebra ℂ B.Alg).algebraMap_mem' c
  · exact bot_le

theorem localizedSubalgebra_one :
    B.localizedSubalgebra 1 B.isProjection_one = ⊤ := by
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
