module

public import BoundedSystem.Projections
public import BoundedSystem.CausalFiltration

/-!
This module develops algebraic causal complements, causal completions, and projection-localized
`StarSubalgebra`s:

- `algComplement S = Set.centralizer S` and `algCompletion S = (S')'`, with Galois closure
  properties and `*-automorphism` covariance.
- Projection-localized causal-diamond subalgebras `localizedSubalgebra P hP`, with isotony,
  commutation with `P`, orthogonality-implies-commutativity (`algComplement`), and
  `*-automorphism` covariance.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section AlgebraicCausalComplement

variable {B : BoundedSystem.{u}}

def algComplement (S : Set B.Alg) : Set B.Alg :=
  Set.centralizer S

def algCompletion (S : Set B.Alg) : Set B.Alg :=
  algComplement (algComplement S)

theorem subset_algCompletion (S : Set B.Alg) : S ⊆ algCompletion S := by
  intro x hx y hy
  exact (hy x hx).symm

theorem algComplement_antitone {S₁ S₂ : Set B.Alg} (h : S₁ ⊆ S₂) :
    algComplement S₂ ⊆ algComplement S₁ :=
  fun _ hx y hy ↦ hx y (h hy)

theorem algCompletion_mono {S₁ S₂ : Set B.Alg} (h : S₁ ⊆ S₂) :
    algCompletion S₁ ⊆ algCompletion S₂ :=
  algComplement_antitone (algComplement_antitone h)

@[simp]
theorem algComplement_algCompletion (S : Set B.Alg) :
    algComplement (algCompletion S) = algComplement S :=
  Set.Subset.antisymm (algComplement_antitone (subset_algCompletion S))
    (subset_algCompletion (algComplement S))

@[simp]
theorem algCompletion_algCompletion (S : Set B.Alg) :
    algCompletion (algCompletion S) = algCompletion S := by
  rw [algCompletion, algComplement_algCompletion]
  rfl

theorem commute_of_mem_algCompletion_of_mem_algComplement {S : Set B.Alg} {x y : B.Alg}
    (hx : x ∈ algCompletion S) (hy : y ∈ algComplement S) : Commute x y :=
  (hx y hy).symm

end AlgebraicCausalComplement

theorem algComplement_image_equiv {B : BoundedSystem.{u}}
    (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (S : Set B.Alg) :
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

theorem algCompletion_image_equiv {B : BoundedSystem.{u}}
    (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (S : Set B.Alg) :
    algCompletion (Φ '' S) = Φ '' (algCompletion S) := by
  rw [algCompletion, algComplement_image_equiv, algComplement_image_equiv]
  rfl

section GeneralLocalizedSubalgebra

variable {B : BoundedSystem.{u}}

/-- The unital `StarSubalgebra` of observables localized on an orthogonal projection `P`, consisting
of elements acting as a scalar multiple of `1 - P` on the complementary subspace on both sides. -/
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
    P ∈ localizedSubalgebra P hP :=
  ⟨0, by rw [hP.complement_mul, zero_smul], by rw [hP.mul_complement, zero_smul]⟩

theorem corner_mem_localizedSubalgebra {P : B.Alg} (hP : IsProjection P) (x : B.Alg) :
    P * x * P ∈ localizedSubalgebra P hP := by
  refine ⟨0, ?_, ?_⟩
  · rw [zero_smul, ← mul_assoc, ← mul_assoc, hP.complement_mul, zero_mul, zero_mul]
  · rw [zero_smul, mul_assoc, hP.mul_complement, mul_zero]

/-- Every observable in `localizedSubalgebra P hP` commutes with `P`. -/
theorem commute_of_mem_localizedSubalgebra {P x : B.Alg} (hP : IsProjection P)
    (hx : x ∈ localizedSubalgebra P hP) : Commute x P := by
  rcases hx with ⟨c, hl, hr⟩
  have hsub : (1 - P) * x = x * (1 - P) := hl.trans hr.symm
  rw [sub_mul, one_mul, mul_sub, mul_one] at hsub
  change x * P = P * x
  exact (sub_right_inj.mp hsub).symm

/-- Isotony of localized subalgebras under projection order `P * Q = P`. -/
theorem localizedSubalgebra_mono {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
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
theorem localizedSubalgebra_subset_algComplement {P Q : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (hPQ : P * Q = 0) :
    (localizedSubalgebra P hP : Set B.Alg) ⊆ algComplement (localizedSubalgebra Q hQ :
      Set B.Alg) := by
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
    localizedSubalgebra (0 : B.Alg) isProjection_zero = ⊥ := by
  apply le_antisymm
  · rintro a ⟨c, hla, _⟩
    rw [sub_zero, one_mul] at hla
    rw [hla, ← Algebra.algebraMap_eq_smul_one]
    exact (⊥ : StarSubalgebra ℂ B.Alg).algebraMap_mem' c
  · exact bot_le

theorem localizedSubalgebra_one :
    localizedSubalgebra (1 : B.Alg) isProjection_one = ⊤ := by
  apply top_unique
  intro a _
  exact ⟨0, by rw [sub_self, zero_mul, smul_zero], by rw [sub_self, mul_zero, smul_zero]⟩

theorem localizedSubalgebra_congr {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (h : P = Q) : localizedSubalgebra P hP = localizedSubalgebra Q hQ := by
  subst h; rfl

theorem localizedSubalgebra_map_equiv (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P : B.Alg} (hP : IsProjection P)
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
