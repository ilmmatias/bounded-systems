module

public import BoundedSystem.Projections
public import BoundedSystem.CausalFiltration

/-!
This module develops algebraic causal complements, causal completions, and projection-localized
`StarSubalgebra`s for any `BoundedSystem`:

- `algComplement S = Set.centralizer S` and `algCompletion S = (S')'`, with Galois closure
  properties and `*-automorphism` covariance.
- Projection-localized causal-diamond subalgebras `localizedSubalgebra P hP`, with isotony,
  commutation with `P`, orthogonality-implies-commutativity (`algComplement`), and `*-automorphism`
  covariance.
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

theorem algComplement_antitone {S T : Set B.Alg} (h : S ⊆ T) :
    algComplement T ⊆ algComplement S :=
  fun _ hx y hy ↦ hx y (h hy)

theorem algCompletion_mono {S T : Set B.Alg} (h : S ⊆ T) :
    algCompletion S ⊆ algCompletion T :=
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

/-- Unital `StarSubalgebra` of elements commuting with `P` whose `(1 - P)`-corner is central in the
`(1 - P)`-corner algebra. -/
def localizedSubalgebra (P : B.Alg) (hP : IsProjection P) : StarSubalgebra ℂ B.Alg where
  carrier := { x : B.Alg |
    x * P = P * x ∧
      ∀ y : B.Alg,
        star (1 - P) * (x * y) * (1 - P) = star (1 - P) * (y * x) * (1 - P) }
  mul_mem' {a b} ha hb := by
    have hQ : (1 - P) * (1 - P) = 1 - P :=
    by simpa only [hP.complement.2.star_eq] using hP.complement.1
    have haQ : a * (1 - P) = (1 - P) * a := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, ha.1]
    have hsplit : (1 - P) * (a * b) * (1 - P) =
        ((1 - P) * a * (1 - P)) * ((1 - P) * b * (1 - P)) := by
      symm
      calc ((1 - P) * a * (1 - P)) * ((1 - P) * b * (1 - P))
          = (1 - P) * a * ((1 - P) * (1 - P)) * b * (1 - P) := by simp only [mul_assoc]
        _ = (1 - P) * (a * (1 - P)) * b * (1 - P) := by rw [hQ]; simp only [mul_assoc]
        _ = ((1 - P) * (1 - P)) * a * b * (1 - P) := by rw [haQ]; simp only [mul_assoc]
        _ = (1 - P) * (a * b) * (1 - P) := by rw [hQ]; simp only [mul_assoc]
    have hQQ : ∀ z : B.Alg, (1 - P) * ((1 - P) * z) = (1 - P) * z := fun z ↦ by
      rw [← mul_assoc, hQ]
    have hQs : star (1 - P) = 1 - P := hP.complement.2.star_eq
    have hbQ : b * (1 - P) = (1 - P) * b := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hb.1]
    refine ⟨by rw [mul_assoc, hb.1, ← mul_assoc, ha.1, mul_assoc], fun y ↦ ?_⟩
    rw [hQs]
    have ha2 : ∀ z : B.Alg, (1 - P) * (a * z) * (1 - P) = (1 - P) * (z * a) * (1 - P) := fun z ↦ by
      have h := ha.2 z; rwa [hQs] at h
    have hb2 : ∀ z : B.Alg, (1 - P) * (b * z) * (1 - P) = (1 - P) * (z * b) * (1 - P) := fun z ↦ by
      have h := hb.2 z; rwa [hQs] at h
    calc (1 - P) * (a * b * y) * (1 - P)
        = (1 - P) * (a * (b * y)) * (1 - P) := by simp only [mul_assoc]
      _ = (1 - P) * (b * y * a) * (1 - P) := ha2 (b * y)
      _ = (1 - P) * (b * (y * a)) * (1 - P) := by simp only [mul_assoc]
      _ = (1 - P) * (y * a * b) * (1 - P) := hb2 (y * a)
      _ = (1 - P) * (y * (a * b)) * (1 - P) := by simp only [mul_assoc]
  one_mem' := ⟨by rw [one_mul, mul_one], fun y ↦ by rw [one_mul, mul_one]⟩
  add_mem' {a b} ha hb :=
    ⟨by rw [add_mul, mul_add, ha.1, hb.1], fun y ↦ by
      simp only [add_mul, mul_add]; rw [ha.2 y, hb.2 y]⟩
  zero_mem' := ⟨by rw [zero_mul, mul_zero], fun y ↦ by simp only [zero_mul, mul_zero]⟩
  algebraMap_mem' c :=
    ⟨Algebra.commutes c P, fun y ↦ by rw [Algebra.commutes]⟩
  star_mem' {a} ha := by
    have hQs : star (1 - P) = 1 - P := hP.complement.2.star_eq
    refine ⟨?_, fun y ↦ ?_⟩
    · have h := congrArg star ha.1
      simpa [star_mul, hP.2.star_eq] using h.symm
    · have h := congrArg star (ha.2 (star y))
      simpa [star_mul, hQs, mul_assoc] using h.symm

theorem self_mem_localizedSubalgebra {P : B.Alg} (hP : IsProjection P) :
    P ∈ localizedSubalgebra P hP :=
  ⟨rfl, fun y ↦ by
    have hQs : star (1 - P) = 1 - P := hP.complement.2.star_eq
    have h0 : (1 - P) * P = 0 := by simpa only [hP.complement.2.star_eq] using hP.complement_mul
    have h0r : P * (1 - P) = 0 := by simpa only [hP.2.star_eq] using hP.mul_complement
    rw [hQs, ← mul_assoc, h0, zero_mul, zero_mul, mul_assoc (1 - P), mul_assoc, h0r, mul_zero,
      mul_zero]⟩

/-- Any two complementary localized subalgebras `localizedSubalgebra (1 - P)` and
`localizedSubalgebra P` commute elementwise. -/
theorem localizedSubalgebra_complement_subset_algComplement {P : B.Alg} (hP : IsProjection P) :
    (localizedSubalgebra (1 - P) hP.complement : Set B.Alg) ⊆
      algComplement (localizedSubalgebra P hP : Set B.Alg) := by
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hQ : IsProjection (1 - P) := hP.complement
  have hQsq : (1 - P) * (1 - P) = 1 - P := by simpa only [hQ.2.star_eq] using hQ.1
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPsq, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPsq, sub_self]
  have h1Q : 1 - (1 - P) = P := sub_sub_cancel 1 P
  intro x hx y hy
  have hxP : x * P = P * x := by
    have h := hx.1
    have h2 : x - x * P = x - P * x := by simpa [mul_sub, sub_mul, mul_one, one_mul] using h
    exact sub_right_inj.mp h2
  have hyQ : y * (1 - P) = (1 - P) * y := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, hy.1]
  have hx_dec : x = P * x * P + (1 - P) * x * (1 - P) := by
    have h1 : x = x * P + x * (1 - P) := by rw [← mul_add, add_sub_cancel, mul_one]
    calc x = x * (P * P) + x * ((1 - P) * (1 - P)) := by rw [hPsq, hQsq]; exact h1
      _ = (x * P) * P + (x * (1 - P)) * (1 - P) := by simp only [mul_assoc]
      _ = P * x * P + (1 - P) * x * (1 - P) := by rw [hxP, hx.1]
  have hy_dec : y = P * y * P + (1 - P) * y * (1 - P) := by
    have h1 : y = y * P + y * (1 - P) := by rw [← mul_add, add_sub_cancel, mul_one]
    calc y = y * (P * P) + y * ((1 - P) * (1 - P)) := by rw [hPsq, hQsq]; exact h1
      _ = (y * P) * P + (y * (1 - P)) * (1 - P) := by simp only [mul_assoc]
      _ = P * y * P + (1 - P) * y * (1 - P) := by rw [hy.1, hyQ]
  have hx_centP : (P * x * P) * (P * y * P) = (P * y * P) * (P * x * P) := by
    have h2 := hx.2 y
    rw [h1Q, hP.2.star_eq] at h2
    calc (P * x * P) * (P * y * P) = P * (x * (P * P)) * y * P := by simp only [mul_assoc]
      _ = P * (x * P) * y * P := by rw [hPsq]
      _ = P * (P * x) * y * P := by rw [hxP]
      _ = (P * P) * (x * y) * P := by simp only [mul_assoc]
      _ = P * (x * y) * P := by rw [hPsq]
      _ = P * (y * x) * P := h2
      _ = (P * P) * (y * x) * P := by rw [hPsq]
      _ = P * (P * y) * x * P := by simp only [mul_assoc]
      _ = P * (y * P) * x * P := by rw [← hy.1]
      _ = P * (y * (P * P)) * x * P := by rw [hPsq]
      _ = (P * y * P) * (P * x * P) := by simp only [mul_assoc]
  have hy_centQ : ((1 - P) * x * (1 - P)) * ((1 - P) * y * (1 - P)) =
      ((1 - P) * y * (1 - P)) * ((1 - P) * x * (1 - P)) := by
    have h2 := hy.2 x
    rw [hQ.2.star_eq] at h2
    calc ((1 - P) * x * (1 - P)) * ((1 - P) * y * (1 - P))
        = (1 - P) * (x * ((1 - P) * (1 - P))) * y * (1 - P) := by simp only [mul_assoc]
      _ = (1 - P) * (x * (1 - P)) * y * (1 - P) := by rw [hQsq]
      _ = (1 - P) * ((1 - P) * x) * y * (1 - P) := by rw [hx.1]
      _ = ((1 - P) * (1 - P)) * (x * y) * (1 - P) := by simp only [mul_assoc]
      _ = (1 - P) * (x * y) * (1 - P) := by rw [hQsq]
      _ = (1 - P) * (y * x) * (1 - P) := h2.symm
      _ = ((1 - P) * (1 - P)) * (y * x) * (1 - P) := by rw [hQsq]
      _ = (1 - P) * ((1 - P) * y) * x * (1 - P) := by simp only [mul_assoc]
      _ = (1 - P) * (y * (1 - P)) * x * (1 - P) := by rw [← hyQ]
      _ = (1 - P) * (y * ((1 - P) * (1 - P))) * x * (1 - P) := by rw [hQsq]
      _ = ((1 - P) * y * (1 - P)) * ((1 - P) * x * (1 - P)) := by simp only [mul_assoc]
  have hcross1 : (P * x * P) * ((1 - P) * y * (1 - P)) = 0 := by
    calc (P * x * P) * ((1 - P) * y * (1 - P))
        = P * x * (P * (1 - P)) * y * (1 - P) := by simp only [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero, zero_mul, zero_mul]
  have hcross2 : ((1 - P) * x * (1 - P)) * (P * y * P) = 0 := by
    calc ((1 - P) * x * (1 - P)) * (P * y * P)
        = (1 - P) * x * ((1 - P) * P) * y * P := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero, zero_mul, zero_mul]
  have hcross3 : (P * y * P) * ((1 - P) * x * (1 - P)) = 0 := by
    calc (P * y * P) * ((1 - P) * x * (1 - P))
        = P * y * (P * (1 - P)) * x * (1 - P) := by simp only [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero, zero_mul, zero_mul]
  have hcross4 : ((1 - P) * y * (1 - P)) * (P * x * P) = 0 := by
    calc ((1 - P) * y * (1 - P)) * (P * x * P)
        = (1 - P) * y * ((1 - P) * P) * x * P := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero, zero_mul, zero_mul]
  change y * x = x * y
  conv_lhs => rw [hy_dec, hx_dec]
  conv_rhs => rw [hx_dec, hy_dec]
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
    hcross1, hcross2, hcross3, hcross4, hx_centP, hy_centQ]

theorem localizedSubalgebra_zero :
    localizedSubalgebra (0 : B.Alg) isProjection_zero = ⊥ := by
  apply le_antisymm
  · intro x hx
    obtain ⟨g0, _, hg0_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
    have hg01 : g0 1 = 1 := by simpa using hg0_one
    have hcent : ∀ y : B.Alg, x * y = y * x := fun y ↦ by
      simpa [sub_zero, one_mul, mul_one] using hx.2 y
    have hxeq : x = g0 x • (1 : B.Alg) := B.trivial_center x g0 hg01 (by
      ext y; change x * y - y * x = 0; exact sub_eq_zero.mpr (hcent y))
    rw [hxeq, ← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_mem ⊥ _
  · exact bot_le

theorem localizedSubalgebra_one :
    localizedSubalgebra (1 : B.Alg) isProjection_one = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨by rw [mul_one, one_mul], fun y ↦ by simp only [sub_self, star_zero, zero_mul]⟩

theorem localizedSubalgebra_map_equiv (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P : B.Alg} (hP : IsProjection P)
    (hFP : IsProjection (Φ P)) :
    (localizedSubalgebra P hP).map Φ.toStarAlgHom = localizedSubalgebra (Φ P) hFP := by
  ext x
  rw [StarSubalgebra.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨by simpa [map_mul] using congrArg Φ ha.1, fun y ↦ ?_⟩
    have h := congrArg Φ (ha.2 (Φ.symm y))
    simpa [map_mul, map_sub, map_one, map_star, Φ.apply_symm_apply] using h
  · intro hx
    refine ⟨Φ.symm x, ⟨?_, fun y ↦ ?_⟩, Φ.apply_symm_apply x⟩
    · simpa [map_mul, Φ.symm_apply_apply] using congrArg Φ.symm hx.1
    · simpa [map_mul, map_sub, map_one, map_star, Φ.symm_apply_apply] using
        congrArg Φ.symm (hx.2 (Φ y))

end GeneralLocalizedSubalgebra
