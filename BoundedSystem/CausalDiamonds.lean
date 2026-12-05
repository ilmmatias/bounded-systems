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

/-- Unital `StarSubalgebra` of elements commuting with `P` whose `(1 - P)`-corner is central in the
`(1 - P)`-corner algebra. -/
def localizedSubalgebra (P : B.Alg) (hP : IsProjection P) : StarSubalgebra ℂ B.Alg where
  carrier := { x : B.Alg |
    x * P = P * x ∧
      ∀ y : B.Alg,
        (1 - P) * x * (1 - P) * y * (1 - P) = (1 - P) * y * (1 - P) * x * (1 - P) }
  mul_mem' {a b} ha hb := by
    have hQ : (1 - P) * (1 - P) = 1 - P := hP.complement.1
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
    refine ⟨by rw [mul_assoc, hb.1, ← mul_assoc, ha.1, mul_assoc], fun y ↦ ?_⟩
    calc (1 - P) * (a * b) * (1 - P) * y * (1 - P)
        = (1 - P) * a * (1 - P) * ((1 - P) * b * (1 - P) * y * (1 - P)) := by
          rw [hsplit]; simp only [mul_assoc]
      _ = (1 - P) * a * (1 - P) * ((1 - P) * y * (1 - P) * b * (1 - P)) := by rw [hb.2 y]
      _ = ((1 - P) * a * (1 - P) * y * (1 - P)) * (b * (1 - P)) := by
          simp only [mul_assoc, hQQ]
      _ = ((1 - P) * y * (1 - P) * a * (1 - P)) * (b * (1 - P)) := by rw [ha.2 y]
      _ = (1 - P) * y * (((1 - P) * a * (1 - P)) * ((1 - P) * b * (1 - P))) := by
          simp only [mul_assoc, hQQ]
      _ = (1 - P) * y * (1 - P) * (a * b) * (1 - P) := by
          rw [← hsplit]; simp only [mul_assoc]
  one_mem' := ⟨by rw [one_mul, mul_one], fun y ↦ by
    rw [mul_one, mul_one, hP.complement.1, mul_assoc ((1 - P) * y), hP.complement.1]⟩
  add_mem' {a b} ha hb :=
    ⟨by rw [add_mul, mul_add, ha.1, hb.1], fun y ↦ by
      simp only [mul_add, add_mul]
      rw [ha.2 y, hb.2 y]⟩
  zero_mem' := ⟨by rw [zero_mul, mul_zero], fun y ↦ by simp only [mul_zero, zero_mul]⟩
  algebraMap_mem' c :=
    ⟨Algebra.commutes c P, fun y ↦ by
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [mul_smul_comm, smul_mul_assoc, mul_one]
      rw [hP.complement.1, mul_assoc ((1 - P) * y), hP.complement.1]⟩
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
    have h0 : (1 - P) * P = 0 := hP.complement_mul
    rw [h0, zero_mul, zero_mul, zero_mul, mul_assoc ((1 - P) * y), h0, mul_zero, zero_mul]⟩

theorem corner_mem_localizedSubalgebra {P : B.Alg} (hP : IsProjection P) (x : B.Alg) :
    P * x * P ∈ localizedSubalgebra P hP := by
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [mul_assoc (P * x), hP.1, ← mul_assoc P (P * x), ← mul_assoc P P, hP.1]
  · have h1 : (1 - P) * (P * x * P) = 0 := by
      rw [← mul_assoc, ← mul_assoc, hP.complement_mul, zero_mul, zero_mul]
    rw [h1, zero_mul, zero_mul, zero_mul, mul_assoc ((1 - P) * y), h1, mul_zero, zero_mul]

/-- Every element in `localizedSubalgebra P hP` commutes with `P`. -/
theorem commute_of_mem_localizedSubalgebra {P x : B.Alg} (hP : IsProjection P)
    (hx : x ∈ localizedSubalgebra P hP) : Commute x P :=
  hx.1

/-- Isotony of localized subalgebras under projection order `P * Q = P`. -/
theorem localizedSubalgebra_mono {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hPQ : P * Q = P) :
    localizedSubalgebra P hP ≤ localizedSubalgebra Q hQ := by
  have hQP : Q * P = P := by
    have h := congrArg star hPQ
    rwa [star_mul, hP.2.star_eq, hQ.2.star_eq] at h
  have h1Q1P : (1 - Q) * (1 - P) = 1 - Q := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hQP]; abel
  have h1P1Q : (1 - P) * (1 - Q) = 1 - Q := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hPQ]; abel
  intro x hx
  have hx1P : x * (1 - P) = (1 - P) * x := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, hx.1]
  have h1 : (1 - P) * x * (1 - P) = x * (1 - P) := by
    rw [← hx1P, mul_assoc, hP.complement.1]
  have h2 : (1 - P) * x * (1 - P) = (1 - P) * x := by
    rw [h1, hx1P]
  have hxQ1 : x * (1 - Q) = (1 - Q) * x := by
    calc x * (1 - Q)
        = (x * (1 - P)) * (1 - Q) * (1 - P) := by
          rw [mul_assoc (x * (1 - P)), h1Q1P, mul_assoc, h1P1Q]
      _ = (1 - P) * x * (1 - P) * (1 - Q) * (1 - P) := by rw [h1]
      _ = (1 - P) * (1 - Q) * (1 - P) * x * (1 - P) := hx.2 (1 - Q)
      _ = (1 - Q) * ((1 - P) * x * (1 - P)) := by rw [h1P1Q]; simp only [mul_assoc]
      _ = (1 - Q) * x := by rw [h2, ← mul_assoc, h1Q1P]
  have hxQ : x * Q = Q * x := by
    calc x * Q = x - x * (1 - Q) := by rw [mul_sub, mul_one, sub_sub_cancel]
      _ = x - (1 - Q) * x := by rw [hxQ1]
      _ = Q * x := by rw [sub_mul, one_mul, sub_sub_cancel]
  refine ⟨hxQ, fun y ↦ ?_⟩
  have hL1 : ∀ z : B.Alg, (1 - Q) * ((1 - P) * z) = (1 - Q) * z := fun z ↦ by
    rw [← mul_assoc, h1Q1P]
  have hL2 : ∀ z : B.Alg, (1 - Q) * ((1 - Q) * z) = (1 - Q) * z := fun z ↦ by
    rw [← mul_assoc, hQ.complement.1]
  calc (1 - Q) * x * (1 - Q) * y * (1 - Q)
      = (1 - Q) * ((1 - P) * x * (1 - P) * ((1 - Q) * y * (1 - Q)) * (1 - P)) * (1 - Q) := by
        rw [h2]; simp only [mul_assoc, hL1, h1P1Q, hQ.complement.1]
    _ = (1 - Q) * ((1 - P) * ((1 - Q) * y * (1 - Q)) * (1 - P) * x * (1 - P)) * (1 - Q) := by
        rw [hx.2 ((1 - Q) * y * (1 - Q))]
    _ = (1 - Q) * y * (1 - Q) * x * (1 - Q) := by
        simp only [mul_assoc, hL1, h1P1Q, hL2]

/-- If `P * Q = 0`, every element localized on `P` lies in the algebraic causal complement of the
subalgebra localized on `Q`. -/
theorem localizedSubalgebra_subset_algComplement {P Q : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (hPQ : P * Q = 0) :
    (localizedSubalgebra P hP : Set B.Alg) ⊆
      algComplement (localizedSubalgebra Q hQ : Set B.Alg) := by
  have hQP : Q * P = 0 := by
    have h := congrArg star hPQ
    rwa [star_mul, hP.2.star_eq, hQ.2.star_eq, star_zero] at h
  have hP1Q : P * (1 - Q) = P := by rw [mul_sub, mul_one, hPQ, sub_zero]
  have h1QP : (1 - Q) * P = P := by rw [sub_mul, one_mul, hQP, sub_zero]
  have hQ1P : Q * (1 - P) = Q := by rw [mul_sub, mul_one, hQP, sub_zero]
  have h1PQ : (1 - P) * Q = Q := by rw [sub_mul, one_mul, hPQ, sub_zero]
  intro x hx y hy
  have hx_dec : x = P * x * P + (1 - P) * x * (1 - P) := by
    have hx1P : x * (1 - P) = (1 - P) * x := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hx.1]
    rw [← hx.1, mul_assoc, hP.1, ← hx1P, mul_assoc, hP.complement.1, ← mul_add, add_sub_cancel,
      mul_one]
  have hy_dec : y = Q * y * Q + (1 - Q) * y * (1 - Q) := by
    have hy1Q : y * (1 - Q) = (1 - Q) * y := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hy.1]
    rw [← hy.1, mul_assoc, hQ.1, ← hy1Q, mul_assoc, hQ.complement.1, ← mul_add, add_sub_cancel,
      mul_one]
  let x1 : B.Alg := P * x * P
  let x2 : B.Alg := (1 - P) * x * (1 - P)
  let y1 : B.Alg := Q * y * Q
  let y2 : B.Alg := (1 - Q) * y * (1 - Q)
  have hc11 : y1 * x1 = x1 * y1 := by
    have h1 : y1 * x1 = 0 := by
      calc Q * y * Q * (P * x * P) = Q * y * (Q * P) * x * P := by simp only [mul_assoc]
        _ = 0 := by rw [hQP, mul_zero, zero_mul, zero_mul]
    have h2 : x1 * y1 = 0 := by
      calc P * x * P * (Q * y * Q) = P * x * (P * Q) * y * Q := by simp only [mul_assoc]
        _ = 0 := by rw [hPQ, mul_zero, zero_mul, zero_mul]
    rw [h1, h2]
  have hx1_qL : (1 - Q) * x1 = x1 := by dsimp only [x1]; rw [← mul_assoc, ← mul_assoc, h1QP]
  have hx1_qR : x1 * (1 - Q) = x1 := by dsimp only [x1]; rw [mul_assoc, hP1Q]
  have hc21 : y2 * x1 = x1 * y2 := by
    calc y2 * x1 = y2 * (x1 * (1 - Q)) := by rw [hx1_qR]
      _ = (1 - Q) * y * (1 - Q) * x1 * (1 - Q) := by dsimp only [y2]; simp only [mul_assoc]
      _ = (1 - Q) * x1 * (1 - Q) * y * (1 - Q) := hy.2 x1
      _ = x1 * y2 := by rw [hx1_qL, mul_assoc x1, mul_assoc x1]
  have hy1_pL : (1 - P) * y1 = y1 := by dsimp only [y1]; rw [← mul_assoc, ← mul_assoc, h1PQ]
  have hy1_pR : y1 * (1 - P) = y1 := by dsimp only [y1]; rw [mul_assoc, hQ1P]
  have hc12 : y1 * x2 = x2 * y1 := by
    calc y1 * x2 = (1 - P) * y1 * (1 - P) * x * (1 - P) := by
          rw [hy1_pL, mul_assoc y1, mul_assoc y1]
      _ = (1 - P) * x * (1 - P) * y1 * (1 - P) := (hx.2 y1).symm
      _ = x2 * (y1 * (1 - P)) := by dsimp only [x2]; simp only [mul_assoc]
      _ = x2 * y1 := by rw [hy1_pR]
  have hP_y2 : P * y2 = y2 * P := by
    symm
    calc y2 * P = y2 * (P * (1 - Q)) := by rw [hP1Q]
      _ = (1 - Q) * y * (1 - Q) * P * (1 - Q) := by dsimp only [y2]; simp only [mul_assoc]
      _ = (1 - Q) * P * (1 - Q) * y * (1 - Q) := hy.2 P
      _ = P * y2 := by rw [h1QP, mul_assoc P, mul_assoc P]
  have h1P_y2 : (1 - P) * y2 = y2 * (1 - P) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hP_y2]
  have hc22 : y2 * x2 = x2 * y2 := by
    calc y2 * x2 = y2 * ((1 - P) * (1 - P)) * x * (1 - P) := by
          rw [hP.complement.1]; dsimp only [x2]; simp only [mul_assoc]
      _ = (1 - P) * y2 * (1 - P) * x * (1 - P) := by rw [← mul_assoc y2, ← h1P_y2]
      _ = (1 - P) * x * (1 - P) * y2 * (1 - P) := (hx.2 y2).symm
      _ = x2 * ((1 - P) * y2) := by
          dsimp only [x2]; rw [mul_assoc ((1 - P) * x * (1 - P)), ← h1P_y2]
      _ = x2 * y2 := by
          dsimp only [x2]
          rw [← mul_assoc ((1 - P) * x * (1 - P)), mul_assoc ((1 - P) * x), hP.complement.1]
  change y * x = x * y
  rw [hx_dec, hy_dec]
  change (y1 + y2) * (x1 + x2) = (x1 + x2) * (y1 + y2)
  simp only [add_mul, mul_add, hc11, hc21, hc12, hc22]
  abel

theorem localizedSubalgebra_zero :
    localizedSubalgebra (0 : B.Alg) isProjection_zero = ⊥ := by
  apply le_antisymm
  · intro x hx
    obtain ⟨g0, _, hg0_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
    have hg01 : g0 1 = 1 := by simpa using hg0_one
    have hcent : ∀ y : B.Alg, x * y = y * x := fun y ↦ by
      simpa [sub_zero, one_mul, mul_one] using hx.2 y
    have hxeq : x = g0 x • (1 : B.Alg) := B.trivial_center x g0 hg01 hcent
    rw [hxeq, ← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_mem ⊥ _
  · exact bot_le

theorem localizedSubalgebra_one :
    localizedSubalgebra (1 : B.Alg) isProjection_one = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨by rw [mul_one, one_mul], fun y ↦ by simp only [sub_self, zero_mul]⟩

theorem localizedSubalgebra_congr {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (h : P = Q) : localizedSubalgebra P hP = localizedSubalgebra Q hQ := by
  subst h; rfl

theorem localizedSubalgebra_map_equiv (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P : B.Alg} (hP : IsProjection P)
    (hFP : IsProjection (Φ P)) :
    (localizedSubalgebra P hP).map Φ.toStarAlgHom = localizedSubalgebra (Φ P) hFP := by
  ext x
  rw [StarSubalgebra.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨by simpa [map_mul] using congrArg Φ ha.1, fun y ↦ ?_⟩
    have h := congrArg Φ (ha.2 (Φ.symm y))
    simpa [map_mul, map_sub, map_one, Φ.apply_symm_apply] using h
  · intro hx
    refine ⟨Φ.symm x, ⟨?_, fun y ↦ ?_⟩, Φ.apply_symm_apply x⟩
    · simpa [map_mul, Φ.symm_apply_apply] using congrArg Φ.symm hx.1
    · simpa [map_mul, map_sub, map_one, Φ.symm_apply_apply] using congrArg Φ.symm (hx.2 (Φ y))

end GeneralLocalizedSubalgebra
