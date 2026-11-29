module

public import BoundedSystem.Subsystems

/-!
This module develops algebraic causal complements (commutants) and causal completions
(bicommutants) on any monoid and on `B.Alg`:

- `algComplement S = Set.centralizer S` and `algCompletion S = (S')'`.
- Galois closure properties (`S ⊆ S''`, antimonotonicity, `S''' = S'`, `S'''' = S''`) and
  elementwise commutativity between `S''` and `S'`.
- Covariance of `algComplement` and `algCompletion` under `B.flipAut`.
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

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem algComplement_image_flipAut (S : Set B.Alg) :
    algComplement (B.flipAut '' S) = B.flipAut '' (algComplement S) := by
  ext x
  constructor
  · intro hx
    refine ⟨B.flipAut x, fun y hy ↦ ?_, B.flipAut_flipAut x⟩
    have h := hx (B.flipAut y) ⟨y, hy, rfl⟩
    have h2 := congrArg B.flipAut h
    simpa [map_mul, B.flipAut_flipAut] using h2
  · rintro ⟨y, hy, rfl⟩ z ⟨w, hw, rfl⟩
    rw [← map_mul, ← map_mul, hy w hw]

theorem algCompletion_image_flipAut (S : Set B.Alg) :
    algCompletion (B.flipAut '' S) = B.flipAut '' (algCompletion S) := by
  rw [algCompletion, algComplement_image_flipAut, algComplement_image_flipAut]
  rfl

end BoundedSystem
