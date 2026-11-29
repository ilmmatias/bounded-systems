module

public import BoundedSystem.System
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
This module proves the kinematic dimension obstruction for unitary transfer matrices:

- Any unitary matrix `U : Matrix (Fin m) (Fin n) ℂ` (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`) forces `m = n`.
-/

@[expose] public section

open scoped Matrix

theorem eq_of_unitary_transfer {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℂ)
    (hleft : Uᴴ * U = 1) (hright : U * Uᴴ = 1) : m = n := by
  have htr : Matrix.trace (Uᴴ * U) = Matrix.trace (U * Uᴴ) :=
    Matrix.trace_mul_comm Uᴴ U
  rw [hleft, hright, Matrix.trace_one, Matrix.trace_one, Fintype.card_fin, Fintype.card_fin] at htr
  exact Nat.cast_injective htr.symm

theorem not_exists_unitary_transfer_of_ne {m n : ℕ} (hne : m ≠ n) :
    ¬ ∃ U : Matrix (Fin m) (Fin n) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  rintro ⟨U, h1, h2⟩
  exact hne (eq_of_unitary_transfer U h1 h2)
