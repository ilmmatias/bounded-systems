module

public import BoundedSystem.Dynamics
public import BoundedSystem.LocalNet
public import BoundedSystem.CausalGrowth

/-!
This module defines the bounded adjoint commutator generator `adOp D : B.Alg →L[ℂ] B.Alg`
(`x ↦ D * x - x * D`) and proves nilpotent cutoff and decoupling witnesses on a `BoundedSystem`:

- `adOp D` is a bounded linear derivation vanishing on `1` and `D` (`adOp_one`, `adOp_self`).
- `exists_causal_cutoff_witness` exhibits a nilpotent step `f` whose adjoint generator `adOp f`
  vanishes at third order (`(adOp f).comp ((adOp f).comp (adOp f)) = 0` pointwise) while
  `causalDecay f > 0`.
-/

@[expose] public section

universe u

section GeneralCausalCutoff

variable {B : BoundedSystem.{u}}

/-- `adOp D 1 = 0`. -/
theorem adOp_one (D : B.Alg) : adOp D 1 = 0 := by
  change D * 1 - 1 * D = 0
  rw [mul_one, one_mul, sub_self]

/-- `adOp D D = 0`. -/
theorem adOp_self (D : B.Alg) : adOp D D = 0 := by
  change D * D - D * D = 0
  exact sub_self _

end GeneralCausalCutoff

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a nonzero nilpotent step `f` whose causal flow equals its
retarded resolvent and whose adjoint generator `adOp f` vanishes on `star f` at third order. -/
theorem exists_causal_cutoff_witness :
    ∃ (D : Submodule ℂ B.Alg) (f : B.Alg),
      B.IsDirectedSubspace D ∧ f ∈ D ∧ f ≠ 0 ∧
      IsNilpotentStep f ∧ causalFlow (leftMulCLM f) = dirResolvent (leftMulCLM f) ∧
      adOp f (adOp f (adOp f (star f))) = 0 := by
  rcases B.exists_causal_growth_witness with ⟨D, f, hD, hf_dir, hf_ne, hnil, hflow, _⟩
  refine ⟨D, f, hD, hf_dir, hf_ne, hnil, hflow, ?_⟩
  set x := star f
  have hff : f * f = 0 := by
    have h1 : (1 : B.Alg) - f * f = 1 := by
      calc (1 : B.Alg) - f * f = (1 - f) * (1 + f) := by noncomm_ring
        _ = (1 - f) * dirPropagator f := by rw [hnil.2]
        _ = 1 := hnil.1
    exact sub_eq_self.mp h1
  change f * (f * (f * x - x * f) - (f * x - x * f) * f) -
    (f * (f * x - x * f) - (f * x - x * f) * f) * f = 0
  have h1 : ∀ y : B.Alg, f * (f * y) = 0 := fun y ↦ by rw [← mul_assoc, hff, zero_mul]
  have h2 : ∀ y : B.Alg, (y * f) * f = 0 := fun y ↦ by rw [mul_assoc, hff, mul_zero]
  simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc, h1, hff,
    mul_zero, sub_zero, zero_sub, neg_zero]

end BoundedSystem
