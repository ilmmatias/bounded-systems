module

public import BoundedSystem.Propagator

/-!
This module formulates causal growth operators for any `BoundedSystem`:

- For any nilpotent step `IsNilpotentStep f`, `causalFlow (leftMulCLM f)` coincides with the
  retarded resolvent `dirResolvent (leftMulCLM f)` and with `leftMulCLM (dirPropagator f)`.
- `exists_causal_growth_witness` exhibits a nonzero nilpotent step `f` whose semigroup and retarded
  resolvent agree on `B.Alg`.
-/

@[expose] public section

universe u

section GeneralCausalGrowth

variable {B : BoundedSystem.{u}}

/-- Retarded Green resolvent `Ring.inverse (1 - L)` of a linear operator `L`. -/
noncomputable def dirResolvent (L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  Ring.inverse (1 - L)

/-- Lévy subordinated operator `L + L ∘ dirResolvent L` of a linear operator `L`. -/
noncomputable def dirSubordGen (L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  L + L.comp (dirResolvent L)

/-- Causal flow semigroup `NormedSpace.exp L` of a linear operator `L`. -/
noncomputable def causalFlow (L : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  NormedSpace.exp L

/-- `dirResolvent 0 = 1`. -/
theorem dirResolvent_zero : dirResolvent (0 : B.Alg →L[ℂ] B.Alg) = 1 := by
  simp [dirResolvent]

/-- `causalFlow 0 = 1`. -/
theorem causalFlow_zero : causalFlow (0 : B.Alg →L[ℂ] B.Alg) = 1 := by
  simp [causalFlow]

/-- On a nilpotent step `IsNilpotentStep f`, the retarded resolvent of `leftMulCLM f` equals
`leftMulCLM (dirPropagator f)`. -/
theorem dirResolvent_leftMulCLM_of_nilpotent {f : B.Alg} (hf : IsNilpotentStep f) :
    dirResolvent (leftMulCLM f) = leftMulCLM (dirPropagator f) := by
  have hff : f * f = 0 := by
    have h1 : (1 : B.Alg) - f * f = 1 := by
      calc (1 : B.Alg) - f * f = (1 - f) * (1 + f) := by noncomm_ring
        _ = (1 - f) * dirPropagator f := by rw [hf.2]
        _ = 1 := hf.1
    exact sub_eq_self.mp h1
  have hR : (1 - leftMulCLM f) * leftMulCLM (dirPropagator f) = 1 := by
    ext x
    simp only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, leftMulCLM, ContinuousLinearMap.mul_apply']
    calc dirPropagator f * x - f * (dirPropagator f * x)
        = (1 - f) * dirPropagator f * x := by noncomm_ring
      _ = x := by rw [hf.1, one_mul]
  have hL : leftMulCLM (dirPropagator f) * (1 - leftMulCLM f) = 1 := by
    ext x
    simp only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, leftMulCLM, ContinuousLinearMap.mul_apply']
    rw [hf.2]
    calc (1 + f) * (x - f * x) = (1 - f * f) * x := by noncomm_ring
      _ = x := by rw [hff, sub_zero, one_mul]
  unfold dirResolvent
  exact Ring.inverse_unit ⟨1 - leftMulCLM f, leftMulCLM (dirPropagator f), hR, hL⟩

/-- On a nilpotent step `IsNilpotentStep f`, `causalFlow (leftMulCLM f)` equals the retarded
resolvent `dirResolvent (leftMulCLM f)`. -/
theorem causalFlow_leftMulCLM_of_nilpotent {f : B.Alg} (hf : IsNilpotentStep f) :
    causalFlow (leftMulCLM f) = dirResolvent (leftMulCLM f) := by
  have hff : f * f = 0 := by
    have h1 : (1 : B.Alg) - f * f = 1 := by
      calc (1 : B.Alg) - f * f = (1 - f) * (1 + f) := by noncomm_ring
        _ = (1 - f) * dirPropagator f := by rw [hf.2]
        _ = 1 := hf.1
    exact sub_eq_self.mp h1
  have hsq : leftMulCLM f * leftMulCLM f = 0 := by
    ext x
    simp only [mul_apply_eq_comp, zero_apply, leftMulCLM,
      ContinuousLinearMap.mul_apply']
    rw [← mul_assoc, hff, zero_mul]
  have hpow : ∀ n : ℕ, 2 ≤ n → leftMulCLM f ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_two, hsq, zero_mul]
  have hexp : NormedSpace.exp (leftMulCLM f) = 1 + leftMulCLM f := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; dsimp only
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      rw [hpow n hn, smul_zero]
  rw [causalFlow, hexp, dirResolvent_leftMulCLM_of_nilpotent hf, hf.2]
  ext x
  simp only [add_apply, one_apply_eq_self, leftMulCLM,
    ContinuousLinearMap.mul_apply']
  rw [add_mul, one_mul]

end GeneralCausalGrowth

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` contains a nonzero nilpotent step `f` whose semigroup
`causalFlow (leftMulCLM f)` coincides with its retarded resolvent `dirResolvent (leftMulCLM f)`. -/
theorem exists_causal_growth_witness :
    ∃ f : B.Alg,
      f ≠ 0 ∧ IsNilpotentStep f ∧
      causalFlow (leftMulCLM f) = dirResolvent (leftMulCLM f) ∧
      causalFlow (leftMulCLM f) 1 = dirPropagator f := by
  rcases B.exists_square_zero_step with ⟨f, hf_ne, hinv, hmul, _⟩
  have hff : f * f = 0 := by
    have h1 : (1 : B.Alg) - f * f = 1 := by
      calc (1 : B.Alg) - f * f = (1 - f) * (1 + f) := by noncomm_ring
        _ = (1 - f) * Ring.inverse (1 - f) := by rw [hinv]
        _ = 1 := hmul
    exact sub_eq_self.mp h1
  have hnil : IsNilpotentStep f := by
    have hR : (1 - f) * (1 + f) = 1 := by
      calc (1 - f) * (1 + f) = 1 - f * f := by noncomm_ring
        _ = 1 := by rw [hff, sub_zero]
    have hL : (1 + f) * (1 - f) = 1 := by
      calc (1 + f) * (1 - f) = 1 - f * f := by noncomm_ring
        _ = 1 := by rw [hff, sub_zero]
    have hdir : dirPropagator f = 1 + f := by
      unfold dirPropagator; exact Ring.inverse_unit ⟨1 - f, 1 + f, hR, hL⟩
    exact ⟨by rw [hdir]; exact hR, hdir⟩
  have hflow := causalFlow_leftMulCLM_of_nilpotent hnil
  have h1 : causalFlow (leftMulCLM f) 1 = dirPropagator f := by
    rw [hflow, dirResolvent_leftMulCLM_of_nilpotent hnil]
    simp only [leftMulCLM, ContinuousLinearMap.mul_apply', mul_one]
  exact ⟨f, hf_ne, hnil, hflow, h1⟩

end BoundedSystem
