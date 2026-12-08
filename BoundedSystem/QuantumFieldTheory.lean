module

public import BoundedSystem.CausalCutoff
public import BoundedSystem.QuantumMechanics

/-!
This module derives two-point operators, Schwinger-Dyson retarded resolvents, and nilpotent
lightcone cutoff identities for any `BoundedSystem`:

- Two-point product `opTwoPointFwd L x = star x * L x` with `*-endomorphism` covariance.
- `exists_schwinger_dyson_witness` exhibits a nonzero nilpotent step `f` whose retarded resolvent
  satisfies the Schwinger-Dyson inverse identity and equals `causalFlow (leftMulCLM f)`.
- `exists_pauli_jordan_lightcone` exhibits a nonzero nilpotent step `f` whose adjoint commutator
  `adOp f` is nonzero at first order on `star f` and vanishes at third order.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralQFT

variable {B : BoundedSystem.{u}}

/-- Two-point forward product `star x * L x` of a linear operator `L`. -/
def opTwoPointFwd (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  star x * L x

/-- Covariance of `opTwoPointFwd` under any `*-endomorphism` `Φ` intertwining `L` and `L'`. -/
theorem opTwoPointFwd_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg} {L L' : B.Alg →L[ℂ] B.Alg}
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L) (x : B.Alg) :
    opTwoPointFwd L' (Φ x) = Φ (opTwoPointFwd L x) := by
  have hL' : L' (Φ x) = Φ (L x) := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hL
  unfold opTwoPointFwd
  rw [hL', map_mul, map_star]

end GeneralQFT

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a nonzero nilpotent step `f` whose retarded resolvent
`dirResolvent (leftMulCLM f)` satisfies the Schwinger-Dyson identity
`((1 - leftMulCLM f).comp (dirResolvent (leftMulCLM f))) = 1` and equals
`causalFlow (leftMulCLM f)`. -/
theorem exists_schwinger_dyson_witness :
    ∃ f : B.Alg,
      f ≠ 0 ∧
      IsNilpotentStep f ∧
      ((1 : B.Alg →L[ℂ] B.Alg) - leftMulCLM f).comp (dirResolvent (leftMulCLM f)) = 1 ∧
      causalFlow (leftMulCLM f) = dirResolvent (leftMulCLM f) := by
  rcases B.exists_causal_growth_witness with ⟨f, hf_ne, hnil, hflow, _⟩
  refine ⟨f, hf_ne, hnil, ?_, hflow⟩
  ext x
  have hff : f * f = 0 := by
    have h1 : (1 : B.Alg) - f * f = 1 := by
      calc (1 : B.Alg) - f * f = (1 - f) * (1 + f) := by noncomm_ring
        _ = (1 - f) * dirPropagator f := by rw [hnil.2]
        _ = 1 := hnil.1
    exact sub_eq_self.mp h1
  have hres : dirResolvent (leftMulCLM f) x = (1 + f) * x := by
    rw [dirResolvent_leftMulCLM_of_nilpotent hnil, hnil.2]; rfl
  change dirResolvent (leftMulCLM f) x - f * dirResolvent (leftMulCLM f) x = x
  rw [hres]
  calc (1 + f) * x - f * ((1 + f) * x) = ((1 + f) - f * (1 + f)) * x := by noncomm_ring
    _ = (1 - f * f) * x := by noncomm_ring
    _ = x := by rw [hff, sub_zero, one_mul]

/-- Every `BoundedSystem` admits a nonzero nilpotent step `f` whose adjoint commutator `adOp f` is
nonzero on `star f` at first order and vanishes at third order. -/
theorem exists_pauli_jordan_lightcone :
    ∃ f : B.Alg,
      f ≠ 0 ∧
      adOp f (star f) ≠ 0 ∧
      adOp f (adOp f (adOp f (star f))) = 0 := by
  rcases B.exists_square_zero_step with ⟨f, hfne, hinv, hmul, hsum⟩
  have hff : f * f = 0 := by
    have h1 : (1 : B.Alg) - f * f = 1 := by
      calc (1 : B.Alg) - f * f = (1 - f) * (1 + f) := by noncomm_ring
        _ = (1 - f) * Ring.inverse (1 - f) := by rw [hinv]
        _ = 1 := hmul
    exact sub_eq_self.mp h1
  have hPQ : (f * star f) * (star f * f) = 0 := by
    calc (f * star f) * (star f * f) = f * star (f * f) * f := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hff, star_zero, mul_zero, zero_mul]
  have hPsq : (f * star f) * (f * star f) = f * star f := by
    calc (f * star f) * (f * star f) = (f * star f) * (1 - star f * f) := by
          rw [eq_sub_of_add_eq hsum]
      _ = f * star f - (f * star f) * (star f * f) := by rw [mul_sub, mul_one]
      _ = f * star f := by rw [hPQ, sub_zero]
  have had1 : adOp f (star f) ≠ 0 := by
    intro h0
    change f * star f - star f * f = 0 at h0
    have heq : f * star f = star f * f := sub_eq_zero.mp h0
    have hP0 : f * star f = 0 := by
      calc f * star f = (f * star f) * (f * star f) := hPsq.symm
        _ = (f * star f) * (star f * f) := by nth_rw 2 [heq]
        _ = 0 := hPQ
    have hQ0 : star f * f = 0 := heq.symm.trans hP0
    exact hfne (star_mul_self_eq_zero.mp hQ0)
  have had3 : adOp f (adOp f (adOp f (star f))) = 0 := by
    set x := star f
    change f * (f * (f * x - x * f) - (f * x - x * f) * f) -
      (f * (f * x - x * f) - (f * x - x * f) * f) * f = 0
    have h1 : ∀ y : B.Alg, f * (f * y) = 0 := fun y ↦ by rw [← mul_assoc, hff, zero_mul]
    have h2 : ∀ y : B.Alg, (y * f) * f = 0 := fun y ↦ by rw [mul_assoc, hff, mul_zero]
    simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc, h1, hff,
      mul_zero, sub_zero, zero_sub, neg_zero]
  exact ⟨f, hfne, had1, had3⟩

end BoundedSystem
