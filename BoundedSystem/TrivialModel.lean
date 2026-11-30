module

public import BoundedSystem.States

/-!
This module constructs the communication-free 1-node witness `BoundedSystem.trivial` (`Alg = ℂ`,
`fwd = 0`, `causalDepth = 1`) and its canonical faithful tracial state `trivialTracialState`.
-/

@[expose] public section

open scoped ComplexOrder

namespace BoundedSystem

/-- Canonical communication-free bounded system (`Alg = ℂ`, `fwd = 0`), witnessing consistency of
Axioms 1–5. -/
noncomputable def trivial : BoundedSystem.{0} where
  Alg := ℂ
  cstar := inferInstance
  partialOrder := inferInstance
  starOrdered := inferInstance
  nontrivial := inferInstance
  fwd := 0
  flipAut := StarAlgEquiv.refl ℂ ℂ
  flipAut_involutive _ := rfl
  flipAut_fwd := by simp
  signAut := StarAlgEquiv.refl ℂ ℂ
  signAut_involutive _ := rfl
  signAut_fwd := by simp
  uniform_scale := ⟨1, zero_lt_one, fun k hk ↦ by
    cases k with
    | zero => simp
    | succ k => exact absurd (zero_pow (Nat.succ_ne_zero k)) hk⟩
  power_scaled_partial_isometry k := by
    cases k with
    | zero => simp
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  trivial_center z _ := ⟨z, by simp⟩
  generated := by
    apply top_unique
    intro c _
    have h1 : (1 : ℂ) ∈ StarAlgebra.elemental ℂ (0 : ℂ) :=
      (StarAlgebra.elemental ℂ (0 : ℂ)).one_mem
    have hc := (StarAlgebra.elemental ℂ (0 : ℂ)).smul_mem h1 c
    simpa using hc
  acyclic z := by
    simp

theorem trivial_causalDepth : trivial.causalDepth = 1 :=
  trivial.causalDepth_eq_one_iff_fwd_eq_zero.mpr rfl

/-- Canonical faithful tracial state on `BoundedSystem.trivial` (`Alg = ℂ`). -/
noncomputable def trivialTracialState : BoundedSystem.trivial.FaithfulTracialState where
  toPosMap :=
    { toLinearMap := LinearMap.id
      monotone' := fun _ _ h ↦ h }
  map_one := rfl
  tracial := fun (x y : ℂ) ↦ mul_comm x y
  faithful := fun (x : ℂ) hx ↦ by
    change star x * x = 0 at hx
    change x = (0 : ℂ)
    have hre := congrArg Complex.re hx
    simp only [Complex.zero_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, neg_mul, sub_neg_eq_add] at hre
    exact Complex.ext (by simp; nlinarith [sq_nonneg x.re, sq_nonneg x.im])
      (by simp; nlinarith [sq_nonneg x.re, sq_nonneg x.im])
  flipAut_inv _ := rfl
  signAut_inv _ := rfl

end BoundedSystem
