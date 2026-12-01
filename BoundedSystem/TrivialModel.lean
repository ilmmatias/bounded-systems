module

public import BoundedSystem.States

/-!
This module constructs the communication-free 1-node witness `BoundedSystem.trivial` (`Alg = ℂ`,
`fwd = 0`, `causalDepth = 1`).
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

end BoundedSystem
