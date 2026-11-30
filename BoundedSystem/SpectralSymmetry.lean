module

public import BoundedSystem.PauliClifford
public import BoundedSystem.CausalFiltration

/-!
This module derives unconditional spectral reflection symmetry across all causal depths from
the Klein four-group (`flipAut`, `signAut`) and exact 2-point spectra at causal depth 2:

- `spectrum_neg_mem_iff_of_map_neg`: if an automorphism `Φ : A ≃⋆ₐ[ℂ] A` satisfies `Φ x = -x`,
  then `-μ ∈ spectrum ℂ x ↔ μ ∈ spectrum ℂ x` for every `μ : ℂ`.
- Unconditional all-depth spectral symmetry of `B.symGen`, `B.fluxGen`, and `B.causalTimeOp`.
- Vanishing of all odd moments `τ (B.causalTimeOp ^ (2 * n + 1)) = 0` in every
  `B.FaithfulTracialState`.
- Exact depth-2 spectral inclusions `spectrum ℂ B.symGen ⊆ {‖B.fwd‖, -‖B.fwd‖}` and
  `spectrum ℂ B.fluxGen ⊆ {‖B.fwd‖, -‖B.fwd‖}` whenever `B.fwd ^ 2 = 0`.
-/

@[expose] public section

universe u

section GeneralSpectralSymmetry

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Any `*-algebra` automorphism reversing the sign of `x` (`Φ x = -x`) forces the spectrum
of `x` to be symmetric about `0`. -/
theorem spectrum_neg_mem_iff_of_map_neg (Φ : A ≃⋆ₐ[ℂ] A) {x : A} (hneg : Φ x = -x) (μ : ℂ) :
    -μ ∈ spectrum ℂ x ↔ μ ∈ spectrum ℂ x := by
  have hunit : IsUnit (algebraMap ℂ A (-μ) - x) ↔ IsUnit (algebraMap ℂ A μ - x) := by
    have hmap : Φ (algebraMap ℂ A μ - x) = -(algebraMap ℂ A (-μ) - x) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        map_sub, map_smul, map_one, hneg, neg_smul]
      abel
    constructor
    · intro hu
      have hneg_u : IsUnit (-(algebraMap ℂ A (-μ) - x)) := hu.neg
      rw [← hmap] at hneg_u
      have hback : IsUnit (Φ.symm (Φ (algebraMap ℂ A μ - x))) :=
        hneg_u.map Φ.symm.toRingHom
      rwa [Φ.symm_apply_apply] at hback
    · intro hu
      have hfwd : IsUnit (Φ (algebraMap ℂ A μ - x)) := hu.map Φ.toRingHom
      rw [hmap] at hfwd
      have h := hfwd.neg
      rwa [neg_neg] at h
  simp only [spectrum.mem_iff, hunit]

omit [StarRing A] in
/-- Any element `x` satisfying `x * x = (c ^ 2) • 1` has spectrum contained in `{c, -c}`. -/
theorem spectrum_subset_pair_of_mul_self_eq_smul_one {x : A} {c : ℂ}
    (hsq : x * x = (c * c) • (1 : A)) :
    spectrum ℂ x ⊆ ({c, -c} : Set ℂ) := by
  intro μ hμ
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨h1, h2⟩
  have hden : μ * μ - c * c ≠ 0 := by
    have hfac : μ * μ - c * c = (μ - c) * (μ + c) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (fun h ↦ h2 (eq_neg_of_add_eq_zero_left h))
  let inv : A := (μ * μ - c * c)⁻¹ • (algebraMap ℂ A μ + x)
  have hmul_r : (algebraMap ℂ A μ - x) * inv = 1 := by
    simp only [inv, mul_smul_comm]
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add,
      smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hsq]
    have hcomb : ((μ * μ) • (1 : A) + μ • x) - (μ • x + (c * c) • (1 : A)) =
        (μ * μ - c * c) • (1 : A) := by
      rw [sub_smul]
      abel
    rw [hcomb, smul_smul, inv_mul_cancel₀ hden, one_smul]
  have hmul_l : inv * (algebraMap ℂ A μ - x) = 1 := by
    simp only [inv, smul_mul_assoc]
    rw [Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, mul_sub,
      smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hsq]
    have hcomb : ((μ * μ) • (1 : A) - μ • x) + (μ • x - (c * c) • (1 : A)) =
        (μ * μ - c * c) • (1 : A) := by
      rw [sub_smul]
      abel
    rw [hcomb, smul_smul, inv_mul_cancel₀ hden, one_smul]
  rw [spectrum.mem_iff] at hμ
  exact hμ ⟨⟨algebraMap ℂ A μ - x, inv, hmul_r, hmul_l⟩, rfl⟩

end GeneralSpectralSymmetry

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Unconditional spectral reflection symmetry of `B.symGen` at every causal depth. -/
theorem spectrum_symGen_neg_iff (μ : ℂ) :
    -μ ∈ spectrum ℂ B.symGen ↔ μ ∈ spectrum ℂ B.symGen :=
  spectrum_neg_mem_iff_of_map_neg B.signAut B.signAut_symGen μ

/-- Unconditional spectral reflection symmetry of `B.fluxGen` at every causal depth. -/
theorem spectrum_fluxGen_neg_iff (μ : ℂ) :
    -μ ∈ spectrum ℂ B.fluxGen ↔ μ ∈ spectrum ℂ B.fluxGen :=
  spectrum_neg_mem_iff_of_map_neg B.signAut B.signAut_fluxGen μ

/-- Unconditional spectral reflection symmetry of `B.causalTimeOp` at every causal depth. -/
theorem spectrum_causalTimeOp_neg_iff (μ : ℂ) :
    -μ ∈ spectrum ℂ B.causalTimeOp ↔ μ ∈ spectrum ℂ B.causalTimeOp :=
  spectrum_neg_mem_iff_of_map_neg B.flipAut B.flipAut_causalTimeOp μ

/-- All odd moments of `B.causalTimeOp` vanish in every `B.FaithfulTracialState`. -/
theorem tracial_odd_pow_causalTimeOp (τ : B.FaithfulTracialState) (n : ℕ) :
    τ.toPosMap (B.causalTimeOp ^ (2 * n + 1)) = 0 := by
  have h1 : τ.toPosMap (B.flipAut (B.causalTimeOp ^ (2 * n + 1))) =
      τ.toPosMap (B.causalTimeOp ^ (2 * n + 1)) := τ.flipAut_inv _
  have hodd : B.flipAut (B.causalTimeOp ^ (2 * n + 1)) = -(B.causalTimeOp ^ (2 * n + 1)) := by
    rw [map_pow, B.flipAut_causalTimeOp, Odd.neg_pow ⟨n, rfl⟩]
  rw [hodd, map_neg] at h1
  have h2 : (2 : ℂ) * τ.toPosMap (B.causalTimeOp ^ (2 * n + 1)) = 0 := by
    rw [two_mul]
    calc
      τ.toPosMap (B.causalTimeOp ^ (2 * n + 1)) + τ.toPosMap (B.causalTimeOp ^ (2 * n + 1))
        = -τ.toPosMap (B.causalTimeOp ^ (2 * n + 1)) + τ.toPosMap (B.causalTimeOp ^ (2 * n + 1)) :=
            by rw [h1]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Depth-2 spectral rigidity for `B.symGen`: `spectrum ℂ B.symGen ⊆ {‖B.fwd‖, -‖B.fwd‖}`. -/
theorem spectrum_symGen_subset_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) :
    spectrum ℂ B.symGen ⊆ ({((‖B.fwd‖ : ℂ)), -((‖B.fwd‖ : ℂ))} : Set ℂ) := by
  refine spectrum_subset_pair_of_mul_self_eq_smul_one ?_
  rw [← sq, B.symGen_sq_of_fwd_sq_eq_zero h2, sq, Complex.ofReal_mul]

/-- Depth-2 spectral rigidity for `B.fluxGen`: `spectrum ℂ B.fluxGen ⊆ {‖B.fwd‖, -‖B.fwd‖}`. -/
theorem spectrum_fluxGen_subset_of_fwd_sq_eq_zero (h2 : B.fwd ^ 2 = 0) :
    spectrum ℂ B.fluxGen ⊆ ({((‖B.fwd‖ : ℂ)), -((‖B.fwd‖ : ℂ))} : Set ℂ) := by
  refine spectrum_subset_pair_of_mul_self_eq_smul_one ?_
  rw [← sq, B.fluxGen_sq_of_fwd_sq_eq_zero h2, sq, Complex.ofReal_mul]

end BoundedSystem
