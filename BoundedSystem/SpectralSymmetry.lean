module

public import BoundedSystem.PauliClifford
public import BoundedSystem.CausalFiltration

/-!
This module derives spectral reflection symmetry from the Klein-4 group (`flipAut`, `signAut`) and
two-point Pauli spectra on any `BoundedSystem` `B`:

- If an automorphism `Φ : A ≃⋆ₐ[ℂ] A` satisfies `Φ x = -x`, then
  `-μ ∈ spectrum ℂ x ↔ μ ∈ spectrum ℂ x` for every `μ : ℂ`.
- Spectral reflection symmetry for `B.symGenOf f` and `B.fluxGenOf f` on `signAut`-odd or
  `flipAut`-star-covariant `f`, and for `B.causalTimeOp k` at every scale `k`.
- Vanishing of all odd vacuum moments `B.vacuum (B.causalTimeOp k ^ (2 * n + 1)) = 0`.
- Two-point spectrum `{1, -1}` for all three Pauli involutions `B.pauliX`, `B.pauliY`, and
  `B.pauliZ`.
-/

@[expose] public section

universe u

section GeneralSpectralSymmetry

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Any `*-algebra` automorphism reversing the sign of `x` (`Φ x = -x`) forces the spectrum of `x`
to be symmetric about `0`. -/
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
/-- Any element `x` satisfying `x * x = (c * c) • 1` has spectrum contained in `{c, -c}`. -/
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

/-- Any element `x` in a nontrivial algebra satisfying `x * x = (c * c) • 1` (`c ≠ 0`) with a
sign-reversing automorphism `Φ x = -x` has 2-point spectrum `spectrum ℂ x = {c, -c}`. -/
theorem spectrum_eq_pair_of_mul_self_eq_smul_one_of_map_neg [Nontrivial A] (Φ : A ≃⋆ₐ[ℂ] A)
    {x : A} {c : ℂ} (hc : c ≠ 0) (hsq : x * x = (c * c) • (1 : A)) (hneg : Φ x = -x) :
    spectrum ℂ x = ({c, -c} : Set ℂ) := by
  refine Set.Subset.antisymm (spectrum_subset_pair_of_mul_self_eq_smul_one hsq) ?_
  have hc_mem : c ∈ spectrum ℂ x := by
    rw [spectrum.mem_iff]
    intro hu
    rcases hu with ⟨u, hu⟩
    have hprod : (algebraMap ℂ A c - x) * (algebraMap ℂ A c + x) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add,
        smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hsq]
      abel
    have hadd0 : algebraMap ℂ A c + x = 0 := by
      calc
        algebraMap ℂ A c + x = (u⁻¹ : Aˣ) * ((u : A) * (algebraMap ℂ A c + x)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u⁻¹ : Aˣ) * ((algebraMap ℂ A c - x) * (algebraMap ℂ A c + x)) := by rw [hu]
        _ = 0 := by rw [hprod, mul_zero]
    have hx_eq : x = -(c • (1 : A)) := by
      rw [Algebra.algebraMap_eq_smul_one] at hadd0
      exact eq_neg_of_add_eq_zero_right hadd0
    have hmap : Φ x = -(c • (1 : A)) := by
      rw [hx_eq, map_neg, map_smul, map_one]
    have hx_neg : -x = x := by rw [← hneg, hmap, ← hx_eq]
    have hx0 : x = 0 := by
      have h2 : (2 : ℂ) • x = 0 := by
        rw [two_smul]
        calc
          x + x = -x + x := by rw [hx_neg]
          _ = 0 := neg_add_cancel x
      have hinv := congrArg (fun a : A ↦ ((2 : ℂ)⁻¹) • a) h2
      simp only [smul_smul, smul_zero] at hinv
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      rw [inv_mul_cancel₀ h2ne, one_smul] at hinv
      exact hinv
    rw [hx0, zero_mul] at hsq
    have h1 : (1 : A) = 0 := by
      have hinv := congrArg (fun a : A ↦ (c * c)⁻¹ • a) hsq.symm
      simp only [smul_smul, smul_zero, inv_mul_cancel₀ (mul_ne_zero hc hc), one_smul] at hinv
      exact hinv
    exact one_ne_zero h1
  have hnc_mem : -c ∈ spectrum ℂ x := (spectrum_neg_mem_iff_of_map_neg Φ hneg c).mpr hc_mem
  intro μ hμ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl
  · exact hc_mem
  · exact hnc_mem

end GeneralSpectralSymmetry

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Spectral reflection symmetry of `B.symGenOf f` for any `signAut`-odd `f`. -/
theorem spectrum_symGenOf_neg_iff {f : B.Alg} (hf : B.signAut f = -f) (μ : ℂ) :
    -μ ∈ spectrum ℂ (B.symGenOf f) ↔ μ ∈ spectrum ℂ (B.symGenOf f) := by
  refine spectrum_neg_mem_iff_of_map_neg B.signAut ?_ μ
  rw [symGenOf, map_add, map_star, hf, star_neg, neg_add]

/-- Spectral reflection symmetry of `B.fluxGenOf f` whenever `B.flipAut f = star f`. -/
theorem spectrum_fluxGenOf_neg_iff {f : B.Alg} (hf : B.flipAut f = star f) (μ : ℂ) :
    -μ ∈ spectrum ℂ (B.fluxGenOf f) ↔ μ ∈ spectrum ℂ (B.fluxGenOf f) := by
  refine spectrum_neg_mem_iff_of_map_neg B.flipAut ?_ μ
  rw [fluxGenOf, map_smul, map_sub, map_star, hf, star_star, ← smul_neg, neg_sub]

/-- Spectral reflection symmetry of `B.causalTimeOp k` at every scale `k`. -/
theorem spectrum_causalTimeOp_neg_iff (k : ℕ) (μ : ℂ) :
    -μ ∈ spectrum ℂ (B.causalTimeOp k) ↔ μ ∈ spectrum ℂ (B.causalTimeOp k) :=
  spectrum_neg_mem_iff_of_map_neg B.flipAut (B.flipAut_causalTimeOp k) μ

/-- All odd vacuum moments of `B.causalTimeOp k` vanish at every scale `k`. -/
theorem vacuum_odd_pow_causalTimeOp (k n : ℕ) :
    B.vacuum (B.causalTimeOp k ^ (2 * n + 1)) = 0 := by
  refine B.vacuum_eq_zero_of_flipAut_odd ?_
  rw [map_pow, B.flipAut_causalTimeOp, Odd.neg_pow ⟨n, rfl⟩]

/-- Two-point spectrum `spectrum ℂ B.pauliY = {1, -1}`. -/
theorem spectrum_pauliY : spectrum ℂ B.pauliY = ({(1 : ℂ), -1} : Set ℂ) :=
  spectrum_eq_pair_of_mul_self_eq_smul_one_of_map_neg B.flipAut one_ne_zero
    (by simpa using B.pauliY_mul_self) B.flipAut_pauliY

/-- Two-point spectrum `spectrum ℂ B.pauliZ = {1, -1}`. -/
theorem spectrum_pauliZ : spectrum ℂ B.pauliZ = ({(1 : ℂ), -1} : Set ℂ) :=
  spectrum_eq_pair_of_mul_self_eq_smul_one_of_map_neg B.flipAut one_ne_zero
    (by simpa using B.pauliZ_mul_self) B.flipAut_pauliZ

/-- Two-point spectrum `spectrum ℂ B.pauliX = {1, -1}`. -/
theorem spectrum_pauliX : spectrum ℂ B.pauliX = ({(1 : ℂ), -1} : Set ℂ) := by
  let conjZ : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
    { toFun := fun x ↦ B.pauliZ * x * B.pauliZ
      invFun := fun x ↦ B.pauliZ * x * B.pauliZ
      left_inv := fun x ↦ by
        calc
          B.pauliZ * (B.pauliZ * x * B.pauliZ) * B.pauliZ
            = (B.pauliZ * B.pauliZ) * x * (B.pauliZ * B.pauliZ) := by simp only [mul_assoc]
          _ = x := by rw [B.pauliZ_mul_self, one_mul, mul_one]
      right_inv := fun x ↦ by
        calc
          B.pauliZ * (B.pauliZ * x * B.pauliZ) * B.pauliZ
            = (B.pauliZ * B.pauliZ) * x * (B.pauliZ * B.pauliZ) := by simp only [mul_assoc]
          _ = x := by rw [B.pauliZ_mul_self, one_mul, mul_one]
      map_mul' := fun x y ↦ by
        calc
          B.pauliZ * (x * y) * B.pauliZ
            = B.pauliZ * x * (B.pauliZ * B.pauliZ) * y * B.pauliZ := by
                rw [B.pauliZ_mul_self, mul_one]; simp only [mul_assoc]
          _ = (B.pauliZ * x * B.pauliZ) * (B.pauliZ * y * B.pauliZ) := by simp only [mul_assoc]
      map_add' := fun x y ↦ by rw [mul_add, add_mul]
      map_smul' := fun c x ↦ by rw [mul_smul_comm, smul_mul_assoc]
      map_star' := fun x ↦ by
        rw [star_mul, star_mul, B.isSelfAdjoint_pauliZ.star_eq, mul_assoc] }
  have hneg : conjZ B.pauliX = -B.pauliX := by
    change B.pauliZ * B.pauliX * B.pauliZ = -B.pauliX
    have hanti : B.pauliZ * B.pauliX = -(B.pauliX * B.pauliZ) :=
      eq_neg_of_add_eq_zero_left B.pauliZ_anticommute_pauliX
    rw [hanti, neg_mul, mul_assoc, B.pauliZ_mul_self, mul_one]
  exact spectrum_eq_pair_of_mul_self_eq_smul_one_of_map_neg conjZ one_ne_zero
    (by simpa using B.pauliX_mul_self) hneg

end BoundedSystem
