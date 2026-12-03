module

public import BoundedSystem.PauliClifford
public import BoundedSystem.CausalFiltration

/-!
This module derives spectral reflection symmetry from sign-reversing automorphisms and two-point
spectra for anticommuting involutions:

- If an automorphism `Φ : A ≃⋆ₐ[ℂ] A` satisfies `Φ x = -x`, then
  `-μ ∈ spectrum ℂ x ↔ μ ∈ spectrum ℂ x` for every `μ : ℂ`.
- Spectral reflection symmetry for `symGenOf f` (when `Φ f = -f`) and `fluxGenOf f`
  (when `Φ f = star f`).
- Two-point spectrum `{c, -c}` for `x * x = (c * c) • 1` with `Φ x = -x`, and `{1, -1}` for any
  anticommuting self-adjoint involutions.
- Internal Pauli two-point spectra and symmetric-spectrum zero-odd-moment observables on every
  `BoundedSystem`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralSpectralSymmetry

variable {B : BoundedSystem.{u}}

/-- Any `*-algebra` automorphism reversing the sign of `x` (`Φ x = -x`) forces the spectrum of `x`
to be symmetric about `0`. -/
theorem spectrum_neg_mem_iff_of_map_neg (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {x : B.Alg} (hneg :
    Φ x = -x) (μ : ℂ) :
    -μ ∈ spectrum ℂ x ↔ μ ∈ spectrum ℂ x := by
  have hunit : IsUnit (algebraMap ℂ B.Alg (-μ) - x) ↔ IsUnit (algebraMap ℂ B.Alg μ - x) := by
    have hmap : Φ (algebraMap ℂ B.Alg μ - x) = -(algebraMap ℂ B.Alg (-μ) - x) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        map_sub, map_smul, map_one, hneg, neg_smul]
      abel
    constructor
    · intro hu
      have hneg_u : IsUnit (-(algebraMap ℂ B.Alg (-μ) - x)) := hu.neg
      rw [← hmap] at hneg_u
      have hback : IsUnit (Φ.symm (Φ (algebraMap ℂ B.Alg μ - x))) :=
        hneg_u.map Φ.symm.toRingHom
      rwa [Φ.symm_apply_apply] at hback
    · intro hu
      have hfwd : IsUnit (Φ (algebraMap ℂ B.Alg μ - x)) := hu.map Φ.toRingHom
      rw [hmap] at hfwd
      have h := hfwd.neg
      rwa [neg_neg] at h
  simp only [spectrum.mem_iff, hunit]

/-- Spectral reflection symmetry of `symGenOf f` for any `Φ`-odd `f`. -/
theorem spectrum_symGenOf_neg_iff (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {f : B.Alg} (hf : Φ f = -f) (μ : ℂ) :
    -μ ∈ spectrum ℂ (symGenOf f) ↔ μ ∈ spectrum ℂ (symGenOf f) := by
  refine spectrum_neg_mem_iff_of_map_neg Φ ?_ μ
  rw [symGenOf, map_add, map_star, hf, star_neg, neg_add]

/-- Spectral reflection symmetry of `fluxGenOf f` whenever `Φ f = star f`. -/
theorem spectrum_fluxGenOf_neg_iff (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {f : B.Alg} (hf : Φ f = star f) (μ :
    ℂ) :
    -μ ∈ spectrum ℂ (fluxGenOf f) ↔ μ ∈ spectrum ℂ (fluxGenOf f) := by
  refine spectrum_neg_mem_iff_of_map_neg Φ ?_ μ
  rw [fluxGenOf, map_smul, map_sub, map_star, hf, star_star, ← smul_neg, neg_sub]

/-- Any element `x` satisfying `x * x = (c * c) • 1` has spectrum contained in `{c, -c}`. -/
theorem spectrum_subset_pair_of_mul_self_eq_smul_one {x : B.Alg} {c : ℂ}
    (hsq : x * x = (c * c) • (1 : B.Alg)) :
    spectrum ℂ x ⊆ ({c, -c} : Set ℂ) := by
  intro μ hμ
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨h1, h2⟩
  have hden : μ * μ - c * c ≠ 0 := by
    have hfac : μ * μ - c * c = (μ - c) * (μ + c) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (fun h ↦ h2 (eq_neg_of_add_eq_zero_left h))
  let inv : B.Alg := (μ * μ - c * c)⁻¹ • (algebraMap ℂ B.Alg μ + x)
  have hmul_r : (algebraMap ℂ B.Alg μ - x) * inv = 1 := by
    simp only [inv, mul_smul_comm]
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add,
      smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hsq]
    have hcomb : ((μ * μ) • (1 : B.Alg) + μ • x) - (μ • x + (c * c) • (1 : B.Alg)) =
        (μ * μ - c * c) • (1 : B.Alg) := by
      rw [sub_smul]
      abel
    rw [hcomb, smul_smul, inv_mul_cancel₀ hden, one_smul]
  have hmul_l : inv * (algebraMap ℂ B.Alg μ - x) = 1 := by
    simp only [inv, smul_mul_assoc]
    rw [Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, mul_sub,
      smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hsq]
    have hcomb : ((μ * μ) • (1 : B.Alg) - μ • x) + (μ • x - (c * c) • (1 : B.Alg)) =
        (μ * μ - c * c) • (1 : B.Alg) := by
      rw [sub_smul]
      abel
    rw [hcomb, smul_smul, inv_mul_cancel₀ hden, one_smul]
  rw [spectrum.mem_iff] at hμ
  exact hμ ⟨⟨algebraMap ℂ B.Alg μ - x, inv, hmul_r, hmul_l⟩, rfl⟩

/-- Any element `x` in a nontrivial algebra satisfying `x * x = (c * c) • 1` (`c ≠ 0`) with a
sign-reversing automorphism `Φ x = -x` has 2-point spectrum `spectrum ℂ x = {c, -c}`. -/
theorem spectrum_eq_pair_of_mul_self_eq_smul_one_of_map_neg (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    {x : B.Alg} {c : ℂ} (hc : c ≠ 0) (hsq : x * x = (c * c) • (1 : B.Alg)) (hneg : Φ x = -x) :
    spectrum ℂ x = ({c, -c} : Set ℂ) := by
  refine Set.Subset.antisymm (spectrum_subset_pair_of_mul_self_eq_smul_one hsq) ?_
  have hc_mem : c ∈ spectrum ℂ x := by
    rw [spectrum.mem_iff]
    intro hu
    rcases hu with ⟨u, hu⟩
    have hprod : (algebraMap ℂ B.Alg c - x) * (algebraMap ℂ B.Alg c + x) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add,
        smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hsq]
      abel
    have hadd0 : algebraMap ℂ B.Alg c + x = 0 := by
      calc
        algebraMap ℂ B.Alg c + x = (u⁻¹ : B.Algˣ) * ((u : B.Alg) * (algebraMap ℂ B.Alg c + x)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u⁻¹ : B.Algˣ) * ((algebraMap ℂ B.Alg c - x) * (algebraMap ℂ B.Alg c + x)) := by rw [hu]
        _ = 0 := by rw [hprod, mul_zero]
    have hx_eq : x = -(c • (1 : B.Alg)) := by
      rw [Algebra.algebraMap_eq_smul_one] at hadd0
      exact eq_neg_of_add_eq_zero_right hadd0
    have hmap : Φ x = -(c • (1 : B.Alg)) := by
      rw [hx_eq, map_neg, map_smul, map_one]
    have hx_neg : -x = x := by rw [← hneg, hmap, ← hx_eq]
    have hx0 : x = 0 := by
      have h2 : (2 : ℂ) • x = 0 := by
        rw [two_smul]
        calc
          x + x = -x + x := by rw [hx_neg]
          _ = 0 := neg_add_cancel x
      have hinv := congrArg (fun a : B.Alg ↦ ((2 : ℂ)⁻¹) • a) h2
      simp only [smul_smul, smul_zero] at hinv
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      rw [inv_mul_cancel₀ h2ne, one_smul] at hinv
      exact hinv
    rw [hx0, zero_mul] at hsq
    have h1 : (1 : B.Alg) = 0 := by
      have hinv := congrArg (fun a : B.Alg ↦ (c * c)⁻¹ • a) hsq.symm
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

section CStarSpectralSymmetry

variable {B : BoundedSystem.{u}}

/-- Any self-adjoint involution `X * X = 1` anticommuting with a self-adjoint involution `Y * Y = 1`
in a nontrivial C⋆-algebra has 2-point spectrum `{1, -1}`. -/
theorem spectrum_eq_pair_of_anticommute_involution {X Y : B.Alg}
    (hY : IsSelfAdjoint Y) (hXsq : X * X = 1) (hYsq : Y * Y = 1) (hanti : Y * X + X * Y = 0) :
    spectrum ℂ X = ({(1 : ℂ), -1} : Set ℂ) := by
  have hYl : star Y * Y = 1 := by rw [hY.star_eq, hYsq]
  have hYr : Y * star Y = 1 := by rw [hY.star_eq, hYsq]
  let conjY : B.Alg ≃⋆ₐ[ℂ] B.Alg := innerStarAlgEquiv hYl hYr
  have hneg : conjY X = -X := by
    change Y * X * star Y = -X
    rw [hY.star_eq, eq_neg_of_add_eq_zero_left hanti, neg_mul, mul_assoc, hYsq, mul_one]
  exact spectrum_eq_pair_of_mul_self_eq_smul_one_of_map_neg conjY one_ne_zero (by simpa using hXsq)
    hneg

end CStarSpectralSymmetry

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` contains a self-adjoint Pauli triple whose elements each carry the
2-point spectrum `{1, -1}`. -/
theorem exists_pauli_two_point_spectrum :
    ∃ X Y Z : B.Alg,
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Z ∧
      spectrum ℂ X = ({(1 : ℂ), -1} : Set ℂ) ∧
      spectrum ℂ Y = ({(1 : ℂ), -1} : Set ℂ) ∧
      spectrum ℂ Z = ({(1 : ℂ), -1} : Set ℂ) := by
  rcases B.exists_pauli_triple with
    ⟨_, flipAut, _, X, Y, Z, _, _, _, _, _, _, hX, hY, hZ, hXsq, hYsq, hZsq, _, _, _, hZXanti,
      _, hflipY, hflipZ, _⟩
  exact ⟨X, Y, Z, hX, hY, hZ,
    spectrum_eq_pair_of_anticommute_involution hZ hXsq hZsq hZXanti,
    spectrum_eq_pair_of_mul_self_eq_smul_one_of_map_neg flipAut one_ne_zero (by simpa using hYsq)
      hflipY,
    spectrum_eq_pair_of_mul_self_eq_smul_one_of_map_neg flipAut one_ne_zero (by simpa using hZsq)
      hflipZ⟩

/-- Every `BoundedSystem` admits a normalized state `ω` and a nonzero self-adjoint observable `T`
with reflection-symmetric spectrum whose odd moments all vanish in `ω`. -/
theorem exists_symmetric_spectrum_odd_moments :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (T : B.Alg),
      ω 1 = 1 ∧ IsSelfAdjoint T ∧ T ≠ 0 ∧
      (∀ μ : ℂ, -μ ∈ spectrum ℂ T ↔ μ ∈ spectrum ℂ T) ∧
      (∀ n : ℕ, ω (T ^ (2 * n + 1)) = 0) := by
  rcases B.exists_pauli_triple with
    ⟨ω, flipAut, _, _, _, Z, hω1, hωflip, _, _, _, _, _, _, hZ, _, _, hZsq, _, _, _, _, _, _,
      hflipZ, _⟩
  have hZne : Z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hZsq
    exact zero_ne_one hZsq
  refine ⟨ω, Z, hω1, hZ, hZne, spectrum_neg_mem_iff_of_map_neg flipAut hflipZ, fun n ↦ ?_⟩
  refine posMap_eq_zero_of_aut_odd hωflip ?_
  rw [map_pow, hflipZ, Odd.neg_pow ⟨n, rfl⟩]

end BoundedSystem
