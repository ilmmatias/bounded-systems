module

public import BoundedSystem.PauliClifford
public import BoundedSystem.CausalFiltration
public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
This module proves spectral reflection symmetry and 2-point spectra `{1, -1}` for involutions
on any `BoundedSystem`:

- Any `*-algebra` automorphism reversing the sign of `x` (`Φ x = -x`) forces
  `spectrum ℂ (-x) = spectrum ℂ x` (`spectrum_neg_eq_of_map_neg`), with immediate applications to
  `symGenOf f` and `fluxGenOf f`.
- Any involution `x * x = 1` has `spectrum ℂ x ⊆ {1, -1}`
  (`spectrum_subset_pair_of_mul_self_eq_one`),
  upgrading to equality `spectrum ℂ x = {1, -1}` under a sign-reversing automorphism or an
  anticommuting self-adjoint involution (`spectrum_eq_pair_of_mul_self_eq_one_of_map_neg`,
  `spectrum_eq_pair_of_anticommute_involution`).
- Every `BoundedSystem` carries a self-adjoint Pauli triple with 2-point spectrum `{1, -1}`
  (`exists_pauli_two_point_spectrum`) and a reflection-symmetric element with vanishing odd
  moments (`exists_symmetric_spectrum_odd_moments`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralSpectralSymmetry

variable {B : BoundedSystem.{u}}

/-- Any `*-algebra` automorphism reversing the sign of `x` (`Φ x = -x`) forces
`spectrum ℂ (-x) = spectrum ℂ x`. -/
theorem spectrum_neg_eq_of_map_neg (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {x : B.Alg} (hneg : Φ x = -x) :
    spectrum ℂ (-x) = spectrum ℂ x := by
  ext μ
  have hunit : IsUnit (algebraMap ℂ B.Alg μ - -x) ↔ IsUnit (algebraMap ℂ B.Alg μ - x) := by
    have hmap : Φ (algebraMap ℂ B.Alg μ - x) = algebraMap ℂ B.Alg μ - -x := by
      rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_one, hneg]
    constructor
    · intro hu
      rw [← hmap] at hu
      have hback : IsUnit (Φ.symm (Φ (algebraMap ℂ B.Alg μ - x))) :=
        hu.map Φ.symm.toRingHom
      rwa [Φ.symm_apply_apply] at hback
    · intro hu; rw [← hmap]; exact hu.map Φ.toRingHom
  simp only [spectrum.mem_iff, hunit]

/-- Spectral reflection symmetry of `symGenOf f` for any `Φ`-odd `f`. -/
theorem spectrum_symGenOf_neg_eq (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {f : B.Alg} (hf : Φ f = -f) :
    spectrum ℂ (-symGenOf f) = spectrum ℂ (symGenOf f) := by
  refine spectrum_neg_eq_of_map_neg Φ ?_
  rw [symGenOf, map_add, map_star, hf, star_neg, neg_add]

/-- Spectral reflection symmetry of `fluxGenOf f` whenever `Φ f = star f`. -/
theorem spectrum_fluxGenOf_neg_eq (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {f : B.Alg} (hf : Φ f = star f) :
    spectrum ℂ (-fluxGenOf f) = spectrum ℂ (fluxGenOf f) := by
  refine spectrum_neg_eq_of_map_neg Φ ?_
  rw [fluxGenOf, map_smul, map_sub, map_star, hf, star_star, ← smul_neg, neg_sub]

/-- Any involution `x * x = 1` has spectrum contained in `{1, -1}`. -/
theorem spectrum_subset_pair_of_mul_self_eq_one {x : B.Alg} (hsq : x * x = 1) :
    spectrum ℂ x ⊆ ({(1 : ℂ), -1} : Set ℂ) := by
  intro μ hμ
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨h1, h2⟩
  have hden : μ * μ - 1 ≠ 0 := by
    have hfac : μ * μ - 1 = (μ - 1) * (μ + 1) := by ring
    rw [hfac]; exact mul_ne_zero (sub_ne_zero.mpr h1) (fun h ↦ h2 (eq_neg_of_add_eq_zero_left h))
  let inv : B.Alg := (μ * μ - 1)⁻¹ • (algebraMap ℂ B.Alg μ + x)
  have hmul_r : (algebraMap ℂ B.Alg μ - x) * inv = 1 := by
    simp only [inv, mul_smul_comm]
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add,
      smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hsq]
    have hcomb : ((μ * μ) • (1 : B.Alg) + μ • x) - (μ • x + (1 : B.Alg)) =
        (μ * μ - 1) • (1 : B.Alg) := by rw [sub_smul, one_smul]; abel
    rw [hcomb, smul_smul, inv_mul_cancel₀ hden, one_smul]
  have hmul_l : inv * (algebraMap ℂ B.Alg μ - x) = 1 := by
    simp only [inv, smul_mul_assoc]
    rw [Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, mul_sub,
      smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hsq]
    have hcomb : ((μ * μ) • (1 : B.Alg) - μ • x) + (μ • x - (1 : B.Alg)) =
        (μ * μ - 1) • (1 : B.Alg) := by rw [sub_smul, one_smul]; abel
    rw [hcomb, smul_smul, inv_mul_cancel₀ hden, one_smul]
  rw [spectrum.mem_iff] at hμ
  exact hμ ⟨⟨algebraMap ℂ B.Alg μ - x, inv, hmul_r, hmul_l⟩, rfl⟩

/-- Any involution `x * x = 1` with a sign-reversing automorphism `Φ x = -x` has 2-point spectrum
`spectrum ℂ x = {1, -1}`. -/
theorem spectrum_eq_pair_of_mul_self_eq_one_of_map_neg (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    {x : B.Alg} (hsq : x * x = 1) (hneg : Φ x = -x) :
    spectrum ℂ x = ({(1 : ℂ), -1} : Set ℂ) := by
  refine Set.Subset.antisymm (spectrum_subset_pair_of_mul_self_eq_one hsq) ?_
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ x := by
    rw [spectrum.mem_iff]
    intro ⟨u, hu⟩
    have hprod : (algebraMap ℂ B.Alg 1 - x) * (algebraMap ℂ B.Alg 1 + x) = 0 := by
      rw [map_one]; calc (1 - x) * (1 + x) = 1 - x * x := by noncomm_ring
        _ = 0 := by rw [hsq, sub_self]
    have hadd0 : algebraMap ℂ B.Alg 1 + x = 0 := by
      calc algebraMap ℂ B.Alg 1 + x
          = (u⁻¹ : B.Algˣ) * ((u : B.Alg) * (algebraMap ℂ B.Alg 1 + x)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u⁻¹ : B.Algˣ) * ((algebraMap ℂ B.Alg 1 - x) * (algebraMap ℂ B.Alg 1 + x)) := by
              rw [hu]
        _ = 0 := by rw [hprod, mul_zero]
    rw [map_one] at hadd0
    have hx_eq : x = -(1 : B.Alg) := eq_neg_of_add_eq_zero_right hadd0
    have hmap : Φ x = -(1 : B.Alg) := by rw [hx_eq, map_neg, map_one]
    have hx_neg : -x = x := by rw [← hneg, hmap, ← hx_eq]
    have hx0 : x = 0 := by
      have h2 : (2 : ℂ) • x = 0 := by
        rw [two_smul]; calc x + x = -x + x := by rw [hx_neg]
          _ = 0 := neg_add_cancel x
      have hinv := congrArg (fun a : B.Alg ↦ ((2 : ℂ)⁻¹) • a) h2
      simp only [smul_smul, smul_zero] at hinv
      rwa [inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at hinv
    rw [hx0, zero_mul] at hsq; exact one_ne_zero hsq.symm
  have hm1_mem : (-1 : ℂ) ∈ spectrum ℂ x := by
    rw [spectrum.mem_iff]
    intro hu
    have hmap : Φ (algebraMap ℂ B.Alg (-1) - x) = -(algebraMap ℂ B.Alg 1 - x) := by
      rw [map_neg, map_one, map_sub, map_neg, map_one, hneg]; abel
    have hu' : IsUnit (algebraMap ℂ B.Alg 1 - x) := by
      have h := (hu.map Φ.toRingHom).neg
      change IsUnit (-Φ _) at h; rw [hmap, neg_neg] at h; exact h
    exact (spectrum.mem_iff.mp h1_mem) hu'
  intro μ hμ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl
  · exact h1_mem
  · exact hm1_mem

end GeneralSpectralSymmetry

section CStarSpectralSymmetry

variable {B : BoundedSystem.{u}}

/-- Any self-adjoint involution `X * X = 1` anticommuting with a self-adjoint involution `Y * Y = 1`
has 2-point spectrum `{1, -1}`. -/
theorem spectrum_eq_pair_of_anticommute_involution {X Y : B.Alg}
    (hY : IsSelfAdjoint Y) (hXsq : X * X = 1) (hYsq : Y * Y = 1) (hanti : Y * X + X * Y = 0) :
    spectrum ℂ X = ({(1 : ℂ), -1} : Set ℂ) := by
  have hYl : star Y * Y = 1 := by rw [hY.star_eq, hYsq]
  have hYr : Y * star Y = 1 := by rw [hY.star_eq, hYsq]
  let conjY : B.Alg ≃⋆ₐ[ℂ] B.Alg := innerStarAlgEquiv hYl hYr
  have hneg : conjY X = -X := by
    change Y * X * star Y = -X
    rw [hY.star_eq, eq_neg_of_add_eq_zero_left hanti, neg_mul, mul_assoc, hYsq, mul_one]
  exact spectrum_eq_pair_of_mul_self_eq_one_of_map_neg conjY hXsq hneg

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
    spectrum_eq_pair_of_mul_self_eq_one_of_map_neg flipAut hYsq hflipY,
    spectrum_eq_pair_of_mul_self_eq_one_of_map_neg flipAut hZsq hflipZ⟩

/-- Every `BoundedSystem` admits a normalized state `ω` and a nonzero self-adjoint involution `T`
with reflection-symmetric spectrum `spectrum ℂ (-T) = spectrum ℂ T` and vanishing odd moments
`ω T = 0` and `ω (T * T * T) = 0`. -/
theorem exists_symmetric_spectrum_odd_moments :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (T : B.Alg),
      ω 1 = 1 ∧ IsSelfAdjoint T ∧ T ≠ 0 ∧
      spectrum ℂ (-T) = spectrum ℂ T ∧ ω T = 0 ∧ ω (T * T * T) = 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, flipAut, _, _, _, Z, hω1, hωflip, _, _, _, _, _, _, hZ, _, _, hZsq, _, _, _, _, _, _,
      hflipZ, _⟩
  have hZne : Z ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hZsq; exact zero_ne_one hZsq
  refine ⟨ω, Z, hω1, hZ, hZne, spectrum_neg_eq_of_map_neg flipAut hflipZ,
    posMap_eq_zero_of_aut_odd hωflip hflipZ, ?_⟩
  rw [hZsq, one_mul]
  exact posMap_eq_zero_of_aut_odd hωflip hflipZ

end BoundedSystem
