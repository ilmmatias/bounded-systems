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

/-- Every `BoundedSystem` admits a normalized state `ω` and a nonzero self-adjoint element `T`
with non-scalar square `T * T ≠ ω (T * T) • 1`, `T * T * T ≠ T`, reflection-symmetric spectrum
`spectrum ℂ (-T) = spectrum ℂ T`, and vanishing odd moments `ω T = 0` and `ω (T * T * T) = 0`. -/
theorem exists_symmetric_spectrum_odd_moments :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (T : B.Alg),
      ω 1 = 1 ∧ IsSelfAdjoint T ∧ T ≠ 0 ∧ T * T ≠ ω (T * T) • (1 : B.Alg) ∧
      T * T * T ≠ T ∧ spectrum ℂ (-T) = spectrum ℂ T ∧ ω T = 0 ∧ ω (T * T * T) = 0 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, flipAut, _, hω1, _, hflip_inv, _, _, _, _, hωflip, _, _, h1, h2, h12, h21, _,
      hflip1, _⟩
  have hflip2 : flipAut s₂ = s₁ := by rw [← hflip1, hflip_inv]
  let X₁ : B.Alg := s₁ * star s₁ - s₂ * star s₂
  let X₂ : B.Alg := s₁ * X₁ * star s₁ + s₂ * X₁ * star s₂
  let X₃ : B.Alg := s₁ * X₂ * star s₁ + s₂ * X₂ * star s₂
  let T : B.Alg := X₁ + X₂ + X₃
  have hX1_sa : IsSelfAdjoint X₁ := by
    change star (s₁ * star s₁ - s₂ * star s₂) = s₁ * star s₁ - s₂ * star s₂
    simp only [star_sub, star_mul, star_star]
  have hX2_sa : IsSelfAdjoint X₂ := by
    change star (s₁ * X₁ * star s₁ + s₂ * X₁ * star s₂) = s₁ * X₁ * star s₁ + s₂ * X₁ * star s₂
    simp only [star_add, star_mul, star_star, hX1_sa.star_eq, mul_assoc]
  have hX3_sa : IsSelfAdjoint X₃ := by
    change star (s₁ * X₂ * star s₁ + s₂ * X₂ * star s₂) = s₁ * X₂ * star s₁ + s₂ * X₂ * star s₂
    simp only [star_add, star_mul, star_star, hX2_sa.star_eq, mul_assoc]
  have hTsa : IsSelfAdjoint T := (hX1_sa.add hX2_sa).add hX3_sa
  have hflipX1 : flipAut X₁ = -X₁ := by
    dsimp only [X₁]
    simp only [map_sub, map_mul, map_star, hflip1, hflip2, neg_sub]
  have hflipX2 : flipAut X₂ = -X₂ := by
    dsimp only [X₂]
    simp only [map_add, map_mul, map_star, hflip1, hflip2, hflipX1, mul_neg, neg_mul]
    abel
  have hflipX3 : flipAut X₃ = -X₃ := by
    dsimp only [X₃]
    simp only [map_add, map_mul, map_star, hflip1, hflip2, hflipX2, mul_neg, neg_mul]
    abel
  have hflipT : flipAut T = -T := by
    dsimp only [T]; rw [map_add, map_add, hflipX1, hflipX2, hflipX3]; abel
  have hflipT3 : flipAut (T * T * T) = -(T * T * T) := by
    simp only [map_mul, hflipT, neg_mul, mul_neg, neg_neg]
  have hX1s1 : X₁ * s₁ = s₁ := by
    dsimp only [X₁]
    rw [sub_mul, mul_assoc, h1, mul_one, mul_assoc, h21, mul_zero, sub_zero]
  have hX1s2 : X₁ * s₂ = -s₂ := by
    dsimp only [X₁]
    rw [sub_mul, mul_assoc, h12, mul_zero, mul_assoc, h2, mul_one, zero_sub]
  have hX2s11 : X₂ * (s₁ * s₁) = s₁ * s₁ := by
    dsimp only [X₂]
    rw [add_mul]
    have ha : (s₁ * X₁ * star s₁) * (s₁ * s₁) = s₁ * s₁ := by
      calc (s₁ * X₁ * star s₁) * (s₁ * s₁) = s₁ * X₁ * (star s₁ * s₁) * s₁ := by
            simp only [mul_assoc]
        _ = s₁ * (X₁ * s₁) := by rw [h1, mul_one, mul_assoc]
        _ = s₁ * s₁ := by rw [hX1s1]
    have hb : (s₂ * X₁ * star s₂) * (s₁ * s₁) = 0 := by
      calc (s₂ * X₁ * star s₂) * (s₁ * s₁) = s₂ * X₁ * (star s₂ * s₁) * s₁ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    rw [ha, hb, add_zero]
  have hX2s12 : X₂ * (s₁ * s₂) = -(s₁ * s₂) := by
    dsimp only [X₂]
    rw [add_mul]
    have ha : (s₁ * X₁ * star s₁) * (s₁ * s₂) = -(s₁ * s₂) := by
      calc (s₁ * X₁ * star s₁) * (s₁ * s₂) = s₁ * X₁ * (star s₁ * s₁) * s₂ := by
            simp only [mul_assoc]
        _ = s₁ * (X₁ * s₂) := by rw [h1, mul_one, mul_assoc]
        _ = -(s₁ * s₂) := by rw [hX1s2, mul_neg]
    have hb : (s₂ * X₁ * star s₂) * (s₁ * s₂) = 0 := by
      calc (s₂ * X₁ * star s₂) * (s₁ * s₂) = s₂ * X₁ * (star s₂ * s₁) * s₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    rw [ha, hb, add_zero]
  let u : B.Alg := s₁ * (s₁ * s₁)
  let v : B.Alg := s₁ * (s₁ * s₂)
  have hu_isom : star u * u = 1 := by
    dsimp only [u]; simp only [star_mul]
    calc star s₁ * star s₁ * star s₁ * (s₁ * (s₁ * s₁))
        = star s₁ * star s₁ * (star s₁ * s₁) * (s₁ * s₁) := by simp only [mul_assoc]
      _ = star s₁ * ((star s₁ * s₁) * s₁) := by
        rw [h1, mul_one, mul_assoc, ← mul_assoc (star s₁) s₁, h1]
      _ = 1 := by rw [h1, one_mul, h1]
  have hv_isom : star v * v = 1 := by
    dsimp only [v]; simp only [star_mul]
    calc star s₂ * star s₁ * star s₁ * (s₁ * (s₁ * s₂))
        = star s₂ * star s₁ * (star s₁ * s₁) * (s₁ * s₂) := by simp only [mul_assoc]
      _ = star s₂ * ((star s₁ * s₁) * s₂) := by
        rw [h1, mul_one, mul_assoc, ← mul_assoc (star s₁) s₁, h1]
      _ = 1 := by rw [h1, one_mul, h2]
  have hX1u : X₁ * u = u := by dsimp only [u]; rw [← mul_assoc, hX1s1]
  have hX1v : X₁ * v = v := by dsimp only [v]; rw [← mul_assoc, hX1s1]
  have hX2u : X₂ * u = u := by
    dsimp only [u]; rw [← mul_assoc s₁ s₁ s₁, ← mul_assoc, hX2s11, mul_assoc]
  have hX2v : X₂ * v = v := by
    dsimp only [v]; rw [← mul_assoc s₁ s₁ s₂, ← mul_assoc, hX2s11, mul_assoc]
  have hX3u : X₃ * u = u := by
    dsimp only [X₃, u]; rw [add_mul]
    have ha : (s₁ * X₂ * star s₁) * (s₁ * (s₁ * s₁)) = s₁ * (s₁ * s₁) := by
      calc (s₁ * X₂ * star s₁) * (s₁ * (s₁ * s₁))
          = s₁ * X₂ * (star s₁ * s₁) * (s₁ * s₁) := by simp only [mul_assoc]
        _ = s₁ * (X₂ * (s₁ * s₁)) := by rw [h1, mul_one, mul_assoc]
        _ = s₁ * (s₁ * s₁) := by rw [hX2s11]
    have hb : (s₂ * X₂ * star s₂) * (s₁ * (s₁ * s₁)) = 0 := by
      calc (s₂ * X₂ * star s₂) * (s₁ * (s₁ * s₁))
          = s₂ * X₂ * (star s₂ * s₁) * (s₁ * s₁) := by simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    rw [ha, hb, add_zero]
  have hX3v : X₃ * v = -v := by
    dsimp only [X₃, v]; rw [add_mul]
    have ha : (s₁ * X₂ * star s₁) * (s₁ * (s₁ * s₂)) = -(s₁ * (s₁ * s₂)) := by
      calc (s₁ * X₂ * star s₁) * (s₁ * (s₁ * s₂))
          = s₁ * X₂ * (star s₁ * s₁) * (s₁ * s₂) := by simp only [mul_assoc]
        _ = s₁ * (X₂ * (s₁ * s₂)) := by rw [h1, mul_one, mul_assoc]
        _ = -(s₁ * (s₁ * s₂)) := by rw [hX2s12, mul_neg]
    have hb : (s₂ * X₂ * star s₂) * (s₁ * (s₁ * s₂)) = 0 := by
      calc (s₂ * X₂ * star s₂) * (s₁ * (s₁ * s₂))
          = s₂ * X₂ * (star s₂ * s₁) * (s₁ * s₂) := by simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    rw [ha, hb, add_zero]
  have hTu : T * u = (3 : ℂ) • u := by
    dsimp only [T]; rw [add_mul, add_mul, hX1u, hX2u, hX3u]
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  have hTv : T * v = v := by
    dsimp only [T]; rw [add_mul, add_mul, hX1v, hX2v, hX3v]; abel
  have hT2u : (T * T) * u = (9 : ℂ) • u := by
    rw [mul_assoc, hTu, mul_smul_comm, hTu, smul_smul]; norm_num
  have hT2v : (T * T) * v = v := by rw [mul_assoc, hTv, hTv]
  have hT3u : (T * T * T) * u = (27 : ℂ) • u := by
    rw [mul_assoc (T * T), hTu, mul_smul_comm, hT2u, smul_smul]; norm_num
  have hTne : T ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by rw [← hTv, h0, zero_mul]
    rw [hv0, mul_zero] at hv_isom
    exact zero_ne_one hv_isom
  have hT2_not_scalar : T * T ≠ ω (T * T) • (1 : B.Alg) := by
    intro hsc
    have hu9 : (9 : ℂ) • (1 : B.Alg) = ω (T * T) • (1 : B.Alg) := by
      have h := congrArg (fun a : B.Alg ↦ star u * (a * u)) hsc
      simp only [hT2u, smul_mul_assoc, one_mul, mul_smul_comm, hu_isom] at h
      exact h
    have hv1 : (1 : B.Alg) = ω (T * T) • (1 : B.Alg) := by
      have h := congrArg (fun a : B.Alg ↦ star v * (a * v)) hsc
      simp only [hT2v, smul_mul_assoc, one_mul, mul_smul_comm, hv_isom] at h
      exact h
    have h8 : (8 : ℂ) • (1 : B.Alg) = 0 := by
      have h := sub_eq_zero.mpr (hu9.trans hv1.symm)
      rw [show (8 : ℂ) • (1 : B.Alg) = (9 : ℂ) • (1 : B.Alg) - (1 : B.Alg) by
        rw [show (9 : ℂ) = 8 + 1 by norm_num, add_smul, one_smul]; abel]
      exact h
    exact one_ne_zero ((smul_eq_zero.mp h8).resolve_left (by norm_num))
  have hT3ne : T * T * T ≠ T := by
    intro heq
    have h := congrArg (fun a : B.Alg ↦ star u * (a * u)) heq
    simp only [hT3u, hTu, mul_smul_comm, hu_isom] at h
    have h24 : (24 : ℂ) • (1 : B.Alg) = 0 := by
      have h' := sub_eq_zero.mpr h
      rw [← sub_smul] at h'
      convert h' using 2; norm_num
    exact one_ne_zero ((smul_eq_zero.mp h24).resolve_left (by norm_num))
  exact ⟨ω, T, hω1, hTsa, hTne, hT2_not_scalar, hT3ne,
    spectrum_neg_eq_of_map_neg flipAut hflipT,
    posMap_eq_zero_of_aut_odd hωflip hflipT,
    posMap_eq_zero_of_aut_odd hωflip hflipT3⟩
end BoundedSystem
