module

public import BoundedSystem.System
public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
This module proves spectral reflection symmetry and 2-point spectra `{1, -1}` for involutions on any
`BoundedSystem`:

- Any `*-algebra` automorphism reversing the sign of `x` (`Φ x = -x`) gives
  `spectrum ℂ (-x) = spectrum ℂ x` (`spectrum_neg_eq_of_map_neg`), with applications to `symGenOf f`
  and `fluxGenOf f`.
- Any self-adjoint involution `star x * x = 1` has `spectrum ℂ x ⊆ {1, -1}`
  (`spectrum_subset_pair_of_mul_self_eq_one`), upgrading to `spectrum ℂ x = {1, -1}` under a
  sign-reversing automorphism.
- Every `BoundedSystem` carries a self-adjoint involutive triple with 2-point spectrum `{1, -1}`
  (`exists_pauli_two_point_spectrum`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralSpectralSymmetry

variable {B : BoundedSystem.{u}}

/-- Any `*-algebra` automorphism reversing the sign of `x` (`Φ x = -x`) gives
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

/-- Spectral reflection symmetry of `symGenOf f` for a `Φ`-odd element `f`. -/
theorem spectrum_symGenOf_neg_eq (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {f : B.Alg} (hf : Φ f = -f) :
    spectrum ℂ (-symGenOf f) = spectrum ℂ (symGenOf f) := by
  refine spectrum_neg_eq_of_map_neg Φ ?_
  rw [symGenOf, map_add, map_star, hf, star_neg, neg_add]

/-- Spectral reflection symmetry of `fluxGenOf f` whenever `Φ f = star f`. -/
theorem spectrum_fluxGenOf_neg_eq (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {f : B.Alg} (hf : Φ f = star f) :
    spectrum ℂ (-fluxGenOf f) = spectrum ℂ (fluxGenOf f) := by
  refine spectrum_neg_eq_of_map_neg Φ ?_
  rw [fluxGenOf, map_smul, map_sub, map_star, hf, star_star, ← smul_neg, neg_sub]

/-- Any self-adjoint involution `star x * x = 1` has spectrum contained in `{1, -1}`. -/
theorem spectrum_subset_pair_of_mul_self_eq_one {x : B.Alg} (hx : IsSelfAdjoint x)
    (hsq : star x * x = 1) :
    spectrum ℂ x ⊆ ({(1 : ℂ), -1} : Set ℂ) := by
  rw [hx.star_eq] at hsq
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

/-- Any self-adjoint involution with a sign-reversing automorphism `Φ x = -x` has 2-point spectrum
`spectrum ℂ x = {1, -1}`. -/
theorem spectrum_eq_pair_of_mul_self_eq_one_of_map_neg (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    {x : B.Alg} (hx : IsSelfAdjoint x) (hsq : star x * x = 1) (hneg : Φ x = -x) :
    spectrum ℂ x = ({(1 : ℂ), -1} : Set ℂ) := by
  refine Set.Subset.antisymm (spectrum_subset_pair_of_mul_self_eq_one hx hsq) ?_
  rw [hx.star_eq] at hsq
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
    have hx_eq : x = -1 := eq_neg_of_add_eq_zero_right hadd0
    have h1eq : (-1 : B.Alg) = 1 := by
      have hmap := congrArg Φ hx_eq
      rw [hneg, map_neg, map_one, hx_eq, neg_neg] at hmap
      exact hmap.symm
    have h2 : (1 : B.Alg) + 1 = 0 := by
      calc (1 : B.Alg) + 1 = -1 + 1 := by rw [h1eq]
        _ = 0 := neg_add_cancel 1
    have h2' : ((2 : ℂ) • (1 : B.Alg)) = 0 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; exact h2
    exact one_ne_zero ((smul_eq_zero.mp h2').resolve_left (by norm_num))
  have hm1_mem : (-1 : ℂ) ∈ spectrum ℂ x := by
    have h1' : (1 : ℂ) ∈ spectrum ℂ (-x) := by
      rwa [spectrum_neg_eq_of_map_neg Φ hneg]
    rw [spectrum.mem_iff] at h1' ⊢
    intro hu
    apply h1'
    have hneg_u : IsUnit (-(algebraMap ℂ B.Alg (-1) - x)) := hu.neg
    have heq : -(algebraMap ℂ B.Alg (-1) - x) = algebraMap ℂ B.Alg 1 - -x := by
      rw [map_neg, map_one]; abel
    rwa [heq] at hneg_u
  intro μ hμ
  rcases hμ with rfl | rfl
  · exact h1_mem
  · exact hm1_mem

end GeneralSpectralSymmetry

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` carries a nilpotent element `e` whose self-adjoint involutions
`symGenOf e`, `fluxGenOf e`, and `e * star e - star e * e` each have 2-point spectrum `{1, -1}`. -/
theorem exists_pauli_two_point_spectrum :
    ∃ e : B.Alg,
      spectrum ℂ (symGenOf e) = ({(1 : ℂ), -1} : Set ℂ) ∧
      spectrum ℂ (fluxGenOf e) = ({(1 : ℂ), -1} : Set ℂ) ∧
      spectrum ℂ (e * star e - star e * e) = ({(1 : ℂ), -1} : Set ℂ) := by
  rcases B.exists_klein4_nilpotent_splitting with
    ⟨e, flipAut, _, _, hinv, hmul, hsum_e, _, _, _, _, _, hfe, _, _, _, _⟩
  have hee : e * e = 0 := by
    have h1 : (1 : B.Alg) - e * e = 1 := by
      calc (1 : B.Alg) - e * e = (1 - e) * (1 + e) := by noncomm_ring
        _ = (1 - e) * Ring.inverse (1 - e) := by rw [hinv]
        _ = 1 := hmul
    exact sub_eq_self.mp h1
  let σx := symGenOf e
  let σy := fluxGenOf e
  let σz := e * star e - star e * e
  have hstar_sq : star e * star e = 0 := by rw [← star_mul, hee, star_zero]
  have hσx_sa : IsSelfAdjoint σx := isSelfAdjoint_symGenOf e
  have hσy_sa : IsSelfAdjoint σy := isSelfAdjoint_fluxGenOf e
  have hσz_sa : IsSelfAdjoint σz := by
    change star (e * star e - star e * e) = e * star e - star e * e
    rw [star_sub, star_mul, star_mul, star_star]
  have hσx_sq : σx * σx = 1 := by
    change (e + star e) * (e + star e) = 1
    calc (e + star e) * (e + star e) = e * e + e * star e + star e * e + star e * star e := by
          noncomm_ring
      _ = e * star e + star e * e := by rw [hee, hstar_sq, zero_add, add_zero]
      _ = 1 := hsum_e
  have hσy_sq : σy * σy = 1 := by
    change (Complex.I • (e - star e)) * (Complex.I • (e - star e)) = 1
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
    have hdiff : (e - star e) * (e - star e) = -(e * star e + star e * e) := by
      calc (e - star e) * (e - star e) = e * e - e * star e - star e * e + star e * star e := by
            noncomm_ring
        _ = -(e * star e + star e * e) := by rw [hee, hstar_sq, zero_sub, add_zero]; abel
    rw [hdiff, hsum_e, neg_neg]
  have hPQ : (e * star e) * (star e * e) = 0 := by
    calc (e * star e) * (star e * e) = e * star (e * e) * e := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hee, star_zero, mul_zero, zero_mul]
  have hQP : (star e * e) * (e * star e) = 0 := by
    calc (star e * e) * (e * star e) = star e * (e * e) * star e := by simp only [mul_assoc]
      _ = 0 := by rw [hee, mul_zero, zero_mul]
  have hσz_sq : σz * σz = 1 := by
    change (e * star e - star e * e) * (e * star e - star e * e) = 1
    calc (e * star e - star e * e) * (e * star e - star e * e)
        = (e * star e + star e * e) * (e * star e + star e * e)
          - 2 • ((e * star e) * (star e * e) + (star e * e) * (e * star e)) := by
            rw [two_smul]; noncomm_ring
      _ = 1 * 1 - 2 • (0 + 0) := by rw [hsum_e, hPQ, hQP]
      _ = 1 := by simp
  let conjσz : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
    { toFun := fun x ↦ σz * x * σz
      invFun := fun x ↦ σz * x * σz
      left_inv := fun x ↦ by
        calc σz * (σz * x * σz) * σz = (σz * σz) * x * (σz * σz) := by simp only [mul_assoc]
          _ = x := by rw [hσz_sq, one_mul, mul_one]
      right_inv := fun x ↦ by
        calc σz * (σz * x * σz) * σz = (σz * σz) * x * (σz * σz) := by simp only [mul_assoc]
          _ = x := by rw [hσz_sq, one_mul, mul_one]
      map_mul' := fun x y ↦ by
        calc σz * (x * y) * σz = σz * x * (σz * σz) * y * σz := by
              rw [hσz_sq, mul_one]; simp only [mul_assoc]
          _ = (σz * x * σz) * (σz * y * σz) := by simp only [mul_assoc]
      map_add' := fun x y ↦ by rw [mul_add, add_mul]
      map_smul' := fun r x ↦ by rw [mul_smul_comm, smul_mul_assoc]
      map_star' := fun x ↦ by simp only [star_mul, hσz_sa.star_eq, mul_assoc] }
  have hPe : (e * star e) * e = e := by
    calc (e * star e) * e = (e * star e + star e * e) * e - star e * (e * e) := by noncomm_ring
      _ = 1 * e - star e * 0 := by rw [hsum_e, hee]
      _ = e := by simp
  have heQ : e * (star e * e) = e := by
    calc e * (star e * e) = e * (e * star e + star e * e) - (e * e) * star e := by noncomm_ring
      _ = e * 1 - 0 * star e := by rw [hsum_e, hee]
      _ = e := by simp
  have hQe : (star e * e) * e = 0 := by rw [mul_assoc, hee, mul_zero]
  have heP : e * (e * star e) = 0 := by rw [← mul_assoc, hee, zero_mul]
  have hconj_e : conjσz e = -e := by
    change (e * star e - star e * e) * e * (e * star e - star e * e) = -e
    rw [sub_mul, hPe, hQe, sub_zero, mul_sub, heP, heQ, zero_sub]
  have hconj_σx : conjσz σx = -σx := by
    change conjσz (e + star e) = -(e + star e)
    rw [map_add, map_star, hconj_e, star_neg, neg_add]
  have hflip_σy : flipAut σy = -σy := by
    change flipAut (Complex.I • (e - star e)) = -(Complex.I • (e - star e))
    rw [map_smul, map_sub, map_star, hfe, star_star, ← smul_neg, neg_sub]
  have hflip_σz : flipAut σz = -σz := by
    change flipAut (e * star e - star e * e) = -(e * star e - star e * e)
    rw [map_sub, map_mul, map_mul, map_star, hfe, star_star, neg_sub]
  refine ⟨e, ?_, ?_, ?_⟩
  · exact spectrum_eq_pair_of_mul_self_eq_one_of_map_neg conjσz hσx_sa
      (by rwa [hσx_sa.star_eq]) hconj_σx
  · exact spectrum_eq_pair_of_mul_self_eq_one_of_map_neg flipAut hσy_sa
      (by rwa [hσy_sa.star_eq]) hflip_σy
  · exact spectrum_eq_pair_of_mul_self_eq_one_of_map_neg flipAut hσz_sa
      (by rwa [hσz_sa.star_eq]) hflip_σz

end BoundedSystem
