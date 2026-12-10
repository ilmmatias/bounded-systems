module

public import BoundedSystem.System
public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
This module proves spectral reflection symmetry for involutive `*-automorphisms` on any
`BoundedSystem`:

- Any `*-algebra` automorphism reversing the sign of `x` (`Φ x = -x`) gives
  `spectrum ℂ (-x) = spectrum ℂ x` (`spectrum_neg_eq_of_map_neg`), with applications to `symGenOf f`
  and `fluxGenOf f`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralSpectralSymmetry

variable {B : BoundedSystem.{u}}

private theorem spectrum_neg_eq_of_map_neg_aux (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {x : B.Alg}
    (hneg : Φ x = -x) : spectrum ℂ (-x) = spectrum ℂ x := by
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

/-- For any involutive `*-automorphism` `Φ` and any `x`, the `Φ`-odd part `x - Φ x` has
reflection-symmetric spectrum `spectrum ℂ (-(x - Φ x)) = spectrum ℂ (x - Φ x)`. -/
theorem spectrum_neg_eq_of_map_neg {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ) (x : B.Alg) :
    spectrum ℂ (-(x - Φ x)) = spectrum ℂ (x - Φ x) := by
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by
    have h := Φ.symm_apply_apply y; rwa [hinv] at h
  refine spectrum_neg_eq_of_map_neg_aux Φ ?_
  rw [map_sub, hΦ2, neg_sub]

/-- Spectral reflection symmetry of `symGenOf (f - Φ f)` for any involutive `Φ` and any `f`. -/
theorem spectrum_symGenOf_neg_eq {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ) (f : B.Alg) :
    spectrum ℂ (-symGenOf (f - Φ f)) = spectrum ℂ (symGenOf (f - Φ f)) := by
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by
    have h := Φ.symm_apply_apply y; rwa [hinv] at h
  have hf : Φ (f - Φ f) = -(f - Φ f) := by rw [map_sub, hΦ2, neg_sub]
  refine spectrum_neg_eq_of_map_neg_aux Φ ?_
  rw [symGenOf, map_add, map_star, hf, star_neg, neg_add]

/-- Spectral reflection symmetry of `fluxGenOf (f + Φ (star f))` for any involutive `Φ` and any
`f`. -/
theorem spectrum_fluxGenOf_neg_eq {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ) (f : B.Alg) :
    spectrum ℂ (-fluxGenOf (f + Φ (star f))) = spectrum ℂ (fluxGenOf (f + Φ (star f))) := by
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by
    have h := Φ.symm_apply_apply y; rwa [hinv] at h
  refine spectrum_neg_eq_of_map_neg_aux Φ ?_
  set g : B.Alg := f + Φ (star f)
  have hf : Φ g = star g := by
    dsimp only [g]; rw [map_add, hΦ2, star_add, map_star, star_star, add_comm]
  rw [fluxGenOf, map_smul, map_sub, map_star, hf, star_star, ← smul_neg, neg_sub]

end GeneralSpectralSymmetry
