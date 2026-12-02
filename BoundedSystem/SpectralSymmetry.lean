module

public import BoundedSystem.PauliClifford
public import BoundedSystem.CausalFiltration

/-!
This module derives spectral reflection symmetry from the Klein four-group (`flipAut`, `signAut`)
and internal quadratic-commutator characterizations of two-point generator spectra:

- If an automorphism `Φ : A ≃⋆ₐ[ℂ] A` satisfies `Φ x = -x`, then
  `-μ ∈ spectrum ℂ x ↔ μ ∈ spectrum ℂ x` for every `μ : ℂ`.
- Spectral symmetry of `B.symGen`, `B.fluxGen`, and `B.causalTimeOp`.
- Vanishing of all odd moments `B.tracial (B.causalTimeOp ^ (2 * n + 1)) = 0`.
- Internal quadratic-commutator equivalences for `spectrum ℂ B.symGen = {‖B.fwd‖, -‖B.fwd‖}` and
  `spectrum ℂ B.fluxGen = {‖B.fwd‖, -‖B.fwd‖}`.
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

/-- Spectral reflection symmetry of `B.symGen`. -/
theorem spectrum_symGen_neg_iff (μ : ℂ) :
    -μ ∈ spectrum ℂ B.symGen ↔ μ ∈ spectrum ℂ B.symGen :=
  spectrum_neg_mem_iff_of_map_neg B.signAut B.signAut_symGen μ

/-- Spectral reflection symmetry of `B.fluxGen`. -/
theorem spectrum_fluxGen_neg_iff (μ : ℂ) :
    -μ ∈ spectrum ℂ B.fluxGen ↔ μ ∈ spectrum ℂ B.fluxGen :=
  spectrum_neg_mem_iff_of_map_neg B.signAut B.signAut_fluxGen μ

/-- Spectral reflection symmetry of `B.causalTimeOp`. -/
theorem spectrum_causalTimeOp_neg_iff (μ : ℂ) :
    -μ ∈ spectrum ℂ B.causalTimeOp ↔ μ ∈ spectrum ℂ B.causalTimeOp :=
  spectrum_neg_mem_iff_of_map_neg B.flipAut B.flipAut_causalTimeOp μ

/-- All odd moments of `B.causalTimeOp` vanish in every `B.FaithfulTracialState`. -/
theorem tracial_odd_pow_causalTimeOp (n : ℕ) :
    B.tracial (B.causalTimeOp ^ (2 * n + 1)) = 0 := by
  have h1 : B.tracial (B.flipAut (B.causalTimeOp ^ (2 * n + 1))) =
      B.tracial (B.causalTimeOp ^ (2 * n + 1)) := B.tracial_flipAut _
  have hodd : B.flipAut (B.causalTimeOp ^ (2 * n + 1)) = -(B.causalTimeOp ^ (2 * n + 1)) := by
    rw [map_pow, B.flipAut_causalTimeOp, Odd.neg_pow ⟨n, rfl⟩]
  rw [hodd, map_neg] at h1
  have h2 : (2 : ℂ) * B.tracial (B.causalTimeOp ^ (2 * n + 1)) = 0 := by
    rw [two_mul]
    calc
      B.tracial (B.causalTimeOp ^ (2 * n + 1)) + B.tracial (B.causalTimeOp ^ (2 * n + 1))
        = -B.tracial (B.causalTimeOp ^ (2 * n + 1)) + B.tracial (B.causalTimeOp ^ (2 * n + 1)) :=
            by rw [h1]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem sq_eq_smul_one_of_spectrum_subset_pair {x : B.Alg} (hx : IsSelfAdjoint x) {r : ℝ}
    (hsub : spectrum ℂ x ⊆ ({(r : ℂ), -(r : ℂ)} : Set ℂ)) :
    x ^ 2 = ((r ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
  let y : B.Alg := x ^ 2 - ((r ^ 2 : ℝ) : ℂ) • (1 : B.Alg)
  have hy_sa : IsSelfAdjoint y := by
    change star (x ^ 2 - ((r ^ 2 : ℝ) : ℂ) • (1 : B.Alg)) = x ^ 2 - ((r ^ 2 : ℝ) : ℂ) • (1 : B.Alg)
    rw [star_sub, star_pow, hx.star_eq, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hy_spec : spectrum ℂ y ⊆ ({0} : Set ℂ) := by
    intro μ hμ
    rw [Set.mem_singleton_iff]
    by_contra hμ0
    rcases IsAlgClosed.exists_pow_nat_eq (μ + ((r ^ 2 : ℝ) : ℂ)) (by norm_num : 0 < 2) with
      ⟨w, hw⟩
    have hw_ne : w ≠ (r : ℂ) ∧ w ≠ -(r : ℂ) := by
      constructor
      · intro hwr
        rw [hwr, ← Complex.ofReal_pow] at hw
        exact hμ0 (add_eq_right.mp hw.symm)
      · intro hwr
        rw [hwr, neg_sq, ← Complex.ofReal_pow] at hw
        exact hμ0 (add_eq_right.mp hw.symm)
    have hu1 : IsUnit (algebraMap ℂ B.Alg w - x) := by
      have hnot : w ∉ spectrum ℂ x := fun hm ↦ by
        rcases hsub hm with h1 | h2
        · exact hw_ne.1 h1
        · exact hw_ne.2 h2
      rwa [spectrum.mem_iff, not_not] at hnot
    have hu2 : IsUnit (algebraMap ℂ B.Alg w + x) := by
      have hnot : -w ∉ spectrum ℂ x := fun hm ↦ by
        rcases hsub hm with h1 | h2
        · exact hw_ne.2 (neg_eq_iff_eq_neg.mp h1)
        · exact hw_ne.1 (neg_inj.mp h2)
      rw [spectrum.mem_iff, not_not] at hnot
      have heq : algebraMap ℂ B.Alg w + x = -(algebraMap ℂ B.Alg (-w) - x) := by
        rw [map_neg, neg_sub, sub_neg_eq_add, add_comm]
      rw [heq]
      exact hnot.neg
    have hfac : algebraMap ℂ B.Alg μ - y =
        (algebraMap ℂ B.Alg w - x) * (algebraMap ℂ B.Alg w + x) := by
      have hw_sub : w * w - ((r ^ 2 : ℝ) : ℂ) = μ := by
        rw [← sq, hw]
        ring
      simp only [y, Algebra.algebraMap_eq_smul_one, mul_add, sub_mul, mul_smul_comm,
        smul_mul_assoc, one_mul, mul_one, ← sq, ← hw_sub]
      module
    rw [spectrum.mem_iff] at hμ
    exact hμ (hfac ▸ hu1.mul hu2)
  have _ : IsStarNormal y := ⟨by rw [hy_sa.star_eq]⟩
  have hrad : spectralRadius ℂ y = 0 := by
    rw [spectralRadius_eq_of_unital, ← bot_eq_zero, iSup₂_eq_bot]
    intro μ hμ
    have h0 : μ = 0 := hy_spec hμ
    simp [h0]
  have hnorm : (‖y‖₊ : ENNReal) = 0 := by
    rw [← IsStarNormal.spectralRadius_eq_nnNorm y, hrad]
  have hy0 : y = 0 := nnNorm_eq_zero.mp (ENNReal.coe_eq_zero.mp hnorm)
  exact sub_eq_zero.mp hy0

/-- `spectrum ℂ B.symGen ⊆ {‖B.fwd‖, -‖B.fwd‖}` holds if and only if `B.Alg` satisfies Wagner's
quadratic commutator identity. -/
theorem spectrum_symGen_subset_iff :
    spectrum ℂ B.symGen ⊆ ({((‖B.fwd‖ : ℂ)), -((‖B.fwd‖ : ℂ))} : Set ℂ) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [← B.symGen_sq_iff]
  constructor
  · exact B.sq_eq_smul_one_of_spectrum_subset_pair B.isSelfAdjoint_symGen
  · intro hsq
    refine spectrum_subset_pair_of_mul_self_eq_smul_one ?_
    rw [← sq, hsq, sq, Complex.ofReal_mul]

/-- `spectrum ℂ B.fluxGen ⊆ {‖B.fwd‖, -‖B.fwd‖}` holds if and only if `B.Alg` satisfies Wagner's
quadratic commutator identity. -/
theorem spectrum_fluxGen_subset_iff :
    spectrum ℂ B.fluxGen ⊆ ({((‖B.fwd‖ : ℂ)), -((‖B.fwd‖ : ℂ))} : Set ℂ) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  rw [← B.fluxGen_sq_iff]
  constructor
  · exact B.sq_eq_smul_one_of_spectrum_subset_pair B.isSelfAdjoint_fluxGen
  · intro hsq
    refine spectrum_subset_pair_of_mul_self_eq_smul_one ?_
    rw [← sq, hsq, sq, Complex.ofReal_mul]

/-- `spectrum ℂ B.symGen = {‖B.fwd‖, -‖B.fwd‖}` holds if and only if `B.Alg` satisfies Wagner's
quadratic commutator identity. -/
theorem spectrum_symGen_eq_iff :
    spectrum ℂ B.symGen = ({((‖B.fwd‖ : ℂ)), -((‖B.fwd‖ : ℂ))} : Set ℂ) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  constructor
  · intro heq
    exact B.spectrum_symGen_subset_iff.mp heq.subset
  · intro hwag
    by_cases hf : B.fwd = 0
    · have hs0 : B.symGen = 0 := by rw [symGen, bwd, hf, star_zero, add_zero]
      rw [hs0, hf, norm_zero, Complex.ofReal_zero, neg_zero, Set.pair_eq_singleton,
        spectrum.zero_eq]
    · refine spectrum_eq_pair_of_mul_self_eq_smul_one_of_map_neg B.signAut
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf)) ?_ B.signAut_symGen
      rw [← sq, B.symGen_sq_iff.mpr hwag, sq, Complex.ofReal_mul]

/-- `spectrum ℂ B.fluxGen = {‖B.fwd‖, -‖B.fwd‖}` holds if and only if `B.Alg` satisfies Wagner's
quadratic commutator identity. -/
theorem spectrum_fluxGen_eq_iff :
    spectrum ℂ B.fluxGen = ({((‖B.fwd‖ : ℂ)), -((‖B.fwd‖ : ℂ))} : Set ℂ) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z := by
  constructor
  · intro heq
    exact B.spectrum_fluxGen_subset_iff.mp heq.subset
  · intro hwag
    by_cases hf : B.fwd = 0
    · have hfl0 : B.fluxGen = 0 := by rw [fluxGen, bwd, hf, star_zero, sub_self, smul_zero]
      rw [hfl0, hf, norm_zero, Complex.ofReal_zero, neg_zero, Set.pair_eq_singleton,
        spectrum.zero_eq]
    · refine spectrum_eq_pair_of_mul_self_eq_smul_one_of_map_neg B.signAut
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf)) ?_ B.signAut_fluxGen
      rw [← sq, B.fluxGen_sq_iff.mpr hwag, sq, Complex.ofReal_mul]

end BoundedSystem
