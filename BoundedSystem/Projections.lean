module

public import BoundedSystem.Dynamics

/-!
This module formalizes orthogonal projections, compression defects, and subsystem irreducibility on
a `*-ring` and on `B.Alg`:

- Orthogonal projections `IsProjection P` (`P * P = P ∧ IsSelfAdjoint P`) and complement `1 - P`.
- Compression defect identity for any isometry `U` and equivalence between isometric compression
  `star (P * U * P) * (P * U * P) = P` and zero leakage `(1 - P) * U * P = 0`.
- Any projection on a `BoundedSystem` commuting with `B.fwd` and `B.bwd` is `0` or `1`, so every
  non-trivial projection `P ≠ 0, 1` has strict causal boundary leakage
  `P * B.fwd * (1 - P) ≠ 0 ∨ (1 - P) * B.fwd * P ≠ 0`.
-/

@[expose] public section

universe u

section AlgebraicProjections

variable {A : Type*} [Ring A] [StarRing A]

/-- An algebraic orthogonal projection `P` in a `*-ring` (`P * P = P` and `star P = P`). -/
def IsProjection (P : A) : Prop :=
  P * P = P ∧ IsSelfAdjoint P

theorem IsProjection.complement {P : A} (hP : IsProjection P) : IsProjection (1 - P) := by
  refine ⟨?_, ?_⟩
  · calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P - P + P := by rw [hP.1]
      _ = 1 - P := by abel
  · change star (1 - P) = 1 - P
    rw [star_sub, star_one, hP.2.star_eq]

theorem IsProjection.mul_complement {P : A} (hP : IsProjection P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.1, sub_self]

theorem IsProjection.complement_mul {P : A} (hP : IsProjection P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.1, sub_self]

theorem projection_compression_defect {P U : A} (hP : IsProjection P) (hU : star U * U = 1) :
    P - star (P * U * P) * (P * U * P) = star ((1 - P) * U * P) * ((1 - P) * U * P) := by
  have hPc := hP.complement
  have h1 : star (P * U * P) * (P * U * P) = P * star U * P * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc P P, hP.1]
  have h2 : star ((1 - P) * U * P) * ((1 - P) * U * P) = P * star U * (1 - P) * U * P := by
    rw [star_mul, star_mul, hP.2.star_eq, hPc.2.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc (1 - P) (1 - P), hPc.1]
  rw [h1, h2]
  calc
    P - P * star U * P * U * P
      = P * (star U * U) * P - P * star U * P * U * P := by rw [hU, mul_one, hP.1]
    _ = P * star U * (1 - P) * U * P := by noncomm_ring

theorem projection_compression_isometric_iff {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    {P U : R} (hP : IsProjection P) (hU : star U * U = 1) :
    star (P * U * P) * (P * U * P) = P ↔ (1 - P) * U * P = 0 := by
  constructor
  · intro hiso
    have hdef := projection_compression_defect hP hU
    rw [hiso, sub_self] at hdef
    have hnorm : ‖(1 - P) * U * P‖ * ‖(1 - P) * U * P‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, ← hdef, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
  · intro hleak
    have hdef := projection_compression_defect hP hU
    rw [hleak, star_zero, zero_mul, sub_eq_zero] at hdef
    exact hdef.symm

end AlgebraicProjections

namespace BoundedSystem

variable (B : BoundedSystem.{u})

theorem commute_of_fwd_eq_zero (hf : B.fwd = 0) (P H : B.Alg) : Commute P H := by
  rcases B.exists_smul_one_of_fwd_eq_zero hf P with ⟨cP, rfl⟩
  rcases B.exists_smul_one_of_fwd_eq_zero hf H with ⟨cH, rfl⟩
  change (cP • (1 : B.Alg)) * (cH • 1) = (cH • 1) * (cP • 1)
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm cP cH]

/-- Any orthogonal projection `P : B.Alg` commuting with both `B.fwd` and `B.bwd` is trivial
(`P = 0` or `P = 1`). -/
theorem isProjection_eq_zero_or_one_of_commute_fwd_bwd {P : B.Alg} (hP : IsProjection P)
    (hf : Commute P B.fwd) (hb : Commute P B.bwd) :
    P = 0 ∨ P = 1 := by
  rcases B.exists_smul_one_of_commute_fwd_bwd hf hb with ⟨c, rfl⟩
  have hidem : (c * c - c) • (1 : B.Alg) = 0 := by
    have h := hP.1
    rw [smul_mul_smul_comm, mul_one] at h
    rw [sub_smul, h, sub_self]
  have h1ne : (1 : B.Alg) ≠ 0 := one_ne_zero
  have hcc : c * c - c = 0 := by
    by_contra hne
    have hinv := congrArg (fun a : B.Alg ↦ (c * c - c)⁻¹ • a) hidem
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
    exact h1ne hinv
  have hfac : c * (c - 1) = 0 := by linear_combination hcc
  rcases mul_eq_zero.mp hfac with hc0 | hc1
  · left; rw [hc0, zero_smul]
  · right; rw [sub_eq_zero.mp hc1, one_smul]

/-- Every non-trivial orthogonal projection `P ≠ 0, 1` has strictly non-zero causal transport across
its boundary (`P` ↔ `1 - P`). -/
theorem exists_fwd_leakage_of_isProjection_ne_zero_ne_one {P : B.Alg} (hP : IsProjection P)
    (h0 : P ≠ 0) (h1 : P ≠ 1) :
    P * B.fwd * (1 - P) ≠ 0 ∨ (1 - P) * B.fwd * P ≠ 0 := by
  by_contra h
  rcases not_or.mp h with ⟨hR', hL'⟩
  have hR : P * B.fwd * (1 - P) = 0 := not_not.mp hR'
  have hL : (1 - P) * B.fwd * P = 0 := not_not.mp hL'
  have hcomm_fwd : Commute P B.fwd := by
    have h1' : P * B.fwd = P * B.fwd * P := by
      have hs : P * B.fwd - P * B.fwd * P = 0 := by
        simpa [mul_sub, mul_one] using hR
      exact sub_eq_zero.mp hs
    have h2' : B.fwd * P = P * B.fwd * P := by
      have hs : B.fwd * P - P * B.fwd * P = 0 := by
        simpa [sub_mul, one_mul] using hL
      exact sub_eq_zero.mp hs
    exact h1'.trans h2'.symm
  have hcomm_bwd : Commute P B.bwd := by
    have hs := congrArg star hcomm_fwd.eq
    rw [star_mul, star_mul, hP.2.star_eq, star_fwd] at hs
    exact hs.symm
  rcases B.isProjection_eq_zero_or_one_of_commute_fwd_bwd hP hcomm_fwd hcomm_bwd with rfl | rfl
  · exact h0 rfl
  · exact h1 rfl

end BoundedSystem
