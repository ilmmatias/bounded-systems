module

public import BoundedSystem.System

/-!
This module formalizes orthogonal projections, compression defects, and causal boundary leakage:

- Orthogonal projections `IsProjection P` (`P * P = P ∧ IsSelfAdjoint P`) and complement `1 - P`.
- Compression defect identity for an isometry `U` and equivalence between isometric compression
  `star (P * U * P) * (P * U * P) = P` and zero leakage `(1 - P) * U * P = 0`.
- Central projections are `0` or `1`, nontrivial projections exist, and any nontrivial projection
  `P ≠ 0, 1` has nonzero causal boundary leakage across `B.dirOf s₁ s₂`.
-/

@[expose] public section

universe u

section AlgebraicProjections

variable {B : BoundedSystem.{u}}

/-- An algebraic orthogonal projection `P` in a `*-ring` (`P * P = P` and `star P = P`). -/
def IsProjection (P : B.Alg) : Prop :=
  P * P = P ∧ IsSelfAdjoint P

theorem IsProjection.complement {P : B.Alg} (hP : IsProjection P) : IsProjection (1 - P) := by
  refine ⟨?_, ?_⟩
  · calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P - P + P := by rw [hP.1]
      _ = 1 - P := by abel
  · change star (1 - P) = 1 - P
    rw [star_sub, star_one, hP.2.star_eq]

theorem IsProjection.mul_complement {P : B.Alg} (hP : IsProjection P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.1, sub_self]

theorem IsProjection.complement_mul {P : B.Alg} (hP : IsProjection P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.1, sub_self]

theorem isProjection_zero : IsProjection (0 : B.Alg) :=
  ⟨zero_mul 0, star_zero B.Alg⟩

theorem isProjection_one : IsProjection (1 : B.Alg) :=
  ⟨one_mul 1, star_one B.Alg⟩

theorem IsProjection.add_of_mul_eq_zero {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) : IsProjection (P + Q) := by
  refine ⟨?_, ?_⟩
  · calc
      (P + Q) * (P + Q) = P * P + P * Q + Q * P + Q * Q := by noncomm_ring
      _ = P + Q := by rw [hP.1, hQ.1, hPQ, hQP, add_zero, add_zero]
  · change star (P + Q) = P + Q
    rw [star_add, hP.2.star_eq, hQ.2.star_eq]

theorem IsProjection.mul_of_commute {P Q : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hcomm : Commute P Q) : IsProjection (P * Q) := by
  refine ⟨?_, ?_⟩
  · calc
      (P * Q) * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
      _ = P * (P * Q) * Q := by rw [hcomm.symm.eq]
      _ = (P * P) * (Q * Q) := by simp only [mul_assoc]
      _ = P * Q := by rw [hP.1, hQ.1]
  · change star (P * Q) = P * Q
    rw [star_mul, hP.2.star_eq, hQ.2.star_eq, hcomm.symm.eq]

theorem projection_compression_defect {P Q U : B.Alg} (hP : IsProjection P)
    (hsum : P + Q = 1) (hU : star U * U = 1) :
    P - star (P * U * P) * (P * U * P) = star (Q * U * P) * (Q * U * P) := by
  have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
  subst hQeq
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

theorem projection_compression_isometric_iff
    {P U : B.Alg} (hP : IsProjection P) (hU : star U * U = 1) :
    star (P * U * P) * (P * U * P) = P ↔ (1 - P) * U * P = 0 := by
  constructor
  · intro hiso
    have hdef := projection_compression_defect hP (by abel : P + (1 - P) = 1) hU
    rw [hiso, sub_self] at hdef
    have hnorm : ‖(1 - P) * U * P‖ * ‖(1 - P) * U * P‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, ← hdef, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
  · intro hleak
    have hdef := projection_compression_defect hP (by abel : P + (1 - P) = 1) hU
    rw [hleak, star_zero, zero_mul, sub_eq_zero] at hdef
    exact hdef.symm

end AlgebraicProjections

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Any central idempotent in `B.Alg` is `0` or `1`. -/
theorem isProjection_eq_zero_or_one_of_commute {P : B.Alg} (hP : P * P = P)
    (hcomm : ∀ x : B.Alg, P * x = x * P) : P = 0 ∨ P = 1 := by
  obtain ⟨g0, _, hg0_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hg01 : g0 1 = 1 := by simpa using hg0_one
  have hPeq : P = g0 P • (1 : B.Alg) := B.trivial_center P g0 hg01 hcomm
  set c : ℂ := g0 P
  rw [hPeq] at hP ⊢
  have hidem : (c * c - c) • (1 : B.Alg) = 0 := by
    have h := hP
    rw [smul_mul_smul_comm, mul_one] at h
    rw [sub_smul, h, sub_self]
  have hcc : c * c - c = 0 := by
    by_contra hne
    have hinv := congrArg (fun a : B.Alg ↦ (c * c - c)⁻¹ • a) hidem
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
    exact one_ne_zero hinv
  have hfac : c * (c - 1) = 0 := by linear_combination hcc
  rcases mul_eq_zero.mp hfac with hc0 | hc1
  · left; rw [hc0, zero_smul]
  · right; rw [sub_eq_zero.mp hc1, one_smul]

private theorem commute_all_of_commute_dir {s₁ s₂ z : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    (hf : ∀ f ∈ B.dirOf s₁ s₂, Commute z f) (hb : ∀ f ∈ B.dirOf s₁ s₂, Commute z (star f)) :
    ∀ x : B.Alg, z * x = x * z := by
  let C : StarSubalgebra ℂ B.Alg :=
    { carrier := { x : B.Alg | Commute z x ∧ Commute z (star x) }
      mul_mem' := fun {a b} ha hb' ↦ by
        refine ⟨ha.1.mul_right hb'.1, ?_⟩
        rw [star_mul]
        exact hb'.2.mul_right ha.2
      one_mem' := ⟨Commute.one_right z, by rw [star_one]; exact Commute.one_right z⟩
      add_mem' := fun {a b} ha hb' ↦
        ⟨ha.1.add_right hb'.1, by rw [star_add]; exact ha.2.add_right hb'.2⟩
      zero_mem' := ⟨Commute.zero_right z, by rw [star_zero]; exact Commute.zero_right z⟩
      algebraMap_mem' := fun c ↦ by
        refine ⟨(Algebra.commutes c z).symm, ?_⟩
        rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
        exact (Algebra.commutes (star c) z).symm
      star_mem' := fun {a} ha ↦ ⟨ha.2, by rw [star_star]; exact ha.1⟩ }
  have hclosed : IsClosed (C : Set B.Alg) := by
    have h1 : IsClosed { x : B.Alg | z * x = x * z } :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    have h2 : IsClosed { x : B.Alg | z * star x = star x * z } :=
      isClosed_eq (continuous_const.mul continuous_star) (continuous_star.mul continuous_const)
    exact h1.inter h2
  have hadj : StarAlgebra.adjoin ℂ (B.dirOf s₁ s₂ : Set B.Alg) ≤ C := by
    rw [StarAlgebra.adjoin_le_iff]
    intro f hf'
    exact ⟨hf f hf', hb f hf'⟩
  have htop : (⊤ : StarSubalgebra ℂ B.Alg) ≤ C := by
    rw [← B.dirOf_generated h1 h2 hsum hgen]
    exact StarSubalgebra.topologicalClosure_minimal hadj hclosed
  exact fun x ↦ ((htop (by trivial : x ∈ (⊤ : StarSubalgebra ℂ B.Alg))).1).eq

/-- Every non-trivial orthogonal projection `P ≠ 0, 1` has non-zero causal transport across its
boundary (`P` ↔ `1 - P`) for some directed element `f ∈ B.dirOf s₁ s₂`. -/
theorem exists_dir_leakage_of_isProjection_ne_zero_ne_one {s₁ s₂ P : B.Alg}
    (hs1 : star s₁ * s₁ = 1) (hs2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hgen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg)) = ⊤)
    (hP : P * P = P) (hsa : star P = P) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    ∃ f ∈ B.dirOf s₁ s₂, P * f * (1 - P) ≠ 0 ∨ (1 - P) * f * P ≠ 0 := by
  by_contra h
  push Not at h
  have hcomm : ∀ f ∈ B.dirOf s₁ s₂, Commute P f := by
    intro f hf
    rcases h f hf with ⟨hR, hL⟩
    have h1' : P * f = P * f * P := sub_eq_zero.mp (by simpa [mul_sub, mul_one] using hR)
    have h2' : f * P = P * f * P := sub_eq_zero.mp (by simpa [sub_mul, one_mul] using hL)
    exact h1'.trans h2'.symm
  have hb : ∀ f ∈ B.dirOf s₁ s₂, Commute P (star f) := by
    intro f hf'
    have hs := congrArg star (hcomm f hf').eq
    rw [star_mul, star_mul, hsa] at hs
    exact hs.symm
  have hP' : ∀ x : B.Alg, P * x = x * P :=
    B.commute_all_of_commute_dir hs1 hs2 hsum hgen hcomm hb
  rcases B.isProjection_eq_zero_or_one_of_commute hP hP' with rfl | rfl
  · exact h0 rfl
  · exact h1 rfl

/-- `B.Alg` contains a nontrivial orthogonal projection `P` (`P ≠ 0`, `P ≠ 1` ) paired with Klein-4
symmetries `flipAut` and `signAut` satisfying `P + flipAut P = 1` and `signAut P = P` . -/
theorem exists_nontrivial_projection :
    ∃ (s₁ s₂ P : B.Alg) (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg),
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      (∀ x : B.Alg, flipAut (flipAut x) = x) ∧
      (∀ x : B.Alg, signAut (signAut x) = x) ∧
      (∀ x : B.Alg, flipAut (signAut x) = signAut (flipAut x)) ∧
      (∀ x : B.Alg, x ∈ B.dirOf s₁ s₂ ↔ star (flipAut x) ∈ B.dirOf s₁ s₂) ∧
      (∀ x : B.Alg, x ∈ B.dirOf s₁ s₂ ↔ signAut x ∈ B.dirOf s₁ s₂) ∧
      P + flipAut P = 1 ∧ signAut P = P := by
  rcases B.exists_klein4_dir_splitting with
    ⟨s₁, s₂, flipAut, signAut, h1, h2, hsum, hflip, _, hflip_inv, hsign1, _, hsign_inv, hcomm,
      hflip_dir, hsign_dir, _, _⟩
  refine ⟨s₁, s₂, s₁ * star s₁, flipAut, signAut, ⟨?_, ?_⟩, ?_, ?_, hflip_inv, hsign_inv, hcomm,
    hflip_dir, hsign_dir, ?_, ?_⟩
  · calc
      (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  · change star (s₁ * star s₁) = s₁ * star s₁
    rw [star_mul, star_star]
  · intro h0
    have heq := congrArg (fun u : B.Alg ↦ star s₁ * u * s₁) h0
    simp only [mul_zero, zero_mul] at heq
    have hlhs : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
      calc
        star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    rw [hlhs] at heq
    exact one_ne_zero heq
  · intro h1'
    rw [h1'] at hsum
    have h20 : s₂ * star s₂ = 0 := add_eq_left.mp hsum
    have heq := congrArg (fun u : B.Alg ↦ star s₂ * u * s₂) h20
    simp only [mul_zero, zero_mul] at heq
    have hlhs : star s₂ * (s₂ * star s₂) * s₂ = 1 := by
      calc
        star s₂ * (s₂ * star s₂) * s₂ = (star s₂ * s₂) * (star s₂ * s₂) := by simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one]
    rw [hlhs] at heq
    exact one_ne_zero heq
  · rw [map_mul, map_star, hflip, hsum]
  · rw [map_mul, map_star, hsign1, star_neg, neg_mul, mul_neg, neg_neg]

end BoundedSystem
