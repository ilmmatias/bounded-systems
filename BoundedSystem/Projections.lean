module

public import BoundedSystem.System

/-!
This module develops orthogonal projections `IsProjection P` (`star P * P = P ∧ IsSelfAdjoint P`)
on a `BoundedSystem`:

- Complement laws (`IsProjection.complement`, `IsProjection.mul_complement`,
  `IsProjection.complement_mul`) and trivial projections `0, 1`.
- Centrality obstruction (`isProjection_eq_zero_or_one_of_commute`) showing any central projection
  in `B.Alg` is `0` or `1`.
- Causal boundary leakage (`exists_dir_leakage_of_isProjection_ne_zero_ne_one`) showing every
  nontrivial projection `P ≠ 0, 1` has nonzero transport across `P ↔ 1 - P` in any directed subspace
  `D`.
- Existence of a nontrivial Klein-4 symmetric projection (`exists_nontrivial_projection`).
-/

@[expose] public section

universe u

variable {B : BoundedSystem.{u}}

/-- The complement `1 - P` of an orthogonal projection is an orthogonal projection. -/
theorem IsProjection.complement {P : B.Alg} (hP : IsProjection P) : IsProjection (1 - P) := by
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hsa : IsSelfAdjoint (1 - P) := by
    change star (1 - P) = 1 - P
    rw [star_sub, star_one, hP.2.star_eq]
  refine ⟨?_, hsa⟩
  rw [hsa.star_eq, sub_mul, mul_sub, mul_sub, one_mul, mul_one, hPsq]; simp

/-- `star P * (1 - P) = 0` for any orthogonal projection `P`. -/
theorem IsProjection.mul_complement {P : B.Alg} (hP : IsProjection P) : star P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.1, hP.2.star_eq, sub_self]

/-- `star (1 - P) * P = 0` for any orthogonal projection `P`. -/
theorem IsProjection.complement_mul {P : B.Alg} (hP : IsProjection P) : star (1 - P) * P = 0 := by
  rw [star_sub, star_one, sub_mul, one_mul, hP.1, sub_self]

/-- `0` is an orthogonal projection. -/
theorem isProjection_zero : IsProjection (0 : B.Alg) :=
  ⟨by simp, IsSelfAdjoint.zero _⟩

/-- `1` is an orthogonal projection. -/
theorem isProjection_one : IsProjection (1 : B.Alg) :=
  ⟨by simp, IsSelfAdjoint.one _⟩

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Any central projection (`adOp P = 0`) in `B.Alg` is `0` or `1`. -/
theorem isProjection_eq_zero_or_one_of_commute {P : B.Alg} (hP : IsProjection P)
    (hcomm : adOp P = 0) : P = 0 ∨ P = 1 := by
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  obtain ⟨g0, _, hg0_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hg01 : g0 1 = 1 := by simpa using hg0_one
  have hPeq : P = g0 P • (1 : B.Alg) := B.trivial_center P g0 hg01 hcomm
  set c : ℂ := g0 P
  rw [hPeq] at hPsq ⊢
  have hidem : (c * c - c) • (1 : B.Alg) = 0 := by
    have h := hPsq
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

/-- Every nontrivial orthogonal projection `P ≠ 0, 1` fails to commute with any directed subspace
`D` (`¬ (D : Set B.Alg) ⊆ Set.centralizer {P}`). -/
theorem exists_dir_leakage_of_isProjection_ne_zero_ne_one {D : Submodule ℂ B.Alg} {P : B.Alg}
    (hD : B.IsDirectedSubspace D)
    (hP : IsProjection P) (hZero : P ≠ 0) (hOne : P ≠ 1) :
    ¬ (D : Set B.Alg) ⊆ Set.centralizer {P} := by
  intro hsub
  have hcomm : ∀ f ∈ D, Commute P f := fun f hf ↦ hsub hf P rfl
  have hb : ∀ f ∈ D, Commute P (star f) := by
    intro f hf'
    have hs := congrArg star (hcomm f hf').eq
    rw [star_mul, star_mul, hP.2.star_eq] at hs
    exact hs.symm
  let C : StarSubalgebra ℂ B.Alg :=
    { carrier := { x : B.Alg | Commute P x ∧ Commute P (star x) }
      mul_mem' := fun {a b} ha hb' ↦ by
        refine ⟨ha.1.mul_right hb'.1, ?_⟩
        rw [star_mul]
        exact hb'.2.mul_right ha.2
      one_mem' := ⟨Commute.one_right P, by rw [star_one]; exact Commute.one_right P⟩
      add_mem' := fun {a b} ha hb' ↦
        ⟨ha.1.add_right hb'.1, by rw [star_add]; exact ha.2.add_right hb'.2⟩
      zero_mem' := ⟨Commute.zero_right P, by rw [star_zero]; exact Commute.zero_right P⟩
      algebraMap_mem' := fun c ↦ by
        refine ⟨(Algebra.commutes c P).symm, ?_⟩
        rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
        exact (Algebra.commutes (star c) P).symm
      star_mem' := fun {a} ha ↦ ⟨ha.2, by rw [star_star]; exact ha.1⟩ }
  have hclosed : IsClosed (C : Set B.Alg) := by
    have h1 : IsClosed { x : B.Alg | P * x = x * P } :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    have h2 : IsClosed { x : B.Alg | P * star x = star x * P } :=
      isClosed_eq (continuous_const.mul continuous_star) (continuous_star.mul continuous_const)
    exact h1.inter h2
  have hadj : StarAlgebra.adjoin ℂ (D : Set B.Alg) ≤ C := by
    rw [StarAlgebra.adjoin_le_iff]
    intro f hf'
    exact ⟨hcomm f hf', hb f hf'⟩
  have htop : (⊤ : StarSubalgebra ℂ B.Alg) ≤ C := by
    rw [← B.isDirectedSubspace_generated hD]
    exact StarSubalgebra.topologicalClosure_minimal hadj hclosed
  have hP' : adOp P = 0 := by
    ext x
    change P * x - x * P = 0
    exact sub_eq_zero.mpr ((htop (by trivial : x ∈ (⊤ : StarSubalgebra ℂ B.Alg))).1).eq
  rcases B.isProjection_eq_zero_or_one_of_commute hP hP' with rfl | rfl
  · exact hZero rfl
  · exact hOne rfl

/-- `B.Alg` contains a nontrivial orthogonal projection `P` (`P ≠ 0`, `P ≠ 1`) paired with a
directed subspace `D` and Klein-4 symmetries `flipAut` and `signAut` satisfying `P + flipAut P = 1`
and `signAut P = P`. -/
theorem exists_nontrivial_projection :
    ∃ (D : Submodule ℂ B.Alg) (P : B.Alg) (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg),
      B.IsDirectedSubspace D ∧ IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      flipAut.symm = flipAut ∧ signAut.symm = signAut ∧
      flipAut.trans signAut = signAut.trans flipAut ∧
      star '' (flipAut '' (D : Set B.Alg)) = (D : Set B.Alg) ∧
      signAut '' (D : Set B.Alg) = (D : Set B.Alg) ∧
      P + flipAut P = 1 ∧ signAut P = P := by
  rcases B.exists_klein4_dir_splitting with
    ⟨D, e, flipAut, signAut, hD, _, _, hP, _, _, hP0, hP1,
      hflip_symm, hsign_symm, hcomm, hflip_dir, hsign_dir, hadd, hsignP, _⟩
  exact ⟨D, e * star e, flipAut, signAut, hD, hP, hP0, hP1,
    hflip_symm, hsign_symm, hcomm, hflip_dir, hsign_dir, hadd, hsignP⟩

/-- For any projection `P`, the forward corner `x ↦ P * x * (1 - P)` lies in the `+1`-eigenspace of
`adOp P`. -/
theorem adOp_proj_fwd_eigen {P : B.Alg} (hP : IsProjection P) :
    (adOp P).comp ((leftMulCLM P).comp (1 - rightMulCLM P)) =
      (leftMulCLM P).comp (1 - rightMulCLM P) := by
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  ext x
  change P * (P * (x - x * P)) - (P * (x - x * P)) * P = P * (x - x * P)
  have h1 : P * (P * (x - x * P)) = P * (x - x * P) := by rw [← mul_assoc, hPsq]
  have h2 : (P * (x - x * P)) * P = 0 := by
    rw [mul_assoc, sub_mul, mul_assoc, hPsq, sub_self, mul_zero]
  rw [h1, h2, sub_zero]

/-- For any projection `P`, the backward corner `x ↦ (1 - P) * x * P` lies in the `-1`-eigenspace of
`adOp P`. -/
theorem adOp_proj_bwd_eigen {P : B.Alg} (hP : IsProjection P) :
    (adOp P).comp ((1 - leftMulCLM P).comp (rightMulCLM P)) =
      -((1 - leftMulCLM P).comp (rightMulCLM P)) := by
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  ext x
  change P * (x * P - P * (x * P)) - (x * P - P * (x * P)) * P = -(x * P - P * (x * P))
  have h1 : P * (x * P - P * (x * P)) = 0 := by
    rw [mul_sub, ← mul_assoc P P (x * P), hPsq, sub_self]
  have h2 : (x * P - P * (x * P)) * P = x * P - P * (x * P) := by
    rw [sub_mul, mul_assoc x P P, mul_assoc P (x * P) P, mul_assoc x P P, hPsq]
  rw [h1, h2, zero_sub]

/-- For any projection `P`, the diagonal pinching `x ↦ P * x * P + (1 - P) * x * (1 - P)` lies in
the kernel of `adOp P`. -/
theorem adOp_proj_diag_kernel {P : B.Alg} (hP : IsProjection P) :
    (adOp P).comp
        ((leftMulCLM P).comp (rightMulCLM P) +
          (1 - leftMulCLM P).comp (1 - rightMulCLM P)) = 0 := by
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  ext x
  change P * (P * (x * P) + ((x - x * P) - P * (x - x * P))) -
      (P * (x * P) + ((x - x * P) - P * (x - x * P))) * P = 0
  have hL : P * ((x - x * P) - P * (x - x * P)) = 0 := by
    rw [mul_sub, ← mul_assoc, hPsq, sub_self]
  have hR : ((x - x * P) - P * (x - x * P)) * P = 0 := by
    rw [sub_mul, sub_mul, mul_assoc, hPsq, sub_self, zero_sub, mul_assoc, sub_mul, mul_assoc,
      hPsq, sub_self, mul_zero, neg_zero]
  rw [mul_add, add_mul, hL, hR, add_zero, add_zero, ← mul_assoc, hPsq, mul_assoc, mul_assoc,
    hPsq, sub_self]

/-- For any projection `P`, `adOp P` decomposes into the difference of its `+1`- and `-1`-eigenspace
projections. -/
theorem adOp_proj_eq_fwd_sub_bwd (P : B.Alg) :
    adOp P = (leftMulCLM P).comp (1 - rightMulCLM P) -
      (1 - leftMulCLM P).comp (rightMulCLM P) := by
  ext x
  change P * x - x * P = P * (x - x * P) - (x * P - P * (x * P))
  rw [mul_sub]
  abel

/-- For any projection `P`, applying `adOp P` to the off-diagonal sum projection
`x ↦ P * x * (1 - P) + (1 - P) * x * P` recovers `adOp P`. -/
theorem adOp_proj_offdiag_sum {P : B.Alg} (hP : IsProjection P) :
    (adOp P).comp ((leftMulCLM P).comp (1 - rightMulCLM P) +
      (1 - leftMulCLM P).comp (rightMulCLM P)) = adOp P := by
  rw [ContinuousLinearMap.comp_add, B.adOp_proj_fwd_eigen hP, B.adOp_proj_bwd_eigen hP,
    ← sub_eq_add_neg, ← B.adOp_proj_eq_fwd_sub_bwd P]

end BoundedSystem
