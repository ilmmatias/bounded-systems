module

public import BoundedSystem.States
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
This module develops inner `*-derivations` for any `BoundedSystem`:

- Inner `*-derivations` `innerDeriv H : x ↦ Complex.I • (H * x - x * H)` satisfying the Leibniz
  rule, star-preservation for self-adjoint `H`, and kernel characterization by commutation.
- Existence of a nonzero self-adjoint inner derivation inside `stateCentralizer ω`
  (`exists_nonzero_innerDeriv`).
-/

@[expose] public section

open scoped ComplexOrder
open NormedSpace

universe u

section InnerDerivations

variable {B : BoundedSystem.{u}}

/-- Inner `*-derivation` `x ↦ Complex.I • (H * x - x * H)`. -/
def innerDeriv (H : B.Alg) : B.Alg →ₗ[ℂ] B.Alg where
  toFun x := Complex.I • (H * x - x * H)
  map_add' x y := by
    rw [mul_add, add_mul]
    have h : H * x + H * y - (x * H + y * H) = (H * x - x * H) + (H * y - y * H) := by abel
    rw [h, smul_add]
  map_smul' r x := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm Complex.I r]

theorem innerDeriv_one (H : B.Alg) : innerDeriv H 1 = 0 := by
  simp [innerDeriv]

@[simp]
theorem innerDeriv_self (H : B.Alg) : innerDeriv H H = 0 := by
  simp [innerDeriv]

end InnerDerivations

section UnitaryEvolution

variable {B : BoundedSystem.{u}}

/-- Unitary operator `exp (Complex.I • H)` for a bounded generator `H : B.Alg`. -/
noncomputable def unitaryEvol (H : B.Alg) : B.Alg :=
  NormedSpace.exp (Complex.I • H)

@[simp]
theorem unitaryEvol_zero : unitaryEvol (0 : B.Alg) = 1 := by
  simp [unitaryEvol, NormedSpace.exp_zero]

theorem unitaryEvol_mul_neg (H : B.Alg) : unitaryEvol H * unitaryEvol (-H) = 1 := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  unfold unitaryEvol
  rw [← NormedSpace.exp_add_of_commute (by
    show Commute (Complex.I • H) (Complex.I • (-H))
    exact ((Commute.refl H).neg_right).smul_left _ |>.smul_right _),
    ← smul_add, add_neg_cancel, smul_zero, NormedSpace.exp_zero]

/-- `unitaryEvol (-H) * unitaryEvol H = 1`. -/
theorem unitaryEvol_neg_mul (H : B.Alg) : unitaryEvol (-H) * unitaryEvol H = 1 := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  unfold unitaryEvol
  rw [← NormedSpace.exp_add_of_commute (by
    show Commute (Complex.I • (-H)) (Complex.I • H)
    exact ((Commute.refl H).neg_left).smul_left _ |>.smul_right _),
    ← smul_add, neg_add_cancel, smul_zero, NormedSpace.exp_zero]

@[simp]
theorem star_unitaryEvol {H : B.Alg} (hH : IsSelfAdjoint H) :
    star (unitaryEvol H) = unitaryEvol (-H) := by
  unfold unitaryEvol
  rw [star_exp, star_smul, hH.star_eq, Complex.star_def, Complex.conj_I, neg_smul, smul_neg]

theorem star_unitaryEvol_mul_self {H : B.Alg} (hH : IsSelfAdjoint H) :
    star (unitaryEvol H) * unitaryEvol H = 1 := by
  rw [star_unitaryEvol hH, unitaryEvol_neg_mul]

theorem unitaryEvol_mul_star_self {H : B.Alg} (hH : IsSelfAdjoint H) :
    unitaryEvol H * star (unitaryEvol H) = 1 := by
  rw [star_unitaryEvol hH, unitaryEvol_mul_neg]

theorem unitaryEvol_mem_closed_starSubalgebra {S : StarSubalgebra ℂ B.Alg}
    (hS : IsClosed (S : Set B.Alg)) {H : B.Alg} (hH : H ∈ S) :
    unitaryEvol H ∈ S := by
  let x : B.Alg := Complex.I • H
  have hx : x ∈ S := SMulMemClass.smul_mem _ hH
  have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • x ^ n) (NormedSpace.exp x) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) x).hasSum
  have hpart : ∀ s : Finset ℕ, (∑ n ∈ s, (n.factorial : ℂ)⁻¹ • x ^ n) ∈ S := fun s ↦
    sum_mem fun n _ ↦ SMulMemClass.smul_mem _ (pow_mem hx n)
  exact hS.mem_of_tendsto hhas (Filter.Eventually.of_forall hpart)

theorem unitaryEvol_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH : H ∈ stateCentralizer ω) : unitaryEvol H ∈ stateCentralizer ω :=
  unitaryEvol_mem_closed_starSubalgebra (stateCentralizer_closed ω) hH

theorem unitaryEvol_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (H : B.Alg) :
    Φ (unitaryEvol H) = unitaryEvol (Φ H) := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  have hcont : Continuous Φ :=
    (Φ.toLinearMap.mkContinuous 1 fun x ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le Φ.toNonUnitalStarAlgHom x).continuous
  unfold unitaryEvol
  calc Φ (NormedSpace.exp (Complex.I • H))
      = Φ.toRingHom (NormedSpace.exp (Complex.I • H)) := rfl
    _ = NormedSpace.exp (Φ.toRingHom (Complex.I • H)) := map_exp _ hcont _
    _ = NormedSpace.exp (Complex.I • Φ H) := by
        change NormedSpace.exp (Φ (Complex.I • H)) = _
        rw [map_smul]

/-- Inner Heisenberg `*-automorphism` `x ↦ unitaryEvol H * x * unitaryEvol (-H)`. -/
noncomputable def heisenbergEvol (H : B.Alg) (hH : IsSelfAdjoint H) : B.Alg ≃⋆ₐ[ℂ] B.Alg where
  toFun x := unitaryEvol H * x * unitaryEvol (-H)
  invFun x := unitaryEvol (-H) * x * unitaryEvol H
  left_inv x := by
    calc unitaryEvol (-H) * (unitaryEvol H * x * unitaryEvol (-H)) * unitaryEvol H
        = (unitaryEvol (-H) * unitaryEvol H) * x * (unitaryEvol (-H) * unitaryEvol H) := by
          simp only [mul_assoc]
      _ = x := by rw [unitaryEvol_neg_mul, one_mul, mul_one]
  right_inv x := by
    calc unitaryEvol H * (unitaryEvol (-H) * x * unitaryEvol H) * unitaryEvol (-H)
        = (unitaryEvol H * unitaryEvol (-H)) * x * (unitaryEvol H * unitaryEvol (-H)) := by
          simp only [mul_assoc]
      _ = x := by rw [unitaryEvol_mul_neg, one_mul, mul_one]
  map_mul' x y := by
    calc unitaryEvol H * (x * y) * unitaryEvol (-H)
        = unitaryEvol H * x * (unitaryEvol (-H) * unitaryEvol H) * y * unitaryEvol (-H) := by
          rw [unitaryEvol_neg_mul, mul_one]; simp only [mul_assoc]
      _ = (unitaryEvol H * x * unitaryEvol (-H)) * (unitaryEvol H * y * unitaryEvol (-H)) := by
          simp only [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r x := by rw [mul_smul_comm, smul_mul_assoc]
  map_star' x := by
    simp only [star_mul, star_unitaryEvol hH, star_unitaryEvol hH.neg, neg_neg, mul_assoc]

/-- Heisenberg evolution by a centralizer Hamiltonian `H ∈ stateCentralizer ω` preserves `ω`. -/
theorem posMap_heisenbergEvol {ω : B.Alg →ₚ[ℂ] ℂ} {H : B.Alg}
    (hH : IsSelfAdjoint H) (hH_cent : H ∈ stateCentralizer ω) :
    pullbackPosMap (heisenbergEvol H hH).toStarAlgHom ω = ω := by
  ext x
  change ω (unitaryEvol H * x * unitaryEvol (-H)) = ω x
  rw [← star_unitaryEvol hH]
  have hU_cent : unitaryEvol H ∈ stateCentralizer ω := unitaryEvol_mem_stateCentralizer hH_cent
  rw [mul_assoc, hU_cent (x * star (unitaryEvol H)), mul_assoc, star_unitaryEvol_mul_self hH,
    mul_one]

/-- Any isometry `s` with `ω (s * star s) ≠ ω 1` lies outside `stateCentralizer ω`. -/
theorem not_mem_stateCentralizer_of_range_ne {ω : B.Alg →ₚ[ℂ] ℂ} {s : B.Alg}
    (hs : star s * s = 1) (hne : ω (s * star s) ≠ ω 1) :
    s ∉ stateCentralizer ω := by
  intro hcent
  exact hne (by rw [hcent (star s), hs])
end UnitaryEvolution

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a normalized state `ω` and a centralizer element `e` whose self-adjoint generators
`symGenOf e` and `fluxGenOf e` satisfy `innerDeriv (symGenOf e) (fluxGenOf e) ≠ 0`. -/
theorem exists_nonzero_innerDeriv :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (e : B.Alg),
      ω 1 = 1 ∧ symGenOf e ∈ stateCentralizer ω ∧ fluxGenOf e ∈ stateCentralizer ω ∧
      IsSelfAdjoint (symGenOf e) ∧ innerDeriv (symGenOf e) (fluxGenOf e) ≠ 0 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, _, e, _, _, hω1, _, _, _, _, _, _, _, _, _,
      hP, hQ, hsum, _, _, _, _, _, _, he_cent, _, hωP_ne, _⟩
  have hPsq_e : (e * star e) * (e * star e) = e * star e := by simpa only [hP.2.star_eq] using hP.1
  have hQsq_e : (star e * e) * (star e * e) = star e * e := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq_e : star e * e = 1 - e * star e := eq_sub_of_add_eq' hsum
  have hQP_e : (star e * e) * (e * star e) = 0 := by rw [hQeq_e, sub_mul, one_mul, hPsq_e, sub_self]
  have he_pi : (e * star e) * e = e := by
    have h0 : ((1 - e * star e) * e) * star ((1 - e * star e) * e) = 0 := by
      rw [star_mul, star_sub, star_one, hP.2.star_eq]
      calc (1 - e * star e) * e * (star e * (1 - e * star e))
          = (1 - e * star e) * (e * star e) * (1 - e * star e) := by simp only [mul_assoc]
        _ = 0 := by rw [← hQeq_e, hQP_e, zero_mul]
    have hn : ‖star ((1 - e * star e) * e)‖ * ‖star ((1 - e * star e) * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, star_star, h0, norm_zero]
    rw [norm_star] at hn
    have h1 : (1 - e * star e) * e = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have he_Q : e * (star e * e) = e := by
    have h0 : star (e * (1 - star e * e)) * (e * (1 - star e * e)) = 0 := by
      rw [star_mul, star_sub, star_one, hQ.2.star_eq]
      calc (1 - star e * e) * star e * (e * (1 - star e * e))
          = (1 - star e * e) * (star e * e) * (1 - star e * e) := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hQsq_e, sub_self, zero_mul]
    have hn : ‖e * (1 - star e * e)‖ * ‖e * (1 - star e * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    have h1 : e * (1 - star e * e) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have he_sq : e * e = 0 := by
    calc e * e = (e * (star e * e)) * ((e * star e) * e) := by rw [he_Q, he_pi]
      _ = e * ((star e * e) * (e * star e)) * e := by simp only [mul_assoc]
      _ = 0 := by rw [hQP_e, mul_zero, zero_mul]
  set P := e * star e
  set Q := star e * e
  have hest : e * star e = P := rfl
  have hste : star e * e = Q := rfl
  have hPQ : P * Q = 0 := by
    calc (e * star e) * (star e * e) = e * (star (e * e)) * e := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 0 := by rw [he_sq, star_zero, mul_zero, zero_mul]
  refine ⟨ω, e, hω1,
    add_mem he_cent (star_mem he_cent),
    SMulMemClass.smul_mem _ (sub_mem he_cent (star_mem he_cent)),
    isSelfAdjoint_symGenOf e, ?_⟩
  intro h0
  have hcomm : Commute (symGenOf e) (fluxGenOf e) := by
    change Complex.I • (symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e) = 0 at h0
    have hsub : symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e = 0 :=
      (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    exact sub_eq_zero.mp hsub
  have hprod : symGenOf e * fluxGenOf e - fluxGenOf e * symGenOf e =
      ((-2 : ℂ) * Complex.I) • (e * star e - star e * e) := by
    rw [symGenOf, fluxGenOf, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have h1' : (e + star e) * (e - star e) - (e - star e) * (e + star e) =
        (-2 : ℂ) • (e * star e - star e * e) := by
      rw [neg_smul, two_smul]; noncomm_ring
    rw [h1', smul_smul, mul_comm Complex.I]
  rw [sub_eq_zero.mpr hcomm.eq] at hprod
  have hdiff : e * star e - star e * e = 0 := by
    have hne : ((-2 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hinv := congrArg (fun u : B.Alg ↦ ((-2 : ℂ) * Complex.I)⁻¹ • u) hprod.symm
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
    exact hinv
  have heq : P = Q := by rw [← hest, ← hste]; exact sub_eq_zero.mp hdiff
  have hP0 : P = 0 := by
    calc P = P * P := (by simpa only [hP.2.star_eq] using hP.1 : P * P = P).symm
      _ = P * Q := by nth_rw 2 [heq]
      _ = 0 := hPQ
  exact hωP_ne (by rw [hP0, map_zero])

/-- Every normalized state `ω` on a `BoundedSystem` has a proper centralizer, forcing nontrivial
modular thermal time. -/
theorem exists_not_mem_stateCentralizer (ω : B.Alg →ₚ[ℂ] ℂ) (hOne : ω 1 = 1) :
    ∃ x : B.Alg, x ∉ stateCentralizer ω := by
  rcases B.not_exists_tracial_linearMap (posMapCLM ω) hOne with ⟨x, hx⟩
  exact ⟨x, fun hmem ↦ hx (mem_stateCentralizer_iff.mp hmem)⟩

end BoundedSystem
