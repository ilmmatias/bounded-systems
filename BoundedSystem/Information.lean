module

public import BoundedSystem.LiebRobinson
public import BoundedSystem.States

/-!
This module connects states and unitary dynamics to regional subsystems on `NodeHilbert G`:

* Vector expectation functionals `T ↦ ⟪ψ, T ψ⟫_ℂ` are positive on `T† T`, satisfy Schrödinger–
  Heisenberg duality, and split total probability mass exactly as
  `‖P_R ψ‖² + ‖P_{Rᶜ} ψ‖² = ‖ψ‖²`.
* Every observable `A` commuting with `P_R` (in particular every `A ∈ G.regionCStar R`) evolves
  under the compressed Heisenberg map `A ↦ P_R (U† A U) P_R` via the exact two-Kraus decomposition
  with internal Kraus operator `K₀ = P_R U P_R` and boundary-leakage operator `K₁ = P_{Rᶜ} U P_R`.
* Whenever `P_R` commutes with a global unitary `U`, the reduced Heisenberg map is strictly
  multiplicative on `P_R`-commuting observables; in general, its multiplicativity (decoherence)
  defect satisfies the exact positive identity `Φ(A† A) - Φ(A)† Φ(A) = D† D` with
  `D = P_{Rᶜ} U† A U P_R`.
* On any closed subsystem `R`, every self-adjoint Hamiltonian `H ∈ LocalChannelCStar G` conserves
  `‖P_R (U_H(t) ψ)‖ = ‖P_R ψ‖` for all `ψ` and `t : ℝ`.
* Conversely, any boundary channel `e` crossing `∂R` generates exact Rabi oscillations
  `exp((t * i) • (T_e + T_e†)) |src e⟩ = cos t • |src e⟩ + (i sin t) • |tgt e⟩`, transferring
  100% of the localized probability mass from `R` into `Rᶜ` at `t = π / 2`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Finset
open NormedSpace

universe u

namespace DirectedMultigraph

section VectorStatesAndPopulations

variable (G : DirectedMultigraph.{u})

/-- Vector expectation functional `T ↦ ⟪ψ, T ψ⟫_ℂ` on `B(ℓ²(G.Node))`. -/
noncomputable def vectorFun (ψ : G.NodeHilbert) :
    (G.NodeHilbert →L[ℂ] G.NodeHilbert) →ₗ[ℂ] ℂ where
  toFun T := ⟪ψ, T ψ⟫_ℂ
  map_add' T₁ T₂ := by simp
  map_smul' c T := by simp

@[simp]
theorem vectorFun_apply (ψ : G.NodeHilbert) (T : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    G.vectorFun ψ T = ⟪ψ, T ψ⟫_ℂ := rfl

theorem vectorFun_one (ψ : G.NodeHilbert) :
    G.vectorFun ψ 1 = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  simp [Complex.ofReal_pow]

theorem vectorFun_star_mul_self (ψ : G.NodeHilbert) (T : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    G.vectorFun ψ (star T * T) = ((‖T ψ‖ ^ 2 : ℝ) : ℂ) := by
  change ⟪ψ, (ContinuousLinearMap.adjoint T) (T ψ)⟫_ℂ = ((‖T ψ‖ ^ 2 : ℝ) : ℂ)
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [Complex.ofReal_pow]

theorem vectorFun_star_mul_self_nonneg (ψ : G.NodeHilbert)
    (T : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    (0 : ℂ) ≤ G.vectorFun ψ (star T * T) := by
  rw [G.vectorFun_star_mul_self, Complex.le_def]
  exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; positivity,
    by rw [Complex.zero_im, Complex.ofReal_im]⟩

theorem vectorFun_regionProj (ψ : G.NodeHilbert) (R : Set G.Node) :
    G.vectorFun ψ (G.regionProj R) = ((‖G.regionProj R ψ‖ ^ 2 : ℝ) : ℂ) := by
  have h : G.regionProj R = star (G.regionProj R) * G.regionProj R := by
    rw [G.star_regionProj, G.regionProj_mul_self]
  conv_lhs => rw [h]
  exact G.vectorFun_star_mul_self ψ (G.regionProj R)

/-- Regional probability mass `‖P_R ψ‖^2` and its complement `‖P_{Rᶜ} ψ‖^2` sum to `‖ψ‖^2`. -/
theorem norm_regionProj_sq_add_compl (R : Set G.Node) (ψ : G.NodeHilbert) :
    ‖G.regionProj R ψ‖ ^ 2 + ‖G.regionProj Rᶜ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hsplit : G.regionProj R ψ + G.regionProj Rᶜ ψ = ψ := by
    have h := congrArg (fun T : G.NodeHilbert →L[ℂ] G.NodeHilbert ↦ T ψ) (G.regionProj_compl R)
    simp only [sub_apply, one_apply_eq_self] at h
    rw [h, add_sub_cancel]
  have hdisj : ∀ u : G.Node, G.regionProj R ψ u = 0 ∨ G.regionProj Rᶜ ψ u = 0 := by
    intro u
    simp only [regionProj_apply, Set.mem_compl_iff]
    by_cases hu : u ∈ R <;> simp [hu]
  rw [← G.norm_add_sq_of_disjoint_support hdisj, hsplit]

theorem vectorFun_heisenberg (ψ : G.NodeHilbert) (U T : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    G.vectorFun ψ (star U * T * U) = G.vectorFun (U ψ) T := by
  change ⟪ψ, (ContinuousLinearMap.adjoint U) (T (U ψ))⟫_ℂ = ⟪U ψ, T (U ψ)⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]

end VectorStatesAndPopulations

section ReducedHeisenbergChannel

variable (G : DirectedMultigraph.{u})

/-- Compressed Heisenberg evolution `A ↦ P_R (U† A U) P_R` of an observable under a global
operator `U` restricted back to region `R`. -/
noncomputable def reducedHeisenberg (R : Set G.Node)
    (U A : G.NodeHilbert →L[ℂ] G.NodeHilbert) : G.NodeHilbert →L[ℂ] G.NodeHilbert :=
  G.regionProj R * (star U * A * U) * G.regionProj R

theorem reducedHeisenberg_one (R : Set G.Node) {U : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hU : star U * U = 1) :
    G.reducedHeisenberg R U 1 = G.regionProj R := by
  rw [reducedHeisenberg, mul_one, hU, mul_one, G.regionProj_mul_self]

theorem reducedHeisenberg_star (R : Set G.Node) (U A : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    star (G.reducedHeisenberg R U A) = G.reducedHeisenberg R U (star A) := by
  simp [reducedHeisenberg, star_mul, mul_assoc]

theorem vectorFun_reducedHeisenberg_star_mul_self_nonneg (R : Set G.Node)
    (U A : G.NodeHilbert →L[ℂ] G.NodeHilbert) (ψ : G.NodeHilbert) :
    (0 : ℂ) ≤ G.vectorFun ψ (G.reducedHeisenberg R U (star A * A)) := by
  have h : G.reducedHeisenberg R U (star A * A) =
      star (A * U * G.regionProj R) * (A * U * G.regionProj R) := by
    simp [reducedHeisenberg, star_mul, mul_assoc]
  rw [h]
  exact G.vectorFun_star_mul_self_nonneg ψ (A * U * G.regionProj R)

/-- Every observable `A` commuting with `P_R` (in particular every `A ∈ G.regionCStar R`) evolves
under `reducedHeisenberg R U` via the exact two-Kraus decomposition with internal Kraus operator
`K₀ = P_R U P_R` and boundary-leakage Kraus operator `K₁ = P_{Rᶜ} U P_R`. -/
theorem reducedHeisenberg_eq_kraus (R : Set G.Node)
    {U A : G.NodeHilbert →L[ℂ] G.NodeHilbert} (hA : Commute (G.regionProj R) A) :
    G.reducedHeisenberg R U A =
      star (G.compress R U) * A * G.compress R U +
        star (G.boundaryLeakage R U) * A * G.boundaryLeakage R U := by
  have hsum : G.regionProj R + G.regionProj Rᶜ = 1 := by
    rw [G.regionProj_compl, add_sub_cancel]
  have hA_compl : Commute (G.regionProj Rᶜ) A := by
    rw [G.regionProj_compl]
    exact (Commute.one_left A).sub_left hA
  have hterm₁ : G.regionProj R * A = G.regionProj R * A * G.regionProj R := by
    calc
      G.regionProj R * A
        = G.regionProj R * G.regionProj R * A := by rw [G.regionProj_mul_self]
      _ = G.regionProj R * (G.regionProj R * A) := mul_assoc _ _ _
      _ = G.regionProj R * (A * G.regionProj R) := by rw [hA.eq]
      _ = G.regionProj R * A * G.regionProj R := (mul_assoc _ _ _).symm
  have hterm₂ : G.regionProj Rᶜ * A = G.regionProj Rᶜ * A * G.regionProj Rᶜ := by
    calc
      G.regionProj Rᶜ * A
        = G.regionProj Rᶜ * G.regionProj Rᶜ * A := by rw [G.regionProj_mul_self]
      _ = G.regionProj Rᶜ * (G.regionProj Rᶜ * A) := mul_assoc _ _ _
      _ = G.regionProj Rᶜ * (A * G.regionProj Rᶜ) := by rw [hA_compl.eq]
      _ = G.regionProj Rᶜ * A * G.regionProj Rᶜ := (mul_assoc _ _ _).symm
  have hA_split : A = G.regionProj R * A * G.regionProj R +
      G.regionProj Rᶜ * A * G.regionProj Rᶜ := by
    calc
      A = 1 * A := (one_mul A).symm
      _ = (G.regionProj R + G.regionProj Rᶜ) * A := by rw [hsum]
      _ = G.regionProj R * A + G.regionProj Rᶜ * A := add_mul _ _ _
      _ = G.regionProj R * A * G.regionProj R + G.regionProj Rᶜ * A * G.regionProj Rᶜ :=
          congrArg₂ (· + ·) hterm₁ hterm₂
  have hstar_comp : star (G.compress R U) = G.regionProj R * star U * G.regionProj R := by
    simp [compress, star_mul, mul_assoc]
  have hstar_leak : star (G.boundaryLeakage R U) = G.regionProj R * star U * G.regionProj Rᶜ := by
    simp [boundaryLeakage, star_mul, mul_assoc]
  calc
    G.reducedHeisenberg R U A
      = G.regionProj R * (star U *
          (G.regionProj R * A * G.regionProj R + G.regionProj Rᶜ * A * G.regionProj Rᶜ) * U) *
          G.regionProj R := by rw [reducedHeisenberg, ← hA_split]
    _ = G.regionProj R * star U * G.regionProj R * A * G.regionProj R * U * G.regionProj R +
          G.regionProj R * star U * G.regionProj Rᶜ * A *
            G.regionProj Rᶜ * U * G.regionProj R := by
        simp only [mul_add, add_mul, mul_assoc]
    _ = star (G.compress R U) * A * G.compress R U +
          star (G.boundaryLeakage R U) * A * G.boundaryLeakage R U := by
        rw [hstar_comp, hstar_leak, compress, boundaryLeakage]
        simp only [mul_assoc]

/-- Whenever `P_R` commutes with `U`, the reduced Heisenberg map is strictly multiplicative on
observables commuting with `P_R`. -/
theorem reducedHeisenberg_mul_of_commute (R : Set G.Node)
    {U A B : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hU : U * star U = 1) (hcommU : Commute (G.regionProj R) U)
    (hA : Commute (G.regionProj R) A) :
    G.reducedHeisenberg R U (A * B) =
      G.reducedHeisenberg R U A * G.reducedHeisenberg R U B := by
  have hstarU : Commute (G.regionProj R) (star U) := by
    have h := congrArg star hcommU.eq
    simp only [star_mul, G.star_regionProj] at h
    exact h.symm
  have hcomm_conj : Commute (G.regionProj R) (star U * A * U) :=
    (hstarU.mul_right hA).mul_right hcommU
  symm
  calc
    G.reducedHeisenberg R U A * G.reducedHeisenberg R U B
      = G.regionProj R * (star U * A * U) * (G.regionProj R * G.regionProj R) *
          (star U * B * U) * G.regionProj R := by
          simp only [reducedHeisenberg, mul_assoc]
    _ = G.regionProj R * ((star U * A * U) * G.regionProj R) *
          (star U * B * U) * G.regionProj R := by
          rw [G.regionProj_mul_self]; simp only [mul_assoc]
    _ = G.regionProj R * (G.regionProj R * (star U * A * U)) *
          (star U * B * U) * G.regionProj R := by
          rw [← hcomm_conj.eq]
    _ = (G.regionProj R * G.regionProj R) * (star U * A * (U * star U) * B * U) *
          G.regionProj R := by
          simp only [mul_assoc]
    _ = G.reducedHeisenberg R U (A * B) := by
          rw [G.regionProj_mul_self, hU, mul_one]
          simp only [reducedHeisenberg, mul_assoc]

/-- For any global unitary `U` (`U * U† = 1`) and any observable `A`, the multiplicativity
(decoherence) defect `Φ(A† A) - Φ(A)† Φ(A)` equals `D† D` where `D = P_{Rᶜ} U† A U P_R`. -/
theorem reducedHeisenberg_mul_defect (R : Set G.Node)
    {U A : G.NodeHilbert →L[ℂ] G.NodeHilbert} (hU : U * star U = 1) :
    let D : G.NodeHilbert →L[ℂ] G.NodeHilbert :=
      G.regionProj Rᶜ * star U * A * U * G.regionProj R
    G.reducedHeisenberg R U (star A * A) -
        star (G.reducedHeisenberg R U A) * G.reducedHeisenberg R U A =
      star D * D := by
  intro D
  have hsum : G.regionProj R + G.regionProj Rᶜ = 1 := by
    rw [G.regionProj_compl, add_sub_cancel]
  have hstar_red : star (G.reducedHeisenberg R U A) =
      G.regionProj R * star U * star A * U * G.regionProj R := by
    simp [reducedHeisenberg, star_mul, mul_assoc]
  have hstar_D : star D = G.regionProj R * star U * star A * U * G.regionProj Rᶜ := by
    simp [D, star_mul, mul_assoc]
  have hdecomp :
      G.reducedHeisenberg R U (star A * A) =
        star (G.reducedHeisenberg R U A) * G.reducedHeisenberg R U A + star D * D := by
    calc
      G.reducedHeisenberg R U (star A * A)
        = G.regionProj R * star U * star A * 1 * A * U * G.regionProj R := by
            simp [reducedHeisenberg, mul_assoc]
      _ = G.regionProj R * star U * star A * (U * star U) * A * U * G.regionProj R := by
            rw [hU]
      _ = G.regionProj R * star U * star A * U * 1 * star U * A * U * G.regionProj R := by
            simp [mul_assoc]
      _ = G.regionProj R * star U * star A * U * (G.regionProj R + G.regionProj Rᶜ) *
            star U * A * U * G.regionProj R := by rw [hsum]
      _ = G.regionProj R * star U * star A * U * G.regionProj R * star U * A * U * G.regionProj R +
            G.regionProj R * star U * star A * U * G.regionProj Rᶜ * star U * A * U *
              G.regionProj R := by
            simp only [mul_add, add_mul, mul_assoc]
      _ = star (G.reducedHeisenberg R U A) * G.reducedHeisenberg R U A + star D * D := by
            rw [hstar_red, hstar_D, reducedHeisenberg]
            simp only [D, mul_assoc]
            congr 1
            · rw [← mul_assoc (G.regionProj R) (G.regionProj R), G.regionProj_mul_self]
            · rw [← mul_assoc (G.regionProj Rᶜ) (G.regionProj Rᶜ), G.regionProj_mul_self]
  rw [hdecomp, add_sub_cancel_left]

end ReducedHeisenbergChannel

section ClosedConservationAndBoundaryLeakage

variable (G : DirectedMultigraph.{u})

noncomputable local instance instAlgebraRatOpInfo :
    Algebra ℚ (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
  Algebra.ofModule (fun r x y ↦ smul_mul_assoc r x y) (fun r x y ↦ mul_smul_comm r x y)

noncomputable local instance instNormedAlgebraRatOpInfo :
    NormedAlgebra ℚ (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem hasSum_exp_complex {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • x ^ n) (NormedSpace.exp x) := by
  have hsum := (NormedSpace.expSeries ℂ 𝔸).hasSum (x := x)
    (by simp [NormedSpace.expSeries_radius_eq_top])
  rw [NormedSpace.expSeries_sum_eq] at hsum
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  simpa only [NormedSpace.expSeries_apply_eq] using hsum

private theorem exp_smul_eigenvec {H : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    {v : G.NodeHilbert} {c lam : ℂ} (hv : H v = lam • v) :
    NormedSpace.exp (c • H) v = Complex.exp (c * lam) • v := by
  have hpow : ∀ n : ℕ, ((c • H) ^ n) v = (c * lam) ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, smul_apply, ih, map_smul, hv, smul_smul, smul_smul,
        pow_succ']
      ring_nf
  have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (c • H) ^ n) v)
      (NormedSpace.exp (c • H) v) :=
    (hasSum_exp_complex (c • H)).map
      (ContinuousLinearMap.apply ℂ _ v) (ContinuousLinearMap.apply ℂ _ v).continuous
  have h2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * (c * lam) ^ n) • v)
      (Complex.exp (c * lam) • v) := by
    have hexp : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * (c * lam) ^ n)
        (Complex.exp (c * lam)) := by
      have h := NormedSpace.expSeries_div_hasSum_exp (c * lam)
      simpa [Complex.exp_eq_exp_ℂ, div_eq_inv_mul] using h
    exact hexp.smul_const v
  have heq : (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (c • H) ^ n) v) =
      (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * (c * lam) ^ n) • v) := by
    funext n
    rw [smul_apply, hpow n, smul_smul]
  rw [heq] at h1
  exact h1.unique h2

/-- On a closed subsystem `R`, every self-adjoint Hamiltonian `H ∈ LocalChannelCStar G` conserves
the exact regional probability `‖P_R (U_H(t) ψ)‖ = ‖P_R ψ‖` for all `ψ` and all `t : ℝ`. -/
theorem regionProb_conserved_of_isClosedSubsystem {R : Set G.Node}
    (hR : G.IsClosedSubsystem R) {H : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hSA : IsSelfAdjoint H) (hH : H ∈ G.LocalChannelCStar) (t : ℝ) (ψ : G.NodeHilbert) :
    ‖G.regionProj R (NormedSpace.exp (((t : ℂ) * Complex.I) • H) ψ)‖ =
      ‖G.regionProj R ψ‖ := by
  let U : G.NodeHilbert →L[ℂ] G.NodeHilbert := NormedSpace.exp (((t : ℂ) * Complex.I) • H)
  have hcomm : Commute (G.regionProj R) U :=
    G.commute_regionProj_exp_of_isClosedSubsystem hR hH t
  have hstarU : star U = NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H) := by
    change star (NormedSpace.exp (((t : ℂ) * Complex.I) • H)) = _
    rw [star_exp, star_smul, hSA.star_eq, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg]
    congr 1
    congr 1
    ring
  have hunitary : star U * U = 1 := by
    rw [hstarU]
    have hc : Commute ((((-t : ℝ) : ℂ) * Complex.I) • H) (((t : ℂ) * Complex.I) • H) :=
      (Commute.refl H).smul_left _ |>.smul_right _
    have hadd : ((((-t : ℝ) : ℂ) * Complex.I) • H) + (((t : ℂ) * Complex.I) • H) = 0 := by
      rw [← add_smul, Complex.ofReal_neg]
      simp
    rw [← NormedSpace.exp_add_of_commute hc, hadd, NormedSpace.exp_zero]
  have hnorm_eq : ‖G.regionProj R (U ψ)‖ ^ 2 = ‖G.regionProj R ψ‖ ^ 2 := by
    have h1 : ((‖G.regionProj R (U ψ)‖ ^ 2 : ℝ) : ℂ) = G.vectorFun (U ψ) (G.regionProj R) :=
      (G.vectorFun_regionProj (U ψ) R).symm
    have h2 : ((‖G.regionProj R ψ‖ ^ 2 : ℝ) : ℂ) = G.vectorFun ψ (G.regionProj R) :=
      (G.vectorFun_regionProj ψ R).symm
    apply Complex.ofReal_injective
    rw [h1, h2, ← G.vectorFun_heisenberg ψ U (G.regionProj R)]
    congr 1
    rw [mul_assoc, hcomm.eq, ← mul_assoc, hunitary, one_mul]
  exact le_antisymm
    (le_of_sq_le_sq hnorm_eq.le (norm_nonneg _))
    (le_of_sq_le_sq hnorm_eq.ge (norm_nonneg _))

/-- On any channel with `src e ≠ tgt e`, the single-channel Hamiltonian `H_e = T_e + T_e†`
generates exact Rabi oscillations
`exp((t * i) • H_e) |src e⟩ = cos t • |src e⟩ + (i sin t) • |tgt e⟩`. -/
theorem exp_channelHamiltonian_nodeKet_src {e : G.Channel} (hne : G.src e ≠ G.tgt e) (t : ℝ) :
    let H : G.NodeHilbert →L[ℂ] G.NodeHilbert := G.channelOp e + star (G.channelOp e)
    NormedSpace.exp (((t : ℂ) * Complex.I) • H) (G.nodeKet (G.src e)) =
      (Real.cos t : ℂ) • G.nodeKet (G.src e) +
        (Complex.I * (Real.sin t : ℂ)) • G.nodeKet (G.tgt e) := by
  intro H
  let u := G.src e
  let v := G.tgt e
  have hHu : H (G.nodeKet u) = G.nodeKet v := by
    change G.channelOp e (G.nodeKet u) + star (G.channelOp e) (G.nodeKet u) = G.nodeKet v
    rw [channelOp, star_nodeMatrixUnit, nodeMatrixUnit_apply, nodeMatrixUnit_apply,
      nodeKet_apply, nodeKet_apply]
    simp [u, v, hne.symm]
  have hHv : H (G.nodeKet v) = G.nodeKet u := by
    change G.channelOp e (G.nodeKet v) + star (G.channelOp e) (G.nodeKet v) = G.nodeKet u
    rw [channelOp, star_nodeMatrixUnit, nodeMatrixUnit_apply, nodeMatrixUnit_apply,
      nodeKet_apply, nodeKet_apply]
    simp [u, v, hne]
  have hplus : H (G.nodeKet u + G.nodeKet v) = (1 : ℂ) • (G.nodeKet u + G.nodeKet v) := by
    rw [map_add, hHu, hHv, one_smul, add_comm]
  have hminus : H (G.nodeKet u - G.nodeKet v) = (-1 : ℂ) • (G.nodeKet u - G.nodeKet v) := by
    rw [map_sub, hHu, hHv, neg_one_smul, neg_sub]
  have hUplus := G.exp_smul_eigenvec (c := (t : ℂ) * Complex.I) hplus
  have hUminus := G.exp_smul_eigenvec (c := (t : ℂ) * Complex.I) hminus
  have hket : G.nodeKet u =
      ((1 / 2 : ℂ)) • ((G.nodeKet u + G.nodeKet v) + (G.nodeKet u - G.nodeKet v)) := by
    rw [add_add_sub_cancel, ← two_smul ℂ (G.nodeKet u), smul_smul]
    norm_num
  have hcos : ((1 / 2 : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) +
      Complex.exp (-((t : ℂ) * Complex.I)))) = (Real.cos t : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring_nf
  have hsin : ((1 / 2 : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) -
      Complex.exp (-((t : ℂ) * Complex.I)))) = Complex.I * (Real.sin t : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hI2]
    ring
  calc
    NormedSpace.exp (((t : ℂ) * Complex.I) • H) (G.nodeKet u)
      = (1 / 2 : ℂ) •
          (NormedSpace.exp (((t : ℂ) * Complex.I) • H) (G.nodeKet u + G.nodeKet v) +
            NormedSpace.exp (((t : ℂ) * Complex.I) • H) (G.nodeKet u - G.nodeKet v)) := by
          conv_lhs => rw [hket]
          rw [map_smul, map_add]
    _ = (1 / 2 : ℂ) •
          (Complex.exp ((t : ℂ) * Complex.I) • (G.nodeKet u + G.nodeKet v) +
            Complex.exp (-((t : ℂ) * Complex.I)) • (G.nodeKet u - G.nodeKet v)) := by
          rw [hUplus, hUminus]
          simp [mul_neg]
    _ = ((1 / 2 : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) +
          Complex.exp (-((t : ℂ) * Complex.I)))) • G.nodeKet u +
        ((1 / 2 : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) -
          Complex.exp (-((t : ℂ) * Complex.I)))) • G.nodeKet v := by
          simp only [smul_add, smul_smul, sub_eq_add_neg]
          module
    _ = (Real.cos t : ℂ) • G.nodeKet u + (Complex.I * (Real.sin t : ℂ)) • G.nodeKet v := by
          rw [hcos, hsin]

/-- If `src e ∈ R` and `tgt e ∉ R`, evolving the localized state `|src e⟩` for time `t = π / 2`
under `H_e = T_e + T_e† ∈ LocalChannelCStar G` transfers all probability mass into `Rᶜ`. -/
theorem boundary_channel_complete_leakage {R : Set G.Node} {e : G.Channel}
    (hsrc : G.src e ∈ R) (htgt : G.tgt e ∉ R) :
    let H : G.NodeHilbert →L[ℂ] G.NodeHilbert := G.channelOp e + star (G.channelOp e)
    let ψt : G.NodeHilbert :=
      NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • H) (G.nodeKet (G.src e))
    ‖G.regionProj R ψt‖ = 0 ∧ ‖G.regionProj Rᶜ ψt‖ = 1 := by
  intro H ψt
  have hne : G.src e ≠ G.tgt e := fun h ↦ htgt (h ▸ hsrc)
  have hψt : ψt = Complex.I • G.nodeKet (G.tgt e) := by
    have h := G.exp_channelHamiltonian_nodeKet_src hne (Real.pi / 2)
    simpa [ψt, H, Real.cos_pi_div_two, Real.sin_pi_div_two] using h
  constructor
  · rw [hψt, map_smul, G.regionProj_nodeKet]
    simp [htgt]
  · rw [hψt, map_smul, G.regionProj_nodeKet]
    simp [htgt, norm_smul]

end ClosedConservationAndBoundaryLeakage

end DirectedMultigraph
