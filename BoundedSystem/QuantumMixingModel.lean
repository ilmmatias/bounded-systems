module

public import BoundedSystem.FiniteOperators
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
This module constructs the depth-3 irreducible quantum-mixing model
`mixingModel θ hθ : BoundedSystem.{0}` on `FinOp 4` for every angle `θ ∈ (0, π / 2)`:

- `mixingOp θ = E₀₂ + cos θ • E₁₃ + sin θ • E₂₃`: a partial isometry (`‖V‖ = 1`) with
  `V ^ 2 = sin θ • E₀₃` (`‖V ^ 2‖ = sin θ < 1`) and `V ^ 3 = 0`.
- Satisfies every `BoundedSystem` axiom (`flipAut`, `signAut`, `uniform_scale`, Level-2
  `power_scaled_partial_isometry`, `trivial_center`, `generated`, and `acyclic`).
- `mixingModel_causalDepth`: `(mixingModel θ hθ).causalDepth = 3`.
- `mixingModel_not_commute_proj`: `¬ Commute ((mixingModel θ hθ).sourceProj 1)
  ((mixingModel θ hθ).targetProj 1)`, witnessing genuine Level-2 non-commutativity of source and
  target projections strictly outside the Level-3 chain family.
-/

@[expose] public section

open scoped ComplexOrder

namespace BoundedSystem

/-- Depth-3 quantum-mixing generator `V(θ) = E₀₂ + cos θ • E₁₃ + sin θ • E₂₃` on `FinOp 4`. -/
noncomputable def mixingOp (θ : ℝ) : FinOp 4 :=
  matUnit 4 0 2 + (Real.cos θ : ℂ) • matUnit 4 1 3 + (Real.sin θ : ℂ) • matUnit 4 2 3

theorem mixingOp_basis (θ : ℝ) :
    mixingOp θ (stdBasis 4 0) = 0 ∧
    mixingOp θ (stdBasis 4 1) = 0 ∧
    mixingOp θ (stdBasis 4 2) = stdBasis 4 0 ∧
    mixingOp θ (stdBasis 4 3) =
      (Real.cos θ : ℂ) • stdBasis 4 1 + (Real.sin θ : ℂ) • stdBasis 4 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mixingOp]

theorem star_mixingOp_basis (θ : ℝ) :
    star (mixingOp θ) (stdBasis 4 0) = stdBasis 4 2 ∧
    star (mixingOp θ) (stdBasis 4 1) = (Real.cos θ : ℂ) • stdBasis 4 3 ∧
    star (mixingOp θ) (stdBasis 4 2) = (Real.sin θ : ℂ) • stdBasis 4 3 ∧
    star (mixingOp θ) (stdBasis 4 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [mixingOp, star_add, star_add, star_smul, star_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]; simp)

theorem mixingOp_sq (θ : ℝ) : mixingOp θ ^ 2 = (Real.sin θ : ℂ) • matUnit 4 0 3 := by
  have h := mixingOp_basis θ
  apply finOp_ext_basis
  intro k
  fin_cases k <;> simp [sq, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem mixingOp_cube (θ : ℝ) : mixingOp θ ^ 3 = 0 := by
  have h := mixingOp_basis θ
  have h2 := mixingOp_sq θ
  apply finOp_ext_basis
  intro k
  rw [pow_succ, h2]
  fin_cases k <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem mixingOp_partial_isometry (θ : ℝ) :
    mixingOp θ * star (mixingOp θ) * mixingOp θ = mixingOp θ := by
  have h := mixingOp_basis θ
  have hs := star_mixingOp_basis θ
  have htrig : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  apply finOp_ext_basis
  intro k
  change mixingOp θ (star (mixingOp θ) (mixingOp θ (stdBasis 4 k))) = mixingOp θ (stdBasis 4 k)
  match k with
  | 0 => simp [h.1]
  | 1 => simp [h.2.1]
  | 2 => simp [h.2.2.1, hs.1]
  | 3 =>
      rw [h.2.2.2, map_add, map_smul, map_smul, hs.2.1, hs.2.2.1, smul_smul, smul_smul,
        ← add_smul, htrig, one_smul, h.2.2.2]

theorem mixingOp_ne_zero (θ : ℝ) : mixingOp θ ≠ 0 := by
  intro h0
  have h := congrArg (fun f : FinOp 4 ↦ f (stdBasis 4 2)) h0
  rw [(mixingOp_basis θ).2.2.1] at h
  exact stdBasis_ne_zero 4 0 (by simpa using h)

theorem norm_mixingOp (θ : ℝ) : ‖mixingOp θ‖ = 1 :=
  norm_eq_one_of_partial_isometry (mixingOp_partial_isometry θ) (mixingOp_ne_zero θ)

theorem norm_matUnit_zero_three : ‖matUnit 4 0 3‖ = 1 := by
  apply norm_eq_one_of_partial_isometry
  · rw [star_matUnit, matUnit_mul]
    simp only [↓reduceIte]
    rw [matUnit_mul]
    simp
  · intro h0
    have h := congrArg (fun f : FinOp 4 ↦ f (stdBasis 4 3)) h0
    exact stdBasis_ne_zero 4 0 (by simpa using h)

theorem norm_mixingOp_sq {θ : ℝ} (hs : 0 < Real.sin θ) :
    ‖mixingOp θ ^ 2‖ = Real.sin θ := by
  rw [mixingOp_sq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le,
    norm_matUnit_zero_three, mul_one]

/-- Causal-reversal unitary involution `T(θ)` on `FinOp 4` satisfying `T(θ) V(θ) T(θ) = V(θ)*`. -/
noncomputable def mixingFlipUnitary (θ : ℝ) : FinOp 4 :=
  matUnit 4 0 3 + (-Real.sin θ : ℂ) • matUnit 4 1 1 + (Real.cos θ : ℂ) • matUnit 4 1 2 +
    (Real.cos θ : ℂ) • matUnit 4 2 1 + (Real.sin θ : ℂ) • matUnit 4 2 2 + matUnit 4 3 0

theorem mixingFlipUnitary_basis (θ : ℝ) :
    mixingFlipUnitary θ (stdBasis 4 0) = stdBasis 4 3 ∧
    mixingFlipUnitary θ (stdBasis 4 1) =
      (-Real.sin θ : ℂ) • stdBasis 4 1 + (Real.cos θ : ℂ) • stdBasis 4 2 ∧
    mixingFlipUnitary θ (stdBasis 4 2) =
      (Real.cos θ : ℂ) • stdBasis 4 1 + (Real.sin θ : ℂ) • stdBasis 4 2 ∧
    mixingFlipUnitary θ (stdBasis 4 3) = stdBasis 4 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mixingFlipUnitary]

theorem star_mixingFlipUnitary (θ : ℝ) :
    star (mixingFlipUnitary θ) = mixingFlipUnitary θ := by
  simp only [mixingFlipUnitary, star_add, star_smul, star_matUnit,
    Complex.star_def, Complex.conj_ofReal, map_neg]
  abel

theorem mixingFlipUnitary_mul_self (θ : ℝ) :
    mixingFlipUnitary θ * mixingFlipUnitary θ = 1 := by
  have h := mixingFlipUnitary_basis θ
  have htrig : (Real.sin θ : ℂ) * (Real.sin θ : ℂ) + (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.sin_sq_add_cos_sq, Complex.ofReal_one]
  apply finOp_ext_basis
  intro k
  change mixingFlipUnitary θ (mixingFlipUnitary θ (stdBasis 4 k)) = stdBasis 4 k
  match k with
  | 0 => rw [h.1, h.2.2.2]
  | 1 =>
      rw [h.2.1, map_add, map_smul, map_smul, h.2.1, h.2.2.1, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul, smul_smul]
      have h1 : (-(Real.sin θ : ℂ)) * (-(Real.sin θ : ℂ)) +
          (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 := by
        rw [neg_mul_neg, htrig]
      have h2 : (-(Real.sin θ : ℂ)) * (Real.cos θ : ℂ) +
          (Real.cos θ : ℂ) * (Real.sin θ : ℂ) = 0 := by ring
      calc
        ((-(Real.sin θ : ℂ) * -(Real.sin θ : ℂ)) • stdBasis 4 1 +
            (-(Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 4 2) +
          (((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 4 1 +
            ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 4 2)
          = (-(Real.sin θ : ℂ) * -(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * (Real.cos θ : ℂ)) •
              stdBasis 4 1 +
            (-(Real.sin θ : ℂ) * (Real.cos θ : ℂ) + (Real.cos θ : ℂ) * (Real.sin θ : ℂ)) •
              stdBasis 4 2 := by rw [add_smul, add_smul]; abel
        _ = stdBasis 4 1 := by rw [h1, h2, one_smul, zero_smul, add_zero]
  | 2 =>
      rw [h.2.2.1, map_add, map_smul, map_smul, h.2.1, h.2.2.1, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul, smul_smul]
      have h1 : (Real.cos θ : ℂ) * (-(Real.sin θ : ℂ)) +
          (Real.sin θ : ℂ) * (Real.cos θ : ℂ) = 0 := by ring
      have h2 : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
          (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by rw [add_comm, htrig]
      calc
        (((Real.cos θ : ℂ) * -(Real.sin θ : ℂ)) • stdBasis 4 1 +
            ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 4 2) +
          (((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 4 1 +
            ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 4 2)
          = ((Real.cos θ : ℂ) * -(Real.sin θ : ℂ) + (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) •
              stdBasis 4 1 +
            ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
              stdBasis 4 2 := by rw [add_smul, add_smul]; abel
        _ = stdBasis 4 2 := by rw [h1, h2, zero_smul, one_smul, zero_add]
  | 3 => rw [h.2.2.2, h.1]

theorem mixingFlipUnitary_conj_mixingOp (θ : ℝ) :
    mixingFlipUnitary θ * mixingOp θ * mixingFlipUnitary θ = star (mixingOp θ) := by
  have h := mixingOp_basis θ
  have hs := star_mixingOp_basis θ
  have ht := mixingFlipUnitary_basis θ
  have htrig : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  apply finOp_ext_basis
  intro k
  change mixingFlipUnitary θ (mixingOp θ (mixingFlipUnitary θ (stdBasis 4 k))) =
    star (mixingOp θ) (stdBasis 4 k)
  match k with
  | 0 =>
      rw [ht.1, h.2.2.2, map_add, map_smul, map_smul, ht.2.1, ht.2.2.1, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul, smul_smul, hs.1]
      have h1 : (Real.cos θ : ℂ) * (-(Real.sin θ : ℂ)) +
          (Real.sin θ : ℂ) * (Real.cos θ : ℂ) = 0 := by ring
      calc
        (((Real.cos θ : ℂ) * -(Real.sin θ : ℂ)) • stdBasis 4 1 +
            ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 4 2) +
          (((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • stdBasis 4 1 +
            ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • stdBasis 4 2)
          = ((Real.cos θ : ℂ) * -(Real.sin θ : ℂ) + (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) •
              stdBasis 4 1 +
            ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
              stdBasis 4 2 := by rw [add_smul, add_smul]; abel
        _ = stdBasis 4 2 := by rw [h1, htrig, zero_smul, one_smul, zero_add]
  | 1 =>
      rw [ht.2.1, map_add, map_smul, map_smul, h.2.1, h.2.2.1, smul_zero, zero_add,
        map_smul, ht.1, hs.2.1]
  | 2 =>
      rw [ht.2.2.1, map_add, map_smul, map_smul, h.2.1, h.2.2.1, smul_zero, zero_add,
        map_smul, ht.1, hs.2.2.1]
  | 3 => rw [ht.2.2.2, h.1, map_zero, hs.2.2.2]

/-- Parity sign-flip unitary `C = diag(1, -1, -1, 1)` on `FinOp 4` satisfying `C V(θ) C = -V(θ)`. -/
noncomputable def mixingSignUnitary : FinOp 4 :=
  matUnit 4 0 0 - matUnit 4 1 1 - matUnit 4 2 2 + matUnit 4 3 3

theorem mixingSignUnitary_basis :
    mixingSignUnitary (stdBasis 4 0) = stdBasis 4 0 ∧
    mixingSignUnitary (stdBasis 4 1) = -stdBasis 4 1 ∧
    mixingSignUnitary (stdBasis 4 2) = -stdBasis 4 2 ∧
    mixingSignUnitary (stdBasis 4 3) = stdBasis 4 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mixingSignUnitary]

theorem star_mixingSignUnitary : star mixingSignUnitary = mixingSignUnitary := by
  simp [mixingSignUnitary, star_add, star_sub]

theorem mixingSignUnitary_mul_self : mixingSignUnitary * mixingSignUnitary = 1 := by
  have h := mixingSignUnitary_basis
  apply finOp_ext_basis
  intro k
  change mixingSignUnitary (mixingSignUnitary (stdBasis 4 k)) = stdBasis 4 k
  fin_cases k <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem mixingSignUnitary_conj_mixingOp (θ : ℝ) :
    mixingSignUnitary * mixingOp θ * mixingSignUnitary = -mixingOp θ := by
  have h := mixingOp_basis θ
  have hc := mixingSignUnitary_basis
  apply finOp_ext_basis
  intro k
  change mixingSignUnitary (mixingOp θ (mixingSignUnitary (stdBasis 4 k))) =
    -(mixingOp θ (stdBasis 4 k))
  match k with
  | 0 => simp [hc.1, h.1]
  | 1 => simp [hc.2.1, h.2.1]
  | 2 => simp [hc.2.2.1, h.2.2.1, hc.1]
  | 3 =>
      rw [hc.2.2.2, h.2.2.2, map_add, map_smul, map_smul, hc.2.1, hc.2.2.1, smul_neg, smul_neg]
      abel

/-- `mixingOp θ` generates all of `FinOp 4` whenever `cos θ ≠ 0` and `sin θ ≠ 0`. -/
theorem elemental_mixingOp_eq_top {θ : ℝ} (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    StarAlgebra.elemental ℂ (mixingOp θ) = ⊤ := by
  let S := StarAlgebra.elemental ℂ (mixingOp θ)
  have hV : mixingOp θ ∈ S := StarAlgebra.elemental.self_mem ℂ (mixingOp θ)
  have hVs : star (mixingOp θ) ∈ S := star_mem hV
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hcC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have h03 : matUnit 4 0 3 ∈ S := by
    have heq : matUnit 4 0 3 = (Real.sin θ : ℂ)⁻¹ • (mixingOp θ ^ 2) := by
      rw [mixingOp_sq, smul_smul, inv_mul_cancel₀ hsC, one_smul]
    rw [heq]
    exact S.smul_mem (pow_mem hV 2) _
  have h30 : matUnit 4 3 0 ∈ S := by
    simpa [star_matUnit] using star_mem h03
  have h00 : matUnit 4 0 0 ∈ S := by
    have heq : matUnit 4 0 0 = matUnit 4 0 3 * matUnit 4 3 0 := by rw [matUnit_mul]; simp
    rw [heq]
    exact mul_mem h03 h30
  have h33 : matUnit 4 3 3 ∈ S := by
    have heq : matUnit 4 3 3 = matUnit 4 3 0 * matUnit 4 0 3 := by rw [matUnit_mul]; simp
    rw [heq]
    exact mul_mem h30 h03
  have h20 : matUnit 4 2 0 ∈ S := by
    have heq : matUnit 4 2 0 = star (mixingOp θ) * matUnit 4 0 0 := by
      have hs0 := (star_mixingOp_basis θ).1
      apply finOp_ext_basis
      intro k
      fin_cases k <;> simp [hs0]
    rw [heq]
    exact mul_mem hVs h00
  have h23 : matUnit 4 2 3 ∈ S := by
    have heq : matUnit 4 2 3 = matUnit 4 2 0 * matUnit 4 0 3 := by rw [matUnit_mul]; simp
    rw [heq]
    exact mul_mem h20 h03
  have h13 : matUnit 4 1 3 ∈ S := by
    have heq : matUnit 4 1 3 =
        (Real.cos θ : ℂ)⁻¹ • (mixingOp θ * matUnit 4 3 3 - (Real.sin θ : ℂ) • matUnit 4 2 3) := by
      have h3 := (mixingOp_basis θ).2.2.2
      apply finOp_ext_basis
      intro k
      fin_cases k
      · simp
      · simp
      · simp
      · have hcC' : Complex.cos (θ : ℂ) ≠ 0 := by rwa [← Complex.ofReal_cos]
        simp [h3, smul_smul, inv_mul_cancel₀ hcC']
    rw [heq]
    exact S.smul_mem (sub_mem (mul_mem hV h33) (S.smul_mem h23 _)) _
  have hcol : ∀ i : Fin 4, matUnit 4 i 3 ∈ S := by
    intro i
    fin_cases i
    · exact h03
    · exact h13
    · exact h23
    · exact h33
  apply top_unique
  intro T _
  rw [finOp_eq_sum_matUnit T]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ S.smul_mem ?_ _
  have heq : matUnit 4 i j = matUnit 4 i 3 * star (matUnit 4 j 3) := by
    rw [star_matUnit, matUnit_mul]
    simp
  rw [heq]
  exact mul_mem (hcol i) (star_mem (hcol j))

/-- The depth-3 irreducible quantum-mixing `BoundedSystem` on `FinOp 4` for `θ ∈ (0, π / 2)`. -/
noncomputable def mixingModel (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) : BoundedSystem.{0} where
  Alg := FinOp 4
  cstar := inferInstance
  partialOrder := CStarAlgebra.spectralOrder (FinOp 4)
  starOrdered := CStarAlgebra.spectralOrderedRing (FinOp 4)
  nontrivial := finOp_nontrivial 4
  fwd := mixingOp θ
  flipAut :=
    conjStarAlgEquiv (mixingFlipUnitary θ) (mixingFlipUnitary_mul_self θ)
      (star_mixingFlipUnitary θ)
  flipAut_involutive x := by
    change mixingFlipUnitary θ * (mixingFlipUnitary θ * x * mixingFlipUnitary θ) *
      mixingFlipUnitary θ = x
    calc
      mixingFlipUnitary θ * (mixingFlipUnitary θ * x * mixingFlipUnitary θ) *
          mixingFlipUnitary θ
        = (mixingFlipUnitary θ * mixingFlipUnitary θ) * x *
            (mixingFlipUnitary θ * mixingFlipUnitary θ) := by simp only [mul_assoc]
      _ = x := by rw [mixingFlipUnitary_mul_self, one_mul, mul_one]
  flipAut_fwd := mixingFlipUnitary_conj_mixingOp θ
  signAut :=
    conjStarAlgEquiv mixingSignUnitary mixingSignUnitary_mul_self star_mixingSignUnitary
  signAut_involutive x := by
    change mixingSignUnitary * (mixingSignUnitary * x * mixingSignUnitary) *
      mixingSignUnitary = x
    calc
      mixingSignUnitary * (mixingSignUnitary * x * mixingSignUnitary) * mixingSignUnitary
        = (mixingSignUnitary * mixingSignUnitary) * x *
            (mixingSignUnitary * mixingSignUnitary) := by simp only [mul_assoc]
      _ = x := by rw [mixingSignUnitary_mul_self, one_mul, mul_one]
  signAut_fwd := mixingSignUnitary_conj_mixingOp θ
  uniform_scale := by
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
    have hs1 : Real.sin θ < 1 := by
      have hsq := Real.sin_sq_add_cos_sq θ
      nlinarith
    refine ⟨Real.sin θ, hs, fun k hk ↦ ?_⟩
    match k with
    | 0 => simp
    | 1 =>
        rw [pow_one, pow_one, norm_mixingOp]
        exact hs1.le
    | 2 =>
        rw [norm_mixingOp_sq hs]
        nlinarith
    | k + 3 =>
        exfalso
        apply hk
        rw [pow_add, mixingOp_cube, mul_zero]
  power_scaled_partial_isometry k := by
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
    match k with
    | 0 => simp
    | 1 =>
        rw [pow_one, norm_mixingOp, mixingOp_partial_isometry]
        simp
    | 2 =>
        rw [norm_mixingOp_sq hs, mixingOp_sq, star_smul, star_matUnit,
          Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, matUnit_mul]
        simp only [↓reduceIte, smul_mul_smul_comm, matUnit_mul, smul_smul]
        congr 1
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, Complex.ofReal_mul, mul_comm]
    | k + 3 =>
        have h0 : mixingOp θ ^ (k + 3) = 0 := by rw [pow_add, mixingOp_cube, mul_zero]
        rw [h0]
        simp
  trivial_center := finOp_trivial_center
  generated := by
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
    exact elemental_mixingOp_eq_top hc.ne' hs.ne'
  acyclic z := by
    let inv : FinOp 4 := ∑ k ∈ Finset.range 3, (z • mixingOp θ) ^ k
    have hnil : (z • mixingOp θ) ^ 3 = 0 := by rw [smul_pow, mixingOp_cube, smul_zero]
    have h1 : (1 - z • mixingOp θ) * inv = 1 := by
      have h := mul_neg_geom_sum (z • mixingOp θ) 3
      rwa [hnil, sub_zero] at h
    have h2 : inv * (1 - z • mixingOp θ) = 1 := by
      have h := geom_sum_mul_neg (z • mixingOp θ) 3
      rwa [hnil, sub_zero] at h
    exact ⟨⟨1 - z • mixingOp θ, inv, h1, h2⟩, rfl⟩

/-- Exact causal depth of `mixingModel θ hθ`: `(mixingModel θ hθ).causalDepth = 3`. -/
theorem mixingModel_causalDepth (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    (mixingModel θ hθ).causalDepth = 3 := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  apply le_antisymm
  · have h0 : (mixingModel θ hθ).fwd ^ 3 = 0 := mixingOp_cube θ
    exact @Nat.find_min' (fun d ↦ (mixingModel θ hθ).fwd ^ d = 0) (Classical.decPred _)
      (mixingModel θ hθ).isNilpotent_fwd 3 h0
  · by_contra hlt
    push Not at hlt
    have hpow : mixingOp θ ^ (mixingModel θ hθ).causalDepth = 0 :=
      (mixingModel θ hθ).fwd_pow_causalDepth
    have h1 : 1 ≤ (mixingModel θ hθ).causalDepth := (mixingModel θ hθ).one_le_causalDepth
    have hcases : (mixingModel θ hθ).causalDepth = 1 ∨ (mixingModel θ hθ).causalDepth = 2 := by
      omega
    rcases hcases with hd | hd
    · rw [hd, pow_one] at hpow
      exact mixingOp_ne_zero θ hpow
    · rw [hd] at hpow
      have hn : ‖mixingOp θ ^ 2‖ = 0 := by rw [hpow, norm_zero]
      rw [norm_mixingOp_sq hs] at hn
      exact hs.ne' hn

/-- Non-vacuity of Level-2 quantum mixing: for every `θ ∈ (0, π / 2)`, the 1-step source and
target projections of `mixingModel θ hθ` do not commute. -/
theorem mixingModel_not_commute_proj (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi / 2) :
    ¬ Commute ((mixingModel θ hθ).sourceProj 1) ((mixingModel θ hθ).targetProj 1) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2⟩
  have hs1 : Real.sin θ < 1 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    nlinarith
  have h2ne : (mixingModel θ hθ).fwd ^ 2 ≠ 0 := by
    intro h0
    have hn : ‖mixingOp θ ^ 2‖ = 0 := by
      have : mixingOp θ ^ 2 = 0 := h0
      rw [this, norm_zero]
    rw [norm_mixingOp_sq hs] at hn
    exact hs.ne' hn
  have hlt : ‖mixingOp θ ^ 2‖ < ‖mixingOp θ‖ ^ 2 := by
    rw [norm_mixingOp_sq hs, norm_mixingOp, one_pow]
    exact hs1
  exact (mixingModel θ hθ).not_commute_proj_of_norm_fwd_sq_lt h2ne hlt

end BoundedSystem
