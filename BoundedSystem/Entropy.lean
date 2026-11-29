module

public import BoundedSystem.Limits
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module develops purity, linear entropy, causal asymmetry, and Shannon entropy for bounded
systems:

* For any Hermitian unit-trace matrix `ρ : Matrix (Fin n) (Fin n) ℂ`, its purity
  `matrixPurity ρ = (Tr(ρᴴ ρ)).re` satisfies the exact Pythagorean identity
  `matrixPurity ρ - 1 / n = hsDistSq ρ ((1 / n) • 1)`, yielding the universal lower bound
  `1 / n ≤ matrixPurity ρ` (with equality iff `ρ = (1 / n) • 1`), unitary invariance, and
  `linearEntropy ρ ≤ 1 - 1 / n`.
* On any finite acyclic multigraph `G`, the canonical propagator density `ρ_K` defines an
  isomorphism-invariant scalar functional `causalAsymmetry G ℓ = matrixPurity ρ_K - 1 / n ≥ 0`,
  proved to vanish if and only if `IsEmpty G.Channel`.
* For any unit vector `ψ ∈ ℓ²(G.Node)` and region `R : Set G.Node`, the regional binary Shannon
  entropy `H_R(ψ) = -p_R log p_R - p_{Rᶜ} log p_{Rᶜ}` satisfies `0 ≤ H_R(ψ) ≤ log 2`, vanishes on
  states localized in `R`, is strictly conserved by every self-adjoint `H ∈ LocalChannelCStar G`
  when `IsClosedSubsystem R`, and reaches its maximum `log 2` at `t = π / 4` under the single-
  channel boundary Hamiltonian `H_e = T_e + T_e†` for any outgoing boundary channel `e`.
* On any finite non-empty graph, the node-basis Shannon entropy `H(ψ) = ∑ u, -p_u log p_u`
  satisfies `0 ≤ H(ψ) ≤ log |N|` (via Gibbs' inequality) and vanishes on every basis ket `|u⟩`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Finset
open NormedSpace

universe u

section MatrixPurityAndLinearEntropy

/-- Purity `γ(ρ) = (Tr(ρᴴ ρ)).re` of a complex `n × n` matrix. -/
noncomputable def matrixPurity {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.trace (ρᴴ * ρ)).re

/-- Linear entropy `S_L(ρ) = 1 - γ(ρ)` of a complex `n × n` matrix. -/
noncomputable def linearEntropy {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  1 - matrixPurity ρ

/-- Squared Hilbert–Schmidt distance `(Tr((A - B)ᴴ (A - B))).re` between two `n × n` matrices. -/
noncomputable def hsDistSq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.trace ((A - B)ᴴ * (A - B))).re

theorem hsDistSq_nonneg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ hsDistSq A B :=
  (Complex.le_def.mp (trace_conjTranspose_mul_self_nonneg (A - B))).1

theorem hsDistSq_eq_zero_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    hsDistSq A B = 0 ↔ A = B := by
  constructor
  · intro h0
    have hnonneg := trace_conjTranspose_mul_self_nonneg (A - B)
    have him : (Matrix.trace ((A - B)ᴴ * (A - B))).im = 0 :=
      (Complex.le_def.mp hnonneg).2.symm
    have htr0 : Matrix.trace ((A - B)ᴴ * (A - B)) = 0 := Complex.ext h0 him
    exact sub_eq_zero.mp ((trace_conjTranspose_mul_self_eq_zero_iff (A - B)).mp htr0)
  · rintro rfl
    simp [hsDistSq]

/-- Every Hermitian unit-trace matrix `ρ` satisfies the Pythagorean identity
`matrixPurity ρ - 1 / n = hsDistSq ρ ((1 / n) • 1)` relative to the maximally mixed state. -/
theorem matrixPurity_sub_inv_eq_hsDistSq {n : ℕ} [NeZero n]
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hH : ρᴴ = ρ) (htr : Matrix.trace ρ = 1) :
    matrixPurity ρ - 1 / (n : ℝ) =
      hsDistSq ρ ((1 / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let c : ℂ := 1 / (n : ℂ)
  have hc_star : star c = c := by
    simp [c]
  have hexp :
      (ρ - c • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * (ρ - c • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        ρᴴ * ρ - c • ρ - c • ρᴴ + (c * c) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hc_star,
      sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, mul_one]
    abel
  have htr_eq :
      Matrix.trace ((ρ - c • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ *
          (ρ - c • (1 : Matrix (Fin n) (Fin n) ℂ))) =
        Matrix.trace (ρᴴ * ρ) - c := by
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, hH, htr, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul, mul_one]
    have hcc : c * c * (n : ℂ) = c := by
      simp only [c]
      field_simp [hn0]
    rw [hcc]
    ring
  have hre := congrArg Complex.re htr_eq
  have hcre : c.re = 1 / (n : ℝ) := by
    have hc_eq : c = ((1 / (n : ℝ) : ℝ) : ℂ) := by
      simp [c]
    rw [hc_eq, Complex.ofReal_re]
  rw [Complex.sub_re, hcre] at hre
  exact hre.symm

/-- Universal purity lower bound `1 / n ≤ matrixPurity ρ` for any Hermitian unit-trace matrix. -/
theorem inv_le_matrixPurity {n : ℕ} [NeZero n] {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hH : ρᴴ = ρ) (htr : Matrix.trace ρ = 1) :
    1 / (n : ℝ) ≤ matrixPurity ρ := by
  have h := matrixPurity_sub_inv_eq_hsDistSq hH htr
  linarith [hsDistSq_nonneg ρ ((1 / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ))]

/-- A Hermitian unit-trace matrix achieves minimum purity `1 / n` if and only if it is the
maximally mixed state `(1 / n) • 1`. -/
theorem matrixPurity_eq_inv_iff {n : ℕ} [NeZero n] {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hH : ρᴴ = ρ) (htr : Matrix.trace ρ = 1) :
    matrixPurity ρ = 1 / (n : ℝ) ↔
      ρ = (1 / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [← sub_eq_zero, matrixPurity_sub_inv_eq_hsDistSq hH htr, hsDistSq_eq_zero_iff]

/-- Linear entropy of any Hermitian unit-trace matrix is bounded above by `1 - 1 / n`. -/
theorem linearEntropy_le {n : ℕ} [NeZero n] {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hH : ρᴴ = ρ) (htr : Matrix.trace ρ = 1) :
    linearEntropy ρ ≤ 1 - 1 / (n : ℝ) := by
  unfold linearEntropy
  linarith [inv_le_matrixPurity hH htr]

/-- Purity is invariant under unitary conjugation `ρ ↦ U * ρ * Uᴴ`. -/
theorem matrixPurity_conj_unitary {n : ℕ} {U ρ : Matrix (Fin n) (Fin n) ℂ}
    (hL : Uᴴ * U = 1) :
    matrixPurity (U * ρ * Uᴴ) = matrixPurity ρ := by
  unfold matrixPurity
  congr 1
  have hmul : (U * ρ * Uᴴ)ᴴ * (U * ρ * Uᴴ) = U * (ρᴴ * ρ) * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      U * (ρᴴ * Uᴴ) * (U * ρ * Uᴴ)
        = U * ρᴴ * (Uᴴ * U) * ρ * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (ρᴴ * ρ) * Uᴴ := by rw [hL]; simp [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hL, Matrix.one_mul]

/-- Any Hermitian idempotent of trace `1` (pure rank-1 density matrix) has purity `1` and linear
entropy `0`. -/
theorem matrixPurity_eq_one_of_isProjection {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hH : ρᴴ = ρ) (hidem : ρ * ρ = ρ) (htr : Matrix.trace ρ = 1) :
    matrixPurity ρ = 1 ∧ linearEntropy ρ = 0 := by
  have hp : matrixPurity ρ = 1 := by
    rw [matrixPurity, hH, hidem, htr, Complex.one_re]
  exact ⟨hp, by rw [linearEntropy, hp, sub_self]⟩

end MatrixPurityAndLinearEntropy

namespace AcyclicMultigraph

section CausalAsymmetry

variable (G : AcyclicMultigraph.{u})

/-- Purity of the canonical propagator-dressed density matrix `ρ_K`. -/
noncomputable def propagatorPurity {n : ℕ} (ℓ : Fin n ≃ G.Node) : ℝ :=
  matrixPurity (InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ))

/-- Excess purity `γ(ρ_K) - 1 / n` measuring how far the canonical propagator-dressed state
departs from the maximally mixed equilibrium `ω_tr`. -/
noncomputable def causalAsymmetry {n : ℕ} (ℓ : Fin n ≃ G.Node) : ℝ :=
  G.propagatorPurity ℓ - 1 / (n : ℝ)

theorem causalAsymmetry_nonneg [Finite G.Channel] {n : ℕ} [NeZero n] (ℓ : Fin n ≃ G.Node) :
    0 ≤ G.causalAsymmetry ℓ := by
  have hH : (InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ))ᴴ =
      InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ) :=
    congrArg (InternalAlgebra.toMatrix ℓ) (G.isSelfAdjoint_propagatorDensityElem ℓ).star_eq
  have htr : Matrix.trace (InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ)) = 1 :=
    G.trace_propagatorDensityElem ℓ
  unfold causalAsymmetry propagatorPurity
  linarith [inv_le_matrixPurity hH htr]

/-- Both `propagatorPurity` and `causalAsymmetry` are invariant under multigraph isomorphisms. -/
theorem propagatorPurity_eq_of_iso {G₁ G₂ : AcyclicMultigraph.{u}}
    [Finite G₁.Channel] [Finite G₂.Channel] {n : ℕ}
    (φ : Iso G₁ G₂) (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    G₁.propagatorPurity ℓ₁ = G₂.propagatorPurity ℓ₂ := by
  unfold propagatorPurity matrixPurity
  congr 1
  have heq := G₁.internalAlgebraEquivOfIso_propagatorDensityElem φ ℓ₁ ℓ₂
  have hsq :
      (InternalAlgebra.toMatrix ℓ₂ (G₂.propagatorDensityElem ℓ₂))ᴴ *
          InternalAlgebra.toMatrix ℓ₂ (G₂.propagatorDensityElem ℓ₂) =
        InternalAlgebra.toMatrix ℓ₂ (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂
          (star (G₁.propagatorDensityElem ℓ₁) * G₁.propagatorDensityElem ℓ₁)) := by
    rw [map_mul, map_star, heq]
    rfl
  rw [hsq, trace_toMatrix_internalAlgebraEquivOfIso]
  rfl

theorem causalAsymmetry_eq_of_iso {G₁ G₂ : AcyclicMultigraph.{u}}
    [Finite G₁.Channel] [Finite G₂.Channel] {n : ℕ}
    (φ : Iso G₁ G₂) (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    G₁.causalAsymmetry ℓ₁ = G₂.causalAsymmetry ℓ₂ := by
  unfold causalAsymmetry
  rw [propagatorPurity_eq_of_iso φ ℓ₁ ℓ₂]

/-- The canonical causal asymmetry vanishes if and only if the system has no directed channels. -/
theorem causalAsymmetry_eq_zero_iff_isEmpty_channel [Finite G.Channel] {n : ℕ} [NeZero n]
    (ℓ : Fin n ≃ G.Node) :
    G.causalAsymmetry ℓ = 0 ↔ IsEmpty G.Channel := by
  have hH : (InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ))ᴴ =
      InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ) :=
    congrArg (InternalAlgebra.toMatrix ℓ) (G.isSelfAdjoint_propagatorDensityElem ℓ).star_eq
  have htr : Matrix.trace (InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ)) = 1 :=
    G.trace_propagatorDensityElem ℓ
  rw [causalAsymmetry, sub_eq_zero, propagatorPurity, matrixPurity_eq_inv_iff hH htr]
  constructor
  · intro hmix
    rw [← G.isTracial_propagatorState_iff_isEmpty_channel ℓ]
    intro x y
    rw [G.propagatorState_apply ℓ, G.propagatorState_apply ℓ, map_mul, map_mul, map_mul, map_mul,
      hmix, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm]
  · intro hemp
    have hA0 : InternalAlgebra.toMatrix ℓ (G.genA ℓ) = 0 := by
      ext i j
      change (Nat.card (G.ChannelBetween (ℓ i) (ℓ j)) : ℂ) = 0
      have : IsEmpty (G.ChannelBetween (ℓ i) (ℓ j)) := ⟨fun e ↦ hemp.false e.1⟩
      simp
    have hK : InternalAlgebra.toMatrix ℓ (G.propagatorElem ℓ) = 1 := by
      have hmul := congrArg (InternalAlgebra.toMatrix ℓ) (G.one_sub_genA_mul_propagatorElem ℓ)
      rw [map_mul, map_sub, map_one, hA0, sub_zero, Matrix.one_mul] at hmul
      exact hmul
    have hgram : InternalAlgebra.toMatrix ℓ (G.propagatorGramElem ℓ) = 1 := by
      rw [propagatorGramElem, map_mul, map_star, Matrix.star_eq_conjTranspose, hK,
        Matrix.conjTranspose_one, Matrix.mul_one]
    have htr_gram :
        Matrix.trace (InternalAlgebra.toMatrix ℓ (G.propagatorGramElem ℓ)) = (n : ℂ) := by
      rw [hgram, Matrix.trace_one, Fintype.card_fin]
    rw [propagatorDensityElem, map_smul, ← G.trace_propagatorGramElem_eq_hsSq ℓ,
      htr_gram, hgram, one_div]

end CausalAsymmetry

end AcyclicMultigraph

namespace DirectedMultigraph

section ShannonEntropy

variable (G : DirectedMultigraph.{u})

private theorem neg_mul_log_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ -(p * Real.log p) := by
  have hlog : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
  nlinarith

private theorem gibbs_term_le {p : ℝ} {n : ℕ} (hp0 : 0 ≤ p) (hn : 0 < (n : ℝ)) :
    -(p * Real.log p) ≤ p * Real.log (n : ℝ) + (1 / (n : ℝ) - p) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp only [zero_mul, neg_zero, sub_zero, zero_add]
    positivity
  · have hpos : 0 < 1 / ((n : ℝ) * p) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hlog_eq : Real.log (1 / ((n : ℝ) * p)) = -(Real.log (n : ℝ) + Real.log p) := by
      rw [one_div, Real.log_inv, Real.log_mul hn.ne' hp_pos.ne']
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp0
    have hsimp : p * (1 / ((n : ℝ) * p) - 1) = 1 / (n : ℝ) - p := by
      field_simp [hp_pos.ne', hn.ne']
    rw [hsimp] at hmul
    linarith

/-- Binary Shannon entropy `-(p_R log p_R + p_{Rᶜ} log p_{Rᶜ})` of the regional bipartition
`(R, Rᶜ)` in state `ψ ∈ ℓ²(G.Node)`. -/
noncomputable def regionBinaryEntropy (R : Set G.Node) (ψ : G.NodeHilbert) : ℝ :=
  -(‖G.regionProj R ψ‖ ^ 2 * Real.log (‖G.regionProj R ψ‖ ^ 2)) +
    -(‖G.regionProj Rᶜ ψ‖ ^ 2 * Real.log (‖G.regionProj Rᶜ ψ‖ ^ 2))

theorem regionBinaryEntropy_nonneg (R : Set G.Node) {ψ : G.NodeHilbert} (hψ : ‖ψ‖ = 1) :
    0 ≤ G.regionBinaryEntropy R ψ := by
  have hsum := G.norm_regionProj_sq_add_compl R ψ
  rw [hψ, one_pow] at hsum
  have h1 : ‖G.regionProj R ψ‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖G.regionProj Rᶜ ψ‖]
  have h2 : ‖G.regionProj Rᶜ ψ‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖G.regionProj R ψ‖]
  exact add_nonneg (neg_mul_log_nonneg (sq_nonneg _) h1) (neg_mul_log_nonneg (sq_nonneg _) h2)

theorem regionBinaryEntropy_le_log_two (R : Set G.Node) {ψ : G.NodeHilbert} (hψ : ‖ψ‖ = 1) :
    G.regionBinaryEntropy R ψ ≤ Real.log 2 := by
  have hsum := G.norm_regionProj_sq_add_compl R ψ
  rw [hψ, one_pow] at hsum
  have h2pos : (0 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  have ht1 := gibbs_term_le (sq_nonneg ‖G.regionProj R ψ‖) h2pos
  have ht2 := gibbs_term_le (sq_nonneg ‖G.regionProj Rᶜ ψ‖) h2pos
  simp only [Nat.cast_ofNat] at ht1 ht2
  calc
    G.regionBinaryEntropy R ψ
      ≤ (‖G.regionProj R ψ‖ ^ 2 * Real.log 2 + (1 / 2 - ‖G.regionProj R ψ‖ ^ 2)) +
          (‖G.regionProj Rᶜ ψ‖ ^ 2 * Real.log 2 + (1 / 2 - ‖G.regionProj Rᶜ ψ‖ ^ 2)) :=
        add_le_add ht1 ht2
    _ = (‖G.regionProj R ψ‖ ^ 2 + ‖G.regionProj Rᶜ ψ‖ ^ 2) * Real.log 2 +
          (1 - (‖G.regionProj R ψ‖ ^ 2 + ‖G.regionProj Rᶜ ψ‖ ^ 2)) := by ring
    _ = Real.log 2 := by rw [hsum]; ring

/-- Any state localized in `R` (`P_R ψ = ψ`) with `‖ψ‖ = 1` has zero regional binary entropy. -/
theorem regionBinaryEntropy_eq_zero_of_localized {R : Set G.Node} {ψ : G.NodeHilbert}
    (hψ : ‖ψ‖ = 1) (hloc : G.regionProj R ψ = ψ) :
    G.regionBinaryEntropy R ψ = 0 := by
  have hsum := G.norm_regionProj_sq_add_compl R ψ
  rw [hloc, hψ, one_pow] at hsum
  have hcompl : ‖G.regionProj Rᶜ ψ‖ ^ 2 = 0 := by linarith
  rw [regionBinaryEntropy, hloc, hψ, one_pow, hcompl]
  simp

/-- On any closed subsystem `R`, every self-adjoint Hamiltonian `H ∈ LocalChannelCStar G`
conserves the regional binary Shannon entropy for all `ψ` and `t : ℝ`. -/
theorem regionBinaryEntropy_conserved_of_isClosedSubsystem {R : Set G.Node}
    (hR : G.IsClosedSubsystem R) {H : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hSA : IsSelfAdjoint H) (hH : H ∈ G.LocalChannelCStar) (t : ℝ) (ψ : G.NodeHilbert) :
    G.regionBinaryEntropy R (NormedSpace.exp (((t : ℂ) * Complex.I) • H) ψ) =
      G.regionBinaryEntropy R ψ := by
  have h1 := G.regionProb_conserved_of_isClosedSubsystem hR hSA hH t ψ
  have h2 := G.regionProb_conserved_of_isClosedSubsystem (G.isClosedSubsystem_compl hR) hSA hH t ψ
  simp only [regionBinaryEntropy, h1, h2]

/-- Evolving a zero-entropy localized ket `|src e⟩` across an outgoing boundary channel `e` under
`H_e = T_e + T_e†` for time `t = π / 4` generates the maximum possible binary entropy `log 2`. -/
theorem boundary_channel_generates_max_regionBinaryEntropy {R : Set G.Node} {e : G.Channel}
    (hsrc : G.src e ∈ R) (htgt : G.tgt e ∉ R) :
    let H : G.NodeHilbert →L[ℂ] G.NodeHilbert := G.channelOp e + star (G.channelOp e)
    let ψt : G.NodeHilbert :=
      NormedSpace.exp ((((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • H) (G.nodeKet (G.src e))
    G.regionBinaryEntropy R (G.nodeKet (G.src e)) = 0 ∧
      G.regionBinaryEntropy R ψt = Real.log 2 := by
  intro H ψt
  have hne : G.src e ≠ G.tgt e := fun h ↦ htgt (h ▸ hsrc)
  have hinit : G.regionBinaryEntropy R (G.nodeKet (G.src e)) = 0 := by
    refine G.regionBinaryEntropy_eq_zero_of_localized (G.norm_nodeKet _) ?_
    rw [G.regionProj_nodeKet]
    simp [hsrc]
  have hψt : ψt =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • G.nodeKet (G.src e) +
        (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • G.nodeKet (G.tgt e) := by
    have h := G.exp_channelHamiltonian_nodeKet_src hne (Real.pi / 4)
    simpa [ψt, H, Real.cos_pi_div_four, Real.sin_pi_div_four] using h
  have hPR : G.regionProj R ψt = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • G.nodeKet (G.src e) := by
    rw [hψt, map_add, map_smul, map_smul, G.regionProj_nodeKet, G.regionProj_nodeKet]
    simp [hsrc, htgt]
  have hPRc : G.regionProj Rᶜ ψt =
      (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • G.nodeKet (G.tgt e) := by
    rw [hψt, map_add, map_smul, map_smul, G.regionProj_nodeKet, G.regionProj_nodeKet]
    simp [hsrc, htgt]
  have hsq_half : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnormR : ‖G.regionProj R ψt‖ ^ 2 = 1 / 2 := by
    rw [hPR, norm_smul, G.norm_nodeKet, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, hsq_half]
  have hnormRc : ‖G.regionProj Rᶜ ψt‖ ^ 2 = 1 / 2 := by
    rw [hPRc, norm_smul, G.norm_nodeKet, mul_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, hsq_half]
  refine ⟨hinit, ?_⟩
  rw [regionBinaryEntropy, hnormR, hnormRc, one_div, Real.log_inv]
  ring

/-- Node-basis Shannon entropy `∑ u, -(‖ψ u‖^2 * log ‖ψ u‖^2)` on a finite node set. -/
noncomputable def nodeEntropy [Fintype G.Node] (ψ : G.NodeHilbert) : ℝ :=
  ∑ u : G.Node, -(‖ψ u‖ ^ 2 * Real.log (‖ψ u‖ ^ 2))

theorem sum_norm_coord_sq [Fintype G.Node] (ψ : G.NodeHilbert) :
    ∑ u : G.Node, ‖ψ u‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hsq : ‖ψ‖ ^ 2 = ∑' u : G.Node, ‖ψ u‖ ^ 2 := by
    rw [lp.norm_eq_tsum_rpow hp, h2]
    have hnn : 0 ≤ ∑' u : G.Node, ‖ψ u‖ ^ (2 : ℝ) := tsum_nonneg fun u ↦ by positivity
    have hpow : ((∑' u : G.Node, ‖ψ u‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) =
        ∑' u : G.Node, ‖ψ u‖ ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    simpa [Real.rpow_two] using hpow
  rw [hsq, tsum_fintype]

theorem nodeEntropy_nonneg [Fintype G.Node] {ψ : G.NodeHilbert} (hψ : ‖ψ‖ = 1) :
    0 ≤ G.nodeEntropy ψ := by
  refine Finset.sum_nonneg fun u _ ↦ neg_mul_log_nonneg (sq_nonneg _) ?_
  have hle : ‖ψ u‖ ^ 2 ≤ ∑ v : G.Node, ‖ψ v‖ ^ 2 :=
    Finset.single_le_sum (fun v _ ↦ sq_nonneg ‖ψ v‖) (Finset.mem_univ u)
  rwa [G.sum_norm_coord_sq, hψ, one_pow] at hle

theorem nodeEntropy_nodeKet [Fintype G.Node] (u : G.Node) :
    G.nodeEntropy (G.nodeKet u) = 0 := by
  classical
  unfold nodeEntropy
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [nodeKet_apply]
  by_cases hv : v = u <;> simp [hv]

/-- Node-basis Shannon entropy of any normalized state on a finite non-empty graph is bounded
above by `log |N|`. -/
theorem nodeEntropy_le_log_card [Fintype G.Node] [Nonempty G.Node]
    {ψ : G.NodeHilbert} (hψ : ‖ψ‖ = 1) :
    G.nodeEntropy ψ ≤ Real.log (Fintype.card G.Node : ℝ) := by
  have hNpos : (0 : ℝ) < (Fintype.card G.Node : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ u : G.Node, ‖ψ u‖ ^ 2 = 1 := by rw [G.sum_norm_coord_sq, hψ, one_pow]
  calc
    G.nodeEntropy ψ
      ≤ ∑ u : G.Node,
          (‖ψ u‖ ^ 2 * Real.log (Fintype.card G.Node : ℝ) +
            (1 / (Fintype.card G.Node : ℝ) - ‖ψ u‖ ^ 2)) :=
        Finset.sum_le_sum fun u _ ↦ gibbs_term_le (sq_nonneg _) hNpos
    _ = (∑ u : G.Node, ‖ψ u‖ ^ 2) * Real.log (Fintype.card G.Node : ℝ) +
          ((Fintype.card G.Node : ℝ) * (1 / (Fintype.card G.Node : ℝ)) -
            ∑ u : G.Node, ‖ψ u‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = Real.log (Fintype.card G.Node : ℝ) := by
        rw [hsum, one_mul, mul_one_div_cancel hNpos.ne', sub_self, add_zero]

end ShannonEntropy

end DirectedMultigraph
