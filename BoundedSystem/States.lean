module

public import BoundedSystem.GNS

/-!
This module constructs canonical faithful states on the finite internal channel C⋆-algebra
`𝒜_int(G, ℓ)` and derives the canonical non-traciality obstruction induced by directed channels:

* Faithful `⋆`-algebra embedding `𝒜_int(G, ℓ) ↪ Matrix (Fin n) (Fin n) ℂ` preserving generators and
  propagators, with trace invariant under `internalAlgebraEquivOfIso`.
* The normalized matrix trace `ω_tr(X) = (1 / n) * Tr(X)` on `𝒜_int(G, ℓ)`, proved to be a faithful,
  tracial, gauge-invariant normalized state whenever `n > 0` (witnessing that
  `GNS.two_le_rank_gns_of_faithful` is non-vacuously inhabited for every finite bounded system with
  a channel).
* `propagatorGramElem` (`K * Kᴴ`) and `propagatorDensityElem` (`ρ_K = (K * Kᴴ) / ‖K‖_HS²`) inside
  `𝒜_int(G, ℓ)`, together with the exact algebraic inverse `propagatorDensityInvElem`
  (`‖K‖_HS² • ((1 - Aᴴ) * (1 - A))`), paying off `BoundedSystem.propagatorHilbertSchmidtSq_pos`.
* The canonical propagator-dressed state `ω_K(X) = Tr(ρ_K * X) = Tr(Kᴴ * X * K) / ‖K‖_HS²` on
  `𝒜_int(G, ℓ)`, proved to be normalized, faithful, and gauge-invariant under
  `internalAlgebraEquivOfIso`.
* `ω_K` is tracial on `𝒜_int(G, ℓ)` if and only if `G` has no channels (`IsEmpty G.Channel`).
  Equivalently, the presence of even a single directed channel forces the canonical
  propagator-dressed state to be strictly non-tracial.
-/

@[expose] public section

open scoped ComplexOrder Matrix Finset

universe u

section TracePositivityHelpers

/-- For any `ℂ`-linear functional `f` on a `StarOrderedRing` `A`, nonnegativity on elements of the
form `star s * s` suffices for monotonicity (positivity as a `PositiveLinearMap`). -/
theorem monotone_of_nonneg_star_mul_self {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [StarOrderedRing A] [Module ℂ A] (f : A →ₗ[ℂ] ℂ)
    (hpos : ∀ s : A, (0 : ℂ) ≤ f (star s * s)) : Monotone f := by
  intro x y hxy
  rw [StarOrderedRing.le_iff] at hxy
  rcases hxy with ⟨p, hp, rfl⟩
  rw [map_add]
  refine le_add_of_nonneg_right ?_
  induction hp using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    exact hpos s
  | zero =>
    rw [map_zero]
  | add u v _ _ ihu ihv =>
    rw [map_add]
    exact add_nonneg ihu ihv

/-- For any `z : ℂ`, `0 ≤ star z * z` in `ComplexOrder`. -/
theorem star_mul_self_nonneg_complex (z : ℂ) : (0 : ℂ) ≤ star z * z := by
  rw [Complex.le_def]
  constructor
  · simp only [Complex.zero_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, neg_mul, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)
  · simp [mul_comm]

/-- For any `z : ℂ`, `star z * z = 0` implies `z = 0`. -/
theorem star_mul_self_eq_zero_complex {z : ℂ} (h : star z * z = 0) : z = 0 := by
  have hre := congrArg Complex.re h
  simp only [Complex.zero_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add] at hre
  have hzre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hzim : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact Complex.ext hzre hzim

/-- For any complex matrix `M`, `0 ≤ Matrix.trace (Mᴴ * M)` in `ComplexOrder`. -/
theorem trace_conjTranspose_mul_self_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (0 : ℂ) ≤ Matrix.trace (Mᴴ * M) := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply]
  exact star_mul_self_nonneg_complex (M j i)

/-- For any complex matrix `M`, `Matrix.trace (Mᴴ * M) = 0` if and only if `M = 0`. -/
theorem trace_conjTranspose_mul_self_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (Mᴴ * M) = 0 ↔ M = 0 := by
  constructor
  · intro h0
    have hre : (Matrix.trace (Mᴴ * M)).re = 0 := by rw [h0]; rfl
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] at hre
    have houter : ∀ i ∈ (Finset.univ : Finset (Fin n)), ((Mᴴ * M) i i).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_nonneg fun j _ ↦ ?_
        rw [Matrix.conjTranspose_apply]
        exact (Complex.le_def.mp (star_mul_self_nonneg_complex (M j i))).1).mp hre
    ext j i
    have hi := houter i (Finset.mem_univ i)
    rw [Matrix.mul_apply, Complex.re_sum] at hi
    have hinner : ∀ k ∈ (Finset.univ : Finset (Fin n)), (Mᴴ i k * M k i).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
        rw [Matrix.conjTranspose_apply]
        exact (Complex.le_def.mp (star_mul_self_nonneg_complex (M k i))).1).mp hi
    have hji := hinner j (Finset.mem_univ j)
    rw [Matrix.conjTranspose_apply] at hji
    have him : (star (M j i) * M j i).im = 0 :=
      (Complex.le_def.mp (star_mul_self_nonneg_complex (M j i))).2.symm
    exact star_mul_self_eq_zero_complex (Complex.ext hji him)
  · rintro rfl
    simp

/-- Matrix trace is invariant under permutation similarity `M ↦ P(σ)⁻¹ M P(σ)`. -/
theorem trace_permConj {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (permMat ℂ σ⁻¹ * M * permMat ℂ σ) = Matrix.trace M := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, permMat_mul_inv_self, Matrix.one_mul]

/-- Scaling a nonnegative complex number by the inverse of a positive real preserves nonnegativity
in `ComplexOrder`. -/
theorem inv_natCast_mul_nonneg_complex {n : ℕ} {z : ℂ} (hz : (0 : ℂ) ≤ z) :
    (0 : ℂ) ≤ (n : ℂ)⁻¹ * z := by
  rw [Complex.le_def] at hz ⊢
  rcases hz with ⟨hre, him⟩
  have him0 : z.im = 0 := by simpa using him.symm
  have hn : ((n : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  have hnre : 0 ≤ ((n : ℂ)⁻¹).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_nonneg.mpr (Nat.cast_nonneg n)
  constructor
  · simp only [Complex.zero_re, Complex.mul_re, hn, him0, mul_zero, sub_zero]
    exact mul_nonneg hnre hre
  · simp [Complex.mul_im, hn, him0]

end TracePositivityHelpers

namespace AcyclicMultigraph

section MatrixBridge

variable (G : AcyclicMultigraph.{u})

/-- Canonical faithful `⋆`-algebra embedding `𝒜_int(G, ℓ) ↪ Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def InternalAlgebra.toMatrix {G : AcyclicMultigraph.{u}} {n : ℕ}
    (ℓ : Fin n ≃ G.Node) : G.InternalAlgebra ℓ →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (cstarOfMatrixEquiv n).symm.toStarAlgHom.comp (InternalAlgebra.toCStarMatrix ℓ)

theorem InternalAlgebra.toMatrix_injective {G : AcyclicMultigraph.{u}} {n : ℕ}
    (ℓ : Fin n ≃ G.Node) :
    Function.Injective (InternalAlgebra.toMatrix (G := G) ℓ) :=
  (cstarOfMatrixEquiv n).symm.injective.comp (InternalAlgebra.toCStarMatrix_injective ℓ)

@[simp]
theorem InternalAlgebra.toMatrix_genA {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    InternalAlgebra.toMatrix ℓ (G.genA ℓ) = G.adjacencyMatrixOver ℂ ℓ :=
  rfl

@[simp]
theorem InternalAlgebra.toMatrix_retardedPropagatorElem {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    InternalAlgebra.toMatrix ℓ (G.retardedPropagatorElem ℓ z) = G.retardedPropagator ℂ ℓ z := by
  change (cstarOfMatrixEquiv n).symm
      (InternalAlgebra.toCStarMatrix ℓ (G.retardedPropagatorElem ℓ z)) = _
  rw [G.toCStarMatrix_retardedPropagatorElem ℓ z]
  exact (cstarOfMatrixEquiv n).left_inv _

@[simp]
theorem InternalAlgebra.toMatrix_propagatorElem {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    InternalAlgebra.toMatrix ℓ (G.propagatorElem ℓ) = G.propagator ℂ ℓ :=
  InternalAlgebra.toMatrix_retardedPropagatorElem G ℓ 1

@[simp]
theorem InternalAlgebra.toMatrix_causalPropagatorElem {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    InternalAlgebra.toMatrix ℓ (G.causalPropagatorElem ℓ z) = G.causalPropagator ℂ ℓ z := by
  change (cstarOfMatrixEquiv n).symm
      (InternalAlgebra.toCStarMatrix ℓ (G.causalPropagatorElem ℓ z)) = _
  rw [G.toCStarMatrix_causalPropagatorElem ℓ z]
  exact (cstarOfMatrixEquiv n).left_inv _

@[simp]
theorem InternalAlgebra.toMatrix_hermitianCausalElem {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    InternalAlgebra.toMatrix ℓ (G.hermitianCausalElem ℓ z) = G.hermitianCausalOperator ℓ z := by
  change (cstarOfMatrixEquiv n).symm
      (InternalAlgebra.toCStarMatrix ℓ (G.hermitianCausalElem ℓ z)) = _
  rw [G.toCStarMatrix_hermitianCausalElem ℓ z]
  exact (cstarOfMatrixEquiv n).left_inv _

/-- Matrix trace on `𝒜_int(G, ℓ)` is strictly invariant under the canonical C⋆-algebra isomorphism
`internalAlgebraEquivOfIso φ ℓ₁ ℓ₂`. -/
theorem trace_toMatrix_internalAlgebraEquivOfIso {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node)
    (x : G₁.InternalAlgebra ℓ₁) :
    Matrix.trace (InternalAlgebra.toMatrix ℓ₂ (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ x)) =
      Matrix.trace (InternalAlgebra.toMatrix ℓ₁ x) := by
  let σ : Equiv.Perm (Fin n) := (ℓ₂.trans φ.nodeEquiv.symm).trans ℓ₁.symm
  have hmat : InternalAlgebra.toMatrix ℓ₂ (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ x) =
      permMat ℂ σ⁻¹ * InternalAlgebra.toMatrix ℓ₁ x * permMat ℂ σ := by
    change (cstarOfMatrixEquiv n).symm
        (cstarPermMat σ⁻¹ * InternalAlgebra.toCStarMatrix ℓ₁ x * cstarPermMat σ) = _
    rw [map_mul, map_mul]
    rfl
  rw [hmat, trace_permConj]

/-- Exact left Green identity inside `𝒜_int(G, ℓ)`: `(1 - G.genA ℓ) * G.propagatorElem ℓ = 1`. -/
@[simp]
theorem one_sub_genA_mul_propagatorElem [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    (1 - G.genA ℓ) * G.propagatorElem ℓ = 1 := by
  apply InternalAlgebra.toMatrix_injective ℓ
  rw [map_mul, map_sub, map_one, InternalAlgebra.toMatrix_genA,
    InternalAlgebra.toMatrix_propagatorElem, propagator]
  simpa using G.one_sub_mul_retardedPropagator ℂ ℓ 1

/-- Exact right Green identity inside `𝒜_int(G, ℓ)`: `G.propagatorElem ℓ * (1 - G.genA ℓ) = 1`. -/
@[simp]
theorem propagatorElem_mul_one_sub_genA [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.propagatorElem ℓ * (1 - G.genA ℓ) = 1 := by
  apply InternalAlgebra.toMatrix_injective ℓ
  rw [map_mul, map_sub, map_one, InternalAlgebra.toMatrix_genA,
    InternalAlgebra.toMatrix_propagatorElem, propagator]
  simpa using G.retardedPropagator_mul_one_sub ℂ ℓ 1

end MatrixBridge

section NormalizedTraceState

variable (G : AcyclicMultigraph.{u})

/-- Underlying `ℂ`-linear functional `X ↦ (n : ℂ)⁻¹ * Tr(X)` on `𝒜_int(G, ℓ)`. -/
noncomputable def normalizedTraceLinearMap {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.InternalAlgebra ℓ →ₗ[ℂ] ℂ where
  toFun x := (n : ℂ)⁻¹ * Matrix.trace (InternalAlgebra.toMatrix ℓ x)
  map_add' x y := by
    rw [map_add, Matrix.trace_add, mul_add]
  map_smul' c x := by
    rw [map_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

/-- The canonical normalized trace state `ω_tr(X) = (1 / n) * Tr(X)` on `𝒜_int(G, ℓ)`. -/
noncomputable def normalizedTraceState {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.InternalAlgebra ℓ →ₚ[ℂ] ℂ where
  toLinearMap := G.normalizedTraceLinearMap ℓ
  monotone' := monotone_of_nonneg_star_mul_self (G.normalizedTraceLinearMap ℓ) fun s ↦ by
    change (0 : ℂ) ≤ (n : ℂ)⁻¹ * Matrix.trace (InternalAlgebra.toMatrix ℓ (star s * s))
    rw [map_mul, map_star, Matrix.star_eq_conjTranspose]
    exact inv_natCast_mul_nonneg_complex (trace_conjTranspose_mul_self_nonneg _)

@[simp]
theorem normalizedTraceState_apply {n : ℕ} (ℓ : Fin n ≃ G.Node) (x : G.InternalAlgebra ℓ) :
    G.normalizedTraceState ℓ x = (n : ℂ)⁻¹ * Matrix.trace (InternalAlgebra.toMatrix ℓ x) :=
  rfl

/-- For every non-empty finite system (`NeZero n`), `normalizedTraceState` is normalized
(`ω_tr 1 = 1`). -/
@[simp]
theorem normalizedTraceState_one {n : ℕ} [NeZero n] (ℓ : Fin n ≃ G.Node) :
    G.normalizedTraceState ℓ 1 = 1 := by
  rw [normalizedTraceState_apply, map_one, Matrix.trace_one, Fintype.card_fin]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact inv_mul_cancel₀ hn

/-- `normalizedTraceState` is tracial on `𝒜_int(G, ℓ)`. -/
theorem normalizedTraceState_tracial {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (x y : G.InternalAlgebra ℓ) :
    G.normalizedTraceState ℓ (x * y) = G.normalizedTraceState ℓ (y * x) := by
  rw [normalizedTraceState_apply, normalizedTraceState_apply, map_mul, map_mul,
    Matrix.trace_mul_comm]

/-- For every non-empty finite system (`NeZero n`), `normalizedTraceState` is faithful. -/
theorem isFaithful_normalizedTraceState {n : ℕ} [NeZero n] (ℓ : Fin n ≃ G.Node) :
    IsFaithful (G.normalizedTraceState ℓ) := by
  intro x hx
  rw [normalizedTraceState_apply, map_mul, map_star, Matrix.star_eq_conjTranspose] at hx
  have hn : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have htr : Matrix.trace ((InternalAlgebra.toMatrix ℓ x)ᴴ * InternalAlgebra.toMatrix ℓ x) = 0 :=
    (mul_eq_zero.mp hx).resolve_left hn
  have hmat : InternalAlgebra.toMatrix ℓ x = 0 :=
    (trace_conjTranspose_mul_self_eq_zero_iff _).mp htr
  exact InternalAlgebra.toMatrix_injective ℓ (by rw [hmat, map_zero])

/-- Gauge invariance of `normalizedTraceState` under `internalAlgebraEquivOfIso`. -/
theorem pullbackPosMap_normalizedTraceState_of_iso {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    pullbackPosMap (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂).toStarAlgHom
        (G₂.normalizedTraceState ℓ₂) =
      G₁.normalizedTraceState ℓ₁ := by
  ext x
  change (n : ℂ)⁻¹ *
      Matrix.trace (InternalAlgebra.toMatrix ℓ₂ (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ x)) =
    (n : ℂ)⁻¹ * Matrix.trace (InternalAlgebra.toMatrix ℓ₁ x)
  rw [trace_toMatrix_internalAlgebraEquivOfIso]

/-- Every non-empty finite bounded system admits a faithful normalized state on `𝒜_int(G, ℓ)`,
so `two_le_rank_gns_of_faithful` is non-vacuously inhabited whenever a channel exists. -/
theorem exists_faithful_state {n : ℕ} [NeZero n] (ℓ : Fin n ≃ G.Node) :
    ∃ ω : G.InternalAlgebra ℓ →ₚ[ℂ] ℂ, ω 1 = 1 ∧ IsFaithful ω :=
  ⟨G.normalizedTraceState ℓ, G.normalizedTraceState_one ℓ, G.isFaithful_normalizedTraceState ℓ⟩

end NormalizedTraceState

section PropagatorDressedState

variable (G : AcyclicMultigraph.{u})

/-- The propagator Gram element `K * Kᴴ ∈ 𝒜_int(G, ℓ)`. -/
noncomputable def propagatorGramElem {n : ℕ} (ℓ : Fin n ≃ G.Node) : G.InternalAlgebra ℓ :=
  G.propagatorElem ℓ * star (G.propagatorElem ℓ)

/-- `K * Kᴴ` is self-adjoint inside `𝒜_int(G, ℓ)`. -/
theorem isSelfAdjoint_propagatorGramElem {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    IsSelfAdjoint (G.propagatorGramElem ℓ) := by
  rw [IsSelfAdjoint, propagatorGramElem, star_mul, star_star]

/-- The trace of `K * Kᴴ` equals the squared Hilbert–Schmidt norm `‖K‖_HS² = propagatorHSSq n A`. -/
theorem trace_propagatorGramElem_eq_hsSq [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    Matrix.trace (InternalAlgebra.toMatrix ℓ (G.propagatorGramElem ℓ)) =
      (propagatorHSSq n (G.adjacencyMatrix ℓ) : ℂ) := by
  rw [propagatorGramElem, map_mul, map_star, InternalAlgebra.toMatrix_propagatorElem,
    Matrix.star_eq_conjTranspose, Matrix.trace, propagatorHSSq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Nat.cast_pow, sq]
  have hentry : G.propagator ℂ ℓ i j =
      (((∑ k ∈ Finset.range n, (G.adjacencyMatrix ℓ) ^ k) i j : ℕ) : ℂ) := by
    rw [propagator_eq_sum_pow, Matrix.sum_apply, Matrix.sum_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [G.toDirectedMultigraph.adjacencyMatrixOver_pow_apply ℂ ℓ k i j,
      G.toDirectedMultigraph.adjacencyMatrix_pow_apply ℓ k i j]
  rw [hentry, star_natCast]

/-- For every non-empty finite acyclic multigraph, `0 < propagatorHSSq n (G.adjacencyMatrix ℓ)`. -/
theorem propagatorHSSq_pos [Finite G.Channel] {n : ℕ} [NeZero n] (ℓ : Fin n ≃ G.Node) :
    0 < propagatorHSSq n (G.adjacencyMatrix ℓ) := by
  have : Nonempty G.Node := ⟨ℓ 0⟩
  have hfin : G.IsFinite := ⟨Finite.of_equiv (Fin n) ℓ, inferInstance⟩
  have hpos := BoundedSystem.propagatorHilbertSchmidtSq_pos (BoundedSystem.ofGraph G) hfin
  unfold BoundedSystem.propagatorHilbertSchmidtSq at hpos
  rwa [BoundedSystem.evalInvariant_ofGraph propagatorHSSq isPermInvariant_propagatorHSSq G hfin ℓ,
    DirectedMultigraph.adjacencyMatrixOver_nat] at hpos

/-- For every non-empty finite acyclic multigraph, `Tr(K * Kᴴ) ≠ 0`. -/
theorem trace_propagatorGramElem_ne_zero [Finite G.Channel] {n : ℕ} [NeZero n]
    (ℓ : Fin n ≃ G.Node) :
    Matrix.trace (InternalAlgebra.toMatrix ℓ (G.propagatorGramElem ℓ)) ≠ 0 := by
  rw [G.trace_propagatorGramElem_eq_hsSq ℓ]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (G.propagatorHSSq_pos ℓ))

/-- Canonical propagator-dressed density operator `ρ_K = (‖K‖_HS²)⁻¹ • (K * Kᴴ) ∈ 𝒜_int(G, ℓ)`. -/
noncomputable def propagatorDensityElem {n : ℕ} (ℓ : Fin n ≃ G.Node) : G.InternalAlgebra ℓ :=
  ((propagatorHSSq n (G.adjacencyMatrix ℓ) : ℂ)⁻¹) • G.propagatorGramElem ℓ

/-- Exact algebraic inverse `ρ_K⁻¹ = ‖K‖_HS² • ((1 - Aᴴ) * (1 - A)) ∈ 𝒜_int(G, ℓ)`. -/
noncomputable def propagatorDensityInvElem {n : ℕ} (ℓ : Fin n ≃ G.Node) : G.InternalAlgebra ℓ :=
  (propagatorHSSq n (G.adjacencyMatrix ℓ) : ℂ) • (star (1 - G.genA ℓ) * (1 - G.genA ℓ))

/-- `ρ_K` is self-adjoint inside `𝒜_int(G, ℓ)`. -/
theorem isSelfAdjoint_propagatorDensityElem {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    IsSelfAdjoint (G.propagatorDensityElem ℓ) := by
  rw [IsSelfAdjoint, propagatorDensityElem, star_smul, star_inv₀, star_natCast,
    (G.isSelfAdjoint_propagatorGramElem ℓ).star_eq]

/-- `ρ_K` has unit matrix trace: `Tr(ρ_K) = 1`. -/
@[simp]
theorem trace_propagatorDensityElem [Finite G.Channel] {n : ℕ} [NeZero n] (ℓ : Fin n ≃ G.Node) :
    Matrix.trace (InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ)) = 1 := by
  rw [propagatorDensityElem, map_smul, Matrix.trace_smul, smul_eq_mul,
    G.trace_propagatorGramElem_eq_hsSq ℓ]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (G.propagatorHSSq_pos ℓ)))

/-- Right inverse identity inside `𝒜_int(G, ℓ)`: `ρ_K * ρ_K⁻¹ = 1`. -/
@[simp]
theorem propagatorDensityElem_mul_inv [Finite G.Channel] {n : ℕ} [NeZero n]
    (ℓ : Fin n ≃ G.Node) :
    G.propagatorDensityElem ℓ * G.propagatorDensityInvElem ℓ = 1 := by
  have hne : (propagatorHSSq n (G.adjacencyMatrix ℓ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (G.propagatorHSSq_pos ℓ))
  have hstar : star (G.propagatorElem ℓ) * star (1 - G.genA ℓ) = 1 := by
    rw [← star_mul, G.one_sub_genA_mul_propagatorElem ℓ, star_one]
  rw [propagatorDensityElem, propagatorDensityInvElem, smul_mul_smul_comm,
    inv_mul_cancel₀ hne, one_smul, propagatorGramElem]
  calc
    G.propagatorElem ℓ * star (G.propagatorElem ℓ) * (star (1 - G.genA ℓ) * (1 - G.genA ℓ))
      = G.propagatorElem ℓ * (star (G.propagatorElem ℓ) * star (1 - G.genA ℓ)) *
          (1 - G.genA ℓ) := by simp only [mul_assoc]
    _ = G.propagatorElem ℓ * (1 - G.genA ℓ) := by rw [hstar, mul_one]
    _ = 1 := G.propagatorElem_mul_one_sub_genA ℓ

/-- Left inverse identity inside `𝒜_int(G, ℓ)`: `ρ_K⁻¹ * ρ_K = 1`. -/
@[simp]
theorem propagatorDensityInvElem_mul [Finite G.Channel] {n : ℕ} [NeZero n]
    (ℓ : Fin n ≃ G.Node) :
    G.propagatorDensityInvElem ℓ * G.propagatorDensityElem ℓ = 1 := by
  have hne : (propagatorHSSq n (G.adjacencyMatrix ℓ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (G.propagatorHSSq_pos ℓ))
  have hstar : star (1 - G.genA ℓ) * star (G.propagatorElem ℓ) = 1 := by
    rw [← star_mul, G.propagatorElem_mul_one_sub_genA ℓ, star_one]
  rw [propagatorDensityElem, propagatorDensityInvElem, smul_mul_smul_comm,
    mul_inv_cancel₀ hne, one_smul, propagatorGramElem]
  calc
    star (1 - G.genA ℓ) * (1 - G.genA ℓ) * (G.propagatorElem ℓ * star (G.propagatorElem ℓ))
      = star (1 - G.genA ℓ) * ((1 - G.genA ℓ) * G.propagatorElem ℓ) *
          star (G.propagatorElem ℓ) := by simp only [mul_assoc]
    _ = star (1 - G.genA ℓ) * star (G.propagatorElem ℓ) := by
          rw [G.one_sub_genA_mul_propagatorElem ℓ, mul_one]
    _ = 1 := hstar

/-- `internalAlgebraEquivOfIso` transports `propagatorGramElem` canonically. -/
@[simp]
theorem internalAlgebraEquivOfIso_propagatorGramElem {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ (G₁.propagatorGramElem ℓ₁) = G₂.propagatorGramElem ℓ₂ := by
  rw [propagatorGramElem, propagatorGramElem, map_mul, map_star, propagatorElem, propagatorElem,
    internalAlgebraEquivOfIso_retardedPropagatorElem]

/-- `internalAlgebraEquivOfIso` transports `propagatorDensityElem` canonically. -/
@[simp]
theorem internalAlgebraEquivOfIso_propagatorDensityElem {G₁ G₂ : AcyclicMultigraph.{u}}
    [Finite G₁.Channel] [Finite G₂.Channel]
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ (G₁.propagatorDensityElem ℓ₁) =
      G₂.propagatorDensityElem ℓ₂ := by
  have hhs : propagatorHSSq n (G₁.adjacencyMatrix ℓ₁) =
      propagatorHSSq n (G₂.adjacencyMatrix ℓ₂) :=
    isPermInvariant_propagatorHSSq.eq_of_permSimilar
      (by simpa using φ.permSimilar_adjacencyMatrixOver ℕ ℓ₁ ℓ₂)
  rw [propagatorDensityElem, propagatorDensityElem, map_smul,
    internalAlgebraEquivOfIso_propagatorGramElem, hhs]

/-- `internalAlgebraEquivOfIso` transports `propagatorDensityInvElem` canonically. -/
@[simp]
theorem internalAlgebraEquivOfIso_propagatorDensityInvElem {G₁ G₂ : AcyclicMultigraph.{u}}
    [Finite G₁.Channel] [Finite G₂.Channel]
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ (G₁.propagatorDensityInvElem ℓ₁) =
      G₂.propagatorDensityInvElem ℓ₂ := by
  have hhs : propagatorHSSq n (G₁.adjacencyMatrix ℓ₁) =
      propagatorHSSq n (G₂.adjacencyMatrix ℓ₂) :=
    isPermInvariant_propagatorHSSq.eq_of_permSimilar
      (by simpa using φ.permSimilar_adjacencyMatrixOver ℕ ℓ₁ ℓ₂)
  rw [propagatorDensityInvElem, propagatorDensityInvElem, map_smul, map_mul, map_star, map_sub,
    map_one, internalAlgebraEquivOfIso_genA, hhs]

/-- Underlying `ℂ`-linear functional `X ↦ Tr(ρ_K * X)` on `𝒜_int(G, ℓ)`. -/
noncomputable def propagatorStateLinearMap {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.InternalAlgebra ℓ →ₗ[ℂ] ℂ where
  toFun x := Matrix.trace (InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ * x))
  map_add' x y := by
    rw [mul_add, map_add, Matrix.trace_add]
  map_smul' c x := by
    rw [mul_smul_comm, map_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]

/-- The canonical propagator-dressed state `ω_K(X) = Tr(ρ_K * X) = Tr(Kᴴ * X * K) / ‖K‖_HS²` on
`𝒜_int(G, ℓ)`. -/
noncomputable def propagatorState {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.InternalAlgebra ℓ →ₚ[ℂ] ℂ where
  toLinearMap := G.propagatorStateLinearMap ℓ
  monotone' := monotone_of_nonneg_star_mul_self (G.propagatorStateLinearMap ℓ) fun s ↦ by
    change (0 : ℂ) ≤
      Matrix.trace (InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ * (star s * s)))
    rw [propagatorDensityElem, smul_mul_assoc, map_smul, Matrix.trace_smul, smul_eq_mul,
      propagatorGramElem]
    set K := InternalAlgebra.toMatrix ℓ (G.propagatorElem ℓ)
    set S := InternalAlgebra.toMatrix ℓ s
    have htr :
        Matrix.trace (InternalAlgebra.toMatrix ℓ
            (G.propagatorElem ℓ * star (G.propagatorElem ℓ) * (star s * s))) =
          Matrix.trace ((S * K)ᴴ * (S * K)) := by
      rw [map_mul, map_mul, map_mul, map_star, map_star, Matrix.star_eq_conjTranspose,
        Matrix.star_eq_conjTranspose]
      calc
        Matrix.trace (K * Kᴴ * (Sᴴ * S))
          = Matrix.trace (K * (Kᴴ * (Sᴴ * S))) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((Kᴴ * (Sᴴ * S)) * K) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Kᴴ * Sᴴ) * (S * K)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((S * K)ᴴ * (S * K)) := by rw [Matrix.conjTranspose_mul]
    rw [htr]
    exact inv_natCast_mul_nonneg_complex (trace_conjTranspose_mul_self_nonneg _)

@[simp]
theorem propagatorState_apply {n : ℕ} (ℓ : Fin n ≃ G.Node) (x : G.InternalAlgebra ℓ) :
    G.propagatorState ℓ x =
      Matrix.trace (InternalAlgebra.toMatrix ℓ (G.propagatorDensityElem ℓ * x)) :=
  rfl

/-- Equivalent dressed form `ω_K(X) = (‖K‖_HS²)⁻¹ * Tr(Kᴴ * X * K)`. -/
theorem propagatorState_eq_dressed_trace {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (x : G.InternalAlgebra ℓ) :
    G.propagatorState ℓ x =
      (propagatorHSSq n (G.adjacencyMatrix ℓ) : ℂ)⁻¹ *
        Matrix.trace ((G.propagator ℂ ℓ)ᴴ * InternalAlgebra.toMatrix ℓ x * G.propagator ℂ ℓ) := by
  rw [propagatorState_apply, propagatorDensityElem, smul_mul_assoc, map_smul, Matrix.trace_smul,
    smul_eq_mul, propagatorGramElem, map_mul, map_mul, map_star,
    InternalAlgebra.toMatrix_propagatorElem, Matrix.star_eq_conjTranspose]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm (G.propagator ℂ ℓ), Matrix.mul_assoc]

/-- Normalization: `ω_K 1 = 1` for every non-empty finite acyclic multigraph. -/
@[simp]
theorem propagatorState_one [Finite G.Channel] {n : ℕ} [NeZero n] (ℓ : Fin n ≃ G.Node) :
    G.propagatorState ℓ 1 = 1 := by
  rw [propagatorState_apply, mul_one, G.trace_propagatorDensityElem ℓ]

/-- Faithfulness: `ω_K` is faithful on `𝒜_int(G, ℓ)` for every non-empty finite acyclic multigraph.
-/
theorem isFaithful_propagatorState [Finite G.Channel] {n : ℕ} [NeZero n] (ℓ : Fin n ≃ G.Node) :
    IsFaithful (G.propagatorState ℓ) := by
  intro x hx
  rw [G.propagatorState_eq_dressed_trace ℓ] at hx
  have hne : (propagatorHSSq n (G.adjacencyMatrix ℓ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (G.propagatorHSSq_pos ℓ)))
  have htr : Matrix.trace
      ((G.propagator ℂ ℓ)ᴴ * InternalAlgebra.toMatrix ℓ (star x * x) * G.propagator ℂ ℓ) = 0 :=
    (mul_eq_zero.mp hx).resolve_left hne
  have htr' : Matrix.trace
      ((InternalAlgebra.toMatrix ℓ x * G.propagator ℂ ℓ)ᴴ *
        (InternalAlgebra.toMatrix ℓ x * G.propagator ℂ ℓ)) = 0 := by
    rw [Matrix.conjTranspose_mul]
    rw [map_mul, map_star, Matrix.star_eq_conjTranspose] at htr
    simpa [Matrix.mul_assoc] using htr
  have hmul0 : InternalAlgebra.toMatrix ℓ x * G.propagator ℂ ℓ = 0 :=
    (trace_conjTranspose_mul_self_eq_zero_iff _).mp htr'
  have hxK : x * G.propagatorElem ℓ = 0 := by
    apply InternalAlgebra.toMatrix_injective ℓ
    rw [map_mul, InternalAlgebra.toMatrix_propagatorElem, hmul0, map_zero]
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * (G.propagatorElem ℓ * (1 - G.genA ℓ)) := by
          rw [G.propagatorElem_mul_one_sub_genA ℓ]
    _ = (x * G.propagatorElem ℓ) * (1 - G.genA ℓ) := by rw [mul_assoc]
    _ = 0 := by rw [hxK, zero_mul]

/-- Gauge invariance of `propagatorState` under `internalAlgebraEquivOfIso`. -/
theorem pullbackPosMap_propagatorState_of_iso {G₁ G₂ : AcyclicMultigraph.{u}}
    [Finite G₁.Channel] [Finite G₂.Channel]
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    pullbackPosMap (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂).toStarAlgHom (G₂.propagatorState ℓ₂) =
      G₁.propagatorState ℓ₁ := by
  ext x
  change Matrix.trace (InternalAlgebra.toMatrix ℓ₂
      (G₂.propagatorDensityElem ℓ₂ * internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ x)) =
    Matrix.trace (InternalAlgebra.toMatrix ℓ₁ (G₁.propagatorDensityElem ℓ₁ * x))
  rw [← internalAlgebraEquivOfIso_propagatorDensityElem φ ℓ₁ ℓ₂, ← map_mul,
    trace_toMatrix_internalAlgebraEquivOfIso]

/-- The propagator-dressed state `ω_K` is tracial on `𝒜_int(G, ℓ)` if and only if `G` has no
channels (`IsEmpty G.Channel`). Equivalently, the presence of even a single directed channel
forces `ω_K` to be strictly non-tracial. -/
theorem isTracial_propagatorState_iff_isEmpty_channel [Finite G.Channel] {n : ℕ} [NeZero n]
    (ℓ : Fin n ≃ G.Node) :
    (∀ x y : G.InternalAlgebra ℓ, G.propagatorState ℓ (x * y) = G.propagatorState ℓ (y * x)) ↔
      IsEmpty G.Channel := by
  constructor
  · intro htr
    set A : G.InternalAlgebra ℓ := G.genA ℓ
    set K : G.InternalAlgebra ℓ := G.propagatorElem ℓ
    set ρ : G.InternalAlgebra ℓ := G.propagatorDensityElem ℓ
    let M : G.InternalAlgebra ℓ := ρ * A - A * ρ
    have hM0 : M = 0 := by
      have hcomm := htr A (star M)
      rw [propagatorState_apply, propagatorState_apply] at hcomm
      have hdiff : Matrix.trace (InternalAlgebra.toMatrix ℓ (M * star M)) = 0 := by
        have h1 : Matrix.trace (InternalAlgebra.toMatrix ℓ (ρ * (A * star M))) =
            Matrix.trace (InternalAlgebra.toMatrix ℓ ((ρ * A) * star M)) := by
          rw [mul_assoc]
        have h2 : Matrix.trace (InternalAlgebra.toMatrix ℓ (ρ * (star M * A))) =
            Matrix.trace (InternalAlgebra.toMatrix ℓ ((A * ρ) * star M)) := by
          rw [← mul_assoc, map_mul, Matrix.trace_mul_comm, ← map_mul, ← mul_assoc]
        have hsub : Matrix.trace (InternalAlgebra.toMatrix ℓ ((ρ * A) * star M)) -
            Matrix.trace (InternalAlgebra.toMatrix ℓ ((A * ρ) * star M)) = 0 := by
          rw [← h1, ← h2, hcomm, sub_self]
        rwa [← Matrix.trace_sub, ← map_sub, ← sub_mul] at hsub
      have hMM : Matrix.trace
          ((InternalAlgebra.toMatrix ℓ M)ᴴ * InternalAlgebra.toMatrix ℓ M) = 0 := by
        rw [Matrix.trace_mul_comm]
        simpa [map_mul, map_star, Matrix.star_eq_conjTranspose] using hdiff
      have hmat0 : InternalAlgebra.toMatrix ℓ M = 0 :=
        (trace_conjTranspose_mul_self_eq_zero_iff _).mp hMM
      exact InternalAlgebra.toMatrix_injective ℓ (by rw [hmat0, map_zero])
    have hρA : Commute ρ A := sub_eq_zero.mp hM0
    have hne : (propagatorHSSq n (G.adjacencyMatrix ℓ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (G.propagatorHSSq_pos ℓ))
    have hKKhA : Commute (K * star K) A := by
      have hscale : (propagatorHSSq n (G.adjacencyMatrix ℓ) : ℂ) • ρ = K * star K := by
        rw [show ρ = ((propagatorHSSq n (G.adjacencyMatrix ℓ) : ℂ)⁻¹) • (K * star K) from rfl,
          smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [← hscale]
      exact hρA.smul_left _
    have hKKhK : Commute (K * star K) K := by
      change Commute (K * star K) (∑ k ∈ Finset.range n, ((1 : ℂ) • A) ^ k)
      refine Commute.sum_right _ _ _ fun k _ ↦ ?_
      rw [one_smul]
      exact hKKhA.pow_right k
    have hKnorm : Commute (star K) K := by
      have heq : K * (star K * K) = K * (K * star K) := by
        rw [← mul_assoc, hKKhK.eq]
      calc
        star K * K = 1 * (star K * K) := (one_mul _).symm
        _ = ((1 - A) * K) * (star K * K) := by rw [G.one_sub_genA_mul_propagatorElem ℓ]
        _ = (1 - A) * (K * (star K * K)) := by rw [mul_assoc]
        _ = (1 - A) * (K * (K * star K)) := by rw [heq]
        _ = ((1 - A) * K) * (K * star K) := by rw [← mul_assoc]
        _ = K * star K := by rw [G.one_sub_genA_mul_propagatorElem ℓ, one_mul]
    have hstar_invL : star K * (1 - star A) = 1 := by
      have h := congrArg star (G.one_sub_genA_mul_propagatorElem ℓ)
      rwa [star_mul, star_sub, star_one] at h
    have hstar_invR : (1 - star A) * star K = 1 := by
      have h := congrArg star (G.propagatorElem_mul_one_sub_genA ℓ)
      rwa [star_mul, star_sub, star_one] at h
    have hprodL : ((1 - A) * (1 - star A)) * (star K * K) = 1 := by
      calc
        ((1 - A) * (1 - star A)) * (star K * K)
          = (1 - A) * ((1 - star A) * star K) * K := by simp only [mul_assoc]
        _ = (1 - A) * K := by rw [hstar_invR, mul_one]
        _ = 1 := G.one_sub_genA_mul_propagatorElem ℓ
    have hprodR : (K * star K) * ((1 - star A) * (1 - A)) = 1 := by
      calc
        (K * star K) * ((1 - star A) * (1 - A))
          = K * (star K * (1 - star A)) * (1 - A) := by simp only [mul_assoc]
        _ = K * (1 - A) := by rw [hstar_invL, mul_one]
        _ = 1 := G.propagatorElem_mul_one_sub_genA ℓ
    have h1sub_comm : (1 - A) * (1 - star A) = (1 - star A) * (1 - A) := by
      calc
        (1 - A) * (1 - star A)
          = ((1 - A) * (1 - star A)) * ((K * star K) * ((1 - star A) * (1 - A))) := by
              rw [hprodR, mul_one]
        _ = (((1 - A) * (1 - star A)) * (star K * K)) * ((1 - star A) * (1 - A)) := by
              rw [← mul_assoc ((1 - A) * (1 - star A)), ← hKnorm.eq]
        _ = (1 - star A) * (1 - A) := by rw [hprodL, one_mul]
    have hAnorm : Commute (star A) A := by
      simp only [sub_mul, mul_sub, one_mul, mul_one] at h1sub_comm
      have hcancel : A * star A = star A * A := by
        have h1 : A * star A = (1 - A - (star A - A * star A)) - 1 + A + star A := by abel
        have h2 : star A * A = (1 - star A - (A - star A * A)) - 1 + A + star A := by abel
        rw [h1, h2, h1sub_comm]
      exact hcancel.symm
    have hA0 : A = 0 := eq_zero_of_commute_star_of_isNilpotent hAnorm (G.isNilpotent_genA ℓ)
    exact (G.genA_eq_zero_iff_isEmpty_channel ℓ).mp hA0
  · intro hEmpty x y
    have hcomm : IsMulCommutative (G.InternalAlgebra ℓ) :=
      (G.isMulCommutative_internalAlgebra_iff_isEmpty_channel ℓ).mpr hEmpty
    rw [hcomm.is_comm.comm x y]

end PropagatorDressedState

end AcyclicMultigraph
