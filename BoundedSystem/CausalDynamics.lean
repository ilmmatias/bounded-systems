module

public import BoundedSystem.Infinite

/-!
This module formalizes the permissive communication constraint of Axiom 4 ("a directed edge permits,
but does not require, communication from its source node to its target node") and derives universal
nilpotency, retarded Green kernels, light-cone propagation, and no-signaling theorems for all
admissible finite dynamics:

* `IsChannelAdmissible G ℓ M` (`M i j = 0` whenever no channel `ℓ i → ℓ j` exists),
  `IsStrictlyCausal G ℓ M` (`M i j = 0` unless `ℓ i < ℓ j`), and the causal incidence algebra
  `IsCausallySupported G ℓ M` (`M i j = 0` unless `ℓ i ≤ ℓ j`), closed under ring operations and
  covariant under node relabelings `M ↦ P(σ)⁻¹ M P(σ)`.
* Channel-weighted adjacency matrices `weightedAdjacency G ℓ w` for arbitrary `w : G.Channel → R`
  (recovering `adjacencyMatrixOver R ℓ` at `w = 1` and `0` at `w = 0`), with automorphism-invariant
  weightings commuting with every graph automorphism `permMat R σ`.
* Order-preserving topological labelings (`exists_causal_topological_labeling`), strict upper
  triangularizability, universal nilpotency (`M ^ n = 0`) and vanishing positive-power traces for
  every strictly causal (in particular every Axiom-4-admissible) operator `M` over any `CommRing R`.
* Universal retarded Green kernel `admissiblePropagator M = ∑ k < n, M ^ k = (1 - M)⁻¹` satisfying
  Dyson equations, the general two-operator first resolvent identity
  `G_{M₁} - G_{M₂} = G_{M₁} * (M₁ - M₂) * G_{M₂}`, `det = 1`, `trace = n`, causal support, and
  spacelike microcausality of `Δ_M = G_M - G_Mᴴ` and `i • Δ_M`.
* Light-cone support propagation (`vecMul_pow_support_subset_kStepFuture`,
  `vecMul_admissiblePropagator_support_subset_causalFuture`) and exact no-signaling theorems:
  perturbations to either initial data or channel weights outside `J⁻(v)` leave all propagated
  amplitudes arriving at `v` strictly invariant.
-/

@[expose] public section

open scoped Matrix Finset

universe u

namespace DirectedMultigraph

section AdmissibleAndWeighted

variable (G : DirectedMultigraph.{u})

/-- A matrix `M` over `R` is 1-step Axiom-4-admissible with respect to labeling `ℓ` if it vanishes
on every node pair `(ℓ i, ℓ j)` with no directed channel `ℓ i → ℓ j`. Channels may still be assigned
weight `0` (permitting, without requiring, communication). -/
def IsChannelAdmissible {R : Type*} [Zero R] {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, IsEmpty (G.ChannelBetween (ℓ i) (ℓ j)) → M i j = 0

theorem isChannelAdmissible_zero {R : Type*} [Zero R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.IsChannelAdmissible ℓ (0 : Matrix (Fin n) (Fin n) R) :=
  fun _ _ _ ↦ rfl

theorem isChannelAdmissible_add {R : Type*} [AddZeroClass R] {n : ℕ} {ℓ : Fin n ≃ G.Node}
    {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : G.IsChannelAdmissible ℓ M₁) (h₂ : G.IsChannelAdmissible ℓ M₂) :
    G.IsChannelAdmissible ℓ (M₁ + M₂) := by
  intro i j hemp
  rw [Matrix.add_apply, h₁ i j hemp, h₂ i j hemp, add_zero]

theorem isChannelAdmissible_neg {R : Type*} [AddGroup R] {n : ℕ} {ℓ : Fin n ≃ G.Node}
    {M : Matrix (Fin n) (Fin n) R} (h : G.IsChannelAdmissible ℓ M) :
    G.IsChannelAdmissible ℓ (-M) := by
  intro i j hemp
  rw [Matrix.neg_apply, h i j hemp, neg_zero]

theorem isChannelAdmissible_smul {R : Type*} [MonoidWithZero R] {n : ℕ} {ℓ : Fin n ≃ G.Node}
    (c : R) {M : Matrix (Fin n) (Fin n) R} (h : G.IsChannelAdmissible ℓ M) :
    G.IsChannelAdmissible ℓ (c • M) := by
  intro i j hemp
  rw [Matrix.smul_apply, h i j hemp, smul_zero]

/-- The unweighted adjacency matrix `adjacencyMatrixOver R ℓ` is always channel-admissible. -/
theorem isChannelAdmissible_adjacencyMatrixOver (R : Type*) [Semiring R] {n : ℕ}
    (ℓ : Fin n ≃ G.Node) :
    G.IsChannelAdmissible ℓ (G.adjacencyMatrixOver R ℓ) := by
  intro i j hemp
  rw [adjacencyMatrixOver_apply, adjacencyMatrix_apply, Nat.card_of_isEmpty, Nat.cast_zero]

/-- Relabeling `ℓ ↦ σ.trans ℓ` conjugates channel-admissible matrices by `permMat R σ`. -/
theorem isChannelAdmissible_relabel {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R}
    (h : G.IsChannelAdmissible ℓ M) (σ : Equiv.Perm (Fin n)) :
    G.IsChannelAdmissible (σ.trans ℓ) (permMat R σ⁻¹ * M * permMat R σ) := by
  intro i j hemp
  rw [permMat_conj_eq_submatrix, Matrix.submatrix_apply]
  exact h (σ i) (σ j) hemp

/-- Channel-weighted adjacency matrix `A(w)_{ij} = ∑_{e : ℓ i → ℓ j} w(e)` for an arbitrary channel
weighting `w : G.Channel → R`. -/
noncomputable def weightedAdjacency {R : Type*} [AddCommMonoid R] [Fintype G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (w : G.Channel → R) : Matrix (Fin n) (Fin n) R :=
  letI := Classical.decEq G.Node
  Matrix.of fun i j ↦ ∑ e : G.Channel, if G.src e = ℓ i ∧ G.tgt e = ℓ j then w e else 0

theorem weightedAdjacency_apply {R : Type*} [AddCommMonoid R] [Fintype G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (w : G.Channel → R) (i j : Fin n) :
    G.weightedAdjacency ℓ w i j =
      letI := Classical.decEq G.Node
      ∑ e : G.Channel, if G.src e = ℓ i ∧ G.tgt e = ℓ j then w e else 0 :=
  rfl

/-- Setting every channel weight to `0` produces the zero matrix (no communication occurs). -/
@[simp]
theorem weightedAdjacency_zero {R : Type*} [AddCommMonoid R] [Fintype G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.weightedAdjacency ℓ (fun _ ↦ (0 : R)) = 0 := by
  classical
  ext i j
  simp [weightedAdjacency_apply]

/-- Setting every channel weight to `1` recovers `adjacencyMatrixOver R ℓ`. -/
@[simp]
theorem weightedAdjacency_one (R : Type*) [Semiring R] [Fintype G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.weightedAdjacency ℓ (fun _ ↦ (1 : R)) = G.adjacencyMatrixOver R ℓ := by
  classical
  ext i j
  rw [weightedAdjacency_apply, adjacencyMatrixOver_apply,
    G.adjacencyMatrix_apply_eq_card_filter ℓ i j]
  simp [Finset.sum_boole]

/-- Every channel-weighted adjacency matrix `A(w)` is Axiom-4-admissible. -/
theorem isChannelAdmissible_weightedAdjacency {R : Type*} [AddCommMonoid R] [Fintype G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (w : G.Channel → R) :
    G.IsChannelAdmissible ℓ (G.weightedAdjacency ℓ w) := by
  classical
  intro i j hemp
  rw [weightedAdjacency_apply]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  split_ifs with h
  · exact (hemp.false ⟨e, h.1, h.2⟩).elim
  · rfl

/-- Under node relabeling `ℓ ↦ σ.trans ℓ`, `weightedAdjacency` transforms covariantly as
`A(w) ↦ P(σ)⁻¹ * A(w) * P(σ)`. -/
theorem weightedAdjacency_relabel {R : Type*} [Semiring R] [Fintype G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (w : G.Channel → R) (σ : Equiv.Perm (Fin n)) :
    G.weightedAdjacency (σ.trans ℓ) w =
      permMat R σ⁻¹ * G.weightedAdjacency ℓ w * permMat R σ := by
  rw [permMat_conj_eq_submatrix]
  ext i j
  rfl

/-- A channel weighting `w : G.Channel → R` respects Axiom 3's structural symmetry if it is
invariant under every multigraph automorphism `φ : G ≅ G`. -/
def IsAutInvariantWeight {R : Type*} (w : G.Channel → R) : Prop :=
  ∀ (φ : Iso G G) (e : G.Channel), w (φ.channelEquiv e) = w e

/-- Every constant channel weighting is automorphism-invariant. -/
theorem isAutInvariantWeight_const {R : Type*} (c : R) :
    G.IsAutInvariantWeight (fun _ ↦ c) :=
  fun _ _ ↦ rfl

/-- Any automorphism-invariant channel weighting yields a weighted adjacency matrix fixed under
conjugation by the permutation matrix of every graph automorphism `φ : G ≅ G`. -/
theorem weightedAdjacency_aut_comm {R : Type*} [Semiring R] [Fintype G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) {w : G.Channel → R} (hw : G.IsAutInvariantWeight w)
    (φ : Iso G G) :
    let σ : Equiv.Perm (Fin n) := (ℓ.trans φ.nodeEquiv.symm).trans ℓ.symm
    permMat R σ⁻¹ * G.weightedAdjacency ℓ w * permMat R σ = G.weightedAdjacency ℓ w := by
  classical
  intro σ
  rw [← G.weightedAdjacency_relabel ℓ w σ]
  ext i j
  rw [weightedAdjacency_apply, weightedAdjacency_apply]
  have hi : (σ.trans ℓ) i = φ.nodeEquiv.symm (ℓ i) := by simp [σ]
  have hj : (σ.trans ℓ) j = φ.nodeEquiv.symm (ℓ j) := by simp [σ]
  rw [hi, hj]
  refine Fintype.sum_equiv φ.channelEquiv _ _ fun e ↦ ?_
  have hcond :
      (G.src e = φ.nodeEquiv.symm (ℓ i) ∧ G.tgt e = φ.nodeEquiv.symm (ℓ j)) ↔
        (G.src (φ.channelEquiv e) = ℓ i ∧ G.tgt (φ.channelEquiv e) = ℓ j) := by
    rw [φ.src_comm, φ.tgt_comm, Equiv.eq_symm_apply, Equiv.eq_symm_apply]
  rw [hw φ e]
  exact if_congr hcond rfl rfl

end AdmissibleAndWeighted

end DirectedMultigraph

namespace AcyclicMultigraph

section CausalIncidenceAlgebra

variable (G : AcyclicMultigraph.{u})

/-- A matrix `M` belongs to the causal incidence algebra of `(G, ℓ)` if `M i j = 0` whenever
`¬ (ℓ i ≤ ℓ j)` in `CausalNode`. -/
def IsCausallySupported {R : Type*} [Zero R] {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, ¬ (G.toCausalNode (ℓ i) ≤ G.toCausalNode (ℓ j)) → M i j = 0

/-- A matrix `M` is strictly causal with respect to `(G, ℓ)` if `M i j = 0` whenever
`¬ (ℓ i < ℓ j)` in `CausalNode`. -/
def IsStrictlyCausal {R : Type*} [Zero R] {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, ¬ (G.toCausalNode (ℓ i) < G.toCausalNode (ℓ j)) → M i j = 0

/-- On an acyclic multigraph, every 1-step Axiom-4-admissible operator is strictly causal. -/
theorem isStrictlyCausal_of_isChannelAdmissible {R : Type*} [Zero R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R}
    (h : G.toDirectedMultigraph.IsChannelAdmissible ℓ M) :
    G.IsStrictlyCausal ℓ M := by
  intro i j hnotlt
  refine h i j ⟨fun e ↦ hnotlt (G.causal_lt_of_channelBetween e)⟩

theorem isCausallySupported_of_isStrictlyCausal {R : Type*} [Zero R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R}
    (h : G.IsStrictlyCausal ℓ M) :
    G.IsCausallySupported ℓ M :=
  fun i j hnotle ↦ h i j (fun hlt ↦ hnotle hlt.le)

theorem isCausallySupported_zero {R : Type*} [Zero R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.IsCausallySupported ℓ (0 : Matrix (Fin n) (Fin n) R) :=
  fun _ _ _ ↦ rfl

theorem isStrictlyCausal_zero {R : Type*} [Zero R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.IsStrictlyCausal ℓ (0 : Matrix (Fin n) (Fin n) R) :=
  fun _ _ _ ↦ rfl

theorem isCausallySupported_one {R : Type*} [Zero R] [One R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.IsCausallySupported ℓ (1 : Matrix (Fin n) (Fin n) R) := by
  intro i j hnotle
  have hij : i ≠ j := by
    rintro rfl
    exact hnotle le_rfl
  exact Matrix.one_apply_ne hij

theorem isCausallySupported_add {R : Type*} [AddZeroClass R] {n : ℕ} {ℓ : Fin n ≃ G.Node}
    {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : G.IsCausallySupported ℓ M₁) (h₂ : G.IsCausallySupported ℓ M₂) :
    G.IsCausallySupported ℓ (M₁ + M₂) := by
  intro i j hnotle
  rw [Matrix.add_apply, h₁ i j hnotle, h₂ i j hnotle, add_zero]

theorem isStrictlyCausal_add {R : Type*} [AddZeroClass R] {n : ℕ} {ℓ : Fin n ≃ G.Node}
    {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : G.IsStrictlyCausal ℓ M₁) (h₂ : G.IsStrictlyCausal ℓ M₂) :
    G.IsStrictlyCausal ℓ (M₁ + M₂) := by
  intro i j hnotlt
  rw [Matrix.add_apply, h₁ i j hnotlt, h₂ i j hnotlt, add_zero]

theorem isStrictlyCausal_sub {R : Type*} [AddGroup R] {n : ℕ} {ℓ : Fin n ≃ G.Node}
    {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : G.IsStrictlyCausal ℓ M₁) (h₂ : G.IsStrictlyCausal ℓ M₂) :
    G.IsStrictlyCausal ℓ (M₁ - M₂) := by
  intro i j hnotlt
  rw [Matrix.sub_apply, h₁ i j hnotlt, h₂ i j hnotlt, sub_zero]

theorem isCausallySupported_smul {R : Type*} [MonoidWithZero R] {n : ℕ} {ℓ : Fin n ≃ G.Node}
    (c : R) {M : Matrix (Fin n) (Fin n) R} (h : G.IsCausallySupported ℓ M) :
    G.IsCausallySupported ℓ (c • M) := by
  intro i j hnotle
  rw [Matrix.smul_apply, h i j hnotle, smul_zero]

theorem isStrictlyCausal_smul {R : Type*} [MonoidWithZero R] {n : ℕ} {ℓ : Fin n ≃ G.Node}
    (c : R) {M : Matrix (Fin n) (Fin n) R} (h : G.IsStrictlyCausal ℓ M) :
    G.IsStrictlyCausal ℓ (c • M) := by
  intro i j hnotlt
  rw [Matrix.smul_apply, h i j hnotlt, smul_zero]

/-- Product of two causally supported operators remains causally supported. -/
theorem isCausallySupported_mul {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : G.IsCausallySupported ℓ M₁) (h₂ : G.IsCausallySupported ℓ M₂) :
    G.IsCausallySupported ℓ (M₁ * M₂) := by
  intro i j hnotle
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : G.toCausalNode (ℓ i) ≤ G.toCausalNode (ℓ k)
  · have hkj : ¬ (G.toCausalNode (ℓ k) ≤ G.toCausalNode (ℓ j)) :=
      fun hle ↦ hnotle (le_trans hik hle)
    rw [h₂ k j hkj, mul_zero]
  · rw [h₁ i k hik, zero_mul]

/-- Product of two strictly causal operators remains strictly causal. -/
theorem isStrictlyCausal_mul {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : G.IsStrictlyCausal ℓ M₁) (h₂ : G.IsStrictlyCausal ℓ M₂) :
    G.IsStrictlyCausal ℓ (M₁ * M₂) := by
  intro i j hnotlt
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : G.toCausalNode (ℓ i) < G.toCausalNode (ℓ k)
  · have hkj : ¬ (G.toCausalNode (ℓ k) < G.toCausalNode (ℓ j)) :=
      fun hlt ↦ hnotlt (lt_trans hik hlt)
    rw [h₂ k j hkj, mul_zero]
  · rw [h₁ i k hik, zero_mul]

/-- Positive powers of a strictly causal operator remain strictly causal. -/
theorem isStrictlyCausal_pow {R : Type*} [Semiring R] {n : ℕ} {ℓ : Fin n ≃ G.Node}
    {M : Matrix (Fin n) (Fin n) R} (h : G.IsStrictlyCausal ℓ M) :
    ∀ {k : ℕ}, 1 ≤ k → G.IsStrictlyCausal ℓ (M ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using h
  | k + 2, _ => by
    rw [pow_succ]
    exact G.isStrictlyCausal_mul (isStrictlyCausal_pow h (by omega)) h

/-- All powers `M ^ k` (`k : ℕ`) of a strictly causal operator are causally supported. -/
theorem isCausallySupported_pow_of_isStrictlyCausal {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (h : G.IsStrictlyCausal ℓ M) :
    ∀ k : ℕ, G.IsCausallySupported ℓ (M ^ k)
  | 0 => by simpa using G.isCausallySupported_one ℓ
  | k + 1 => G.isCausallySupported_of_isStrictlyCausal (G.isStrictlyCausal_pow h (Nat.succ_pos k))

/-- Relabeling covariance of `IsStrictlyCausal`. -/
theorem isStrictlyCausal_relabel {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R}
    (h : G.IsStrictlyCausal ℓ M) (σ : Equiv.Perm (Fin n)) :
    G.IsStrictlyCausal (σ.trans ℓ) (permMat R σ⁻¹ * M * permMat R σ) := by
  intro i j hnotlt
  rw [permMat_conj_eq_submatrix, Matrix.submatrix_apply]
  exact h (σ i) (σ j) hnotlt

/-- Relabeling covariance of `IsCausallySupported`. -/
theorem isCausallySupported_relabel {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R}
    (h : G.IsCausallySupported ℓ M) (σ : Equiv.Perm (Fin n)) :
    G.IsCausallySupported (σ.trans ℓ) (permMat R σ⁻¹ * M * permMat R σ) := by
  intro i j hnotle
  rw [permMat_conj_eq_submatrix, Matrix.submatrix_apply]
  exact h (σ i) (σ j) hnotle

end CausalIncidenceAlgebra

section UniversalNilpotencyAndPropagator

variable (G : AcyclicMultigraph.{u})

/-- Every node-finite acyclic multigraph admits an order-preserving topological labeling
`ℓ : Fin n ≃ G.Node` reflecting the full causal partial order (`ℓ i < ℓ j → i < j`). -/
theorem exists_causal_topological_labeling [Finite G.Node] {n : ℕ} (hn : Nat.card G.Node = n) :
    ∃ ℓ : Fin n ≃ G.Node, ∀ (i j : Fin n),
      G.toCausalNode (ℓ i) < G.toCausalNode (ℓ j) → i < j := by
  have hfinCausal : Finite G.CausalNode := Finite.of_equiv G.Node G.toCausalNode
  have instFintype : Fintype (LinearExtension G.CausalNode) :=
    @Fintype.ofFinite G.CausalNode hfinCausal
  have hcard : @Fintype.card (LinearExtension G.CausalNode) instFintype = n := by
    rw [@Fintype.card_eq_nat_card (LinearExtension G.CausalNode) instFintype]
    change Nat.card G.CausalNode = n
    rw [← Nat.card_congr G.toCausalNode]
    exact hn
  let isoFin : Fin n ≃o LinearExtension G.CausalNode :=
    @Fintype.orderIsoFinOfCardEq (LinearExtension G.CausalNode) _ instFintype n hcard
  let ℓ : Fin n ≃ G.Node := isoFin.toEquiv.trans G.toCausalNode.symm
  refine ⟨ℓ, fun i j hlt ↦ ?_⟩
  have hle : toLinearExtension (G.toCausalNode (ℓ i)) ≤
      toLinearExtension (G.toCausalNode (ℓ j)) :=
    toLinearExtension.monotone hlt.le
  have hne : toLinearExtension (G.toCausalNode (ℓ i)) ≠
      toLinearExtension (G.toCausalNode (ℓ j)) :=
    fun heq ↦ hlt.ne heq
  have hlin : isoFin i < isoFin j := lt_of_le_of_ne hle hne
  exact isoFin.lt_iff_lt.mp hlin

/-- Powers of a strictly upper triangular `n × n` matrix vanish on and below the `k`-th
superdiagonal (`(j : ℕ) < (i : ℕ) + k → (U ^ k) i j = 0`). -/
private theorem strictUpperTriangular_pow_apply_eq_zero {R : Type*} [Semiring R] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) R} (hU : ∀ i j : Fin n, j ≤ i → U i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), (j : ℕ) < (i : ℕ) + k → (U ^ k) i j = 0
  | 0, i, j, hij => by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    rw [pow_zero, Matrix.one_apply_ne hne]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmj : j ≤ m
    · rw [hU m j hmj, mul_zero]
    · have hm : (m : ℕ) < (j : ℕ) := Nat.lt_of_not_ge hmj
      rw [strictUpperTriangular_pow_apply_eq_zero hU k i m (by omega), zero_mul]

/-- Every strictly causal (in particular every Axiom-4-admissible) `n × n` matrix `M` over any
semiring `R` satisfies `M ^ n = 0`. -/
theorem IsStrictlyCausal.pow_card_eq_zero {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    M ^ n = 0 := by
  have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
  have hn : Nat.card G.Node = n := Nat.card_eq_of_equiv_fin ℓ.symm
  obtain ⟨ℓ₀, hℓ₀⟩ := G.exists_causal_topological_labeling hn
  let σ : Equiv.Perm (Fin n) := ℓ₀.trans ℓ.symm
  have hσ : σ.trans ℓ = ℓ₀ := by
    ext i
    simp [σ]
  let U : Matrix (Fin n) (Fin n) R := permMat R σ⁻¹ * M * permMat R σ
  have hU_strict : G.IsStrictlyCausal ℓ₀ U := hσ ▸ G.isStrictlyCausal_relabel hM σ
  have hU_tri : ∀ i j : Fin n, j ≤ i → U i j = 0 := fun i j hji ↦
    hU_strict i j fun hlt ↦ Nat.not_lt.mpr hji (hℓ₀ i j hlt)
  have hUn : U ^ n = 0 := by
    ext i j
    exact strictUpperTriangular_pow_apply_eq_zero hU_tri n i j (by omega)
  have hconj : U ^ n = permMat R σ⁻¹ * M ^ n * permMat R σ := permMat_conj_pow σ M n
  calc
    M ^ n = (permMat R σ * permMat R σ⁻¹) * M ^ n * (permMat R σ * permMat R σ⁻¹) := by
          rw [permMat_mul_inv_self, Matrix.one_mul, Matrix.mul_one]
    _ = permMat R σ * (permMat R σ⁻¹ * M ^ n * permMat R σ) * permMat R σ⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = permMat R σ * U ^ n * permMat R σ⁻¹ := by rw [hconj]
    _ = 0 := by rw [hUn, Matrix.mul_zero, Matrix.zero_mul]

/-- Every strictly causal matrix over any semiring `R` is nilpotent. -/
theorem IsStrictlyCausal.isNilpotent {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    IsNilpotent M :=
  ⟨n, hM.pow_card_eq_zero G⟩

/-- Every channel-weighted adjacency matrix `A(w)` on an acyclic multigraph is nilpotent
(`A(w) ^ n = 0`). -/
theorem weightedAdjacency_pow_card_eq_zero {R : Type*} [Semiring R] [Fintype G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (w : G.Channel → R) :
    (G.toDirectedMultigraph.weightedAdjacency ℓ w) ^ n = 0 :=
  (G.isStrictlyCausal_of_isChannelAdmissible
    (G.toDirectedMultigraph.isChannelAdmissible_weightedAdjacency ℓ w)).pow_card_eq_zero G

/-- Every positive power `M ^ k` (`k ≥ 1`) of a strictly causal operator has zero diagonal and zero
trace. -/
theorem IsStrictlyCausal.trace_pow_eq_zero {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M)
    {k : ℕ} (hk : 1 ≤ k) :
    Matrix.trace (M ^ k) = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply]
  exact G.isStrictlyCausal_pow hM hk i i (lt_irrefl _)

/-- Universal retarded Green kernel `G_M = ∑_{k < n} M ^ k` for an arbitrary `n × n` matrix `M`.
When `M` is strictly causal (in particular for any Axiom-4-admissible operator), this sum
terminates at `k < n` and equals `(1 - M)⁻¹` unconditionally. -/
def admissiblePropagator {R : Type*} [Semiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  ∑ k ∈ Finset.range n, M ^ k

/-- Right Green identity: `G_M * (1 - M) = 1` for every strictly causal `M`. -/
@[simp]
theorem admissiblePropagator_mul_one_sub {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    admissiblePropagator M * (1 - M) = 1 := by
  rw [admissiblePropagator, geom_sum_mul_neg, hM.pow_card_eq_zero G, sub_zero]

/-- Left Green identity: `(1 - M) * G_M = 1` for every strictly causal `M`. -/
@[simp]
theorem one_sub_mul_admissiblePropagator {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    (1 - M) * admissiblePropagator M = 1 := by
  rw [admissiblePropagator, mul_neg_geom_sum, hM.pow_card_eq_zero G, sub_zero]

@[simp]
theorem inv_one_sub_of_isStrictlyCausal {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    (1 - M)⁻¹ = admissiblePropagator M :=
  Matrix.inv_eq_right_inv (G.one_sub_mul_admissiblePropagator hM)

@[simp]
theorem admissiblePropagator_inv {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    (admissiblePropagator M)⁻¹ = 1 - M :=
  Matrix.inv_eq_left_inv (G.one_sub_mul_admissiblePropagator hM)

/-- Left Dyson equation: `G_M = 1 + M * G_M`. -/
theorem admissiblePropagator_dyson_left {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    admissiblePropagator M = 1 + M * admissiblePropagator M := by
  have h := G.one_sub_mul_admissiblePropagator hM
  rwa [sub_mul, one_mul, sub_eq_iff_eq_add] at h

/-- Right Dyson equation: `G_M = 1 + G_M * M`. -/
theorem admissiblePropagator_dyson_right {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    admissiblePropagator M = 1 + admissiblePropagator M * M := by
  have h := G.admissiblePropagator_mul_one_sub hM
  rwa [mul_sub, mul_one, sub_eq_iff_eq_add] at h

/-- General two-operator first resolvent identity:
`G_{M₁} - G_{M₂} = G_{M₁} * (M₁ - M₂) * G_{M₂}` for any two strictly causal operators `M₁, M₂`. -/
theorem admissiblePropagator_sub_admissiblePropagator {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : G.IsStrictlyCausal ℓ M₁) (h₂ : G.IsStrictlyCausal ℓ M₂) :
    admissiblePropagator M₁ - admissiblePropagator M₂ =
      admissiblePropagator M₁ * (M₁ - M₂) * admissiblePropagator M₂ := by
  have hdiff : (1 - M₂) - (1 - M₁) = M₁ - M₂ := by abel
  calc
    admissiblePropagator M₁ - admissiblePropagator M₂
      = admissiblePropagator M₁ * (1 - M₂) * admissiblePropagator M₂ -
          admissiblePropagator M₁ * (1 - M₁) * admissiblePropagator M₂ := by
        rw [Matrix.mul_assoc (admissiblePropagator M₁),
          G.one_sub_mul_admissiblePropagator h₂, Matrix.mul_one,
          G.admissiblePropagator_mul_one_sub h₁, Matrix.one_mul]
    _ = admissiblePropagator M₁ * ((1 - M₂) - (1 - M₁)) * admissiblePropagator M₂ := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = admissiblePropagator M₁ * (M₁ - M₂) * admissiblePropagator M₂ := by rw [hdiff]

/-- Every strictly causal operator yields a causally supported retarded Green kernel `G_M`. -/
theorem isCausallySupported_admissiblePropagator {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    G.IsCausallySupported ℓ (admissiblePropagator M) := by
  intro i j hnotle
  rw [admissiblePropagator, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  exact G.isCausallySupported_pow_of_isStrictlyCausal hM k i j hnotle

/-- Diagonal entries of `admissiblePropagator M` equal `1` for every strictly causal `M`. -/
@[simp]
theorem admissiblePropagator_diag {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M)
    (i : Fin n) :
    admissiblePropagator M i i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.eq_zero_or_pos n |>.elim
    (fun h0 ↦ Fin.elim0 (h0 ▸ i))
    (fun hpos ↦ Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos))
  rw [admissiblePropagator, Finset.sum_range_succ', Matrix.add_apply, pow_zero,
    Matrix.one_apply_eq, Matrix.sum_apply]
  have htail : ∑ k ∈ Finset.range m, (M ^ (k + 1)) i i = 0 :=
    Finset.sum_eq_zero fun k _ ↦ G.isStrictlyCausal_pow hM (Nat.succ_pos k) i i (lt_irrefl _)
  rw [htail, zero_add]

/-- Trace of `admissiblePropagator M` equals `n` for every strictly causal `M`. -/
@[simp]
theorem trace_admissiblePropagator {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    Matrix.trace (admissiblePropagator M) = (n : R) := by
  rw [Matrix.trace]
  simp [G.admissiblePropagator_diag hM]

/-- `det (1 - M) = 1` for every strictly causal operator `M` over any `CommRing R`. -/
@[simp]
theorem det_one_sub_of_isStrictlyCausal {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    (1 - M).det = 1 := by
  have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
  have hn : Nat.card G.Node = n := Nat.card_eq_of_equiv_fin ℓ.symm
  obtain ⟨ℓ₀, hℓ₀⟩ := G.exists_causal_topological_labeling hn
  let σ : Equiv.Perm (Fin n) := ℓ₀.trans ℓ.symm
  have hσ : σ.trans ℓ = ℓ₀ := by
    ext i
    simp [σ]
  let U : Matrix (Fin n) (Fin n) R := permMat R σ⁻¹ * M * permMat R σ
  have hU_strict : G.IsStrictlyCausal ℓ₀ U := hσ ▸ G.isStrictlyCausal_relabel hM σ
  have hut : (1 - U).IsUpperTriangular := by
    intro i j hji
    have hij : i ≠ j := ne_of_gt hji
    have h0 : U i j = 0 := hU_strict i j fun hlt ↦ Nat.not_lt.mpr (le_of_lt hji) (hℓ₀ i j hlt)
    rw [Matrix.sub_apply, Matrix.one_apply_ne hij, h0, sub_zero]
  have hdetU : (1 - U).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hut]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have h0 : U i i = 0 := hU_strict i i (lt_irrefl _)
    rw [Matrix.sub_apply, Matrix.one_apply_eq, h0, sub_zero]
  have hconj : 1 - U = permMat R σ⁻¹ * (1 - M) * permMat R σ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, permMat_inv_mul_self]
  rw [hconj, Matrix.det_mul, Matrix.det_mul] at hdetU
  have hswap : (permMat R σ⁻¹).det * (1 - M).det * (permMat R σ).det = (1 - M).det := by
    rw [mul_comm ((permMat R σ⁻¹).det), mul_assoc, ← Matrix.det_mul, permMat_inv_mul_self,
      Matrix.det_one, mul_one]
  rwa [hswap] at hdetU

/-- `det (admissiblePropagator M) = 1` for every strictly causal operator `M`. -/
@[simp]
theorem det_admissiblePropagator {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M) :
    (admissiblePropagator M).det = 1 := by
  have h := congrArg Matrix.det (G.admissiblePropagator_mul_one_sub hM)
  rwa [Matrix.det_mul, G.det_one_sub_of_isStrictlyCausal hM, mul_one, Matrix.det_one] at h

/-- Causal (Pauli–Jordan) propagator `Δ_M = G_M - G_Mᴴ` of any matrix `M` over a `StarRing`. -/
def admissibleCausalPropagator {R : Type*} [Ring R] [StarRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  admissiblePropagator M - (admissiblePropagator M)ᴴ

/-- For every strictly causal operator `M`, `Δ_M` vanishes on all causally incomparable (spacelike)
node pairs. -/
theorem admissibleCausalPropagator_eq_zero_of_spacelike {R : Type*} [Ring R] [StarRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M)
    {i j : Fin n} (h : G.CausallyIncomparable (ℓ i) (ℓ j)) :
    admissibleCausalPropagator M i j = 0 := by
  rw [admissibleCausalPropagator, Matrix.sub_apply, Matrix.conjTranspose_apply,
    G.isCausallySupported_admissiblePropagator hM i j h.1,
    G.isCausallySupported_admissiblePropagator hM j i h.2, star_zero, sub_zero]

/-- `i • Δ_M` is Hermitian over `ℂ` for any matrix `M`. -/
theorem isHermitian_I_smul_admissibleCausalPropagator {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (Complex.I • admissibleCausalPropagator M).IsHermitian := by
  have hI : star Complex.I = -Complex.I := by simp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hI, admissibleCausalPropagator,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, ← neg_sub, smul_neg, neg_smul,
    neg_neg]

end UniversalNilpotencyAndPropagator

section CausalConesAndNoSignaling

variable (G : AcyclicMultigraph.{u})

/-- All nodes reachable from `R₀` by a directed walk of exact length `k`. -/
def kStepFuture (k : ℕ) (R₀ : Set G.Node) : Set G.Node :=
  { v | ∃ u ∈ R₀, ∃ p : G.Walk u v, p.length = k }

/-- The causal future `J⁺(R₀) = ⋃ u ∈ R₀, J⁺(u)` of a node region `R₀`. -/
def causalFutureOfSet (R₀ : Set G.Node) : Set G.Node :=
  { v | ∃ u ∈ R₀, G.toCausalNode u ≤ G.toCausalNode v }

/-- Every `k`-step causal future lies inside the full causal future `J⁺(R₀)`. -/
theorem kStepFuture_subset_causalFutureOfSet (k : ℕ) (R₀ : Set G.Node) :
    G.kStepFuture k R₀ ⊆ G.causalFutureOfSet R₀ := by
  rintro v ⟨u, hu, p, _⟩
  exact ⟨u, hu, ⟨p⟩⟩

/-- If `ψ` is supported on `R₀` and `M` is 1-step channel-admissible, then after `k` steps of
forward transport (`ψ ᵥ* M ^ k`), amplitude is supported strictly inside `kStepFuture G k R₀`. -/
theorem vecMul_pow_support_subset_kStepFuture {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R}
    (hM : G.toDirectedMultigraph.IsChannelAdmissible ℓ M)
    {R₀ : Set G.Node} {ψ : Fin n → R} (hψ : ∀ i : Fin n, ℓ i ∉ R₀ → ψ i = 0) :
    ∀ (k : ℕ) (j : Fin n), ℓ j ∉ G.kStepFuture k R₀ → (ψ ᵥ* M ^ k) j = 0
  | 0, j, hj => by
    rw [pow_zero, Matrix.vecMul_one]
    refine hψ j fun hj0 ↦ hj ⟨ℓ j, hj0, .nil, rfl⟩
  | k + 1, j, hj => by
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    change ∑ m : Fin n, (ψ ᵥ* M ^ k) m * M m j = 0
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : ℓ m ∈ G.kStepFuture k R₀
    · rcases hm with ⟨u, hu, p, hp⟩
      have hemp : IsEmpty (G.ChannelBetween (ℓ m) (ℓ j)) :=
        ⟨fun e ↦ hj ⟨u, hu, .cons p e, by simp [hp]⟩⟩
      rw [hM m j hemp, mul_zero]
    · rw [vecMul_pow_support_subset_kStepFuture hM hψ k m hm, zero_mul]

/-- For any strictly causal operator `M` and initial state `ψ` supported on `R₀`, the retarded
propagated state `ψ ᵥ* G_M` vanishes outside `J⁺(R₀)`. -/
theorem vecMul_admissiblePropagator_support_subset_causalFuture {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M)
    {R₀ : Set G.Node} {ψ : Fin n → R} (hψ : ∀ i : Fin n, ℓ i ∉ R₀ → ψ i = 0)
    {j : Fin n} (hj : ℓ j ∉ G.causalFutureOfSet R₀) :
    (ψ ᵥ* admissiblePropagator M) j = 0 := by
  change ∑ i : Fin n, ψ i * admissiblePropagator M i j = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : ℓ i ∈ R₀
  · have hnotle : ¬ (G.toCausalNode (ℓ i) ≤ G.toCausalNode (ℓ j)) :=
      fun hle ↦ hj ⟨ℓ i, hi, hle⟩
    rw [G.isCausallySupported_admissiblePropagator hM i j hnotle, mul_zero]
  · rw [hψ i hi, zero_mul]

/-- If two initial states `ψ₁, ψ₂` agree on the causal past `J⁻(ℓ j)`, then their retarded
evolutions agree identically at `ℓ j` under every strictly causal operator `M`. -/
theorem vecMul_admissiblePropagator_eq_of_eq_on_causalPast {R : Type*} [Semiring R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M : Matrix (Fin n) (Fin n) R} (hM : G.IsStrictlyCausal ℓ M)
    {ψ₁ ψ₂ : Fin n → R} {j : Fin n}
    (hagree : ∀ i : Fin n, ℓ i ∈ G.causalPast (ℓ j) → ψ₁ i = ψ₂ i) :
    (ψ₁ ᵥ* admissiblePropagator M) j = (ψ₂ ᵥ* admissiblePropagator M) j := by
  change ∑ i : Fin n, ψ₁ i * admissiblePropagator M i j =
    ∑ i : Fin n, ψ₂ i * admissiblePropagator M i j
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hle : G.toCausalNode (ℓ i) ≤ G.toCausalNode (ℓ j)
  · rw [hagree i hle]
  · rw [G.isCausallySupported_admissiblePropagator hM i j hle, mul_zero, mul_zero]

/-- If two strictly causal operators `M₁, M₂` agree on all pairs inside the causal past `J⁻(ℓ j)`,
then their retarded Green kernels agree identically on the entire column `j` (perturbations outside
`J⁻(ℓ j)` cannot affect amplitudes arriving at `ℓ j`). -/
theorem admissiblePropagator_col_eq_of_eq_on_causalPast {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : Fin n ≃ G.Node} {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : G.IsStrictlyCausal ℓ M₁) (h₂ : G.IsStrictlyCausal ℓ M₂)
    {j : Fin n}
    (hagree : ∀ a b : Fin n,
      ℓ a ∈ G.causalPast (ℓ j) → ℓ b ∈ G.causalPast (ℓ j) → M₁ a b = M₂ a b)
    (i : Fin n) :
    admissiblePropagator M₁ i j = admissiblePropagator M₂ i j := by
  have hres := congrFun (congrFun (G.admissiblePropagator_sub_admissiblePropagator h₁ h₂) i) j
  rw [Matrix.sub_apply] at hres
  have hzero : (admissiblePropagator M₁ * (M₁ - M₂) * admissiblePropagator M₂) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbj : G.toCausalNode (ℓ b) ≤ G.toCausalNode (ℓ j)
    · rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hab : G.toCausalNode (ℓ a) < G.toCausalNode (ℓ b)
      · have haj : G.toCausalNode (ℓ a) ≤ G.toCausalNode (ℓ j) := le_trans hab.le hbj
        rw [Matrix.sub_apply, hagree a b haj hbj, sub_self, mul_zero, zero_mul]
      · rw [Matrix.sub_apply, h₁ a b hab, h₂ a b hab, sub_self, mul_zero, zero_mul]
    · rw [G.isCausallySupported_admissiblePropagator h₂ b j hbj, mul_zero]
  exact sub_eq_zero.mp (hres.trans hzero)

end CausalConesAndNoSignaling

end AcyclicMultigraph
