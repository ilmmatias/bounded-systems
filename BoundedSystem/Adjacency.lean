module

public import BoundedSystem.System
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
This module formalizes the finite matrix representation of `G = (N, E, s, t)` and its
gauge-like transformation under node relabelings:

* Temporary node labeling `ℓ : Fin n ≃ G.Node` and adjacency matrix
  `A_{ij} = Nat.card (G.ChannelBetween (ℓ i) (ℓ j))` (and scalar extension `adjacencyMatrixOver R`).
* Relabeling covariance `A ↦ P⁻¹ A P` (`adjacencyMatrixOver_relabel` and
  `adjacencyMatrix_relabel_unit`), where `P = permMat R σ` is the permutation matrix of `σ`.
* Two finite representatives with `n` nodes are isomorphic if and only if their adjacency matrices
  are permutation-similar.
* Canonical descent (`System.evalInvariant` / `BoundedSystem.evalInvariant`) of any
  permutation-similarity-invariant quantity to a well-defined property of `B`, plus the
  converse necessity theorem (`permInvariantOnNilpotent_of_labeling_indep`).
* Walk-counting (`(A ^ k)_{ij}` counts walks of length `k`), strict upper-triangularizability under
  topological labelings, nilpotency `A ^ n = 0`, vanishing trace of positive powers, and the exact
  equivalence `G.IsAcyclic ↔ A ^ n = 0 ↔ IsNilpotent A` for finite multigraphs.
-/

@[expose] public section

open scoped Matrix Finset

universe u

section PermutationMatrices

/-- Standard covariant permutation matrix `P(σ)` on `Fin n` over `R`, satisfying
`P(σ)_{i, j} = 1` iff `σ j = i` (bundled in mathlib as `Matrix.permMatrixHom`). -/
def permMat (R : Type*) [NonAssocSemiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.permMatrixHom σ

@[simp]
theorem permMat_one (R : Type*) [NonAssocSemiring R] {n : ℕ} :
    permMat R (1 : Equiv.Perm (Fin n)) = 1 :=
  Matrix.permMatrixHom.map_one

@[simp]
theorem permMat_mul (R : Type*) [NonAssocSemiring R] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMat R (σ * τ) = permMat R σ * permMat R τ :=
  Matrix.permMatrixHom.map_mul σ τ

@[simp]
theorem permMat_transpose (R : Type*) [NonAssocSemiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMat R σ)ᵀ = permMat R σ⁻¹ := by
  simp [permMat, Matrix.permMatrixHom_apply]

@[simp]
theorem permMat_inv_mul_self (R : Type*) [NonAssocSemiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMat R σ⁻¹ * permMat R σ = 1 := by
  rw [← permMat_mul, inv_mul_cancel, permMat_one]

@[simp]
theorem permMat_mul_inv_self (R : Type*) [NonAssocSemiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMat R σ * permMat R σ⁻¹ = 1 := by
  rw [← permMat_mul, mul_inv_cancel, permMat_one]

/-- `permMat` lifted to the unit group `(Matrix (Fin n) (Fin n) R)ˣ` over any semiring `R`
(including `ℕ`, where additive inverses do not exist). -/
def permMatUnit (R : Type*) [Semiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := permMat R σ
  inv := permMat R σ⁻¹
  val_inv := permMat_mul_inv_self R σ
  inv_val := permMat_inv_mul_self R σ

@[simp]
theorem val_permMatUnit (R : Type*) [Semiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatUnit R σ).val = permMat R σ :=
  rfl

@[simp]
theorem val_inv_permMatUnit (R : Type*) [Semiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((permMatUnit R σ)⁻¹).val = permMat R σ⁻¹ :=
  rfl

/-- Over a commutative ring `R`, the matrix inverse `(permMat R σ)⁻¹` equals `permMat R σ⁻¹`. -/
@[simp]
theorem permMat_inv (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMat R σ)⁻¹ = permMat R σ⁻¹ :=
  Matrix.inv_eq_left_inv (permMat_inv_mul_self R σ)

/-- Conjugating any matrix `M` by `permMat R σ` reindexes both rows and columns by `σ`:
`(P(σ)⁻¹ M P(σ))_{i, j} = M_{σ i, σ j}`. -/
theorem permMat_conj_eq_submatrix {R : Type*} [Semiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    permMat R σ⁻¹ * M * permMat R σ = M.submatrix σ σ := by
  simp only [permMat, Matrix.permMatrixHom_apply, inv_inv, Equiv.Perm.permMatrix]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Equiv.Perm.inv_def]

/-- Two `n × n` matrices over a semiring `R` are permutation-similar if `M₂ = P⁻¹ M₁ P` for some
permutation matrix `P`. -/
def PermSimilar {R : Type*} [Semiring R] {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    M₂ = ((permMatUnit R σ)⁻¹).val * M₁ * (permMatUnit R σ).val

/-- Over a commutative ring `R`, `PermSimilar M₁ M₂` is equivalent to `M₂ = P⁻¹ * M₁ * P` written
with the standard matrix inverse `P⁻¹`. -/
theorem permSimilar_iff_inv_mul {R : Type*} [CommRing R] {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    PermSimilar M₁ M₂ ↔ ∃ σ : Equiv.Perm (Fin n), M₂ = (permMat R σ)⁻¹ * M₁ * permMat R σ := by
  simp [PermSimilar]

theorem PermSimilar.refl {R : Type*} [Semiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    PermSimilar M M :=
  ⟨1, by simp⟩

theorem PermSimilar.symm {R : Type*} [Semiring R] {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h : PermSimilar M₁ M₂) : PermSimilar M₂ M₁ := by
  rcases h with ⟨σ, rfl⟩
  refine ⟨σ⁻¹, ?_⟩
  simp only [val_inv_permMatUnit, val_permMatUnit, inv_inv]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permMat_mul_inv_self, Matrix.one_mul,
    Matrix.mul_assoc, permMat_mul_inv_self, Matrix.mul_one]

theorem PermSimilar.trans {R : Type*} [Semiring R] {n : ℕ}
    {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) R}
    (h₁₂ : PermSimilar M₁ M₂) (h₂₃ : PermSimilar M₂ M₃) : PermSimilar M₁ M₃ := by
  rcases h₁₂ with ⟨σ, rfl⟩
  rcases h₂₃ with ⟨τ, rfl⟩
  refine ⟨σ * τ, ?_⟩
  simp only [val_inv_permMatUnit, val_permMatUnit, _root_.mul_inv_rev, permMat_mul]
  simp only [Matrix.mul_assoc]

end PermutationMatrices

namespace DirectedMultigraph

variable (G : DirectedMultigraph.{u})

/-- Transport `G.ChannelBetween` across endpoint equalities. -/
def channelBetweenCongr {u₁ u₂ v₁ v₂ : G.Node} (hu : u₁ = u₂) (hv : v₁ = v₂) :
    G.ChannelBetween u₁ v₁ ≃ G.ChannelBetween u₂ v₂ where
  toFun c := ⟨c.1, c.2.1.trans hu, c.2.2.trans hv⟩
  invFun c := ⟨c.1, c.2.1.trans hu.symm, c.2.2.trans hv.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `ℕ`-valued adjacency matrix of `G` with respect to a temporary node labeling
`ℓ : Fin n ≃ G.Node`, with entries `A_{ij} = Nat.card (G.ChannelBetween (ℓ i) (ℓ j))`. -/
noncomputable def adjacencyMatrix {n : ℕ} (ℓ : Fin n ≃ G.Node) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ Nat.card (G.ChannelBetween (ℓ i) (ℓ j))

@[simp]
theorem adjacencyMatrix_apply {n : ℕ} (ℓ : Fin n ≃ G.Node) (i j : Fin n) :
    G.adjacencyMatrix ℓ i j = Nat.card (G.ChannelBetween (ℓ i) (ℓ j)) :=
  rfl

/-- Explicit `Finset` filter formula for `A_{ij}` when `G.Channel` is a `Fintype` and `G.Node` has
decidable equality `A_{ij} = #{e : G.Channel | G.src e = ℓ i ∧ G.tgt e = ℓ j}`. -/
theorem adjacencyMatrix_apply_eq_card_filter [Fintype G.Channel] [DecidableEq G.Node]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (i j : Fin n) :
    G.adjacencyMatrix ℓ i j =
      #{e : G.Channel | G.src e = ℓ i ∧ G.tgt e = ℓ j} := by
  rw [adjacencyMatrix_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Scalar extension of `G.adjacencyMatrix ℓ` to any semiring `R` (e.g., `ℤ`, `ℝ`, `ℂ`). -/
noncomputable def adjacencyMatrixOver (R : Type*) [Semiring R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    Matrix (Fin n) (Fin n) R :=
  (G.adjacencyMatrix ℓ).map Nat.cast

@[simp]
theorem adjacencyMatrixOver_apply (R : Type*) [Semiring R] {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (i j : Fin n) :
    G.adjacencyMatrixOver R ℓ i j = (G.adjacencyMatrix ℓ i j : R) :=
  rfl

@[simp]
theorem adjacencyMatrixOver_nat {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.adjacencyMatrixOver ℕ ℓ = G.adjacencyMatrix ℓ := by
  ext i j
  simp

/-- Relabeling nodes by `σ : Perm (Fin n)` transforms the adjacency matrix over any semiring `R` by
`A ↦ P(σ)⁻¹ A P(σ)`. -/
theorem adjacencyMatrixOver_relabel_unit (R : Type*) [Semiring R] {n : ℕ}
    (ℓ : Fin n ≃ G.Node) (σ : Equiv.Perm (Fin n)) :
    G.adjacencyMatrixOver R (σ.trans ℓ) =
      ((permMatUnit R σ)⁻¹).val * G.adjacencyMatrixOver R ℓ * (permMatUnit R σ).val := by
  rw [val_inv_permMatUnit, val_permMatUnit, permMat_conj_eq_submatrix]
  ext i j
  rfl

/-- Relabeling nodes by `σ` sends `A` to `P(σ)⁻¹ A P(σ)`. -/
theorem adjacencyMatrix_relabel_unit {n : ℕ} (ℓ : Fin n ≃ G.Node) (σ : Equiv.Perm (Fin n)) :
    G.adjacencyMatrix (σ.trans ℓ) =
      ((permMatUnit ℕ σ)⁻¹).val * G.adjacencyMatrix ℓ * (permMatUnit ℕ σ).val := by
  simpa using G.adjacencyMatrixOver_relabel_unit ℕ ℓ σ

/-- Over any commutative ring `R` (such as `ℤ`, `ℝ`, or `ℂ`), relabeling by `σ` sends `A` to
`(permMat R σ)⁻¹ * A * permMat R σ`. -/
theorem adjacencyMatrixOver_relabel (R : Type*) [CommRing R] {n : ℕ}
    (ℓ : Fin n ≃ G.Node) (σ : Equiv.Perm (Fin n)) :
    G.adjacencyMatrixOver R (σ.trans ℓ) =
      (permMat R σ)⁻¹ * G.adjacencyMatrixOver R ℓ * permMat R σ := by
  rw [permMat_inv]
  exact G.adjacencyMatrixOver_relabel_unit R ℓ σ

/-- Isomorphic multigraphs have permutation-similar adjacency matrices over any semiring `R` for any
choice of temporary node labelings. -/
theorem Iso.permSimilar_adjacencyMatrixOver {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂)
    (R : Type*) [Semiring R] {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    PermSimilar (G₁.adjacencyMatrixOver R ℓ₁) (G₂.adjacencyMatrixOver R ℓ₂) := by
  let σ : Equiv.Perm (Fin n) := (ℓ₂.trans φ.nodeEquiv.symm).trans ℓ₁.symm
  refine ⟨σ, ?_⟩
  rw [← G₁.adjacencyMatrixOver_relabel_unit R ℓ₁ σ]
  ext i j
  simp only [adjacencyMatrixOver_apply, adjacencyMatrix_apply]
  congr 1
  have hi : φ.nodeEquiv ((σ.trans ℓ₁) i) = ℓ₂ i := by simp [σ]
  have hj : φ.nodeEquiv ((σ.trans ℓ₁) j) = ℓ₂ j := by simp [σ]
  have e :
      G₁.ChannelBetween ((σ.trans ℓ₁) i) ((σ.trans ℓ₁) j) ≃
        G₂.ChannelBetween (ℓ₂ i) (ℓ₂ j) :=
    (φ.channelBetweenEquiv ((σ.trans ℓ₁) i) ((σ.trans ℓ₁) j)).trans
      (G₂.channelBetweenCongr hi hj)
  exact (Nat.card_congr e).symm

/-- Two channel-finite directed multigraphs with `n`-node labelings `ℓ₁` and `ℓ₂` are isomorphic if
and only if their `ℕ`-valued adjacency matrices are permutation-similar. -/
theorem iso_iff_permSimilar_adjacencyMatrix {G₁ G₂ : DirectedMultigraph.{u}}
    [Finite G₁.Channel] [Finite G₂.Channel]
    {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    Nonempty (Iso G₁ G₂) ↔ PermSimilar (G₁.adjacencyMatrix ℓ₁) (G₂.adjacencyMatrix ℓ₂) := by
  constructor
  · rintro ⟨φ⟩
    simpa using φ.permSimilar_adjacencyMatrixOver ℕ ℓ₁ ℓ₂
  · rintro ⟨σ, hsim⟩
    rw [← G₁.adjacencyMatrix_relabel_unit ℓ₁ σ] at hsim
    let ℓ₁' : Fin n ≃ G₁.Node := σ.trans ℓ₁
    let nodeEquiv : G₁.Node ≃ G₂.Node := ℓ₁'.symm.trans ℓ₂
    have hcard : ∀ u v : G₁.Node,
        Nat.card (G₁.ChannelBetween u v) =
          Nat.card (G₂.ChannelBetween (nodeEquiv u) (nodeEquiv v)) := by
      intro u v
      obtain ⟨i, rfl⟩ := ℓ₁'.surjective u
      obtain ⟨j, rfl⟩ := ℓ₁'.surjective v
      have hmat := congrFun (congrFun hsim i) j
      simp only [adjacencyMatrix_apply] at hmat
      simpa [nodeEquiv, ℓ₁'] using hmat.symm
    have hfib : ∀ p : G₁.Node × G₁.Node,
        G₁.ChannelBetween p.1 p.2 ≃
          G₂.ChannelBetween (nodeEquiv p.1) (nodeEquiv p.2) := by
      intro p
      let i₁ : Fintype (G₁.ChannelBetween p.1 p.2) := Fintype.ofFinite _
      let i₂ : Fintype (G₂.ChannelBetween (nodeEquiv p.1) (nodeEquiv p.2)) := Fintype.ofFinite _
      apply @Fintype.equivOfCardEq _ _ i₁ i₂
      rw [@Fintype.card_eq_nat_card _ i₁, @Fintype.card_eq_nat_card _ i₂]
      exact hcard p.1 p.2
    let sigEquiv :
        (Σ p : G₁.Node × G₁.Node, G₁.ChannelBetween p.1 p.2) ≃
          (Σ q : G₂.Node × G₂.Node, G₂.ChannelBetween q.1 q.2) :=
      Equiv.sigmaCongr (nodeEquiv.prodCongr nodeEquiv) hfib
    let channelEquiv : G₁.Channel ≃ G₂.Channel :=
      (G₁.channelEquivSigma.trans sigEquiv).trans G₂.channelEquivSigma.symm
    refine ⟨{
      nodeEquiv := nodeEquiv
      channelEquiv := channelEquiv
      src_comm := fun e ↦ ((hfib (G₁.src e, G₁.tgt e)) ⟨e, rfl, rfl⟩).2.1
      tgt_comm := fun e ↦ ((hfib (G₁.src e, G₁.tgt e)) ⟨e, rfl, rfl⟩).2.2 }⟩

/-- For any channel-finite directed multigraph `G`, the `(i, j)` entry of
`(G.adjacencyMatrix ℓ) ^ k` equals the number of directed walks of length `k` from
`ℓ i` to `ℓ j`. -/
theorem adjacencyMatrix_pow_apply [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (k : ℕ) (i j : Fin n) :
    ((G.adjacencyMatrix ℓ) ^ k) i j = Nat.card (G.WalkOfLength k (ℓ i) (ℓ j)) := by
  have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.card_congr (G.walkOfLengthZeroEquiv (ℓ i) (ℓ j))]
    by_cases h : i = j
    · subst h
      have : Nonempty (PLift (ℓ i = ℓ i)) := ⟨⟨rfl⟩⟩
      simp
    · have : IsEmpty (PLift (ℓ i = ℓ j)) := ⟨fun ⟨heq⟩ ↦ h (ℓ.injective heq)⟩
      simp [h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Nat.card_congr (G.walkOfLengthSuccEquiv k (ℓ i) (ℓ j))]
    let reidx :
        (Σ m : Fin n, G.WalkOfLength k (ℓ i) (ℓ m) × G.ChannelBetween (ℓ m) (ℓ j)) ≃
          (Σ v : G.Node, G.WalkOfLength k (ℓ i) v × G.ChannelBetween v (ℓ j)) :=
      @Equiv.sigmaCongrLeft (Fin n) G.Node
        (fun v ↦ G.WalkOfLength k (ℓ i) v × G.ChannelBetween v (ℓ j)) ℓ
    rw [← Nat.card_congr reidx, Nat.card_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.card_prod, ih i m, adjacencyMatrix_apply]

/-- Over any semiring `R`, `((G.adjacencyMatrixOver R ℓ) ^ k) i j` casts the count of length-`k`
walks from `ℓ i` to `ℓ j`. -/
theorem adjacencyMatrixOver_pow_apply (R : Type*) [Semiring R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (k : ℕ) (i j : Fin n) :
    ((G.adjacencyMatrixOver R ℓ) ^ k) i j =
      (Nat.card (G.WalkOfLength k (ℓ i) (ℓ j)) : R) := by
  rw [← G.adjacencyMatrix_pow_apply ℓ k i j]
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.cast_mul, ih i m, adjacencyMatrixOver_apply]

end DirectedMultigraph

namespace AcyclicMultigraph

variable (G : AcyclicMultigraph.{u})

/-- Every node-finite acyclic multigraph admits a topological labeling `ℓ : Fin n ≃ G.Node` under
which its adjacency matrix is strictly upper triangular (`j ≤ i → A_{ij} = 0`). -/
theorem exists_strictUpperTriangular_labeling [Finite G.Node] {n : ℕ}
    (hn : Nat.card G.Node = n) :
    ∃ ℓ : Fin n ≃ G.Node, ∀ i j : Fin n, j ≤ i → G.adjacencyMatrix ℓ i j = 0 := by
  obtain ⟨ℓ, hℓ⟩ := G.exists_topological_labeling hn
  refine ⟨ℓ, fun i j hji ↦ ?_⟩
  rw [DirectedMultigraph.adjacencyMatrix_apply]
  have : IsEmpty (G.ChannelBetween (ℓ i) (ℓ j)) :=
    ⟨fun e ↦ Nat.not_lt.mpr hji (hℓ i j ⟨e⟩)⟩
  exact Nat.card_of_isEmpty

/-- Acyclicity implies that all diagonal entries of `G.adjacencyMatrix ℓ` vanish. -/
@[simp]
theorem adjacencyMatrix_diag_eq_zero {n : ℕ} (ℓ : Fin n ≃ G.Node) (i : Fin n) :
    G.adjacencyMatrix ℓ i i = 0 := by
  rw [DirectedMultigraph.adjacencyMatrix_apply]
  have : IsEmpty (G.ChannelBetween (ℓ i) (ℓ i)) := G.acyclic.isEmpty_channelBetween_self (ℓ i)
  exact Nat.card_of_isEmpty

/-- For any channel-finite acyclic multigraph `G` with `n` nodes,
`(G.adjacencyMatrix ℓ) ^ n = 0`. -/
theorem adjacencyMatrix_pow_card_eq_zero [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    (G.adjacencyMatrix ℓ) ^ n = 0 := by
  have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
  have hn : Nat.card G.Node = n := Nat.card_eq_of_equiv_fin ℓ.symm
  ext i j
  rw [G.toDirectedMultigraph.adjacencyMatrix_pow_apply ℓ n i j, Matrix.zero_apply]
  have : IsEmpty (G.WalkOfLength n (ℓ i) (ℓ j)) :=
    G.isEmpty_walkOfLength_of_ge (le_of_eq hn) (ℓ i) (ℓ j)
  exact Nat.card_of_isEmpty

/-- Over any semiring `R`, `(G.adjacencyMatrixOver R ℓ) ^ n = 0`. -/
theorem adjacencyMatrixOver_pow_card_eq_zero (R : Type*) [Semiring R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    (G.adjacencyMatrixOver R ℓ) ^ n = 0 := by
  have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
  have hn : Nat.card G.Node = n := Nat.card_eq_of_equiv_fin ℓ.symm
  ext i j
  rw [G.toDirectedMultigraph.adjacencyMatrixOver_pow_apply R ℓ n i j, Matrix.zero_apply]
  have : IsEmpty (G.WalkOfLength n (ℓ i) (ℓ j)) :=
    G.isEmpty_walkOfLength_of_ge (le_of_eq hn) (ℓ i) (ℓ j)
  simp

/-- The adjacency matrix of a finite acyclic multigraph over any semiring `R` is nilpotent. -/
theorem isNilpotent_adjacencyMatrixOver (R : Type*) [Semiring R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    IsNilpotent (G.adjacencyMatrixOver R ℓ) :=
  ⟨n, G.adjacencyMatrixOver_pow_card_eq_zero R ℓ⟩

/-- Every positive power `A ^ k` (`k ≥ 1`) of the adjacency matrix of a channel-finite acyclic
multigraph has vanishing diagonal and vanishing trace over any semiring `R`. -/
theorem trace_adjacencyMatrixOver_pow_eq_zero (R : Type*) [Semiring R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.trace ((G.adjacencyMatrixOver R ℓ) ^ k) = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, G.toDirectedMultigraph.adjacencyMatrixOver_pow_apply R ℓ k i i]
  have : IsEmpty (G.WalkOfLength k (ℓ i) (ℓ i)) :=
    ⟨fun ⟨p, hp⟩ ↦ by
      have h0 := G.acyclic (ℓ i) p
      omega⟩
  simp

end AcyclicMultigraph

namespace DirectedMultigraph

/-- Builder for the `t`-fold iteration of a closed walk `p : G.Walk u u`. -/
private def iterateClosedWalk {G : DirectedMultigraph.{u}} {u : G.Node} (p : G.Walk u u) :
    ℕ → G.Walk u u
  | 0 => .nil
  | t + 1 => (iterateClosedWalk p t).comp p

private theorem length_iterateClosedWalk {G : DirectedMultigraph.{u}} {u : G.Node}
    (p : G.Walk u u) : ∀ t : ℕ, (iterateClosedWalk p t).length = t * p.length
  | 0 => by simp [iterateClosedWalk]
  | t + 1 => by simp [iterateClosedWalk, length_iterateClosedWalk p t, Nat.succ_mul]

/-- A channel-finite directed multigraph with `n` nodes is acyclic if and only if
`(G.adjacencyMatrix ℓ) ^ n = 0` (if and only if `G.adjacencyMatrix ℓ` is nilpotent). -/
theorem isAcyclic_iff_isNilpotent_adjacencyMatrix (G : DirectedMultigraph.{u})
    [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.IsAcyclic ↔ IsNilpotent (G.adjacencyMatrix ℓ) := by
  constructor
  · intro hacyc
    have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
    let G' : AcyclicMultigraph.{u} :=
      ⟨G, hacyc, G.isAcyclic_orbitQuotient_of_isAcyclic_finite hacyc⟩
    exact ⟨n, G'.adjacencyMatrix_pow_card_eq_zero ℓ⟩
  · rintro ⟨m, hm⟩ u p
    obtain ⟨i, rfl⟩ := ℓ.surjective u
    by_contra hlen
    have hp_pos : 0 < p.length := Nat.pos_of_ne_zero hlen
    by_cases hm0 : m = 0
    · subst hm0
      rw [pow_zero] at hm
      have h10 : (1 : Matrix (Fin n) (Fin n) ℕ) i i = (0 : Matrix (Fin n) (Fin n) ℕ) i i :=
        congrFun (congrFun hm i) i
      simp at h10
    · have hge : m ≤ m * p.length := Nat.le_mul_of_pos_right m hp_pos
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
      have hpow_zero : (G.adjacencyMatrix ℓ) ^ (m * p.length) = 0 := by
        rw [hd, pow_add, hm, zero_mul]
      have hw : G.WalkOfLength (m * p.length) (ℓ i) (ℓ i) :=
        ⟨iterateClosedWalk p m, length_iterateClosedWalk p m⟩
      have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
      have hcard_pos : 0 < Nat.card (G.WalkOfLength (m * p.length) (ℓ i) (ℓ i)) :=
        @Nat.card_pos _ ⟨hw⟩ (G.instFiniteWalkOfLength (m * p.length) (ℓ i) (ℓ i))
      have hentry := G.adjacencyMatrix_pow_apply ℓ (m * p.length) i i
      rw [hpow_zero, Matrix.zero_apply] at hentry
      omega

theorem isAcyclic_iff_adjacencyMatrix_pow_eq_zero (G : DirectedMultigraph.{u})
    [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.IsAcyclic ↔ (G.adjacencyMatrix ℓ) ^ n = 0 :=
  ⟨fun h ↦ by
      have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
      exact (⟨G, h, G.isAcyclic_orbitQuotient_of_isAcyclic_finite h⟩ :
        AcyclicMultigraph.{u}).adjacencyMatrix_pow_card_eq_zero ℓ,
   fun h ↦ (G.isAcyclic_iff_isNilpotent_adjacencyMatrix ℓ).mpr ⟨n, h⟩⟩

end DirectedMultigraph

section PermutationInvariants

/-- Reversing all channels transposes the adjacency matrix over any semiring `R`. -/
theorem DirectedMultigraph.adjacencyMatrixOver_op (G : DirectedMultigraph.{u}) (R : Type*)
    [Semiring R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.op.adjacencyMatrixOver R ℓ = (G.adjacencyMatrixOver R ℓ)ᵀ := by
  ext i j
  change (Nat.card (G.op.ChannelBetween (ℓ i) (ℓ j)) : R) =
    (Nat.card (G.ChannelBetween (ℓ j) (ℓ i)) : R)
  congr 1
  exact Nat.card_congr
    { toFun := fun e ↦ ⟨e.1, e.2.2, e.2.1⟩
      invFun := fun e ↦ ⟨e.1, e.2.2, e.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Two `n × n` matrices are related by the `S_n × ℤ₂` gauge group if one is permutation-similar
either to the other or to its transpose. -/
def PermOrTransposeSimilar {R : Type*} [Semiring R] {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) : Prop :=
  PermSimilar M₁ M₂ ∨ PermSimilar M₁ M₂ᵀ

theorem permSimilar_transpose_iff {R : Type*} [CommSemiring R] {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) R} :
    PermSimilar M₁ᵀ M₂ᵀ ↔ PermSimilar M₁ M₂ := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    have h := congrArg Matrix.transpose hσ
    simp only [Matrix.transpose_transpose, Matrix.transpose_mul, permMat_transpose,
      val_inv_permMatUnit, val_permMatUnit, inv_inv, Matrix.mul_assoc] at h
    simpa [val_inv_permMatUnit, val_permMatUnit, Matrix.mul_assoc] using h
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    have h := congrArg Matrix.transpose hσ
    simp only [Matrix.transpose_mul, permMat_transpose, val_inv_permMatUnit, val_permMatUnit,
      inv_inv, Matrix.mul_assoc] at h
    simpa [val_inv_permMatUnit, val_permMatUnit, Matrix.mul_assoc] using h

theorem DirectedMultigraph.nonempty_symIso_iff_permOrTransposeSimilar
    {G₁ G₂ : DirectedMultigraph.{u}} [Finite G₁.Channel] [Finite G₂.Channel] {n : ℕ}
    (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    Nonempty (SymIso G₁ G₂) ↔
      PermOrTransposeSimilar (G₁.adjacencyMatrix ℓ₁) (G₂.adjacencyMatrix ℓ₂) := by
  have h1 := iso_iff_permSimilar_adjacencyMatrix ℓ₁ ℓ₂
  have h2 := iso_iff_permSimilar_adjacencyMatrix (G₁ := G₁) (G₂ := G₂.op) ℓ₁ ℓ₂
  have hop : G₂.op.adjacencyMatrix ℓ₂ = (G₂.adjacencyMatrix ℓ₂)ᵀ := by
    ext i j
    exact Nat.card_congr
      { toFun := fun e ↦ ⟨e.1, e.2.2, e.2.1⟩
        invFun := fun e ↦ ⟨e.1, e.2.2, e.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hop] at h2
  constructor
  · rintro ⟨φ | φ⟩
    · exact Or.inl (h1.mp ⟨φ⟩)
    · exact Or.inr (h2.mp ⟨φ⟩)
  · rintro (h | h)
    · obtain ⟨φ⟩ := h1.mpr h
      exact ⟨Sum.inl φ⟩
    · obtain ⟨φ⟩ := h2.mpr h
      exact ⟨Sum.inr φ⟩

/-- Skew-symmetric adjacency encoding `S = A - Aᵀ` over any ring `R`. -/
noncomputable def DirectedMultigraph.skewAdjacency (G : DirectedMultigraph.{u}) (R : Type*)
    [Ring R] {n : ℕ} (ℓ : Fin n ≃ G.Node) : Matrix (Fin n) (Fin n) R :=
  G.adjacencyMatrixOver R ℓ - (G.adjacencyMatrixOver R ℓ)ᵀ

/-- On `S = A - Aᵀ`, time reversal (`S ↦ Sᵀ`) and charge/sign flip (`S ↦ -S`) coincide. -/
theorem DirectedMultigraph.skewAdjacency_transpose (G : DirectedMultigraph.{u}) (R : Type*)
    [Ring R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    (G.skewAdjacency R ℓ)ᵀ = -G.skewAdjacency R ℓ := by
  simp [skewAdjacency, Matrix.transpose_sub]

/-- Exact `C ∘ T = id` lock on `S = A - Aᵀ`: `-(Sᵀ) = S`. -/
theorem DirectedMultigraph.neg_skewAdjacency_transpose (G : DirectedMultigraph.{u}) (R : Type*)
    [Ring R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    -((G.skewAdjacency R ℓ)ᵀ) = G.skewAdjacency R ℓ := by
  rw [G.skewAdjacency_transpose, neg_neg]

/-- Global edge reversal `G ↦ G.op` acts on `S = A - Aᵀ` as the sign flip `S ↦ -S`. -/
theorem DirectedMultigraph.skewAdjacency_op (G : DirectedMultigraph.{u}) (R : Type*)
    [Ring R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.op.skewAdjacency R ℓ = -G.skewAdjacency R ℓ := by
  rw [skewAdjacency, G.adjacencyMatrixOver_op R ℓ, Matrix.transpose_transpose, skewAdjacency,
    neg_sub]

/-- Predicate stating that a family of matrix quantities `F n : Matrix (Fin n) (Fin n) R → α` is
invariant under the `S_n × ℤ₂` gauge group (permutation similarity `A ↦ P⁻¹ A P` and transposition
`A ↦ Aᵀ`). -/
def IsPermInvariant {R α : Type*} [Semiring R]
    (F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → α) : Prop :=
  (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R),
    F n (((permMatUnit R σ)⁻¹).val * M * (permMatUnit R σ).val) = F n M) ∧
  (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) R), F n Mᵀ = F n M)

theorem IsPermInvariant.eq_of_permSimilar {R α : Type*} [Semiring R]
    {F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → α} (hF : IsPermInvariant F)
    {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) R} (hsim : PermSimilar M₁ M₂) :
    F n M₁ = F n M₂ := by
  rcases hsim with ⟨σ, rfl⟩
  exact (hF.1 n σ M₁).symm

theorem IsPermInvariant.eq_of_permOrTransposeSimilar {R α : Type*} [Semiring R]
    {F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → α} (hF : IsPermInvariant F)
    {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) R} (hsim : PermOrTransposeSimilar M₁ M₂) :
    F n M₁ = F n M₂ := by
  rcases hsim with hsim | hsim
  · exact hF.eq_of_permSimilar hsim
  · exact (hF.eq_of_permSimilar hsim).trans (hF.2 n M₂)

namespace System

/-- Any matrix quantity `F` invariant under permutation similarity defines a canonical,
representative- and labeling-independent property of every finite
`System` `S = [(N, E, s, t)]_≅`. -/
noncomputable def evalInvariant {R α : Type*} [Semiring R]
    (F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → α) (_hF : IsPermInvariant F)
    (S : System.{u}) (hfin : S.IsFinite) : α :=
  let G := Quotient.out S
  have hG : G.IsFinite := by
    have hmk : mk G = S := Quotient.out_eq S
    rwa [← hmk, isFinite_mk] at hfin
  let inst : Fintype G.Node := @Fintype.ofFinite _ hG.1
  let ℓ : Fin (@Fintype.card G.Node inst) ≃ G.Node := (@Fintype.equivFin G.Node inst).symm
  F (@Fintype.card G.Node inst) (G.adjacencyMatrixOver R ℓ)

/-- Evaluating `evalInvariant` on `[G]_≅` agrees with `F n (G.adjacencyMatrixOver R ℓ)` for any
representative `G` and any temporary node labeling `ℓ : Fin n ≃ G.Node`. -/
theorem evalInvariant_mk {R α : Type*} [Semiring R]
    (F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → α) (hF : IsPermInvariant F)
    (G : AcyclicMultigraph.{u}) (hG : G.IsFinite)
    {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    evalInvariant F hF (mk G) hG = F n (G.adjacencyMatrixOver R ℓ) := by
  unfold evalInvariant
  set G₀ := Quotient.out (mk G)
  have ⟨φ⟩ : Nonempty (AcyclicMultigraph.SymIso G₀ G) :=
    Quotient.exact (Quotient.out_eq (mk G))
  have hG₀ : G₀.IsFinite := φ.symm.isFinite_iff.mp hG
  let inst₀ : Fintype G₀.Node := @Fintype.ofFinite _ hG₀.1
  let ℓ₀ : Fin (@Fintype.card G₀.Node inst₀) ≃ G₀.Node :=
    (@Fintype.equivFin G₀.Node inst₀).symm
  have hn : @Fintype.card G₀.Node inst₀ = n := by
    rw [@Fintype.card_eq_nat_card G₀.Node inst₀, Nat.card_congr φ.nodeEquiv,
      Nat.card_eq_of_equiv_fin ℓ.symm]
  subst hn
  rcases φ with φ | φ
  · exact hF.eq_of_permSimilar (φ.permSimilar_adjacencyMatrixOver R ℓ₀ ℓ)
  · have hsim := φ.permSimilar_adjacencyMatrixOver R ℓ₀ ℓ
    rw [G.toDirectedMultigraph.adjacencyMatrixOver_op R ℓ] at hsim
    exact hF.eq_of_permOrTransposeSimilar (Or.inr hsim)

end System

namespace BoundedSystem

/-- Canonical evaluation of any permutation-similarity invariant `F` on a finite
`BoundedSystem` `B = [(N, E, s, t)]_≅`. -/
noncomputable def evalInvariant {R α : Type*} [Semiring R]
    (F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → α) (hF : IsPermInvariant F)
    (B : BoundedSystem.{u}) (hfin : B.IsFinite) : α :=
  B.toSystem.evalInvariant F hF hfin

theorem evalInvariant_ofGraph {R α : Type*} [Semiring R]
    (F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → α) (hF : IsPermInvariant F)
    (G : AcyclicMultigraph.{u}) [Nonempty G.Node] (hG : G.IsFinite)
    {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    evalInvariant F hF (ofGraph G) hG = F n (G.adjacencyMatrixOver R ℓ) :=
  System.evalInvariant_mk F hF G hG ℓ

end BoundedSystem

/-- Construct the canonical finite directed multigraph on `Fin n` realizing any `ℕ`-matrix `M`, with
channel set `Σ p : Fin n × Fin n, Fin (M p.1 p.2)`. -/
def multigraphOfMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : DirectedMultigraph.{0} where
  Node := Fin n
  Channel := Σ p : Fin n × Fin n, Fin (M p.1 p.2)
  src x := x.1.1
  tgt x := x.1.2

/-- Canonical identity labeling `Fin n ≃ (multigraphOfMatrix M).Node`. -/
def multigraphOfMatrixLabeling {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    Fin n ≃ (multigraphOfMatrix M).Node :=
  Equiv.refl (Fin n)

instance instFiniteChannelMultigraphOfMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    Finite (multigraphOfMatrix M).Channel :=
  inferInstanceAs (Finite (Σ p : Fin n × Fin n, Fin (M p.1 p.2)))

@[simp]
theorem adjacencyMatrix_multigraphOfMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    (multigraphOfMatrix M).adjacencyMatrix (multigraphOfMatrixLabeling M) = M := by
  ext i j
  rw [DirectedMultigraph.adjacencyMatrix_apply]
  let e : (multigraphOfMatrix M).ChannelBetween
      (multigraphOfMatrixLabeling M i) (multigraphOfMatrixLabeling M j) ≃ Fin (M i j) :=
    { toFun := fun ⟨⟨⟨_, _⟩, k⟩, ha, hb⟩ ↦ Fin.cast (congrArg₂ M ha hb) k
      invFun := fun k ↦ ⟨⟨(i, j), k⟩, rfl, rfl⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ha, hb⟩ ↦ by
        apply Subtype.ext
        dsimp [multigraphOfMatrix, multigraphOfMatrixLabeling] at ha hb
        cases ha
        cases hb
        rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- Any quantity `F` on `ℕ`-matrices whose value `F n (G.adjacencyMatrix ℓ)` depends only on the
bounded system `[G]_≅` (independent of node labeling `ℓ`) MUST be invariant under permutation
similarity on all nilpotent `ℕ`-matrices (`n ≥ 1`). -/
theorem permInvariantOnNilpotent_of_labeling_indep {α : Type*}
    (F : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℕ → α)
    (hindep : ∀ (G : AcyclicMultigraph.{0}) [Nonempty G.Node] (_ : G.IsFinite)
      {n : ℕ} (ℓ₁ ℓ₂ : Fin n ≃ G.Node),
      F n (G.adjacencyMatrix ℓ₁) = F n (G.adjacencyMatrix ℓ₂))
    {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℕ) (hM : IsNilpotent M)
    (σ : Equiv.Perm (Fin n)) :
    F n (((permMatUnit ℕ σ)⁻¹).val * M * (permMatUnit ℕ σ).val) = F n M := by
  let ℓ₀ := multigraphOfMatrixLabeling M
  have hacyc : (multigraphOfMatrix M).IsAcyclic := by
    rw [(multigraphOfMatrix M).isAcyclic_iff_isNilpotent_adjacencyMatrix ℓ₀,
      adjacencyMatrix_multigraphOfMatrix]
    exact hM
  have : Finite (multigraphOfMatrix M).Node := inferInstanceAs (Finite (Fin n))
  let G : AcyclicMultigraph.{0} :=
    ⟨multigraphOfMatrix M, hacyc,
      (multigraphOfMatrix M).isAcyclic_orbitQuotient_of_isAcyclic_finite hacyc⟩
  have : Nonempty G.Node := inferInstanceAs (Nonempty (Fin n))
  have hfin : G.IsFinite := ⟨inferInstanceAs (Finite (Fin n)), inferInstance⟩
  have hrel := G.toDirectedMultigraph.adjacencyMatrix_relabel_unit ℓ₀ σ
  rw [adjacencyMatrix_multigraphOfMatrix] at hrel
  rw [← hrel, hindep G hfin (σ.trans ℓ₀) ℓ₀, adjacencyMatrix_multigraphOfMatrix]

section SymmetrizedLinkAndFluxGauge

/-- Symmetrized link adjacency matrix `A + Aᵀ` summing `(u, l, v) + (v, l, u)` over each channel
without privileging a direction. -/
noncomputable def DirectedMultigraph.symAdjacency (G : DirectedMultigraph.{u}) (R : Type*)
    [Semiring R] {n : ℕ} (ℓ : Fin n ≃ G.Node) : Matrix (Fin n) (Fin n) R :=
  G.adjacencyMatrixOver R ℓ + (G.adjacencyMatrixOver R ℓ)ᵀ

/-- `A + Aᵀ` is symmetric (`(A + Aᵀ)ᵀ = A + Aᵀ`). -/
theorem DirectedMultigraph.symAdjacency_transpose (G : DirectedMultigraph.{u}) (R : Type*)
    [Semiring R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    (G.symAdjacency R ℓ)ᵀ = G.symAdjacency R ℓ := by
  simp [symAdjacency, Matrix.transpose_add, add_comm]

/-- Global edge reversal `G ↦ G.op` leaves `A + Aᵀ` strictly invariant. -/
theorem DirectedMultigraph.symAdjacency_op (G : DirectedMultigraph.{u}) (R : Type*)
    [Semiring R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.op.symAdjacency R ℓ = G.symAdjacency R ℓ := by
  rw [symAdjacency, G.adjacencyMatrixOver_op R ℓ, Matrix.transpose_transpose, symAdjacency,
    add_comm]

/-- Adding the symmetrized link matrix `A + Aᵀ` and the signed-flux matrix `A - Aᵀ` recovers
`2 • A`. -/
theorem DirectedMultigraph.symAdjacency_add_skewAdjacency (G : DirectedMultigraph.{u}) (R : Type*)
    [Ring R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.symAdjacency R ℓ + G.skewAdjacency R ℓ = (2 : ℕ) • G.adjacencyMatrixOver R ℓ := by
  rw [symAdjacency, skewAdjacency, two_nsmul]
  abel

/-- Full relational-A3 signed-flux similarity (`S_n × ℤ₂ × ℤ₂`): two matrices are equivalent up to
node permutation `P⁻¹ M P`, endpoint reflection `Mᵀ`, and global signed flux flip `-M`
(`+1 ↔ -1`). -/
def SignedFluxSimilar {R : Type*} [Ring R] {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) : Prop :=
  PermOrTransposeSimilar M₁ M₂ ∨ PermOrTransposeSimilar M₁ (-M₂)

/-- Predicate stating that a matrix functional `F` is invariant under the full `S_n × ℤ₂ × ℤ₂`
relational-A3 gauge group: node relabeling `P⁻¹ M P`, reflection `Mᵀ`, and global signed
edge-addition flux flip `-M` (`+1 ↔ -1`). -/
def IsSignedFluxInvariant {R α : Type*} [Ring R]
    (F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → α) : Prop :=
  IsPermInvariant F ∧ ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) R), F n (-M) = F n M

theorem IsSignedFluxInvariant.eq_of_signedFluxSimilar {R α : Type*} [Ring R]
    {F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → α} (hF : IsSignedFluxInvariant F)
    {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) R} (hsim : SignedFluxSimilar M₁ M₂) :
    F n M₁ = F n M₂ := by
  rcases hsim with h | h
  · exact hF.1.eq_of_permOrTransposeSimilar h
  · rw [hF.1.eq_of_permOrTransposeSimilar h, hF.2 n M₂]

/-- Relabeling `G` by `σ` conjugates its signed-flux matrix `S = A - Aᵀ` by `P_σ`. -/
theorem DirectedMultigraph.skewAdjacency_relabel_unit (G : DirectedMultigraph.{u}) (R : Type*)
    [CommRing R] [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) (σ : Equiv.Perm (Fin n)) :
    G.skewAdjacency R (σ.trans ℓ) =
      ((permMatUnit R σ)⁻¹).val * G.skewAdjacency R ℓ * (permMatUnit R σ).val := by
  have hA := G.adjacencyMatrixOver_relabel_unit R ℓ σ
  have hAT : (G.adjacencyMatrixOver R (σ.trans ℓ))ᵀ =
      ((permMatUnit R σ)⁻¹).val * (G.adjacencyMatrixOver R ℓ)ᵀ * (permMatUnit R σ).val := by
    rw [hA]
    simp only [Matrix.transpose_mul, permMat_transpose, val_inv_permMatUnit, val_permMatUnit,
      inv_inv, Matrix.mul_assoc]
  rw [skewAdjacency, hAT, hA, skewAdjacency, Matrix.mul_sub, Matrix.sub_mul]

/-- Any `S_n × ℤ₂` isomorphism `SymIso G₁ G₂` induces a `SignedFluxSimilar` relation between the
signed-flux matrices `S = A - Aᵀ` (locking reflection `T` and flux sign flip `C`). -/
theorem DirectedMultigraph.symIso_imp_signedFluxSimilar_skewAdjacency
    {G₁ G₂ : DirectedMultigraph.{u}} (R : Type*) [CommRing R]
    [Finite G₁.Channel] [Finite G₂.Channel] {n : ℕ}
    (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) (φ : SymIso G₁ G₂) :
    SignedFluxSimilar (G₁.skewAdjacency R ℓ₁) (G₂.skewAdjacency R ℓ₂) := by
  have hdir : ∀ {A B : DirectedMultigraph.{u}} [Finite A.Channel] [Finite B.Channel]
      (ψ : Iso A B) (m₁ : Fin n ≃ A.Node) (m₂ : Fin n ≃ B.Node),
      PermSimilar (A.skewAdjacency R m₁) (B.skewAdjacency R m₂) := by
    intro A B _ _ ψ m₁ m₂
    let σ : Equiv.Perm (Fin n) := (m₁.trans ψ.nodeEquiv).trans m₂.symm
    have hcomp : m₁.trans ψ.nodeEquiv = σ.trans m₂ := by
      ext i
      simp [σ]
    have hmat : A.skewAdjacency R m₁ = B.skewAdjacency R (m₁.trans ψ.nodeEquiv) := by
      rw [skewAdjacency, skewAdjacency]
      have hA : A.adjacencyMatrixOver R m₁ = B.adjacencyMatrixOver R (m₁.trans ψ.nodeEquiv) := by
        ext i j
        simp only [adjacencyMatrixOver_apply, adjacencyMatrix_apply]
        exact congrArg (Nat.cast : ℕ → R) (Nat.card_congr (ψ.channelBetweenEquiv _ _))
      rw [hA]
    exact PermSimilar.symm ⟨σ, by rw [hmat, hcomp, B.skewAdjacency_relabel_unit R m₂ σ]⟩
  rcases φ with ψ | ψ
  · exact Or.inl (Or.inl (hdir ψ ℓ₁ ℓ₂))
  · have h := hdir ψ ℓ₁ ℓ₂
    rw [G₂.skewAdjacency_op R ℓ₂] at h
    exact Or.inr (Or.inl h)

/-- Every `IsSignedFluxInvariant` matrix functional evaluated on `S = A - Aᵀ` is independent of
labeling, endpoint reflection, and global flux sign (`+1 ↔ -1`), hence descends to a well-defined
invariant of finite bounded systems. -/
theorem AcyclicMultigraph.evalSignedFluxInvariant_eq_of_symIso
    {R α : Type*} [CommRing R] {F : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → α}
    (hF : IsSignedFluxInvariant F)
    {G₁ G₂ : AcyclicMultigraph.{u}} [Finite G₁.Channel] [Finite G₂.Channel]
    {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) (φ : SymIso G₁ G₂) :
    F n (G₁.skewAdjacency R ℓ₁) = F n (G₂.skewAdjacency R ℓ₂) :=
  hF.eq_of_signedFluxSimilar
    (DirectedMultigraph.symIso_imp_signedFluxSimilar_skewAdjacency R ℓ₁ ℓ₂ φ)

end SymmetrizedLinkAndFluxGauge

end PermutationInvariants
