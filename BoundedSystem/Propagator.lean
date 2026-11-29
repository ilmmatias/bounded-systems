module

public import BoundedSystem.Adjacency
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
This module derives the propagator theory of finite bounded systems:

* Permutation matrices satisfy `(permMat R σ)ᴴ = permMat R σ⁻¹` (`= (permMat R σ)⁻¹` over
  commutative rings), so node relabeling acts by unitary conjugation preserving matrix
  adjoints (`ᴴ`).
* Because `A ^ n = 0` by acyclicity, `1 - z • A` is unconditionally invertible over any commutative
  ring `R` and any scalar `z : R`, with exact terminating Neumann series
  `G.retardedPropagator R ℓ z = ∑ k ∈ Finset.range n, (z • A) ^ k = (1 - z • A)⁻¹`.
* Left/right Dyson equations `G_ret(z) = 1 + z • (A * G_ret(z)) = 1 + z • (G_ret(z) * A)` and the
  first resolvent `G_ret(z₁) - G_ret(z₂) = (z₁ - z₂) • (G_ret(z₁) * A * G_ret(z₂))`.
* At `z = 1`, `G.propagator R ℓ = (1 - A)⁻¹` has `(i, j)`-entry equal to the total number of
  directed causal walks `ℓ i ⇝ ℓ j`, `det (G_ret(z)) = 1`, `trace (G_ret(z)) = n`, and
  `G₁ ≅ G₂ ↔ PermSimilar K₁ K₂` (via exact inversion `A = 1 - K⁻¹`).
* `G_ret(z)_{ij} = 0` unless `ℓ i ≤ ℓ j` in the causal partial order (`CausalNode`). The causal
  (Pauli–Jordan) propagator `Δ(z) = G_ret(z) - G_ret(z)ᴴ` vanishes on all causally incomparable
  ("spacelike") pairs, `i • Δ(z)` is Hermitian over `ℂ`, and `Δ_ℤ(1)` is an exact signed
  indicator of the causal partial order without destructive interference.
* Total causal history count `totalWalkCount` and squared Hilbert–Schmidt norm
  `propagatorHilbertSchmidtSq` (`≥ |N| ≥ 1`).
-/

@[expose] public section

open scoped Matrix Finset

universe u

section UnitaryPermutationMatrices

/-- Permutation matrices are unitary: their conjugate transpose equals the inverse permutation
matrix `permMat R σ⁻¹`. -/
@[simp]
theorem permMat_conjTranspose (R : Type*) [NonAssocSemiring R] [StarRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (permMat R σ)ᴴ = permMat R σ⁻¹ := by
  simp [permMat, Matrix.permMatrixHom_apply]

@[simp]
theorem conjTranspose_permMat_mul_self (R : Type*) [NonAssocSemiring R] [StarRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (permMat R σ)ᴴ * permMat R σ = 1 := by
  rw [permMat_conjTranspose, permMat_inv_mul_self]

@[simp]
theorem permMat_mul_conjTranspose_self (R : Type*) [NonAssocSemiring R] [StarRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    permMat R σ * (permMat R σ)ᴴ = 1 := by
  rw [permMat_conjTranspose, permMat_mul_inv_self]

/-- Conjugating a matrix power by `permMat R σ` commutes with exponentiation. -/
theorem permMat_conj_pow {R : Type*} [Semiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    ∀ k : ℕ, (permMat R σ⁻¹ * M * permMat R σ) ^ k = permMat R σ⁻¹ * M ^ k * permMat R σ
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, permMat_conj_pow σ M k]
    calc
      permMat R σ⁻¹ * M ^ k * permMat R σ * (permMat R σ⁻¹ * M * permMat R σ)
        = permMat R σ⁻¹ * (M ^ k * (permMat R σ * permMat R σ⁻¹) * M) * permMat R σ := by
          simp only [Matrix.mul_assoc]
      _ = permMat R σ⁻¹ * M ^ (k + 1) * permMat R σ := by
          rw [permMat_mul_inv_self, Matrix.mul_one, pow_succ]

/-- Because entries of `adjacencyMatrixOver R` are natural-number casts, its conjugate transpose
over any `StarRing` coincides with its transpose. -/
@[simp]
theorem DirectedMultigraph.adjacencyMatrixOver_conjTranspose (R : Type*)
    [Semiring R] [StarRing R] (G : DirectedMultigraph.{u}) {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    (G.adjacencyMatrixOver R ℓ)ᴴ = (G.adjacencyMatrixOver R ℓ)ᵀ := by
  ext i j
  simp

theorem DirectedMultigraph.adjacencyMatrixOver_pow_conjTranspose (R : Type*)
    [CommSemiring R] [StarRing R] (G : DirectedMultigraph.{u}) {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    ∀ k : ℕ, ((G.adjacencyMatrixOver R ℓ) ^ k)ᴴ = ((G.adjacencyMatrixOver R ℓ) ^ k)ᵀ
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Matrix.conjTranspose_mul,
      DirectedMultigraph.adjacencyMatrixOver_conjTranspose R G ℓ,
      DirectedMultigraph.adjacencyMatrixOver_pow_conjTranspose R G ℓ k,
      ← Matrix.transpose_mul]

end UnitaryPermutationMatrices

namespace AcyclicMultigraph

variable (G : AcyclicMultigraph.{u})

section WalkEnumeration

/-- Every directed walk in an `n`-node acyclic multigraph has length `< n`, yielding a canonical
bijection with the sigma type of bounded-length walks over `Fin n`. -/
def walkEquivSigmaFin [Finite G.Node] {n : ℕ} (hn : Nat.card G.Node = n) (u v : G.Node) :
    G.Walk u v ≃ Σ k : Fin n, G.WalkOfLength k.1 u v where
  toFun p := ⟨⟨p.length, hn ▸ G.walk_length_lt_card p⟩, ⟨p, rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv
    | ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl

instance instFiniteWalk [Finite G.Node] [Finite G.Channel] (u v : G.Node) :
    Finite (G.Walk u v) :=
  Finite.of_equiv _ (G.walkEquivSigmaFin rfl u v).symm

/-- Total number of directed walks from `u` to `v` equals the sum of length-`k` walk counts for
`0 ≤ k < n`. -/
theorem card_walk_eq_sum_range [Finite G.Node] [Finite G.Channel] {n : ℕ}
    (hn : Nat.card G.Node = n) (u v : G.Node) :
    Nat.card (G.Walk u v) =
      ∑ k ∈ Finset.range n, Nat.card (G.WalkOfLength k u v) := by
  rw [Nat.card_congr (G.walkEquivSigmaFin hn u v), Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦ Nat.card (G.WalkOfLength k u v)) n]

end WalkEnumeration

section RetardedPropagator

/-- `G_ret(z) = ∑_{k=0}^{n-1} (z • A)^k` associated to a representative `G` and node labeling
`ℓ : Fin n ≃ G.Node` over a commutative ring `R`. -/
noncomputable def retardedPropagator (R : Type*) [CommRing R] {n : ℕ}
    (ℓ : Fin n ≃ G.Node) (z : R) : Matrix (Fin n) (Fin n) R :=
  ∑ k ∈ Finset.range n, (z • G.adjacencyMatrixOver R ℓ) ^ k

/-- Parameter-free retarded propagator `K = G_ret(1) = ∑_{k=0}^{n-1} A^k = (1 - A)⁻¹`. -/
noncomputable def propagator (R : Type*) [CommRing R] {n : ℕ}
    (ℓ : Fin n ≃ G.Node) : Matrix (Fin n) (Fin n) R :=
  G.retardedPropagator R ℓ 1

theorem retardedPropagator_eq_sum_smul_pow (R : Type*) [CommRing R] {n : ℕ}
    (ℓ : Fin n ≃ G.Node) (z : R) :
    G.retardedPropagator R ℓ z =
      ∑ k ∈ Finset.range n, z ^ k • (G.adjacencyMatrixOver R ℓ) ^ k := by
  unfold retardedPropagator
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow]

@[simp]
theorem propagator_eq_sum_pow (R : Type*) [CommRing R] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.propagator R ℓ = ∑ k ∈ Finset.range n, (G.adjacencyMatrixOver R ℓ) ^ k := by
  simp [propagator, retardedPropagator]

@[simp]
theorem retardedPropagator_zero_coupling (R : Type*) [CommRing R] {n : ℕ} [NeZero n]
    (ℓ : Fin n ≃ G.Node) :
    G.retardedPropagator R ℓ 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [retardedPropagator, Finset.sum_range_succ']
  simp

theorem smul_adjacencyMatrixOver_pow_card_eq_zero (R : Type*) [CommRing R]
    [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    (z • G.adjacencyMatrixOver R ℓ) ^ n = 0 := by
  rw [smul_pow, G.adjacencyMatrixOver_pow_card_eq_zero R ℓ, smul_zero]

/-- Right Green Identity: `G_ret(z) * (1 - z • A) = 1`. -/
@[simp]
theorem retardedPropagator_mul_one_sub (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    G.retardedPropagator R ℓ z * (1 - z • G.adjacencyMatrixOver R ℓ) = 1 := by
  rw [retardedPropagator, geom_sum_mul_neg,
    G.smul_adjacencyMatrixOver_pow_card_eq_zero R ℓ z, sub_zero]

/-- Left Green Identity: `(1 - z • A) * G_ret(z) = 1`. -/
@[simp]
theorem one_sub_mul_retardedPropagator (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    (1 - z • G.adjacencyMatrixOver R ℓ) * G.retardedPropagator R ℓ z = 1 := by
  rw [retardedPropagator, mul_neg_geom_sum,
    G.smul_adjacencyMatrixOver_pow_card_eq_zero R ℓ z, sub_zero]

/-- Without any norm or smallness assumption on `z`,
`(1 - z • A)⁻¹ = G.retardedPropagator R ℓ z`. -/
@[simp]
theorem inv_one_sub_smul_adjacencyMatrixOver (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    (1 - z • G.adjacencyMatrixOver R ℓ)⁻¹ = G.retardedPropagator R ℓ z :=
  Matrix.inv_eq_right_inv (G.one_sub_mul_retardedPropagator R ℓ z)

/-- At `z = 1`, `(1 - A)⁻¹ = G.propagator R ℓ`. -/
@[simp]
theorem inv_one_sub_adjacencyMatrixOver (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    (1 - G.adjacencyMatrixOver R ℓ)⁻¹ = G.propagator R ℓ := by
  simpa [propagator] using G.inv_one_sub_smul_adjacencyMatrixOver R ℓ 1

/-- Exact inverse of the retarded propagator: `(G_ret(z))⁻¹ = 1 - z • A`. -/
@[simp]
theorem retardedPropagator_inv (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    (G.retardedPropagator R ℓ z)⁻¹ = 1 - z • G.adjacencyMatrixOver R ℓ :=
  Matrix.inv_eq_left_inv (G.one_sub_mul_retardedPropagator R ℓ z)

/-- Exact recovery of the adjacency matrix from the unweighted propagator:
`A = 1 - K⁻¹`. -/
theorem adjacencyMatrixOver_eq_one_sub_propagator_inv (R : Type*) [CommRing R]
    [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.adjacencyMatrixOver R ℓ = 1 - (G.propagator R ℓ)⁻¹ := by
  rw [propagator, G.retardedPropagator_inv R ℓ 1, one_smul, sub_sub_cancel]

/-- Left Dyson Equation: `G_ret(z) = 1 + z • (A * G_ret(z))`. -/
theorem retardedPropagator_dyson_left (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    G.retardedPropagator R ℓ z =
      1 + z • (G.adjacencyMatrixOver R ℓ * G.retardedPropagator R ℓ z) := by
  have h := G.one_sub_mul_retardedPropagator R ℓ z
  rwa [sub_mul, one_mul, smul_mul_assoc, sub_eq_iff_eq_add] at h

/-- Right Dyson Equation: `G_ret(z) = 1 + z • (G_ret(z) * A)`. -/
theorem retardedPropagator_dyson_right (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    G.retardedPropagator R ℓ z =
      1 + z • (G.retardedPropagator R ℓ z * G.adjacencyMatrixOver R ℓ) := by
  have h := G.retardedPropagator_mul_one_sub R ℓ z
  rwa [mul_sub, mul_one, mul_smul_comm, sub_eq_iff_eq_add] at h

/-- First Resolvent Identity: `G_ret(z₁) - G_ret(z₂) = (z₁ - z₂) • (G_ret(z₁) * A * G_ret(z₂))`. -/
theorem retardedPropagator_sub_retardedPropagator (R : Type*) [CommRing R]
    [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) (z₁ z₂ : R) :
    G.retardedPropagator R ℓ z₁ - G.retardedPropagator R ℓ z₂ =
      (z₁ - z₂) •
        (G.retardedPropagator R ℓ z₁ * G.adjacencyMatrixOver R ℓ *
          G.retardedPropagator R ℓ z₂) := by
  set K₁ := G.retardedPropagator R ℓ z₁
  set K₂ := G.retardedPropagator R ℓ z₂
  set A := G.adjacencyMatrixOver R ℓ
  have h1 : K₁ * ((1 - z₂ • A) - (1 - z₁ • A)) * K₂ = K₁ - K₂ := by
    rw [mul_sub, sub_mul, Matrix.mul_assoc K₁ (1 - z₂ • A) K₂,
      G.one_sub_mul_retardedPropagator R ℓ z₂, Matrix.mul_one,
      G.retardedPropagator_mul_one_sub R ℓ z₁, Matrix.one_mul]
  have h2 : (1 - z₂ • A) - (1 - z₁ • A) = (z₁ - z₂) • A := by
    rw [sub_sub_sub_cancel_left, sub_smul]
  rw [← h1, h2, mul_smul_comm, smul_mul_assoc]

end RetardedPropagator

section CausalSupportAndDeterminant

/-- Each `(i, j)`-entry is the generating polynomial in `z` of directed walks from
`ℓ i` to `ℓ j`. -/
theorem retardedPropagator_apply (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) (i j : Fin n) :
    G.retardedPropagator R ℓ z i j =
      ∑ k ∈ Finset.range n, z ^ k * (Nat.card (G.WalkOfLength k (ℓ i) (ℓ j)) : R) := by
  rw [retardedPropagator_eq_sum_smul_pow, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul,
    G.toDirectedMultigraph.adjacencyMatrixOver_pow_apply R ℓ k i j]

/-- The `(i, j)`-entry of the unweighted propagator `K = (1 - A)⁻¹` equals the total number of
directed causal walks from `ℓ i` to `ℓ j`. -/
theorem propagator_apply_eq_card_walk (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (i j : Fin n) :
    G.propagator R ℓ i j = (Nat.card (G.Walk (ℓ i) (ℓ j)) : R) := by
  have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
  have hn : Nat.card G.Node = n := Nat.card_eq_of_equiv_fin ℓ.symm
  rw [propagator, G.retardedPropagator_apply R ℓ 1 i j, G.card_walk_eq_sum_range hn,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, one_mul]

/-- If `ℓ i` does not causally precede or equal `ℓ j` (`¬ (ℓ i ≤ ℓ j)` in `CausalNode`), then
`G_ret(z) i j = 0` for all `z`. -/
theorem retardedPropagator_eq_zero_of_not_causal_le (R : Type*) [CommRing R]
    [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) {i j : Fin n}
    (h : ¬ (G.toCausalNode (ℓ i) ≤ G.toCausalNode (ℓ j))) :
    G.retardedPropagator R ℓ z i j = 0 := by
  rw [G.retardedPropagator_apply R ℓ z i j]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have : IsEmpty (G.WalkOfLength k (ℓ i) (ℓ j)) :=
    ⟨fun ⟨p, _⟩ ↦ h ⟨p⟩⟩
  simp

/-- Diagonal entries of `G_ret(z)` equal `1` for every `z` (no non-trivial closed walks). -/
@[simp]
theorem retardedPropagator_diag (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) (i : Fin n) :
    G.retardedPropagator R ℓ z i i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.eq_zero_or_pos n |>.elim
    (fun h0 ↦ Fin.elim0 (h0 ▸ i))
    (fun hpos ↦ Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos))
  rw [G.retardedPropagator_apply R ℓ z i i, Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range m,
      z ^ (k + 1) * (Nat.card (G.WalkOfLength (k + 1) (ℓ i) (ℓ i)) : R) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have : IsEmpty (G.WalkOfLength (k + 1) (ℓ i) (ℓ i)) :=
      ⟨fun ⟨p, hp⟩ ↦ by
        have h0 := G.acyclic (ℓ i) p
        omega⟩
    simp
  have hzero : Nat.card (G.WalkOfLength 0 (ℓ i) (ℓ i)) = 1 := by
    rw [Nat.card_congr (G.walkOfLengthZeroEquiv (ℓ i) (ℓ i))]
    have : Nonempty (PLift (ℓ i = ℓ i)) := ⟨⟨rfl⟩⟩
    exact Nat.card_unique
  rw [htail, zero_add, pow_zero, one_mul, hzero, Nat.cast_one]

/-- Trace of the retarded propagator over `Fin n` is identically `n` for all `z`. -/
@[simp]
theorem trace_retardedPropagator (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    Matrix.trace (G.retardedPropagator R ℓ z) = (n : R) := by
  rw [Matrix.trace]
  simp

/-- Under a topological labeling, `1 - z • A` is upper triangular with `1`s on the diagonal, and for
any labeling `ℓ`, `det (1 - z • A) = 1`. -/
@[simp]
theorem det_one_sub_smul_adjacencyMatrixOver (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    (1 - z • G.adjacencyMatrixOver R ℓ).det = 1 := by
  have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
  have hn : Nat.card G.Node = n := Nat.card_eq_of_equiv_fin ℓ.symm
  obtain ⟨ℓ₀, hℓ₀⟩ := G.exists_strictUpperTriangular_labeling hn
  have hut : (1 - z • G.adjacencyMatrixOver R ℓ₀).IsUpperTriangular := by
    intro i j hji
    have hij : i ≠ j := ne_of_gt hji
    have hle : j ≤ i := le_of_lt hji
    rw [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply,
      DirectedMultigraph.adjacencyMatrixOver_apply, hℓ₀ i j hle, Nat.cast_zero,
      smul_zero, sub_zero]
  have hdet₀ : (1 - z • G.adjacencyMatrixOver R ℓ₀).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hut]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have h0 := hℓ₀ i i le_rfl
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      DirectedMultigraph.adjacencyMatrixOver_apply, h0, Nat.cast_zero, smul_zero, sub_zero]
  let σ : Equiv.Perm (Fin n) := ℓ.trans ℓ₀.symm
  have hσ : σ.trans ℓ₀ = ℓ := by
    ext i
    simp [σ]
  have hconj : 1 - z • G.adjacencyMatrixOver R ℓ =
      permMat R σ⁻¹ * (1 - z • G.adjacencyMatrixOver R ℓ₀) * permMat R σ := by
    rw [← hσ, G.toDirectedMultigraph.adjacencyMatrixOver_relabel R ℓ₀ σ, permMat_inv,
      ← smul_mul_assoc, ← mul_smul_comm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      permMat_inv_mul_self]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, hdet₀, mul_one, ← Matrix.det_mul,
    permMat_inv_mul_self, Matrix.det_one]

/-- Determinant of the retarded Green kernel `G_ret(z)` equals `1` for every `z`. -/
@[simp]
theorem det_retardedPropagator (R : Type*) [CommRing R] [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    (G.retardedPropagator R ℓ z).det = 1 := by
  have h := congrArg Matrix.det (G.retardedPropagator_mul_one_sub R ℓ z)
  rwa [Matrix.det_mul, G.det_one_sub_smul_adjacencyMatrixOver R ℓ z, mul_one,
    Matrix.det_one] at h

end CausalSupportAndDeterminant

section AdvancedAndCausalPropagators

/-- Advanced Green Kernel `G_adv(z) = (G_ret(z))ᵀ = (1 - z • Aᵀ)⁻¹`, propagating backward along
channel reversals (`tgt ↦ src`). -/
noncomputable def advancedPropagator (R : Type*) [CommRing R] {n : ℕ}
    (ℓ : Fin n ≃ G.Node) (z : R) : Matrix (Fin n) (Fin n) R :=
  (G.retardedPropagator R ℓ z)ᵀ

@[simp]
theorem advancedPropagator_apply (R : Type*) [CommRing R] {n : ℕ}
    (ℓ : Fin n ≃ G.Node) (z : R) (i j : Fin n) :
    G.advancedPropagator R ℓ z i j = G.retardedPropagator R ℓ z j i :=
  rfl

/-- Over any commutative `StarRing R`, the adjoint `(G_ret(z))ᴴ` equals `G_adv(star z)`. -/
@[simp]
theorem conjTranspose_retardedPropagator (R : Type*) [CommRing R] [StarRing R]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) :
    (G.retardedPropagator R ℓ z)ᴴ = G.advancedPropagator R ℓ (star z) := by
  rw [advancedPropagator, retardedPropagator_eq_sum_smul_pow,
    retardedPropagator_eq_sum_smul_pow]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', star_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact congrFun (congrFun
    (DirectedMultigraph.adjacencyMatrixOver_pow_conjTranspose R G.toDirectedMultigraph ℓ k)
    i) j

/-- Advanced Green kernel is supported on the causal past (`ℓ j ≤ ℓ i`). -/
theorem advancedPropagator_eq_zero_of_not_causal_ge (R : Type*) [CommRing R]
    [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) {i j : Fin n}
    (h : ¬ (G.toCausalNode (ℓ j) ≤ G.toCausalNode (ℓ i))) :
    G.advancedPropagator R ℓ z i j = 0 :=
  G.retardedPropagator_eq_zero_of_not_causal_le R ℓ z h

/-- Two nodes `u, v` are causally incomparable ("spacelike separated") if there is no directed walk
`u ⇝ v` and no directed walk `v ⇝ u`. -/
def CausallyIncomparable (u v : G.Node) : Prop :=
  ¬ (G.toCausalNode u ≤ G.toCausalNode v) ∧ ¬ (G.toCausalNode v ≤ G.toCausalNode u)

theorem CausallyIncomparable.symm {u v : G.Node} (h : G.CausallyIncomparable u v) :
    G.CausallyIncomparable v u :=
  ⟨h.2, h.1⟩

/-- Causal (Pauli–Jordan / Commutator) Propagator:
`Δ(z) = G_ret(z) - (G_ret(z))ᴴ = G_ret(z) - G_adv(star z)`. -/
noncomputable def causalPropagator (R : Type*) [CommRing R] [StarRing R] {n : ℕ}
    (ℓ : Fin n ≃ G.Node) (z : R) : Matrix (Fin n) (Fin n) R :=
  G.retardedPropagator R ℓ z - (G.retardedPropagator R ℓ z)ᴴ

/-- Skew-Hermiticity of the causal propagator: `(Δ(z))ᴴ = - Δ(z)`. -/
@[simp]
theorem conjTranspose_causalPropagator (R : Type*) [CommRing R] [StarRing R] {n : ℕ}
    (ℓ : Fin n ≃ G.Node) (z : R) :
    (G.causalPropagator R ℓ z)ᴴ = -G.causalPropagator R ℓ z := by
  rw [causalPropagator, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]

/-- Diagonal entries of `Δ(z)` vanish when `z` is self-adjoint (`star z = z`). -/
theorem causalPropagator_diag_of_isSelfAdjoint (R : Type*) [CommRing R] [StarRing R]
    [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) {z : R} (hz : IsSelfAdjoint z)
    (i : Fin n) :
    G.causalPropagator R ℓ z i i = 0 := by
  rw [causalPropagator, Matrix.sub_apply, G.conjTranspose_retardedPropagator,
    hz.star_eq, advancedPropagator_apply, sub_self]

/-- Whenever `ℓ i` and `ℓ j` are causally incomparable ("spacelike separated"),
`Δ(z) i j = 0` for all `z : R`. -/
theorem causalPropagator_eq_zero_of_spacelike (R : Type*) [CommRing R] [StarRing R]
    [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : R) {i j : Fin n}
    (h : G.CausallyIncomparable (ℓ i) (ℓ j)) :
    G.causalPropagator R ℓ z i j = 0 := by
  rw [causalPropagator, Matrix.sub_apply, G.conjTranspose_retardedPropagator,
    advancedPropagator_apply,
    G.retardedPropagator_eq_zero_of_not_causal_le R ℓ z h.1,
    G.retardedPropagator_eq_zero_of_not_causal_le R ℓ (star z) h.2, sub_zero]

/-- Hermitian Causal Operator `H_causal(z) = i • Δ(z)` over `ℂ`. -/
noncomputable def hermitianCausalOperator {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Complex.I • G.causalPropagator ℂ ℓ z

/-- `H_causal(z) = i • Δ(z)` is self-adjoint (`IsHermitian`) for every `z : ℂ`. -/
theorem isHermitian_hermitianCausalOperator {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    (G.hermitianCausalOperator ℓ z).IsHermitian := by
  have hI : star Complex.I = -Complex.I := by simp
  rw [Matrix.IsHermitian, hermitianCausalOperator, Matrix.conjTranspose_smul,
    G.conjTranspose_causalPropagator, hI, smul_neg, neg_smul, neg_neg]

/-- Microcausality of `H_causal(z)`: vanishes on all causally incomparable node pairs. -/
theorem hermitianCausalOperator_eq_zero_of_spacelike [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) {i j : Fin n}
    (h : G.CausallyIncomparable (ℓ i) (ℓ j)) :
    G.hermitianCausalOperator ℓ z i j = 0 := by
  rw [hermitianCausalOperator, Matrix.smul_apply,
    G.causalPropagator_eq_zero_of_spacelike ℂ ℓ z h, smul_zero]

/-- Over `ℤ` at `z = 1`, `Δ_ℤ(1) i j > 0` holds if and only if `ℓ i < ℓ j` strictly in the causal
partial order (`CausalNode`), with no destructive interference between retarded and advanced
paths. -/
theorem causalPropagator_int_pos_iff_causal_lt [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (i j : Fin n) :
    0 < G.causalPropagator ℤ ℓ 1 i j ↔ G.toCausalNode (ℓ i) < G.toCausalNode (ℓ j) := by
  have : Finite G.Node := Finite.of_equiv (Fin n) ℓ
  rw [causalPropagator, Matrix.sub_apply, G.conjTranspose_retardedPropagator, star_one,
    advancedPropagator_apply]
  change 0 < G.propagator ℤ ℓ i j - G.propagator ℤ ℓ j i ↔ _
  rw [G.propagator_apply_eq_card_walk ℤ ℓ i j, G.propagator_apply_eq_card_walk ℤ ℓ j i,
    sub_pos, Int.ofNat_lt]
  constructor
  · intro hlt
    have hpos : 0 < Nat.card (G.Walk (ℓ i) (ℓ j)) := Nat.zero_lt_of_lt hlt
    have hne_walk : Nonempty (G.Walk (ℓ i) (ℓ j)) := (Nat.card_pos_iff.mp hpos).1
    refine ⟨hne_walk, ?_⟩
    rintro ⟨q⟩
    dsimp [toCausalNode] at q
    rcases hne_walk with ⟨p⟩
    have h0 := G.acyclic (ℓ i) (p.comp q)
    have hp0 : p.length = 0 := by
      rw [DirectedMultigraph.Walk.length_comp] at h0
      omega
    have heq : ℓ i = ℓ j := DirectedMultigraph.Walk.eq_of_length_zero p hp0
    have hij : i = j := ℓ.injective heq
    subst hij
    exact Nat.lt_irrefl _ hlt
  · rintro ⟨h_ij, h_not_ji⟩
    have : IsEmpty (G.Walk (ℓ j) (ℓ i)) := not_nonempty_iff.mp h_not_ji
    rw [Nat.card_of_isEmpty]
    exact @Nat.card_pos _ h_ij (G.instFiniteWalk (ℓ i) (ℓ j))

/-- Over `ℤ` at `z = 1`, `Δ_ℤ(1) i j = 0` holds if and only if either `i = j` or `ℓ i` and `ℓ j` are
causally incomparable. -/
theorem causalPropagator_int_eq_zero_iff [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (i j : Fin n) :
    G.causalPropagator ℤ ℓ 1 i j = 0 ↔ i = j ∨ G.CausallyIncomparable (ℓ i) (ℓ j) := by
  constructor
  · intro h0
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr ⟨?_, ?_⟩
      · intro hle
        have hne : G.toCausalNode (ℓ i) ≠ G.toCausalNode (ℓ j) :=
          fun heq ↦ hij (ℓ.injective (G.toCausalNode.injective heq))
        have hpos := (G.causalPropagator_int_pos_iff_causal_lt ℓ i j).mpr
          (lt_of_le_of_ne hle hne)
        omega
      · intro hle
        have hne : G.toCausalNode (ℓ j) ≠ G.toCausalNode (ℓ i) :=
          fun heq ↦ hij (ℓ.injective (G.toCausalNode.injective heq.symm))
        have hpos := (G.causalPropagator_int_pos_iff_causal_lt ℓ j i).mpr
          (lt_of_le_of_ne hle hne)
        have hskew := congrFun (congrFun (G.conjTranspose_causalPropagator ℤ ℓ 1) i) j
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.neg_apply] at hskew
        omega
  · rintro (rfl | hinc)
    · exact G.causalPropagator_diag_of_isSelfAdjoint ℤ ℓ (IsSelfAdjoint.one ℤ) i
    · exact G.causalPropagator_eq_zero_of_spacelike ℤ ℓ 1 hinc

end AdvancedAndCausalPropagators

section RelabelingCovariance

/-- Under node relabeling `ℓ ↦ σ.trans ℓ`, `G_ret(z) ↦ P(σ)⁻¹ * G_ret(z) * P(σ)`. -/
theorem retardedPropagator_relabel (R : Type*) [CommRing R]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (σ : Equiv.Perm (Fin n)) (z : R) :
    G.retardedPropagator R (σ.trans ℓ) z =
      (permMat R σ)⁻¹ * G.retardedPropagator R ℓ z * permMat R σ := by
  rw [retardedPropagator_eq_sum_smul_pow, retardedPropagator_eq_sum_smul_pow, permMat_inv,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [G.toDirectedMultigraph.adjacencyMatrixOver_relabel R ℓ σ, permMat_inv,
    permMat_conj_pow σ (G.adjacencyMatrixOver R ℓ) k,
    mul_smul_comm, smul_mul_assoc]

/-- Relabeling covariance of the unweighted propagator `K = G_ret(1)`. -/
theorem propagator_relabel (R : Type*) [CommRing R]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (σ : Equiv.Perm (Fin n)) :
    G.propagator R (σ.trans ℓ) =
      (permMat R σ)⁻¹ * G.propagator R ℓ * permMat R σ :=
  G.retardedPropagator_relabel R ℓ σ 1

/-- Relabeling covariance of the advanced Green kernel `G_adv(z)`. -/
theorem advancedPropagator_relabel (R : Type*) [CommRing R]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (σ : Equiv.Perm (Fin n)) (z : R) :
    G.advancedPropagator R (σ.trans ℓ) z =
      (permMat R σ)⁻¹ * G.advancedPropagator R ℓ z * permMat R σ := by
  rw [advancedPropagator, G.retardedPropagator_relabel R ℓ σ z, permMat_inv,
    Matrix.transpose_mul, Matrix.transpose_mul, permMat_transpose, permMat_transpose,
    inv_inv, Matrix.mul_assoc]
  rfl

/-- Because `P(σ)ᴴ = P(σ)⁻¹`, the causal propagator transforms by
`Δ(z) ↦ P(σ)⁻¹ * Δ(z) * P(σ)`. -/
theorem causalPropagator_relabel (R : Type*) [CommRing R] [StarRing R]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (σ : Equiv.Perm (Fin n)) (z : R) :
    G.causalPropagator R (σ.trans ℓ) z =
      (permMat R σ)⁻¹ * G.causalPropagator R ℓ z * permMat R σ := by
  rw [causalPropagator, G.retardedPropagator_relabel R ℓ σ z, permMat_inv,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, permMat_conjTranspose,
    permMat_conjTranspose, inv_inv]
  simp only [causalPropagator, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Unitary relabeling covariance of `H_causal(z) = i • Δ(z)`. -/
theorem hermitianCausalOperator_relabel
    {n : ℕ} (ℓ : Fin n ≃ G.Node) (σ : Equiv.Perm (Fin n)) (z : ℂ) :
    G.hermitianCausalOperator (σ.trans ℓ) z =
      (permMat ℂ σ)⁻¹ * G.hermitianCausalOperator ℓ z * permMat ℂ σ := by
  rw [hermitianCausalOperator, G.causalPropagator_relabel ℂ ℓ σ z,
    hermitianCausalOperator, mul_smul_comm, smul_mul_assoc]

end RelabelingCovariance

/-- Two finite acyclic directed multigraphs on `n` nodes are isomorphic if and only if their
unweighted retarded Green kernels `K = (1 - A)⁻¹` over `ℤ` are permutation-similar. -/
theorem iso_iff_permSimilar_propagator {G₁ G₂ : AcyclicMultigraph.{u}}
    [Finite G₁.Channel] [Finite G₂.Channel]
    {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    Nonempty (Iso G₁ G₂) ↔ PermSimilar (G₁.propagator ℤ ℓ₁) (G₂.propagator ℤ ℓ₂) := by
  rw [G₁.toDirectedMultigraph.iso_iff_permSimilar_adjacencyMatrix ℓ₁ ℓ₂]
  constructor
  · rintro ⟨σ, hA⟩
    rw [permSimilar_iff_inv_mul]
    refine ⟨σ, ?_⟩
    rw [← G₁.toDirectedMultigraph.adjacencyMatrix_relabel_unit ℓ₁ σ] at hA
    have hA_int : G₂.adjacencyMatrixOver ℤ ℓ₂ =
        G₁.adjacencyMatrixOver ℤ (σ.trans ℓ₁) := by
      ext i j
      exact congrArg Nat.cast (congrFun (congrFun hA i) j)
    have hK_eq : G₂.propagator ℤ ℓ₂ = G₁.propagator ℤ (σ.trans ℓ₁) := by
      rw [propagator_eq_sum_pow, propagator_eq_sum_pow, hA_int]
    rw [hK_eq, G₁.propagator_relabel ℤ ℓ₁ σ]
  · rw [permSimilar_iff_inv_mul]
    rintro ⟨σ, hK⟩
    refine ⟨σ, ?_⟩
    have hK_inv : (G₂.propagator ℤ ℓ₂)⁻¹ =
        permMat ℤ σ⁻¹ * (G₁.propagator ℤ ℓ₁)⁻¹ * permMat ℤ σ := by
      apply Matrix.inv_eq_right_inv
      rw [hK, permMat_inv]
      calc
        permMat ℤ σ⁻¹ * G₁.propagator ℤ ℓ₁ * permMat ℤ σ *
            (permMat ℤ σ⁻¹ * (G₁.propagator ℤ ℓ₁)⁻¹ * permMat ℤ σ)
          = permMat ℤ σ⁻¹ *
              (G₁.propagator ℤ ℓ₁ * (permMat ℤ σ * permMat ℤ σ⁻¹) *
                (G₁.propagator ℤ ℓ₁)⁻¹) * permMat ℤ σ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [permMat_mul_inv_self, Matrix.mul_one, propagator,
              G₁.retardedPropagator_inv ℤ ℓ₁ 1, G₁.retardedPropagator_mul_one_sub ℤ ℓ₁ 1,
              Matrix.mul_one, permMat_inv_mul_self]
    have hA_int : G₂.adjacencyMatrixOver ℤ ℓ₂ =
        permMat ℤ σ⁻¹ * G₁.adjacencyMatrixOver ℤ ℓ₁ * permMat ℤ σ := by
      rw [G₂.adjacencyMatrixOver_eq_one_sub_propagator_inv ℤ ℓ₂, hK_inv,
        G₁.adjacencyMatrixOver_eq_one_sub_propagator_inv ℤ ℓ₁,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, permMat_inv_mul_self]
    rw [val_inv_permMatUnit, val_permMatUnit, permMat_conj_eq_submatrix]
    rw [permMat_conj_eq_submatrix] at hA_int
    ext i j
    exact Int.ofNat.inj (congrFun (congrFun hA_int i) j)

end AcyclicMultigraph

section PropagatorInvariants

/-- Matrix functional computing total sum of entries of the unweighted propagator `∑_{k<n} M^k`. -/
def propagatorEntrySum (n : ℕ) (M : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, (∑ k ∈ Finset.range n, M ^ k) i j

/-- Matrix functional computing the squared Hilbert–Schmidt norm `∑_{i, j} K_{ij}^2`
(equivalently `trace (Kᴴ * K)`) of the unweighted propagator `K = ∑_{k<n} M^k`. -/
def propagatorHSSq (n : ℕ) (M : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, ((∑ k ∈ Finset.range n, M ^ k) i j) ^ 2

private theorem permMat_conj_pow_submatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) :
    (permMat ℕ σ⁻¹ * M * permMat ℕ σ) ^ k = (M ^ k).submatrix σ σ := by
  rw [permMat_conj_pow σ M k, permMat_conj_eq_submatrix]

theorem isPermInvariant_propagatorEntrySum : IsPermInvariant propagatorEntrySum := by
  refine ⟨?_, ?_⟩
  swap
  · intro n M
    unfold propagatorEntrySum
    have htr : (∑ k ∈ Finset.range n, Mᵀ ^ k) = (∑ k ∈ Finset.range n, M ^ k)ᵀ := by
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun k _ ↦ (Matrix.transpose_pow M k).symm
    rw [htr]
    exact Finset.sum_comm
  intro n σ M
  unfold propagatorEntrySum
  have hsum : (∑ k ∈ Finset.range n,
      (((permMatUnit ℕ σ)⁻¹).val * M * (permMatUnit ℕ σ).val) ^ k) =
      (∑ k ∈ Finset.range n, M ^ k).submatrix σ σ := by
    ext i j
    simp only [val_inv_permMatUnit, val_permMatUnit, Matrix.sum_apply, Matrix.submatrix_apply,
      permMat_conj_pow_submatrix σ M]
  rw [hsum]
  calc
    ∑ i : Fin n, ∑ j : Fin n, ((∑ k ∈ Finset.range n, M ^ k).submatrix σ σ) i j
      = ∑ i : Fin n, ∑ j : Fin n, (∑ k ∈ Finset.range n, M ^ k) (σ i) j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Equiv.sum_comp σ fun j ↦ (∑ k ∈ Finset.range n, M ^ k) (σ i) j
    _ = ∑ i : Fin n, ∑ j : Fin n, (∑ k ∈ Finset.range n, M ^ k) i j :=
        Equiv.sum_comp σ fun i ↦ ∑ j : Fin n, (∑ k ∈ Finset.range n, M ^ k) i j

theorem isPermInvariant_propagatorHSSq : IsPermInvariant propagatorHSSq := by
  refine ⟨?_, ?_⟩
  swap
  · intro n M
    unfold propagatorHSSq
    have htr : (∑ k ∈ Finset.range n, Mᵀ ^ k) = (∑ k ∈ Finset.range n, M ^ k)ᵀ := by
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun k _ ↦ (Matrix.transpose_pow M k).symm
    rw [htr]
    exact Finset.sum_comm
  intro n σ M
  unfold propagatorHSSq
  have hsum : (∑ k ∈ Finset.range n,
      (((permMatUnit ℕ σ)⁻¹).val * M * (permMatUnit ℕ σ).val) ^ k) =
      (∑ k ∈ Finset.range n, M ^ k).submatrix σ σ := by
    ext i j
    simp only [val_inv_permMatUnit, val_permMatUnit, Matrix.sum_apply, Matrix.submatrix_apply,
      permMat_conj_pow_submatrix σ M]
  rw [hsum]
  calc
    ∑ i : Fin n, ∑ j : Fin n, (((∑ k ∈ Finset.range n, M ^ k).submatrix σ σ) i j) ^ 2
      = ∑ i : Fin n, ∑ j : Fin n, ((∑ k ∈ Finset.range n, M ^ k) (σ i) j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Equiv.sum_comp σ fun j ↦ ((∑ k ∈ Finset.range n, M ^ k) (σ i) j) ^ 2
    _ = ∑ i : Fin n, ∑ j : Fin n, ((∑ k ∈ Finset.range n, M ^ k) i j) ^ 2 :=
        Equiv.sum_comp σ fun i ↦ ∑ j : Fin n, ((∑ k ∈ Finset.range n, M ^ k) i j) ^ 2

namespace BoundedSystem

/-- The total number of directed walks `∑_{u, v} |Walk(u, v)| = ∑_{i, j} K_{ij}` across all pairs of
nodes. -/
noncomputable def totalWalkCount (B : BoundedSystem.{u}) (hfin : B.IsFinite) : ℕ :=
  B.evalInvariant propagatorEntrySum isPermInvariant_propagatorEntrySum hfin

/-- Squared Hilbert–Schmidt Norm `‖K‖_HS^2 = tr(Kᴴ K) = ∑_{i, j} K_{ij}^2` of the retarded
propagator `K = (1 - A)⁻¹`, descended canonically to `BoundedSystem`. -/
noncomputable def propagatorHilbertSchmidtSq (B : BoundedSystem.{u}) (hfin : B.IsFinite) : ℕ :=
  B.evalInvariant propagatorHSSq isPermInvariant_propagatorHSSq hfin

/-- For every finite `BoundedSystem`, `totalWalkCount` is at least `nodeCard` (`≥ 1`). -/
theorem nodeCard_le_totalWalkCount (B : BoundedSystem.{u}) (hfin : B.IsFinite) :
    B.nodeCard ≤ B.totalWalkCount hfin := by
  rcases B with ⟨S, hNodes⟩
  induction S using Quotient.ind with
  | _ G =>
    have hG : G.IsFinite := hfin
    have : Nonempty G.Node := hNodes
    let inst : Fintype G.Node := @Fintype.ofFinite _ hG.1
    let ℓ : Fin (@Fintype.card G.Node inst) ≃ G.Node := (@Fintype.equivFin G.Node inst).symm
    have hcard : ({ toSystem := System.mk G, hasNodes := hNodes } : BoundedSystem.{u}).nodeCard =
        @Fintype.card G.Node inst := by
      change Nat.card G.Node = @Fintype.card G.Node inst
      exact (@Fintype.card_eq_nat_card G.Node inst).symm
    have heval := BoundedSystem.evalInvariant_ofGraph propagatorEntrySum
      isPermInvariant_propagatorEntrySum G hG ℓ
    change ({ toSystem := System.mk G, hasNodes := hNodes } : BoundedSystem.{u}).nodeCard ≤
      BoundedSystem.evalInvariant propagatorEntrySum isPermInvariant_propagatorEntrySum
        (BoundedSystem.ofGraph G) hG
    rw [hcard, heval]
    have : Finite G.Channel := hG.2
    unfold propagatorEntrySum
    rw [DirectedMultigraph.adjacencyMatrixOver_nat]
    calc
      @Fintype.card G.Node inst
        = ∑ i : Fin (@Fintype.card G.Node inst), 1 := by simp
      _ ≤ ∑ i : Fin (@Fintype.card G.Node inst),
            (∑ k ∈ Finset.range (@Fintype.card G.Node inst), (G.adjacencyMatrix ℓ) ^ k) i i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hdiag := G.retardedPropagator_diag ℤ ℓ 1 i
          rw [AcyclicMultigraph.retardedPropagator_eq_sum_smul_pow] at hdiag
          have hcast : (((∑ k ∈ Finset.range (@Fintype.card G.Node inst),
              (G.adjacencyMatrix ℓ) ^ k) i i : ℕ) : ℤ) = 1 := by
            simpa [Matrix.sum_apply,
              DirectedMultigraph.adjacencyMatrixOver_pow_apply,
              DirectedMultigraph.adjacencyMatrix_pow_apply] using hdiag
          omega
      _ ≤ ∑ i : Fin (@Fintype.card G.Node inst),
            ∑ j : Fin (@Fintype.card G.Node inst),
              (∑ k ∈ Finset.range (@Fintype.card G.Node inst), (G.adjacencyMatrix ℓ) ^ k) i j := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Every finite `BoundedSystem` has strictly positive `propagatorHilbertSchmidtSq`
(`0 < tr(Kᴴ K)`), guaranteeing a non-vanishing normalization factor for
propagator-dressed states. -/
theorem propagatorHilbertSchmidtSq_pos (B : BoundedSystem.{u}) (hfin : B.IsFinite) :
    0 < B.propagatorHilbertSchmidtSq hfin := by
  rcases B with ⟨S, hNodes⟩
  induction S using Quotient.ind with
  | _ G =>
    have hG : G.IsFinite := hfin
    have : Nonempty G.Node := hNodes
    have : Finite G.Channel := hG.2
    let inst : Fintype G.Node := @Fintype.ofFinite _ hG.1
    let ℓ : Fin (@Fintype.card G.Node inst) ≃ G.Node := (@Fintype.equivFin G.Node inst).symm
    have hpos : 0 < @Fintype.card G.Node inst := @Fintype.card_pos G.Node inst hNodes
    have heval := BoundedSystem.evalInvariant_ofGraph propagatorHSSq
      isPermInvariant_propagatorHSSq G hG ℓ
    change 0 < BoundedSystem.evalInvariant propagatorHSSq isPermInvariant_propagatorHSSq
      (BoundedSystem.ofGraph G) hG
    rw [heval]
    unfold propagatorHSSq
    rw [DirectedMultigraph.adjacencyMatrixOver_nat]
    refine lt_of_lt_of_le hpos ?_
    calc
      @Fintype.card G.Node inst
        = ∑ i : Fin (@Fintype.card G.Node inst), 1 := by simp
      _ ≤ ∑ i : Fin (@Fintype.card G.Node inst),
            (((∑ k ∈ Finset.range (@Fintype.card G.Node inst),
              (G.adjacencyMatrix ℓ) ^ k) i i) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hdiag := G.retardedPropagator_diag ℤ ℓ 1 i
          rw [AcyclicMultigraph.retardedPropagator_eq_sum_smul_pow] at hdiag
          have hcast : (((∑ k ∈ Finset.range (@Fintype.card G.Node inst),
              (G.adjacencyMatrix ℓ) ^ k) i i : ℕ) : ℤ) = 1 := by
            simpa [Matrix.sum_apply,
              DirectedMultigraph.adjacencyMatrixOver_pow_apply,
              DirectedMultigraph.adjacencyMatrix_pow_apply] using hdiag
          have h1 : (∑ k ∈ Finset.range (@Fintype.card G.Node inst),
              (G.adjacencyMatrix ℓ) ^ k) i i = 1 := Int.ofNat.inj hcast
          rw [h1]
          decide
      _ ≤ ∑ i : Fin (@Fintype.card G.Node inst),
            ∑ j : Fin (@Fintype.card G.Node inst),
              (((∑ k ∈ Finset.range (@Fintype.card G.Node inst),
                (G.adjacencyMatrix ℓ) ^ k) i j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.single_le_sum
            (f := fun j ↦
              ((∑ k ∈ Finset.range (@Fintype.card G.Node inst),
                (G.adjacencyMatrix ℓ) ^ k) i j) ^ 2)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

end BoundedSystem

end PropagatorInvariants
