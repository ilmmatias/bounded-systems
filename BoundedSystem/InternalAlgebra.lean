module

public import BoundedSystem.Propagator
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
This module constructs and analyzes the internal channel C⋆-subalgebra
`𝒜_int(G, ℓ) = C⋆(1, A) = ℂ⟨1, A, Aᴴ⟩ ⊆ CStarMatrix (Fin n) (Fin n) ℂ` associated to a finite
representative `(G, ℓ)` of a bounded system `B = [(N, E, s, t)]_≅`:

* Via `CStarMatrix (Fin n) (Fin n) ℂ`, permutation matrices induce unitary
  `StarAlgEquiv`s `cstarPermConj σ : M ↦ P(σ)⁻¹ M P(σ) = P(σ)ᴴ M P(σ)`.
* `InternalAlgebra G ℓ`, defined as the unital C⋆-subalgebra
  `StarAlgebra.elemental ℂ (G.cstarAdjacencyMatrix ℓ)`, proved equal to the purely algebraic
  `StarAlgebra.adjoin ℂ {A}` in finite dimensions, and equipped with its canonical `CStarAlgebra`,
  `PartialOrder` (`CStarAlgebra.spectralOrder`), and `StarOrderedRing` instances.
* Every retarded, advanced, causal, and Hermitian causal propagator
  `G_ret(z), G_adv(z), Δ(z), H_causal(z)` lies in `InternalAlgebra G ℓ`; moreover, the unweighted
  propagator `K = (1 - A)⁻¹` generates the exact same C⋆-subalgebra as `A`
  (`internalSubalgebra_eq_propagatorSubalgebra`).
* Every element of `InternalAlgebra G ℓ` commutes with the permutation matrix of every graph
  automorphism `φ : G ≅ G`. Between any two labeled representatives `(G₁, ℓ₁)` and `(G₂, ℓ₂)` of the
  same bounded system, all isomorphisms `φ : G₁ ≅ G₂` induce the exact same canonical unital
  `StarAlgEquiv` `internalAlgebraEquivOfIso` satisfying exact cocycle coherence.
* In any C⋆-algebra, a normal nilpotent element vanishes (`eq_zero_of_commute_star_of_isNilpotent`).
  Consequently, `InternalAlgebra G ℓ` is commutative if and only if `G` has no channels
  (`IsEmpty G.Channel`). Whenever at least one channel exists, `[Aᴴ, A] ≠ 0` and
  `InternalAlgebra G ℓ` is strictly non-commutative.
-/

@[expose] public section

open scoped ComplexOrder Matrix Finset Pointwise

universe u

section CStarAlgebraLemmas

/-- In any C⋆-algebra (in fact any `NormedRing` with `StarRing` and `CStarRing`), a normal nilpotent
element is necessarily zero. -/
theorem eq_zero_of_commute_star_of_isNilpotent {A : Type*} [NormedRing A] [StarRing A]
    [CStarRing A] {x : A} (hcomm : Commute (star x) x) (hnil : IsNilpotent x) : x = 0 := by
  have hpow2 : ∀ (k : ℕ) (y : A), Commute (star y) y → y ^ (2 ^ k) = 0 → y = 0 := by
    intro k
    induction k with
    | zero =>
      intro y _ hy
      simpa using hy
    | succ k ih =>
      intro y hcy hy
      let w : A := y ^ (2 ^ k)
      have hww : w * w = 0 := by
        dsimp [w]
        rw [← pow_add, ← two_mul, mul_comm 2, ← pow_succ]
        exact hy
      have hcw : Commute (star w) w := by
        dsimp [w]
        rw [star_pow]
        exact hcy.pow_pow (2 ^ k) (2 ^ k)
      have hsq : (star w * w) * (star w * w) = 0 := by
        calc
          (star w * w) * (star w * w)
            = star w * (w * star w) * w := by simp only [mul_assoc]
          _ = star w * (star w * w) * w := by rw [hcw.symm.eq]
          _ = (star w * star w) * (w * w) := by simp only [mul_assoc]
          _ = 0 := by rw [hww, mul_zero]
      have hself : star (star w * w) * (star w * w) = 0 := by
        rwa [star_mul, star_star]
      have hnorm_sw : ‖star w * w‖ = 0 := by
        have h1 := CStarRing.norm_star_mul_self (x := star w * w)
        rw [hself, norm_zero] at h1
        exact mul_self_eq_zero.mp h1.symm
      have hsw : star w * w = 0 := norm_eq_zero.mp hnorm_sw
      have hnorm_w : ‖w‖ = 0 := by
        have h2 := CStarRing.norm_star_mul_self (x := w)
        rw [hsw, norm_zero] at h2
        exact mul_self_eq_zero.mp h2.symm
      exact ih y hcy (norm_eq_zero.mp hnorm_w)
  rcases hnil with ⟨m, hm⟩
  have hle : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have h2m : x ^ (2 ^ m) = 0 := by
    rw [hd, pow_add, hm, zero_mul]
  exact hpow2 m x hcomm h2m

end CStarAlgebraLemmas

section CStarMatrixBridge

/-- Canonical unital `StarAlgEquiv` identifying `Matrix (Fin n) (Fin n) ℂ` with
`CStarMatrix (Fin n) (Fin n) ℂ`. -/
def cstarOfMatrixEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ where
  toFun := CStarMatrix.ofMatrix
  invFun := CStarMatrix.ofMatrix.symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp]
theorem cstarOfMatrixEquiv_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    cstarOfMatrixEquiv n M = CStarMatrix.ofMatrix M :=
  rfl

@[simp]
theorem cstarOfMatrixEquiv_symm_apply {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) ℂ) :
    (cstarOfMatrixEquiv n).symm M = CStarMatrix.ofMatrix.symm M :=
  rfl

/-- Permutation matrix `permMat ℂ σ` viewed inside `CStarMatrix (Fin n) (Fin n) ℂ`. -/
def cstarPermMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : CStarMatrix (Fin n) (Fin n) ℂ :=
  cstarOfMatrixEquiv n (permMat ℂ σ)

@[simp]
theorem star_cstarPermMat {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    star (cstarPermMat σ) = cstarPermMat σ⁻¹ := by
  change cstarOfMatrixEquiv n (star (permMat ℂ σ)) = cstarOfMatrixEquiv n (permMat ℂ σ⁻¹)
  rw [Matrix.star_eq_conjTranspose, permMat_conjTranspose]

@[simp]
theorem cstarPermMat_inv_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cstarPermMat σ⁻¹ * cstarPermMat σ = 1 := by
  change cstarOfMatrixEquiv n (permMat ℂ σ⁻¹ * permMat ℂ σ) = cstarOfMatrixEquiv n 1
  rw [permMat_inv_mul_self]

@[simp]
theorem cstarPermMat_mul_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cstarPermMat σ * cstarPermMat σ⁻¹ = 1 := by
  change cstarOfMatrixEquiv n (permMat ℂ σ * permMat ℂ σ⁻¹) = cstarOfMatrixEquiv n 1
  rw [permMat_mul_inv_self]

/-- Unitary permutation conjugation `M ↦ P(σ)⁻¹ M P(σ) = P(σ)ᴴ M P(σ)` as a unital `StarAlgEquiv` of
`CStarMatrix (Fin n) (Fin n) ℂ`. -/
def cstarPermConj {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    CStarMatrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ where
  toFun M := cstarPermMat σ⁻¹ * M * cstarPermMat σ
  invFun M := cstarPermMat σ * M * cstarPermMat σ⁻¹
  left_inv M := by
    simp only [mul_assoc, cstarPermMat_mul_inv_self, mul_one]
    rw [← mul_assoc, cstarPermMat_mul_inv_self, one_mul]
  right_inv M := by
    simp only [mul_assoc, cstarPermMat_inv_mul_self, mul_one]
    rw [← mul_assoc, cstarPermMat_inv_mul_self, one_mul]
  map_mul' M₁ M₂ := by
    calc
      cstarPermMat σ⁻¹ * (M₁ * M₂) * cstarPermMat σ
        = cstarPermMat σ⁻¹ * M₁ * (cstarPermMat σ * cstarPermMat σ⁻¹) * M₂ *
            cstarPermMat σ := by
          rw [cstarPermMat_mul_inv_self, mul_one]
          simp only [mul_assoc]
      _ = (cstarPermMat σ⁻¹ * M₁ * cstarPermMat σ) *
            (cstarPermMat σ⁻¹ * M₂ * cstarPermMat σ) := by
          simp only [mul_assoc]
  map_add' M₁ M₂ := by
    rw [mul_add, add_mul]
  map_smul' r M := by
    rw [mul_smul_comm, smul_mul_assoc]
  map_star' M := by
    simp only [star_mul, star_cstarPermMat, inv_inv, mul_assoc]

@[simp]
theorem cstarPermConj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : CStarMatrix (Fin n) (Fin n) ℂ) :
    cstarPermConj σ M = cstarPermMat σ⁻¹ * M * cstarPermMat σ :=
  rfl

end CStarMatrixBridge

namespace AcyclicMultigraph

variable (G : AcyclicMultigraph.{u})

section DefinitionAndBasicProperties

/-- The complex adjacency matrix `A` viewed in `CStarMatrix (Fin n) (Fin n) ℂ`. -/
noncomputable def cstarAdjacencyMatrix {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    CStarMatrix (Fin n) (Fin n) ℂ :=
  cstarOfMatrixEquiv n (G.adjacencyMatrixOver ℂ ℓ)

/-- The internal channel C⋆-subalgebra `𝒜_int(G, ℓ) = C⋆(1, A) ⊆ CStarMatrix (Fin n) (Fin n) ℂ`
generated by the complex adjacency matrix of `(G, ℓ)`. -/
noncomputable def internalSubalgebra {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  StarAlgebra.elemental ℂ (G.cstarAdjacencyMatrix ℓ)

/-- Because `CStarMatrix (Fin n) (Fin n) ℂ` is finite-dimensional over `ℂ`, the topological closure
in `StarAlgebra.elemental` is redundant: `internalSubalgebra G ℓ` equals the purely algebraic
`StarAlgebra.adjoin ℂ {A}`. -/
theorem internalSubalgebra_eq_adjoin {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.internalSubalgebra ℓ = StarAlgebra.adjoin ℂ ({G.cstarAdjacencyMatrix ℓ} : Set _) := by
  unfold internalSubalgebra StarAlgebra.elemental
  have : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
    Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (m := Fin n) (n := Fin n) (A := ℂ))
  have hclosed : IsClosed
      ((StarAlgebra.adjoin ℂ ({G.cstarAdjacencyMatrix ℓ} : Set _) :
          StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ)) :
        Set (CStarMatrix (Fin n) (Fin n) ℂ)) :=
    Submodule.isClosed_of_finiteDimensional
      (StarAlgebra.adjoin ℂ ({G.cstarAdjacencyMatrix ℓ} : Set _)).toSubalgebra.toSubmodule
  exact le_antisymm
    (StarSubalgebra.topologicalClosure_minimal le_rfl hclosed)
    (StarSubalgebra.le_topologicalClosure _)

/-- Bundled type of the internal channel C⋆-algebra `𝒜_int(G, ℓ)`, equipped with its canonical
`CStarAlgebra`, `PartialOrder` (`CStarAlgebra.spectralOrder`), and `StarOrderedRing` instances so
that `mathlib`'s GNS construction applies directly. -/
def InternalAlgebra {n : ℕ} (ℓ : Fin n ≃ G.Node) : Type :=
  G.internalSubalgebra ℓ

namespace InternalAlgebra

variable {G}

noncomputable instance instCStarAlgebra {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    CStarAlgebra (G.InternalAlgebra ℓ) :=
  inferInstanceAs (CStarAlgebra (StarAlgebra.elemental ℂ (G.cstarAdjacencyMatrix ℓ)))

noncomputable instance instPartialOrder {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    PartialOrder (G.InternalAlgebra ℓ) :=
  CStarAlgebra.spectralOrder _

instance instStarOrderedRing {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    StarOrderedRing (G.InternalAlgebra ℓ) :=
  CStarAlgebra.spectralOrderedRing _

/-- Canonical faithful inclusion `𝒜_int(G, ℓ) ↪ CStarMatrix (Fin n) (Fin n) ℂ`. -/
noncomputable def toCStarMatrix {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.InternalAlgebra ℓ →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
  (G.internalSubalgebra ℓ).subtype

theorem toCStarMatrix_injective {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    Function.Injective (toCStarMatrix (G := G) ℓ) :=
  Subtype.coe_injective

instance instFiniteDimensional {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    FiniteDimensional ℂ (G.InternalAlgebra ℓ) := by
  have : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
    Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (m := Fin n) (n := Fin n) (A := ℂ))
  exact FiniteDimensional.of_injective
    (toCStarMatrix (G := G) ℓ).toLinearMap (toCStarMatrix_injective ℓ)

@[ext]
theorem ext {n : ℕ} {ℓ : Fin n ≃ G.Node} {x y : G.InternalAlgebra ℓ}
    (h : toCStarMatrix ℓ x = toCStarMatrix ℓ y) : x = y :=
  toCStarMatrix_injective ℓ h

/-- Helper constructing an element of `G.InternalAlgebra ℓ` from a matrix in
`G.internalSubalgebra ℓ`. -/
def mk {n : ℕ} {ℓ : Fin n ≃ G.Node} (M : CStarMatrix (Fin n) (Fin n) ℂ)
    (hM : M ∈ G.internalSubalgebra ℓ) : G.InternalAlgebra ℓ :=
  ⟨M, hM⟩

@[simp]
theorem toCStarMatrix_mk {n : ℕ} {ℓ : Fin n ≃ G.Node} (M : CStarMatrix (Fin n) (Fin n) ℂ)
    (hM : M ∈ G.internalSubalgebra ℓ) :
    toCStarMatrix ℓ (mk M hM) = M :=
  rfl

end InternalAlgebra

/-- The canonical adjacency generator `A ∈ 𝒜_int(G, ℓ)`. -/
noncomputable def genA {n : ℕ} (ℓ : Fin n ≃ G.Node) : G.InternalAlgebra ℓ :=
  InternalAlgebra.mk (G.cstarAdjacencyMatrix ℓ) (StarAlgebra.elemental.self_mem ℂ _)

@[simp]
theorem toCStarMatrix_genA {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    InternalAlgebra.toCStarMatrix ℓ (G.genA ℓ) = G.cstarAdjacencyMatrix ℓ :=
  rfl

/-- Nilpotency of the adjacency generator inside `𝒜_int(G, ℓ)`: `(G.genA ℓ) ^ n = 0`. -/
theorem genA_pow_card_eq_zero [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    (G.genA ℓ) ^ n = 0 := by
  apply InternalAlgebra.ext
  rw [map_pow, map_zero, toCStarMatrix_genA, cstarAdjacencyMatrix, ← map_pow,
    G.adjacencyMatrixOver_pow_card_eq_zero ℂ ℓ, map_zero]

theorem isNilpotent_genA [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    IsNilpotent (G.genA ℓ) :=
  ⟨n, G.genA_pow_card_eq_zero ℓ⟩

end DefinitionAndBasicProperties

section PropagatorContainmentAndGeneration

/-- The retarded propagator `G_ret(z) = ∑_{k<n} (z • A)^k` viewed inside `𝒜_int(G, ℓ)`. -/
noncomputable def retardedPropagatorElem {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    G.InternalAlgebra ℓ :=
  ∑ k ∈ Finset.range n, (z • G.genA ℓ) ^ k

/-- The unweighted retarded propagator `K = (1 - A)⁻¹` inside `𝒜_int(G, ℓ)`. -/
noncomputable def propagatorElem {n : ℕ} (ℓ : Fin n ≃ G.Node) : G.InternalAlgebra ℓ :=
  G.retardedPropagatorElem ℓ 1

/-- The causal propagator `Δ(z) = G_ret(z) - G_ret(z)ᴴ` inside `𝒜_int(G, ℓ)`. -/
noncomputable def causalPropagatorElem {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    G.InternalAlgebra ℓ :=
  G.retardedPropagatorElem ℓ z - star (G.retardedPropagatorElem ℓ z)

/-- The Hermitian causal operator `H_causal(z) = i • Δ(z)` inside `𝒜_int(G, ℓ)`. -/
noncomputable def hermitianCausalElem {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    G.InternalAlgebra ℓ :=
  Complex.I • G.causalPropagatorElem ℓ z

@[simp]
theorem toCStarMatrix_retardedPropagatorElem {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    InternalAlgebra.toCStarMatrix ℓ (G.retardedPropagatorElem ℓ z) =
      cstarOfMatrixEquiv n (G.retardedPropagator ℂ ℓ z) := by
  unfold retardedPropagatorElem retardedPropagator
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_pow, map_pow, map_smul, map_smul, toCStarMatrix_genA, cstarAdjacencyMatrix]

@[simp]
theorem toCStarMatrix_propagatorElem {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    InternalAlgebra.toCStarMatrix ℓ (G.propagatorElem ℓ) =
      cstarOfMatrixEquiv n (G.propagator ℂ ℓ) :=
  G.toCStarMatrix_retardedPropagatorElem ℓ 1

@[simp]
theorem toCStarMatrix_causalPropagatorElem {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    InternalAlgebra.toCStarMatrix ℓ (G.causalPropagatorElem ℓ z) =
      cstarOfMatrixEquiv n (G.causalPropagator ℂ ℓ z) := by
  rw [causalPropagatorElem, map_sub, map_star, toCStarMatrix_retardedPropagatorElem,
    causalPropagator, map_sub, ← map_star, Matrix.star_eq_conjTranspose]

@[simp]
theorem toCStarMatrix_hermitianCausalElem {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    InternalAlgebra.toCStarMatrix ℓ (G.hermitianCausalElem ℓ z) =
      cstarOfMatrixEquiv n (G.hermitianCausalOperator ℓ z) := by
  rw [hermitianCausalElem, map_smul, toCStarMatrix_causalPropagatorElem,
    hermitianCausalOperator, map_smul]

/-- Every retarded Green kernel `G_ret(z)` belongs to `G.internalSubalgebra ℓ`. -/
theorem retardedPropagator_mem_internalSubalgebra {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    cstarOfMatrixEquiv n (G.retardedPropagator ℂ ℓ z) ∈ G.internalSubalgebra ℓ := by
  rw [← G.toCStarMatrix_retardedPropagatorElem ℓ z]
  exact (G.retardedPropagatorElem ℓ z).2

/-- Every causal propagator `Δ(z)` belongs to `G.internalSubalgebra ℓ`. -/
theorem causalPropagator_mem_internalSubalgebra {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    cstarOfMatrixEquiv n (G.causalPropagator ℂ ℓ z) ∈ G.internalSubalgebra ℓ := by
  rw [← G.toCStarMatrix_causalPropagatorElem ℓ z]
  exact (G.causalPropagatorElem ℓ z).2

/-- Every Hermitian causal operator `i • Δ(z)` belongs to `G.internalSubalgebra ℓ`. -/
theorem hermitianCausalOperator_mem_internalSubalgebra {n : ℕ} (ℓ : Fin n ≃ G.Node) (z : ℂ) :
    cstarOfMatrixEquiv n (G.hermitianCausalOperator ℓ z) ∈ G.internalSubalgebra ℓ := by
  rw [← G.toCStarMatrix_hermitianCausalElem ℓ z]
  exact (G.hermitianCausalElem ℓ z).2

/-- The unweighted retarded propagator `K = (1 - A)⁻¹` generates the exact same C⋆-subalgebra as the
adjacency matrix `A`: `C⋆(1, K) = C⋆(1, A) = 𝒜_int(G, ℓ)`. -/
theorem internalSubalgebra_eq_propagatorSubalgebra [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.internalSubalgebra ℓ =
      StarAlgebra.elemental ℂ (cstarOfMatrixEquiv n (G.propagator ℂ ℓ)) := by
  set K : CStarMatrix (Fin n) (Fin n) ℂ := cstarOfMatrixEquiv n (G.propagator ℂ ℓ)
  set A : CStarMatrix (Fin n) (Fin n) ℂ := G.cstarAdjacencyMatrix ℓ
  apply le_antisymm
  · refine StarAlgebra.elemental.le_of_mem (StarAlgebra.elemental.isClosed ℂ K) ?_
    set N : CStarMatrix (Fin n) (Fin n) ℂ := K - 1
    have hK_dyson : K = 1 + A * K := by
      have hd := congrArg (cstarOfMatrixEquiv n) (G.retardedPropagator_dyson_left ℂ ℓ 1)
      rw [one_smul, map_add, map_one, map_mul] at hd
      exact hd
    have hK_comm : A * K = K * A := by
      have h1 := congrArg (cstarOfMatrixEquiv n) (G.retardedPropagator_dyson_left ℂ ℓ 1)
      have h2 := congrArg (cstarOfMatrixEquiv n) (G.retardedPropagator_dyson_right ℂ ℓ 1)
      rw [one_smul, map_add, map_one, map_mul] at h1 h2
      have heq : 1 + A * K = 1 + K * A := h1.symm.trans h2
      exact add_left_cancel heq
    have hN_eq : N = A * K := by
      dsimp [N]
      conv_lhs => rw [hK_dyson]
      rw [add_sub_cancel_left]
    have hA_pow : A ^ n = 0 := by
      change (cstarOfMatrixEquiv n (G.adjacencyMatrixOver ℂ ℓ)) ^ n = 0
      rw [← map_pow, G.adjacencyMatrixOver_pow_card_eq_zero ℂ ℓ, map_zero]
    have hN_pow : N ^ n = 0 := by
      have hc : Commute A K := hK_comm
      rw [hN_eq, hc.mul_pow, hA_pow, zero_mul]
    have hnegN_pow : (-N) ^ n = 0 := by
      rw [neg_eq_neg_one_mul, (Commute.neg_one_left N).mul_pow, hN_pow, mul_zero]
    have hsum_mul : (∑ j ∈ Finset.range n, (-N) ^ j) * K = 1 := by
      have hK_sub : K = 1 - (-N) := by dsimp [N]; abel
      rw [hK_sub, geom_sum_mul_neg, hnegN_pow, sub_zero]
    have hK_mul_1subA : K * (1 - A) = 1 := by
      have h1 := congrArg (cstarOfMatrixEquiv n) (G.retardedPropagator_mul_one_sub ℂ ℓ 1)
      rw [one_smul, map_mul, map_sub, map_one] at h1
      exact h1
    have h1subA_eq : 1 - A = ∑ j ∈ Finset.range n, (-N) ^ j := by
      calc
        1 - A = ((∑ j ∈ Finset.range n, (-N) ^ j) * K) * (1 - A) := by
          rw [hsum_mul, one_mul]
        _ = (∑ j ∈ Finset.range n, (-N) ^ j) * (K * (1 - A)) := by rw [mul_assoc]
        _ = ∑ j ∈ Finset.range n, (-N) ^ j := by rw [hK_mul_1subA, mul_one]
    have hA_eq : A = 1 - ∑ j ∈ Finset.range n, (-N) ^ j := by
      rw [← h1subA_eq, sub_sub_cancel]
    change A ∈ StarAlgebra.elemental ℂ K
    rw [hA_eq]
    have hN_mem : N ∈ StarAlgebra.elemental ℂ K :=
      sub_mem (StarAlgebra.elemental.self_mem ℂ K) (one_mem _)
    exact sub_mem (one_mem _) (sum_mem fun j _ ↦ pow_mem (neg_mem hN_mem) j)
  · exact StarAlgebra.elemental.le_of_mem (StarAlgebra.elemental.isClosed ℂ A)
      (G.retardedPropagator_mem_internalSubalgebra ℓ 1)

end PropagatorContainmentAndGeneration

section CanonicalIsomorphismsAndSymmetry

/-- Because `𝒜_int(G, ℓ)` is generated as a unital ⋆-algebra by the single generator `G.genA ℓ`, any
two unital ⋆-algebra homomorphisms out of `𝒜_int(G, ℓ)` that agree on `G.genA ℓ` are identical. -/
theorem InternalAlgebra.starAlgHom_ext {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    {n : ℕ} {ℓ : Fin n ≃ G.Node}
    {f g : G.InternalAlgebra ℓ →⋆ₐ[ℂ] B}
    (hgen : f (G.genA ℓ) = g (G.genA ℓ)) : f = g := by
  ext x
  have hx : x.1 ∈ StarAlgebra.adjoin ℂ ({G.cstarAdjacencyMatrix ℓ} : Set _) := by
    rw [← G.internalSubalgebra_eq_adjoin ℓ]
    exact x.2
  rw [← StarSubalgebra.mem_toSubalgebra, StarAlgebra.adjoin_toSubalgebra] at hx
  have hall : ∀ M (_ : M ∈ Algebra.adjoin ℂ
      ({G.cstarAdjacencyMatrix ℓ} ∪ star ({G.cstarAdjacencyMatrix ℓ} : Set _))),
      ∃ hM' : M ∈ G.internalSubalgebra ℓ,
        f (InternalAlgebra.mk M hM') = g (InternalAlgebra.mk M hM') := by
    intro M hM
    induction hM using Algebra.adjoin_induction with
    | mem u hu =>
      rcases hu with rfl | hu
      · exact ⟨StarAlgebra.elemental.self_mem ℂ _, hgen⟩
      · have hsu : u = star (G.cstarAdjacencyMatrix ℓ) := by
          have : star u = G.cstarAdjacencyMatrix ℓ := by simpa using hu
          rw [← this, star_star]
        subst hsu
        refine ⟨StarAlgebra.elemental.star_self_mem ℂ _, ?_⟩
        have h1 : InternalAlgebra.mk (ℓ := ℓ) (star (G.cstarAdjacencyMatrix ℓ))
            (StarAlgebra.elemental.star_self_mem ℂ _) = star (G.genA ℓ) := rfl
        rw [h1, map_star, map_star, hgen]
    | algebraMap r =>
      refine ⟨algebraMap_mem _ r, ?_⟩
      have h1 : InternalAlgebra.mk (ℓ := ℓ) (algebraMap ℂ _ r) (algebraMap_mem _ r) =
          algebraMap ℂ (G.InternalAlgebra ℓ) r := rfl
      rw [h1, AlgHomClass.commutes, AlgHomClass.commutes]
    | add u v _ _ ihu ihv =>
      rcases ihu with ⟨hu', hfu⟩
      rcases ihv with ⟨hv', hfv⟩
      refine ⟨add_mem hu' hv', ?_⟩
      have h1 : InternalAlgebra.mk (ℓ := ℓ) (u + v) (add_mem hu' hv') =
          InternalAlgebra.mk (ℓ := ℓ) u hu' + InternalAlgebra.mk (ℓ := ℓ) v hv' := rfl
      rw [h1, map_add, map_add, hfu, hfv]
    | mul u v _ _ ihu ihv =>
      rcases ihu with ⟨hu', hfu⟩
      rcases ihv with ⟨hv', hfv⟩
      refine ⟨mul_mem hu' hv', ?_⟩
      have h1 : InternalAlgebra.mk (ℓ := ℓ) (u * v) (mul_mem hu' hv') =
          InternalAlgebra.mk (ℓ := ℓ) u hu' * InternalAlgebra.mk (ℓ := ℓ) v hv' := rfl
      rw [h1, map_mul, map_mul, hfu, hfv]
  rcases hall x.1 hx with ⟨_, hfx⟩
  exact hfx

/-- Every element of `𝒜_int(G, ℓ)` is fixed by unitary conjugation by the permutation matrix of
every graph automorphism `φ : G ≅ G` (equivalently, commutes with `cstarPermMat σ`). -/
theorem InternalAlgebra.permConj_eq_self_of_aut {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (σ : Equiv.Perm (Fin n))
    (hσ : cstarPermConj σ (G.cstarAdjacencyMatrix ℓ) = G.cstarAdjacencyMatrix ℓ)
    (x : G.InternalAlgebra ℓ) :
    cstarPermConj σ (InternalAlgebra.toCStarMatrix ℓ x) = InternalAlgebra.toCStarMatrix ℓ x := by
  let f : G.InternalAlgebra ℓ →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    (cstarPermConj σ).toStarAlgHom.comp (InternalAlgebra.toCStarMatrix ℓ)
  let g : G.InternalAlgebra ℓ →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    InternalAlgebra.toCStarMatrix ℓ
  have hfg : f = g := InternalAlgebra.starAlgHom_ext G (by simpa [f, g] using hσ)
  exact congrFun (congrArg DFunLike.coe hfg) x

theorem InternalAlgebra.commute_cstarPermMat_of_aut {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (σ : Equiv.Perm (Fin n))
    (hσ : cstarPermConj σ (G.cstarAdjacencyMatrix ℓ) = G.cstarAdjacencyMatrix ℓ)
    (x : G.InternalAlgebra ℓ) :
    Commute (InternalAlgebra.toCStarMatrix ℓ x) (cstarPermMat σ) := by
  have hfix := InternalAlgebra.permConj_eq_self_of_aut G ℓ σ hσ x
  rw [cstarPermConj_apply] at hfix
  rw [Commute, SemiconjBy]
  calc
    InternalAlgebra.toCStarMatrix ℓ x * cstarPermMat σ
      = (cstarPermMat σ * cstarPermMat σ⁻¹) *
          (InternalAlgebra.toCStarMatrix ℓ x * cstarPermMat σ) := by
        rw [cstarPermMat_mul_inv_self, one_mul]
    _ = cstarPermMat σ * (cstarPermMat σ⁻¹ * InternalAlgebra.toCStarMatrix ℓ x *
          cstarPermMat σ) := by
        simp only [mul_assoc]
    _ = cstarPermMat σ * InternalAlgebra.toCStarMatrix ℓ x := by
        rw [hfix]

/-- Given `cstarPermConj σ A₁ = A₂`, conjugation maps `G₁.internalSubalgebra ℓ₁` into
`G₂.internalSubalgebra ℓ₂`. -/
theorem cstarPermConj_mem_internalSubalgebra {G₁ G₂ : AcyclicMultigraph.{u}}
    {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) (σ : Equiv.Perm (Fin n))
    (hσ : cstarPermConj σ (G₁.cstarAdjacencyMatrix ℓ₁) = G₂.cstarAdjacencyMatrix ℓ₂)
    {M : CStarMatrix (Fin n) (Fin n) ℂ} (hM : M ∈ G₁.internalSubalgebra ℓ₁) :
    cstarPermConj σ M ∈ G₂.internalSubalgebra ℓ₂ := by
  rw [G₁.internalSubalgebra_eq_adjoin ℓ₁, ← StarSubalgebra.mem_toSubalgebra,
    StarAlgebra.adjoin_toSubalgebra] at hM
  induction hM using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with rfl | hu
    · rw [hσ]
      exact StarAlgebra.elemental.self_mem ℂ _
    · have hsu : u = star (G₁.cstarAdjacencyMatrix ℓ₁) := by
        have : star u = G₁.cstarAdjacencyMatrix ℓ₁ := by simpa using hu
        rw [← this, star_star]
      subst hsu
      rw [map_star, hσ]
      exact StarAlgebra.elemental.star_self_mem ℂ _
  | algebraMap r =>
    rw [AlgEquivClass.commutes]
    exact algebraMap_mem _ r
  | add u v _ _ ihu ihv =>
    rw [map_add]
    exact add_mem ihu ihv
  | mul u v _ _ ihu ihv =>
    rw [map_mul]
    exact mul_mem ihu ihv

/-- Helper computing `cstarPermConj σ A₁ = A₂` for the permutation induced by `φ : G₁ ≅ G₂`. -/
theorem cstarPermConj_cstarAdjacencyMatrix_of_iso {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    cstarPermConj ((ℓ₂.trans φ.nodeEquiv.symm).trans ℓ₁.symm) (G₁.cstarAdjacencyMatrix ℓ₁) =
      G₂.cstarAdjacencyMatrix ℓ₂ := by
  let σ : Equiv.Perm (Fin n) := (ℓ₂.trans φ.nodeEquiv.symm).trans ℓ₁.symm
  change cstarOfMatrixEquiv n
      (permMat ℂ σ⁻¹ * G₁.adjacencyMatrixOver ℂ ℓ₁ * permMat ℂ σ) =
    cstarOfMatrixEquiv n (G₂.adjacencyMatrixOver ℂ ℓ₂)
  congr 1
  rw [← permMat_inv, ← G₁.toDirectedMultigraph.adjacencyMatrixOver_relabel ℂ ℓ₁ σ]
  ext i j
  simp only [DirectedMultigraph.adjacencyMatrixOver_apply,
    DirectedMultigraph.adjacencyMatrix_apply]
  congr 1
  have hi : φ.nodeEquiv ((σ.trans ℓ₁) i) = ℓ₂ i := by simp [σ]
  have hj : φ.nodeEquiv ((σ.trans ℓ₁) j) = ℓ₂ j := by simp [σ]
  exact Nat.card_congr
    ((φ.channelBetweenEquiv ((σ.trans ℓ₁) i) ((σ.trans ℓ₁) j)).trans
      (G₂.toDirectedMultigraph.channelBetweenCongr hi hj))

/-- Canonical Unital C⋆-Algebra Isomorphism induced by any graph isomorphism `φ : G₁ ≅ G₂` and
temporary node labelings `ℓ₁, ℓ₂`. -/
noncomputable def internalAlgebraEquivOfIso {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    G₁.InternalAlgebra ℓ₁ ≃⋆ₐ[ℂ] G₂.InternalAlgebra ℓ₂ :=
  let σ : Equiv.Perm (Fin n) := (ℓ₂.trans φ.nodeEquiv.symm).trans ℓ₁.symm
  have hσ : cstarPermConj σ (G₁.cstarAdjacencyMatrix ℓ₁) = G₂.cstarAdjacencyMatrix ℓ₂ :=
    cstarPermConj_cstarAdjacencyMatrix_of_iso φ ℓ₁ ℓ₂
  have hσ_inv : cstarPermConj σ⁻¹ (G₂.cstarAdjacencyMatrix ℓ₂) = G₁.cstarAdjacencyMatrix ℓ₁ := by
    rw [← hσ, cstarPermConj_apply, cstarPermConj_apply, inv_inv]
    simp only [mul_assoc, cstarPermMat_mul_inv_self, mul_one]
    rw [← mul_assoc, cstarPermMat_mul_inv_self, one_mul]
  { toFun := fun x ↦ ⟨cstarPermConj σ x.1, cstarPermConj_mem_internalSubalgebra ℓ₁ ℓ₂ σ hσ x.2⟩
    invFun := fun y ↦
      ⟨cstarPermConj σ⁻¹ y.1, cstarPermConj_mem_internalSubalgebra ℓ₂ ℓ₁ σ⁻¹ hσ_inv y.2⟩
    left_inv := fun x ↦ by
      apply InternalAlgebra.ext
      change cstarPermConj σ⁻¹ (cstarPermConj σ x.1) = x.1
      exact (cstarPermConj σ).left_inv x.1
    right_inv := fun y ↦ by
      apply InternalAlgebra.ext
      change cstarPermConj σ (cstarPermConj σ⁻¹ y.1) = y.1
      exact (cstarPermConj σ).right_inv y.1
    map_mul' := fun x y ↦ by
      apply InternalAlgebra.ext
      exact map_mul (cstarPermConj σ) x.1 y.1
    map_add' := fun x y ↦ by
      apply InternalAlgebra.ext
      exact map_add (cstarPermConj σ) x.1 y.1
    map_smul' := fun r x ↦ by
      apply InternalAlgebra.ext
      exact map_smul (cstarPermConj σ) r x.1
    map_star' := fun x ↦ by
      apply InternalAlgebra.ext
      exact map_star (cstarPermConj σ) x.1 }

@[simp]
theorem internalAlgebraEquivOfIso_genA {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ (G₁.genA ℓ₁) = G₂.genA ℓ₂ := by
  apply InternalAlgebra.ext
  exact cstarPermConj_cstarAdjacencyMatrix_of_iso φ ℓ₁ ℓ₂

@[simp]
theorem internalAlgebraEquivOfIso_retardedPropagatorElem {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) (z : ℂ) :
    internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ (G₁.retardedPropagatorElem ℓ₁ z) =
      G₂.retardedPropagatorElem ℓ₂ z := by
  unfold retardedPropagatorElem
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_pow, map_smul, internalAlgebraEquivOfIso_genA]

@[simp]
theorem internalAlgebraEquivOfIso_causalPropagatorElem {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) (z : ℂ) :
    internalAlgebraEquivOfIso φ ℓ₁ ℓ₂ (G₁.causalPropagatorElem ℓ₁ z) =
      G₂.causalPropagatorElem ℓ₂ z := by
  rw [causalPropagatorElem, map_sub, map_star, internalAlgebraEquivOfIso_retardedPropagatorElem,
    causalPropagatorElem]

/-- Any two graph isomorphisms `φ₁, φ₂ : G₁ ≅ G₂` induce the exact same canonical C⋆-algebra
isomorphism `𝒜_int(G₁, ℓ₁) ≃⋆ₐ[ℂ] 𝒜_int(G₂, ℓ₂)`. -/
theorem internalAlgebraEquivOfIso_indep {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ₁ φ₂ : Iso G₁ G₂) {n : ℕ} (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) :
    internalAlgebraEquivOfIso φ₁ ℓ₁ ℓ₂ = internalAlgebraEquivOfIso φ₂ ℓ₁ ℓ₂ := by
  have hhom : (internalAlgebraEquivOfIso φ₁ ℓ₁ ℓ₂).toStarAlgHom =
      (internalAlgebraEquivOfIso φ₂ ℓ₁ ℓ₂).toStarAlgHom :=
    InternalAlgebra.starAlgHom_ext G₁ (by simp)
  exact StarAlgEquiv.ext fun x ↦ congrFun (congrArg DFunLike.coe hhom) x

/-- The canonical isomorphism on `Iso.refl` is the identity, and composition of graph isomorphisms
corresponds strictly to composition of C⋆-algebra isomorphisms. -/
theorem internalAlgebraEquivOfIso_refl {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    internalAlgebraEquivOfIso (DirectedMultigraph.Iso.refl G.toDirectedMultigraph) ℓ ℓ =
      StarAlgEquiv.refl ℂ (G.InternalAlgebra ℓ) := by
  have hhom :
      (internalAlgebraEquivOfIso (DirectedMultigraph.Iso.refl G.toDirectedMultigraph)
        ℓ ℓ).toStarAlgHom = (StarAlgEquiv.refl ℂ (G.InternalAlgebra ℓ)).toStarAlgHom :=
    InternalAlgebra.starAlgHom_ext G (by simp)
  exact StarAlgEquiv.ext fun x ↦ congrFun (congrArg DFunLike.coe hhom) x

theorem internalAlgebraEquivOfIso_trans {G₁ G₂ G₃ : AcyclicMultigraph.{u}}
    (φ : Iso G₁ G₂) (ψ : Iso G₂ G₃) {n : ℕ}
    (ℓ₁ : Fin n ≃ G₁.Node) (ℓ₂ : Fin n ≃ G₂.Node) (ℓ₃ : Fin n ≃ G₃.Node) :
    internalAlgebraEquivOfIso (φ.trans ψ) ℓ₁ ℓ₃ =
      (internalAlgebraEquivOfIso φ ℓ₁ ℓ₂).trans (internalAlgebraEquivOfIso ψ ℓ₂ ℓ₃) := by
  have hhom : (internalAlgebraEquivOfIso (φ.trans ψ) ℓ₁ ℓ₃).toStarAlgHom =
      ((internalAlgebraEquivOfIso φ ℓ₁ ℓ₂).trans
        (internalAlgebraEquivOfIso ψ ℓ₂ ℓ₃)).toStarAlgHom :=
    InternalAlgebra.starAlgHom_ext G₁ (by simp)
  exact StarAlgEquiv.ext fun x ↦ congrFun (congrArg DFunLike.coe hhom) x

end CanonicalIsomorphismsAndSymmetry

section AxiomaticStructuralTheorems

/-- `𝒜_int(G, ℓ)` is nontrivial (`1 ≠ 0`) if and only if nodes are present (`Nonempty G.Node`),
i.e., the system is not the null system. -/
theorem nontrivial_internalAlgebra_iff {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    Nontrivial (G.InternalAlgebra ℓ) ↔ Nonempty G.Node := by
  constructor
  · intro hnt
    by_contra hne
    have : IsEmpty G.Node := not_nonempty_iff.mp hne
    have : IsEmpty (Fin n) := ⟨fun i ↦ isEmptyElim (ℓ i)⟩
    have : Subsingleton (CStarMatrix (Fin n) (Fin n) ℂ) :=
      ⟨fun M₁ M₂ ↦ CStarMatrix.ext fun i _ ↦ isEmptyElim i⟩
    have : Subsingleton (G.InternalAlgebra ℓ) :=
      ⟨fun x y ↦ InternalAlgebra.ext (Subsingleton.elim _ _)⟩
    exact false_of_nontrivial_of_subsingleton (G.InternalAlgebra ℓ)
  · intro hne
    have : Nonempty (Fin n) := ⟨ℓ.symm (Classical.arbitrary G.Node)⟩
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h01
    have hval := congrArg (InternalAlgebra.toCStarMatrix ℓ) h01
    rw [map_zero, map_one] at hval
    have i0 : Fin n := Classical.arbitrary (Fin n)
    have hdiag := congrFun (congrFun hval i0) i0
    simp at hdiag

/-- If `G` has no channels (`IsEmpty G.Channel`), then `G.genA ℓ = 0` and every element of
`𝒜_int(G, ℓ)` is a scalar multiple of `1` (`ℂ • 1`). -/
theorem genA_eq_zero_iff_isEmpty_channel [Finite G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    G.genA ℓ = 0 ↔ IsEmpty G.Channel := by
  constructor
  · intro h0
    refine ⟨fun e ↦ ?_⟩
    let i := ℓ.symm (G.src e)
    let j := ℓ.symm (G.tgt e)
    have hi : ℓ i = G.src e := ℓ.apply_symm_apply _
    have hj : ℓ j = G.tgt e := ℓ.apply_symm_apply _
    have hmat := congrArg (InternalAlgebra.toCStarMatrix ℓ) h0
    rw [toCStarMatrix_genA, map_zero] at hmat
    have hentry := congrFun (congrFun hmat i) j
    change ((Nat.card (G.ChannelBetween (ℓ i) (ℓ j)) : ℕ) : ℂ) = 0 at hentry
    have hcard0 : Nat.card (G.ChannelBetween (ℓ i) (ℓ j)) = 0 := Nat.cast_eq_zero.mp hentry
    have hc : G.ChannelBetween (ℓ i) (ℓ j) := ⟨e, hi.symm, hj.symm⟩
    have hpos : 0 < Nat.card (G.ChannelBetween (ℓ i) (ℓ j)) := @Nat.card_pos _ ⟨hc⟩ inferInstance
    omega
  · intro hEmpty
    apply InternalAlgebra.ext
    rw [toCStarMatrix_genA, map_zero]
    ext i j
    change ((Nat.card (G.ChannelBetween (ℓ i) (ℓ j)) : ℕ) : ℂ) = 0
    have : IsEmpty (G.ChannelBetween (ℓ i) (ℓ j)) := ⟨fun c ↦ isEmptyElim c.1⟩
    simp

theorem internalAlgebra_eq_scalars_of_isEmpty_channel [Finite G.Channel]
    [IsEmpty G.Channel] {n : ℕ} (ℓ : Fin n ≃ G.Node) (x : G.InternalAlgebra ℓ) :
    ∃ c : ℂ, x = algebraMap ℂ (G.InternalAlgebra ℓ) c := by
  have hA0 : G.cstarAdjacencyMatrix ℓ = 0 := by
    have := (G.genA_eq_zero_iff_isEmpty_channel ℓ).mpr inferInstance
    simpa [toCStarMatrix_genA] using congrArg (InternalAlgebra.toCStarMatrix ℓ) this
  have hx : x.1 ∈ StarAlgebra.adjoin ℂ ({G.cstarAdjacencyMatrix ℓ} : Set _) := by
    rw [← G.internalSubalgebra_eq_adjoin ℓ]
    exact x.2
  rw [hA0, ← StarSubalgebra.mem_toSubalgebra, StarAlgebra.adjoin_toSubalgebra] at hx
  have hscalar : ∀ M ∈ Algebra.adjoin ℂ (({0} ∪ star ({0} : Set (CStarMatrix (Fin n) (Fin n) ℂ))) :
      Set (CStarMatrix (Fin n) (Fin n) ℂ)), ∃ c : ℂ, M = algebraMap ℂ _ c := by
    intro M hM
    induction hM using Algebra.adjoin_induction with
    | mem u hu =>
      rcases hu with rfl | hu
      · exact ⟨0, by simp⟩
      · have hu0 : u = 0 := by
          have : star u = 0 := by simpa using hu
          simpa [this] using (star_star u).symm
        exact ⟨0, by simp [hu0]⟩
    | algebraMap r => exact ⟨r, rfl⟩
    | add _ _ _ _ ihu ihv =>
      rcases ihu with ⟨c₁, rfl⟩
      rcases ihv with ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, (map_add _ _ _).symm⟩
    | mul _ _ _ _ ihu ihv =>
      rcases ihu with ⟨c₁, rfl⟩
      rcases ihv with ⟨c₂, rfl⟩
      exact ⟨c₁ * c₂, (map_mul _ _ _).symm⟩
  rcases hscalar x.1 hx with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  apply InternalAlgebra.ext
  exact hc

/-- For any finite acyclic directed multigraph `G` with temporary node labeling `ℓ`, the internal
channel C⋆-algebra `𝒜_int(G, ℓ)` is commutative if and only if `G` has no channels
(`IsEmpty G.Channel`). Equivalently, the presence of even a single directed channel forces
`[Aᴴ, A] ≠ 0` and strict non-commutativity of `𝒜_int(G, ℓ)`. -/
theorem isMulCommutative_internalAlgebra_iff_isEmpty_channel [Finite G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    IsMulCommutative (G.InternalAlgebra ℓ) ↔ IsEmpty G.Channel := by
  constructor
  · intro hcomm
    have hnorm : Commute (star (G.genA ℓ)) (G.genA ℓ) := hcomm.is_comm.comm _ _
    have hA0 : G.genA ℓ = 0 :=
      eq_zero_of_commute_star_of_isNilpotent hnorm (G.isNilpotent_genA ℓ)
    exact (G.genA_eq_zero_iff_isEmpty_channel ℓ).mp hA0
  · intro hEmpty
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    obtain ⟨c₁, rfl⟩ := G.internalAlgebra_eq_scalars_of_isEmpty_channel ℓ x
    obtain ⟨c₂, rfl⟩ := G.internalAlgebra_eq_scalars_of_isEmpty_channel ℓ y
    rw [← map_mul, mul_comm c₁ c₂, map_mul]

/-- Explicit non-commutativity witness: whenever `Nonempty G.Channel`, `star A * A ≠ A * star A` in
`𝒜_int(G, ℓ)`. -/
theorem star_genA_mul_ne_mul_star_genA [Finite G.Channel] [Nonempty G.Channel]
    {n : ℕ} (ℓ : Fin n ≃ G.Node) :
    star (G.genA ℓ) * G.genA ℓ ≠ G.genA ℓ * star (G.genA ℓ) := by
  intro hcomm
  have hA0 : G.genA ℓ = 0 :=
    eq_zero_of_commute_star_of_isNilpotent hcomm (G.isNilpotent_genA ℓ)
  have hEmpty := (G.genA_eq_zero_iff_isEmpty_channel ℓ).mp hA0
  exact not_nonempty_iff.mpr hEmpty inferInstance

end AxiomaticStructuralTheorems

end AcyclicMultigraph
