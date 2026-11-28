module

public import BoundedSystem.Infinite
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
This module develops the foliation theory of maximal spacelike slices and derives exact kinematic
obstructions to unitary slice-to-slice evolution from Axioms 4 and 5:

* `MaximalSlice G`: the type of maximal spacelike slices equipped with the canonical causal
  `PartialOrder` (`S₁ ≤ S₂ ↔ weakPastOfSlice S₁.carrier ⊆ weakPastOfSlice S₂.carrier`), proved
  antisymmetric via uniqueness of the inclusive past `I⁻(S) ∪ S`, equivalent to
  `∀ u ∈ S₁.carrier, ∃ v ∈ S₂.carrier, u ≤ v`, and functorial (`OrderIso`) under multigraph
  isomorphisms `φ : G₁ ≅ G₂`.
* Elementary slice advance (`advanceSlice G S w = insert w (S \ causalPast w)`) is always a
  spacelike slice for `w ∈ I⁺(S)`, extending via Zorn's lemma to a strictly later maximal slice
  `S < S'` containing `w`. A maximal slice `S` has a strictly later maximal slice iff `I⁺(S)` is
  non-empty.
* Axiom-4-admissible causal transfer matrices `IsCausalTransfer G ℓ₁ ℓ₂ T` (`T i j = 0` whenever
  `¬ (ℓ₁ i ≤ ℓ₂ j)`) between finite labeled slices.
* Kinematic cardinality obstructions: any unitary transfer `U : Matrix (Fin m) (Fin n) ℂ`
  (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`) forces `m = n` (via `trace_mul_comm`), any isometric transfer
  (`Tᴴ * T = 1`) forces `n ≤ m`, and any co-isometric transfer (`T * Tᴴ = 1`) forces `m ≤ n`.
* Exact Unitary Foliation Characterization (`exists_unitary_causalTransfer_iff`): a unitary
  Axiom-4-admissible transfer matrix `U : Matrix (Fin n) (Fin n) ℂ` between two `n`-node slices
  exists if and only if there is a causal matching `σ : Perm (Fin n)` with `ℓ₁ (σ j) ≤ ℓ₂ j` for
  all `j` (necessity via `Matrix.det_apply`, sufficiency via `permMat ℂ σ`).
-/

@[expose] public section

open scoped Matrix Finset

universe u

namespace AcyclicMultigraph

section MaximalSliceOrder

variable (G : AcyclicMultigraph.{u})

/-- Inclusive causal past `J⁻(S) = I⁻(S) ∪ S` of a node set `S`. -/
def weakPastOfSlice (S : Set G.Node) : Set G.Node :=
  G.strictPastOfSlice S ∪ S

theorem mem_weakPastOfSlice_iff {S : Set G.Node} {v : G.Node} :
    v ∈ G.weakPastOfSlice S ↔ ∃ u ∈ S, G.toCausalNode v ≤ G.toCausalNode u := by
  constructor
  · rintro (⟨u, hu, hlt⟩ | hv)
    · exact ⟨u, hu, hlt.le⟩
    · exact ⟨v, hv, le_rfl⟩
  · rintro ⟨u, hu, hle⟩
    by_cases hvu : v = u
    · exact Or.inr (hvu ▸ hu)
    · have hne : G.toCausalNode v ≠ G.toCausalNode u :=
        fun heq ↦ hvu (G.toCausalNode.injective heq)
      exact Or.inl ⟨u, hu, lt_of_le_of_ne hle hne⟩

/-- A maximal spacelike slice is uniquely determined by its inclusive causal past `I⁻(S) ∪ S`. -/
theorem eq_of_weakPastOfSlice_eq {S₁ S₂ : Set G.Node}
    (h₁ : G.IsSpacelikeSlice S₁) (h₂ : G.IsSpacelikeSlice S₂)
    (heq : G.weakPastOfSlice S₁ = G.weakPastOfSlice S₂) : S₁ = S₂ := by
  have hsub : ∀ {A B : Set G.Node}, G.IsSpacelikeSlice A →
      G.weakPastOfSlice A ⊆ G.weakPastOfSlice B →
      G.weakPastOfSlice B ⊆ G.weakPastOfSlice A → A ⊆ B := by
    intro A B hA hAB hBA u huA
    have huB : u ∈ G.weakPastOfSlice B := hAB (Or.inr huA)
    rcases G.mem_weakPastOfSlice_iff.mp huB with ⟨v, hvB, huv⟩
    have hvA : v ∈ G.weakPastOfSlice A := hBA (Or.inr hvB)
    rcases G.mem_weakPastOfSlice_iff.mp hvA with ⟨w, hwA, hvw⟩
    have huw : G.toCausalNode u ≤ G.toCausalNode w := le_trans huv hvw
    have hu_eq_w : u = w := by
      by_contra hne
      exact (hA huA hwA hne).1 huw
    have hu_eq_v : u = v := by
      apply G.toCausalNode.injective
      exact le_antisymm huv (hu_eq_w ▸ hvw)
    exact hu_eq_v ▸ hvB
  exact Set.Subset.antisymm (hsub h₁ heq.subset heq.symm.subset)
    (hsub h₂ heq.symm.subset heq.subset)

/-- The type of maximal spacelike slices of an acyclic multigraph `G`. -/
@[ext]
structure MaximalSlice : Type u where
  /-- The underlying set of nodes. -/
  carrier : Set G.Node
  /-- Proof that `carrier` is a maximal spacelike slice. -/
  isMaximal : G.IsMaximalSpacelikeSlice carrier

instance instPartialOrderMaximalSlice : PartialOrder G.MaximalSlice where
  le S₁ S₂ := G.weakPastOfSlice S₁.carrier ⊆ G.weakPastOfSlice S₂.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm S₁ S₂ h₁₂ h₂₁ := MaximalSlice.ext <|
    G.eq_of_weakPastOfSlice_eq S₁.isMaximal.prop S₂.isMaximal.prop
      (Set.Subset.antisymm h₁₂ h₂₁)

/-- `S₁ ≤ S₂` in `MaximalSlice G` if and only if every node of `S₁` lies in the causal past of some
node of `S₂`. -/
theorem maximalSlice_le_iff {S₁ S₂ : G.MaximalSlice} :
    S₁ ≤ S₂ ↔ ∀ u ∈ S₁.carrier, ∃ v ∈ S₂.carrier, G.toCausalNode u ≤ G.toCausalNode v := by
  constructor
  · intro hle u hu
    exact G.mem_weakPastOfSlice_iff.mp (hle (Or.inr hu))
  · intro hall x hx
    rcases G.mem_weakPastOfSlice_iff.mp hx with ⟨u, hu, hxu⟩
    rcases hall u hu with ⟨v, hv, huv⟩
    exact G.mem_weakPastOfSlice_iff.mpr ⟨v, hv, le_trans hxu huv⟩

/-- Multigraph isomorphisms preserve maximality of spacelike slices. -/
theorem isMaximalSpacelikeSlice_image_of_iso {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂)
    {S : Set G₁.Node} (hS : G₁.IsMaximalSpacelikeSlice S) :
    G₂.IsMaximalSpacelikeSlice (φ.nodeEquiv '' S) := by
  have hslice : ∀ A : Set G₁.Node,
      G₁.IsSpacelikeSlice A ↔ G₂.IsSpacelikeSlice (φ.nodeEquiv '' A) := by
    intro A
    constructor
    · rintro hA _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
      have huv : u ≠ v := fun h ↦ hne (congrArg φ.nodeEquiv h)
      exact (causallyIncomparable_iff_of_iso φ u v).mp (hA hu hv huv)
    · intro hA u hu v hv huv
      have hne : φ.nodeEquiv u ≠ φ.nodeEquiv v := fun h ↦ huv (φ.nodeEquiv.injective h)
      exact (causallyIncomparable_iff_of_iso φ u v).mpr
        (hA ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hne)
  refine ⟨(hslice S).mp hS.prop, fun T hT hsub ↦ ?_⟩
  have hpre_slice : G₁.IsSpacelikeSlice (φ.nodeEquiv.symm '' T) := by
    have himg : φ.nodeEquiv '' (φ.nodeEquiv.symm '' T) = T := by
      ext w
      simp
    exact (hslice _).mpr (himg.symm ▸ hT)
  have hpre_sub : S ⊆ φ.nodeEquiv.symm '' T := by
    intro u hu
    exact ⟨φ.nodeEquiv u, hsub ⟨u, hu, rfl⟩, φ.nodeEquiv.symm_apply_apply u⟩
  have hle := hS.le_of_ge hpre_slice hpre_sub
  intro w hw
  exact ⟨φ.nodeEquiv.symm w, hle ⟨w, hw, rfl⟩, φ.nodeEquiv.apply_symm_apply w⟩

/-- Every multigraph isomorphism `φ : G₁ ≅ G₂` transports maximal spacelike slices
order-isomorphically. -/
def Iso.mapMaximalSlice {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂) :
    G₁.MaximalSlice ≃o G₂.MaximalSlice where
  toFun S := ⟨φ.nodeEquiv '' S.carrier, isMaximalSpacelikeSlice_image_of_iso φ S.isMaximal⟩
  invFun T := ⟨φ.symm.nodeEquiv '' T.carrier,
    isMaximalSpacelikeSlice_image_of_iso φ.symm T.isMaximal⟩
  left_inv S := MaximalSlice.ext (by ext u; simp [DirectedMultigraph.Iso.symm])
  right_inv T := MaximalSlice.ext (by ext v; simp [DirectedMultigraph.Iso.symm])
  map_rel_iff' := by
    intro S₁ S₂
    rw [maximalSlice_le_iff, maximalSlice_le_iff]
    constructor
    · intro h u hu
      rcases h (φ.nodeEquiv u) ⟨u, hu, rfl⟩ with ⟨_, ⟨v, hv, rfl⟩, hle⟩
      exact ⟨v, hv, (causal_le_iff_of_iso φ u v).mpr hle⟩
    · rintro h _ ⟨u, hu, rfl⟩
      rcases h u hu with ⟨v, hv, hle⟩
      exact ⟨φ.nodeEquiv v, ⟨v, hv, rfl⟩, (causal_le_iff_of_iso φ u v).mp hle⟩

/-- Elementary advance of a spacelike slice `S` across a node `w ∈ I⁺(S)`: adjoin `w` and drop all
nodes of `S` lying in its causal past `J⁻(w)`. -/
def advanceSlice (S : Set G.Node) (w : G.Node) : Set G.Node :=
  insert w (S \ G.causalPast w)

/-- Advancing a spacelike slice `S` across any node `w ∈ I⁺(S)` produces a valid spacelike slice. -/
theorem isSpacelikeSlice_advanceSlice {S : Set G.Node} (hS : G.IsSpacelikeSlice S)
    {w : G.Node} (hw : w ∈ G.strictFutureOfSlice S) :
    G.IsSpacelikeSlice (G.advanceSlice S w) := by
  rcases hw with ⟨s₀, hs₀, hs₀w⟩
  intro x hx y hy hxy
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨hxS, hxNotPast⟩
  · rcases Set.mem_insert_iff.mp hy with rfl | ⟨hyS, hyNotPast⟩
    · exact (hxy rfl).elim
    · refine ⟨fun hwy ↦ ?_, hyNotPast⟩
      have hlt : G.toCausalNode s₀ < G.toCausalNode y := lt_of_lt_of_le hs₀w hwy
      have hne : s₀ ≠ y := fun h ↦ lt_irrefl _ (h ▸ hlt)
      exact (hS hs₀ hyS hne).1 hlt.le
  · rcases Set.mem_insert_iff.mp hy with rfl | ⟨hyS, _⟩
    · refine ⟨hxNotPast, fun hwx ↦ ?_⟩
      have hlt : G.toCausalNode s₀ < G.toCausalNode x := lt_of_lt_of_le hs₀w hwx
      have hne : s₀ ≠ x := fun h ↦ lt_irrefl _ (h ▸ hlt)
      exact (hS hs₀ hxS hne).1 hlt.le
    · exact hS hxS hyS hxy

/-- Whenever `w ∈ I⁺(S)` lies strictly to the future of a maximal spacelike slice `S`, there exists
a strictly later maximal spacelike slice `S' > S` containing `w`. -/
theorem exists_maximalSlice_gt_of_mem_strictFuture (S : G.MaximalSlice)
    {w : G.Node} (hw : w ∈ G.strictFutureOfSlice S.carrier) :
    ∃ S' : G.MaximalSlice, w ∈ S'.carrier ∧ S < S' := by
  obtain ⟨T, hsub, hmax⟩ := G.exists_maximal_spacelikeSlice (G.advanceSlice S.carrier w)
    (G.isSpacelikeSlice_advanceSlice S.isMaximal.prop hw)
  let S' : G.MaximalSlice := ⟨T, hmax⟩
  have hwT : w ∈ T := hsub (Set.mem_insert w _)
  have hle : S ≤ S' := by
    rw [maximalSlice_le_iff]
    intro u hu
    by_cases hup : u ∈ G.causalPast w
    · exact ⟨w, hwT, hup⟩
    · exact ⟨u, hsub (Set.mem_insert_of_mem w ⟨hu, hup⟩), le_rfl⟩
  have hne : S ≠ S' := by
    intro heq
    have hwS : w ∈ S.carrier := heq ▸ hwT
    have hdisj := (G.spacelikeSlice_disjoint_past_slice_future S.isMaximal.prop).2.1
    exact Set.disjoint_left.mp hdisj hwS hw
  exact ⟨S', hwT, lt_of_le_of_ne hle hne⟩

/-- A maximal spacelike slice `S` admits a strictly later maximal slice `S' > S` if and only if its
strict causal future `I⁺(S)` is non-empty. -/
theorem exists_gt_maximalSlice_iff (S : G.MaximalSlice) :
    (∃ S' : G.MaximalSlice, S < S') ↔ (G.strictFutureOfSlice S.carrier).Nonempty := by
  constructor
  · rintro ⟨S', hlt⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle' : S' ≤ S := by
      intro x hx
      have hpart := (G.maximal_spacelikeSlice_partition S.isMaximal).2.2.2
      have hxU : x ∈ G.strictPastOfSlice S.carrier ∪ S.carrier ∪ G.strictFutureOfSlice S.carrier :=
        by rw [hpart]; trivial
      rw [hemp, Set.union_empty] at hxU
      exact hxU
    exact hlt.not_ge hle'
  · rintro ⟨w, hw⟩
    obtain ⟨S', _, hlt⟩ := G.exists_maximalSlice_gt_of_mem_strictFuture S hw
    exact ⟨S', hlt⟩

end MaximalSliceOrder

section CausalSliceTransfer

variable (G : AcyclicMultigraph.{u})

/-- A transfer matrix `T : Matrix (Fin m) (Fin n) R` between labeled node sets `ℓ₁ : Fin m → G.Node`
and `ℓ₂ : Fin n → G.Node` is Axiom-4-admissible (causal) if `T i j = 0` whenever
`¬ (ℓ₁ i ≤ ℓ₂ j)` in `CausalNode`. -/
def IsCausalTransfer {R : Type*} [Zero R] {m n : ℕ}
    (ℓ₁ : Fin m → G.Node) (ℓ₂ : Fin n → G.Node) (T : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (i : Fin m) (j : Fin n), ¬ (G.toCausalNode (ℓ₁ i) ≤ G.toCausalNode (ℓ₂ j)) → T i j = 0

/-- Two `n`-node slices `ℓ₁, ℓ₂ : Fin n → G.Node` admit a causal matching if there exists a
bijection `σ : Perm (Fin n)` pairing each target `ℓ₂ j` with a causally preceding source
`ℓ₁ (σ j) ≤ ℓ₂ j`. -/
def IsCausalMatching {n : ℕ} (ℓ₁ ℓ₂ : Fin n → G.Node) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, G.toCausalNode (ℓ₁ (σ j)) ≤ G.toCausalNode (ℓ₂ j)

/-- Any unitary matrix `U : Matrix (Fin m) (Fin n) ℂ` (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`) necessarily has
equal dimensions `m = n`. -/
theorem card_eq_of_isUnitary {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℂ}
    (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1) : m = n := by
  have h1 : Matrix.trace (Uᴴ * U) = (n : ℂ) := by
    rw [hL, Matrix.trace_one, Fintype.card_fin]
  have h2 : Matrix.trace (U * Uᴴ) = (m : ℂ) := by
    rw [hR, Matrix.trace_one, Fintype.card_fin]
  have hEq : (m : ℂ) = (n : ℂ) := by
    rw [← h2, ← h1, Matrix.trace_mul_comm]
  exact Nat.cast_injective hEq

/-- Any isometric transfer matrix `T : Matrix (Fin m) (Fin n) ℂ` (`Tᴴ * T = 1`) requires `n ≤ m`
(the codomain dimension must be at least the domain dimension). -/
theorem le_of_isometricTransfer {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℂ}
    (hiso : Tᴴ * T = 1) : n ≤ m := by
  have hinj : Function.Injective T.mulVecLin := by
    intro v₁ v₂ hv
    have h1 := congrArg Tᴴ.mulVecLin hv
    change Tᴴ *ᵥ (T *ᵥ v₁) = Tᴴ *ᵥ (T *ᵥ v₂) at h1
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fin_fun] using hle

/-- Any co-isometric transfer matrix `T : Matrix (Fin m) (Fin n) ℂ` (`T * Tᴴ = 1`) requires
`m ≤ n`. -/
theorem le_of_coisometricTransfer {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℂ}
    (hcoiso : T * Tᴴ = 1) : m ≤ n := by
  have hiso : (Tᴴ)ᴴ * Tᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  exact le_of_isometricTransfer hiso

/-- Any square causal transfer `T : Matrix (Fin n) (Fin n) R` with `T.det ≠ 0` requires a causal
matching between `ℓ₁` and `ℓ₂`. -/
theorem isCausalMatching_of_det_ne_zero {R : Type*} [CommRing R] {n : ℕ}
    {ℓ₁ ℓ₂ : Fin n → G.Node} {T : Matrix (Fin n) (Fin n) R}
    (hT : G.IsCausalTransfer ℓ₁ ℓ₂ T) (hdet : T.det ≠ 0) :
    G.IsCausalMatching ℓ₁ ℓ₂ := by
  rw [Matrix.det_apply] at hdet
  have hex : ∃ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • ∏ j : Fin n, T (σ j) j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hdet (Finset.sum_eq_zero fun σ _ ↦ hall σ)
  rcases hex with ⟨σ, hσ⟩
  refine ⟨σ, fun j ↦ ?_⟩
  by_contra hnotle
  have hzero : ∏ k : Fin n, T (σ k) k = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (hT (σ j) j hnotle)
  rw [hzero, smul_zero] at hσ
  exact hσ rfl

/-- Any unitary square causal transfer `U : Matrix (Fin n) (Fin n) ℂ` requires a causal matching
between `ℓ₁` and `ℓ₂`. -/
theorem isCausalMatching_of_isUnitaryCausalTransfer {n : ℕ}
    {ℓ₁ ℓ₂ : Fin n → G.Node} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : G.IsCausalTransfer ℓ₁ ℓ₂ U) (hL : Uᴴ * U = 1) :
    G.IsCausalMatching ℓ₁ ℓ₂ := by
  have hdet : U.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hL
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  exact G.isCausalMatching_of_det_ne_zero hU hdet

/-- Every causal matching `σ` is realized by the unitary permutation transfer `permMat ℂ σ`. -/
theorem exists_unitary_causalTransfer_of_isCausalMatching {n : ℕ}
    {ℓ₁ ℓ₂ : Fin n → G.Node} (hmatch : G.IsCausalMatching ℓ₁ ℓ₂) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ G.IsCausalTransfer ℓ₁ ℓ₂ U := by
  rcases hmatch with ⟨σ, hσ⟩
  refine ⟨permMat ℂ σ, conjTranspose_permMat_mul_self ℂ σ,
    permMat_mul_conjTranspose_self ℂ σ, fun i j hnotle ↦ ?_⟩
  have hne : σ.symm i ≠ j := fun h ↦ by
    have h' : σ j = i := (σ.symm_apply_eq.mp h).symm
    exact hnotle (h' ▸ hσ j)
  simp [permMat, Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hne]

/-- A unitary Axiom-4-admissible transfer operator between two `n`-node slices exists if and only if
they admit a causal matching. -/
theorem exists_unitary_causalTransfer_iff {n : ℕ} (ℓ₁ ℓ₂ : Fin n → G.Node) :
    (∃ U : Matrix (Fin n) (Fin n) ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ G.IsCausalTransfer ℓ₁ ℓ₂ U) ↔
      G.IsCausalMatching ℓ₁ ℓ₂ :=
  ⟨fun ⟨_, hL, _, hU⟩ ↦ G.isCausalMatching_of_isUnitaryCausalTransfer hU hL,
   G.exists_unitary_causalTransfer_of_isCausalMatching⟩

/-- No unitary transfer matrix can exist between two slices of unequal cardinality (`m ≠ n`),
forcing isometric embedding (`m < n`) or non-unitary information loss (`m > n`). -/
theorem no_unitary_transfer_of_ne_card {m n : ℕ} (hne : m ≠ n)
    (U : Matrix (Fin m) (Fin n) ℂ) : ¬ (Uᴴ * U = 1 ∧ U * Uᴴ = 1) :=
  fun ⟨hL, hR⟩ ↦ hne (card_eq_of_isUnitary hL hR)

end CausalSliceTransfer

end AcyclicMultigraph
