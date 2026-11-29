module

public import BoundedSystem.Propagator
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Order.Zorn

/-!
This module extends the theory of bounded systems `B = [(N, E, s, t)]_≅` to arbitrary non-finite
acyclic directed multigraph:

* Causal future `J⁺(u)`, causal past `J⁻(u)`, order-convex causal diamonds `J⁺(u) ∩ J⁻(v)`,
  spacelike slices (`IsSpacelikeSlice`), Zorn existence of maximal spacelike slices
  containing any given slice or node (`exists_maximal_spacelikeSlice`), and the
  Global Past–Present–Future Partition Theorem (`maximal_spacelikeSlice_partition`):
  every maximal spacelike slice `S` partitions `G.Node` into the disjoint union
  `I⁻(S) ⊔ S ⊔ I⁺(S)`.
* Every non-empty acyclic multigraph of bounded causal depth (`HasBoundedDepth G d`)
  possesses both a causal source and a causal sink regardless of node cardinality or degree
  (`exists_source_of_hasBoundedDepth`, `exists_sink_of_hasBoundedDepth`). Well-foundedness
  of the causal past is characterized by absence of infinite descending causal chains.
  Explicit infinite bounded systems prove sharpness: `intChain` (`ℤ` with `k → k + 1`)
  has no source, no sink, and no bounded depth, whereas `infiniteParallelGraph` and
  `infiniteStarGraph` violate local finiteness and bounded degree yet have bounded depth `2`.
* Defined for arbitrary `G` as `G.TotalWalk →₀ R` with walk-concatenation multiplication,
  orthogonal node idempotents `e_u`, channel generators, functorial isomorphism transport,
  and an explicit net of finite-region idempotent local units `e_S = ∑_{u ∈ S} e_u`.
  * Over any nontrivial ring `R`, `PathAlgebra R G` admits a left (equivalently two-sided)
    unit iff `Finite G.Node`, independently of channel cardinality or local finiteness.
  * For any `AcyclicMultigraph G` (even uncountable, infinite-degree, infinite-depth),
    every finitely supported positive-length element `x ∈ posWalkIdeal R G` satisfies
    `x^(|V_x| + 1) = 0` and is nilpotent in the unitization `Unitization R (PathAlgebra R G)`.
  * Every `x ∈ posWalkIdeal R G` admits a unique terminating retarded quasi-inverse
    `q(x) = ∑_{k=0}^{|V_x|} x^(k+1)` satisfying the exact Dyson equations
    `q(x) - x * q(x) = x = q(x) - q(x) * x`, inverting `1 - inr x` in
    `Unitization R (PathAlgebra R G)`, and satisfying the first resolvent identity.
-/

@[expose] public section

open scoped Finset

universe u v

namespace AcyclicMultigraph

section CausalGeometry

variable (G : AcyclicMultigraph.{u})

/-- Any directed walk of strictly positive length induces a strict causal precedence `u < v`. -/
theorem causal_lt_of_pos_walk {u v : G.Node} (p : G.Walk u v) (hp : 0 < p.length) :
    G.toCausalNode u < G.toCausalNode v := by
  refine ⟨⟨p⟩, ?_⟩
  rintro ⟨q⟩
  dsimp [toCausalNode] at q
  have h0 := G.acyclic u (p.comp q)
  rw [DirectedMultigraph.Walk.length_comp] at h0
  omega

/-- The causal future `J⁺(u) = { v | u ≤ v }` of a node `u` in `G`. -/
def causalFuture (u : G.Node) : Set G.Node :=
  { v | G.toCausalNode u ≤ G.toCausalNode v }

/-- The causal past `J⁻(u) = { v | v ≤ u }` of a node `u` in `G`. -/
def causalPast (u : G.Node) : Set G.Node :=
  { v | G.toCausalNode v ≤ G.toCausalNode u }

/-- The causal diamond (Alexandrov interval) `J⁺(u) ∩ J⁻(v) = { w | u ≤ w ≤ v }`. -/
def causalDiamond (u v : G.Node) : Set G.Node :=
  G.causalFuture u ∩ G.causalPast v

@[simp]
theorem mem_causalFuture {u v : G.Node} :
    v ∈ G.causalFuture u ↔ G.toCausalNode u ≤ G.toCausalNode v :=
  Iff.rfl

@[simp]
theorem mem_causalPast {u v : G.Node} :
    v ∈ G.causalPast u ↔ G.toCausalNode v ≤ G.toCausalNode u :=
  Iff.rfl

@[simp]
theorem mem_causalDiamond {u v w : G.Node} :
    w ∈ G.causalDiamond u v ↔
      G.toCausalNode u ≤ G.toCausalNode w ∧ G.toCausalNode w ≤ G.toCausalNode v :=
  Iff.rfl

theorem self_mem_causalFuture (u : G.Node) : u ∈ G.causalFuture u :=
  le_rfl (a := G.toCausalNode u)

theorem self_mem_causalPast (u : G.Node) : u ∈ G.causalPast u :=
  le_rfl (a := G.toCausalNode u)

/-- Causal futures shrink along causal progression: `u ≤ v → J⁺(v) ⊆ J⁺(u)`. -/
theorem causalFuture_anti {u v : G.Node} (h : G.toCausalNode u ≤ G.toCausalNode v) :
    G.causalFuture v ⊆ G.causalFuture u :=
  fun _ hw ↦ le_trans h hw

/-- Causal pasts grow along causal progression: `u ≤ v → J⁻(u) ⊆ J⁻(v)`. -/
theorem causalPast_mono {u v : G.Node} (h : G.toCausalNode u ≤ G.toCausalNode v) :
    G.causalPast u ⊆ G.causalPast v :=
  fun _ hw ↦ le_trans hw h

/-- By Axiom 5 (acyclicity), the self-diamond `J⁺(u) ∩ J⁻(u)` collapses to `{u}`. -/
@[simp]
theorem causalDiamond_self (u : G.Node) : G.causalDiamond u u = {u} := by
  ext w
  simp only [mem_causalDiamond, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact G.toCausalNode.injective (le_antisymm h2 h1)
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

/-- A causal diamond `J⁺(u) ∩ J⁻(v)` is non-empty if and only if `u ≤ v`. -/
theorem causalDiamond_nonempty_iff {u v : G.Node} :
    (G.causalDiamond u v).Nonempty ↔ G.toCausalNode u ≤ G.toCausalNode v := by
  constructor
  · rintro ⟨w, huw, hwv⟩
    exact le_trans huw hwv
  · intro huv
    exact ⟨u, G.self_mem_causalFuture u, huv⟩

/-- Any node causally between two nodes of `J⁺(u) ∩ J⁻(v)` belongs to `J⁺(u) ∩ J⁻(v)`. -/
theorem causalDiamond_convex {u v x y z : G.Node}
    (hx : x ∈ G.causalDiamond u v) (hy : y ∈ G.causalDiamond u v)
    (hxz : G.toCausalNode x ≤ G.toCausalNode z)
    (hzy : G.toCausalNode z ≤ G.toCausalNode y) :
    z ∈ G.causalDiamond u v :=
  ⟨le_trans hx.1 hxz, le_trans hzy hy.2⟩

/-- Multigraph isomorphisms preserve causal precedence. -/
theorem causal_le_iff_of_iso {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂)
    (u v : G₁.Node) :
    G₁.toCausalNode u ≤ G₁.toCausalNode v ↔
      G₂.toCausalNode (φ.nodeEquiv u) ≤ G₂.toCausalNode (φ.nodeEquiv v) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨φ.mapWalk p⟩
  · rintro ⟨q⟩
    have hq : G₁.Walk (φ.symm.nodeEquiv (φ.nodeEquiv u)) (φ.symm.nodeEquiv (φ.nodeEquiv v)) :=
      φ.symm.mapWalk q
    have hu : φ.symm.nodeEquiv (φ.nodeEquiv u) = u := φ.nodeEquiv.symm_apply_apply u
    have hv : φ.symm.nodeEquiv (φ.nodeEquiv v) = v := φ.nodeEquiv.symm_apply_apply v
    rw [hu, hv] at hq
    exact ⟨hq⟩

/-- Multigraph isomorphisms preserve strict causal precedence. -/
theorem causal_lt_iff_of_iso {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂)
    (u v : G₁.Node) :
    G₁.toCausalNode u < G₁.toCausalNode v ↔
      G₂.toCausalNode (φ.nodeEquiv u) < G₂.toCausalNode (φ.nodeEquiv v) := by
  simp only [lt_iff_le_not_ge, causal_le_iff_of_iso φ]

/-- Multigraph isomorphisms preserve spacelike separation (`CausallyIncomparable`). -/
theorem causallyIncomparable_iff_of_iso {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂)
    (u v : G₁.Node) :
    G₁.CausallyIncomparable u v ↔
      G₂.CausallyIncomparable (φ.nodeEquiv u) (φ.nodeEquiv v) := by
  simp only [CausallyIncomparable, causal_le_iff_of_iso φ]

/-- Multigraph isomorphisms transport causal diamonds. -/
theorem image_causalDiamond_of_iso {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂)
    (u v : G₁.Node) :
    φ.nodeEquiv '' G₁.causalDiamond u v =
      G₂.causalDiamond (φ.nodeEquiv u) (φ.nodeEquiv v) := by
  ext w
  constructor
  · rintro ⟨x, ⟨hux, hxv⟩, rfl⟩
    exact ⟨(causal_le_iff_of_iso φ u x).mp hux, (causal_le_iff_of_iso φ x v).mp hxv⟩
  · rintro ⟨h1, h2⟩
    refine ⟨φ.nodeEquiv.symm w, ⟨?_, ?_⟩, φ.nodeEquiv.apply_symm_apply w⟩
    · rw [mem_causalFuture, causal_le_iff_of_iso φ, φ.nodeEquiv.apply_symm_apply]
      exact h1
    · rw [mem_causalPast, causal_le_iff_of_iso φ, φ.nodeEquiv.apply_symm_apply]
      exact h2

/-- A spacelike slice (antichain) in `G` is a set of pairwise causally incomparable nodes. -/
def IsSpacelikeSlice (S : Set G.Node) : Prop :=
  S.Pairwise G.CausallyIncomparable

/-- A maximal spacelike slice is a spacelike slice that cannot be properly enlarged. -/
def IsMaximalSpacelikeSlice (S : Set G.Node) : Prop :=
  Maximal G.IsSpacelikeSlice S

/-- The strict causal future `I⁺(S)` of a set of nodes `S`: all nodes lying strictly after
some node of `S`. -/
def strictFutureOfSlice (S : Set G.Node) : Set G.Node :=
  { v | ∃ u ∈ S, G.toCausalNode u < G.toCausalNode v }

/-- The strict causal past `I⁻(S)` of a set of nodes `S`: all nodes lying strictly before
some node of `S`. -/
def strictPastOfSlice (S : Set G.Node) : Set G.Node :=
  { v | ∃ u ∈ S, G.toCausalNode v < G.toCausalNode u }

/-- Every singleton `{u}` is trivially a spacelike slice. -/
theorem isSpacelikeSlice_singleton (u : G.Node) : G.IsSpacelikeSlice {u} :=
  Set.pairwise_singleton _ _

/-- Every spacelike slice `S₀` extends to a maximal spacelike slice `S ⊇ S₀`. -/
theorem exists_maximal_spacelikeSlice (S₀ : Set G.Node) (hS₀ : G.IsSpacelikeSlice S₀) :
    ∃ S : Set G.Node, S₀ ⊆ S ∧ G.IsMaximalSpacelikeSlice S := by
  refine zorn_subset_nonempty { S : Set G.Node | G.IsSpacelikeSlice S } ?_ S₀ hS₀
  intro c hc hchain _
  refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  intro x hx y hy hxy
  rcases Set.mem_sUnion.mp hx with ⟨s₁, hs₁, hxs₁⟩
  rcases Set.mem_sUnion.mp hy with ⟨s₂, hs₂, hys₂⟩
  rcases hchain.total hs₁ hs₂ with hsub | hsub
  · exact hc hs₂ (hsub hxs₁) hys₂ hxy
  · exact hc hs₁ hxs₁ (hsub hys₂) hxy

/-- Every node in an arbitrary acyclic multigraph belongs to at least one maximal spacelike
slice. -/
theorem exists_maximal_spacelikeSlice_containing (u : G.Node) :
    ∃ S : Set G.Node, u ∈ S ∧ G.IsMaximalSpacelikeSlice S := by
  obtain ⟨S, hsub, hmax⟩ := G.exists_maximal_spacelikeSlice {u} (G.isSpacelikeSlice_singleton u)
  exact ⟨S, hsub (Set.mem_singleton u), hmax⟩

/-- For any spacelike slice `S`, the strict past `I⁻(S)`, the slice `S`, and the strict future
`I⁺(S)` are pairwise disjoint. -/
theorem spacelikeSlice_disjoint_past_slice_future {S : Set G.Node}
    (hS : G.IsSpacelikeSlice S) :
    Disjoint (G.strictPastOfSlice S) S ∧
    Disjoint S (G.strictFutureOfSlice S) ∧
    Disjoint (G.strictPastOfSlice S) (G.strictFutureOfSlice S) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v ⟨u, hu, hvu⟩ hv
    have hne : v ≠ u := fun heq ↦ lt_irrefl _ (heq ▸ hvu)
    exact (hS hv hu hne).1 hvu.le
  · rw [Set.disjoint_left]
    rintro v hv ⟨u, hu, huv⟩
    have hne : u ≠ v := fun heq ↦ lt_irrefl _ (heq ▸ huv)
    exact (hS hu hv hne).1 huv.le
  · rw [Set.disjoint_left]
    rintro v ⟨u₁, hu₁, hvu₁⟩ ⟨u₂, hu₂, hu₂v⟩
    have hlt : G.toCausalNode u₂ < G.toCausalNode u₁ := lt_trans hu₂v hvu₁
    have hne : u₂ ≠ u₁ := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
    exact (hS hu₂ hu₁ hne).1 hlt.le

/-- For every maximal spacelike slice `S` in an arbitrary acyclic multigraph `G`, the three regions
`I⁻(S)`, `S`, and `I⁺(S)` are pairwise disjoint and cover all of `G.Node`. -/
theorem maximal_spacelikeSlice_partition {S : Set G.Node}
    (hS : G.IsMaximalSpacelikeSlice S) :
    Disjoint (G.strictPastOfSlice S) S ∧
    Disjoint S (G.strictFutureOfSlice S) ∧
    Disjoint (G.strictPastOfSlice S) (G.strictFutureOfSlice S) ∧
    G.strictPastOfSlice S ∪ S ∪ G.strictFutureOfSlice S = Set.univ := by
  obtain ⟨hd1, hd2, hd3⟩ := G.spacelikeSlice_disjoint_past_slice_future hS.prop
  refine ⟨hd1, hd2, hd3, ?_⟩
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases hv : v ∈ S
  · exact Or.inl (Or.inr hv)
  · have hnotSlice : ¬ G.IsSpacelikeSlice (insert v S) := by
      intro hslice
      have hsub : insert v S ⊆ S := hS.le_of_ge hslice (Set.subset_insert v S)
      exact hv (hsub (Set.mem_insert v S))
    have hex : ∃ u ∈ S, ¬ G.CausallyIncomparable v u := by
      by_contra hall
      push Not at hall
      apply hnotSlice
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxS
      · rcases Set.mem_insert_iff.mp hy with rfl | hyS
        · exact (hxy rfl).elim
        · exact hall y hyS
      · rcases Set.mem_insert_iff.mp hy with rfl | hyS
        · exact (hall x hxS).symm
        · exact hS.prop hxS hyS hxy
    rcases hex with ⟨u, hu, hnc⟩
    have hne : v ≠ u := fun heq ↦ hv (heq ▸ hu)
    have hneCausal : G.toCausalNode v ≠ G.toCausalNode u :=
      fun heq ↦ hne (G.toCausalNode.injective heq)
    rw [CausallyIncomparable, not_and_or, Classical.not_not, Classical.not_not] at hnc
    rcases hnc with hle | hge
    · exact Or.inl (Or.inl ⟨u, hu, lt_of_le_of_ne hle hneCausal⟩)
    · exact Or.inr ⟨u, hu, lt_of_le_of_ne hge hneCausal.symm⟩

end CausalGeometry

section CausalDepthAndWellFounded

variable (G : AcyclicMultigraph.{u})

/-- A causal multigraph has bounded causal depth `d` if every directed walk has length strictly less
than `d`. -/
def HasBoundedDepth (d : ℕ) : Prop :=
  ∀ (u v : G.Node) (p : G.Walk u v), p.length < d

/-- Every node-finite acyclic multigraph has bounded causal depth `Nat.card G.Node`. -/
theorem hasBoundedDepth_card [Finite G.Node] : G.HasBoundedDepth (Nat.card G.Node) :=
  fun _ _ p ↦ G.walk_length_lt_card p

/-- Bounded causal depth is invariant under multigraph isomorphism. -/
theorem hasBoundedDepth_iff_of_iso {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂) (d : ℕ) :
    G₁.HasBoundedDepth d ↔ G₂.HasBoundedDepth d := by
  constructor
  · intro h u v p
    have hp := h (φ.symm.nodeEquiv u) (φ.symm.nodeEquiv v) (φ.symm.mapWalk p)
    simpa using hp
  · intro h u v p
    have hp := h (φ.nodeEquiv u) (φ.nodeEquiv v) (φ.mapWalk p)
    simpa using hp

/-- Any non-empty acyclic multigraph with bounded causal depth possesses a causal source (a node
with no incoming channels). -/
theorem exists_source_of_hasBoundedDepth [Nonempty G.Node] {d : ℕ}
    (hd : G.HasBoundedDepth d) :
    ∃ u : G.Node, ∀ v : G.Node, IsEmpty (G.ChannelBetween v u) := by
  obtain ⟨u₀⟩ := ‹Nonempty G.Node›
  let S : Set ℕ := { k | ∃ (u : G.Node) (p : G.Walk u u₀), p.length = k }
  have hS_ne : S.Nonempty := ⟨0, u₀, .nil, rfl⟩
  have hS_bdd : BddAbove S := ⟨d, by rintro k ⟨u, p, rfl⟩; exact le_of_lt (hd u u₀ p)⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  rcases hmem with ⟨u, p, hp⟩
  refine ⟨u, fun v ↦ ⟨fun e ↦ ?_⟩⟩
  let q : G.Walk v u₀ := (DirectedMultigraph.Walk.ofChannel e).comp p
  have hq_mem : q.length ∈ S := ⟨v, q, rfl⟩
  have hle : q.length ≤ sSup S := le_csSup hS_bdd hq_mem
  have hq_len : q.length = 1 + p.length := by
    simp [q, DirectedMultigraph.Walk.length_comp]
  omega

/-- Any non-empty acyclic multigraph with bounded causal depth possesses a causal sink (a node with
no outgoing channels). -/
theorem exists_sink_of_hasBoundedDepth [Nonempty G.Node] {d : ℕ}
    (hd : G.HasBoundedDepth d) :
    ∃ w : G.Node, ∀ v : G.Node, IsEmpty (G.ChannelBetween w v) := by
  obtain ⟨u₀⟩ := ‹Nonempty G.Node›
  let S : Set ℕ := { k | ∃ (w : G.Node) (p : G.Walk u₀ w), p.length = k }
  have hS_ne : S.Nonempty := ⟨0, u₀, .nil, rfl⟩
  have hS_bdd : BddAbove S := ⟨d, by rintro k ⟨w, p, rfl⟩; exact le_of_lt (hd u₀ w p)⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  rcases hmem with ⟨w, p, hp⟩
  refine ⟨w, fun v ↦ ⟨fun e ↦ ?_⟩⟩
  let q : G.Walk u₀ v := DirectedMultigraph.Walk.cons p e
  have hq_mem : q.length ∈ S := ⟨v, q, rfl⟩
  have hle : q.length ≤ sSup S := le_csSup hS_bdd hq_mem
  have hq_len : q.length = p.length + 1 := rfl
  omega

/-- A causal multigraph has well-founded past if `(· < ·)` on `G.CausalNode` is well-founded
(every non-empty subset of nodes has a causally minimal element). -/
def HasWellFoundedPast : Prop :=
  WellFounded ((· < ·) : G.CausalNode → G.CausalNode → Prop)

/-- Well-foundedness of the causal past is equivalent to the absence of infinite strictly descending
causal chains `f(0) > f(1) > f(2) > ⋯`. -/
theorem hasWellFoundedPast_iff_no_descending_chain :
    G.HasWellFoundedPast ↔
      ¬ ∃ f : ℕ → G.Node, ∀ k : ℕ, G.toCausalNode (f (k + 1)) < G.toCausalNode (f k) := by
  rw [HasWellFoundedPast, wellFounded_iff_isEmpty_descending_chain, isEmpty_iff]
  constructor
  · rintro h ⟨f, hf⟩
    exact h ⟨fun k ↦ G.toCausalNode (f k), hf⟩
  · rintro h ⟨f, hf⟩
    exact h ⟨fun k ↦ G.toCausalNode.symm (f k), fun k ↦ by simpa using hf k⟩

/-- Well-foundedness of the causal past is invariant under multigraph isomorphism. -/
theorem hasWellFoundedPast_iff_of_iso {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂) :
    G₁.HasWellFoundedPast ↔ G₂.HasWellFoundedPast := by
  rw [hasWellFoundedPast_iff_no_descending_chain, hasWellFoundedPast_iff_no_descending_chain]
  constructor
  · rintro h₁ ⟨f, hf⟩
    refine h₁ ⟨fun k ↦ φ.nodeEquiv.symm (f k), fun k ↦ ?_⟩
    rw [causal_lt_iff_of_iso φ, φ.nodeEquiv.apply_symm_apply, φ.nodeEquiv.apply_symm_apply]
    exact hf k
  · rintro h₂ ⟨f, hf⟩
    refine h₂ ⟨fun k ↦ φ.nodeEquiv (f k), fun k ↦ ?_⟩
    exact (causal_lt_iff_of_iso φ _ _).mp (hf k)

/-- Every bounded-depth acyclic multigraph has well-founded causal past (no infinite descending
causal chain can exist when all walks have length `< d`). -/
theorem hasWellFoundedPast_of_hasBoundedDepth {d : ℕ} (hd : G.HasBoundedDepth d) :
    G.HasWellFoundedPast := by
  rw [hasWellFoundedPast_iff_no_descending_chain]
  rintro ⟨f, hf⟩
  have hwalk : ∀ k : ℕ, ∃ p : G.Walk (f k) (f 0), k ≤ p.length := by
    intro k
    induction k with
    | zero => exact ⟨.nil, le_rfl⟩
    | succ k ih =>
      rcases ih with ⟨p, hp⟩
      rcases (hf k).1 with ⟨q⟩
      dsimp [toCausalNode] at q
      have hq_pos : 0 < q.length := by
        by_contra h0
        have hq0 : q.length = 0 := Nat.eq_zero_of_not_pos h0
        have heq := DirectedMultigraph.Walk.eq_of_length_zero q hq0
        exact (hf k).ne (congrArg G.toCausalNode heq)
      refine ⟨q.comp p, ?_⟩
      rw [DirectedMultigraph.Walk.length_comp]
      omega
  rcases hwalk d with ⟨p, hp⟩
  have hlt := hd (f d) (f 0) p
  omega

/-- Every non-empty subset of a multigraph with well-founded past admits a causally minimal
element. -/
theorem exists_minimal_of_hasWellFoundedPast (hwf : G.HasWellFoundedPast)
    {S : Set G.Node} (hS : S.Nonempty) :
    ∃ u ∈ S, ∀ v ∈ S, ¬ (G.toCausalNode v < G.toCausalNode u) := by
  have hS' : (G.toCausalNode '' S).Nonempty := hS.image _
  obtain ⟨m, hm, hmin⟩ := hwf.has_min (G.toCausalNode '' S) hS'
  rcases hm with ⟨u, hu, rfl⟩
  exact ⟨u, hu, fun v hv hlt ↦ hmin (G.toCausalNode v) ⟨v, hv, rfl⟩ hlt⟩

/-- In any non-empty multigraph with well-founded past, a causal source always exists. -/
theorem exists_source_of_hasWellFoundedPast [Nonempty G.Node] (hwf : G.HasWellFoundedPast) :
    ∃ u : G.Node, ∀ v : G.Node, IsEmpty (G.ChannelBetween v u) := by
  obtain ⟨u, _, hmin⟩ := G.exists_minimal_of_hasWellFoundedPast hwf Set.univ_nonempty
  exact ⟨u, fun v ↦ ⟨fun e ↦ hmin v (Set.mem_univ v) (G.causal_lt_of_channelBetween e)⟩⟩

end CausalDepthAndWellFounded

section InfiniteExamples

/-- Underlying directed multigraph of the bi-infinite integer chain `⋯ → -1 → 0 → 1 → 2 → ⋯`. -/
abbrev intChainGraph : DirectedMultigraph.{0} where
  Node := ℤ
  Channel := ℤ
  src k := k
  tgt k := k + 1

private theorem intChainGraph_walk_endpoint {u : ℤ} :
    ∀ {v : ℤ} (p : intChainGraph.Walk u v), v = u + (p.length : ℤ)
  | _, .nil => by simp
  | w, @DirectedMultigraph.Walk.cons _ _ m _ q e => by
    have ih : (m : ℤ) = u + (q.length : ℤ) := intChainGraph_walk_endpoint q
    have hsrc : (e.1 : ℤ) = (m : ℤ) := e.2.1
    have htgt : (e.1 : ℤ) + 1 = w := e.2.2
    calc
      w = (e.1 : ℤ) + 1 := htgt.symm
      _ = (m : ℤ) + 1 := by rw [hsrc]
      _ = u + (q.length : ℤ) + 1 := congrArg (· + 1) ih
      _ = u + ((q.cons e).length : ℤ) := by
        simp [DirectedMultigraph.Walk.length_cons, add_assoc]

/-- As a raw directed multigraph, `intChainGraph` is acyclic. -/
theorem intChainGraph_isAcyclic : intChainGraph.IsAcyclic := by
  intro u p
  have h := intChainGraph_walk_endpoint p
  omega

/-- The bi-infinite integer chain `intChainGraph` fails orbit-quotient acyclicity via the shift
automorphism `k ↦ k + 1`, which collapses every edge into a 1-cycle in `intChainGraph / Aut`. -/
theorem intChainGraph_not_isAcyclic_orbitQuotient : ¬ intChainGraph.orbitQuotient.IsAcyclic := by
  intro hacyc
  let shift : DirectedMultigraph.Iso intChainGraph intChainGraph :=
    { nodeEquiv := (Equiv.addRight (1 : ℤ) : ℤ ≃ ℤ)
      channelEquiv := (Equiv.addRight (1 : ℤ) : ℤ ≃ ℤ)
      src_comm := fun _ ↦ rfl
      tgt_comm := fun _ ↦ rfl }
  have hmk : Quotient.mk intChainGraph.autOrbitSetoid (1 : ℤ) =
      Quotient.mk intChainGraph.autOrbitSetoid (0 : ℤ) :=
    (@Quotient.sound _ intChainGraph.autOrbitSetoid _ _
      ⟨shift, by change (0 : ℤ) + 1 = 1; omega⟩).symm
  let e : intChainGraph.orbitQuotient.ChannelBetween
      (Quotient.mk intChainGraph.autOrbitSetoid (0 : ℤ))
      (Quotient.mk intChainGraph.autOrbitSetoid (0 : ℤ)) :=
    ⟨(0 : ℤ), rfl, by
      change Quotient.mk intChainGraph.autOrbitSetoid ((0 : ℤ) + 1) = _
      exact hmk⟩
  have h0 := hacyc _ (.cons .nil e)
  simp [DirectedMultigraph.Walk.length_cons] at h0

/-- No `AcyclicMultigraph` (and hence no `BoundedSystem`) can have `intChainGraph` as its
underlying directed multigraph. -/
theorem no_acyclicMultigraph_of_intChainGraph :
    ¬ ∃ G : AcyclicMultigraph.{0}, G.toDirectedMultigraph = intChainGraph := by
  rintro ⟨G, hG⟩
  exact intChainGraph_not_isAcyclic_orbitQuotient (hG ▸ G.orbit_acyclic)

/-- A 2-node bounded system with countably infinitely many parallel channels `false → true`.
Violates local finiteness and finite channel multiplicity, yet has bounded causal depth `2`. -/
def infiniteParallelGraph : AcyclicMultigraph.{0} where
  Node := Bool
  Channel := ℕ
  src _ := false
  tgt _ := true
  acyclic := by
    intro u p
    cases p with
    | nil => rfl
    | cons q e =>
      cases q with
      | nil =>
        have h1 : false = u := e.2.1
        have h2 : true = u := e.2.2
        exact absurd (h1.trans h2.symm) (by decide)
      | cons _ f =>
        have h1 : true = _ := f.2.2
        have h2 : false = _ := e.2.1
        exact absurd (h1.trans h2.symm) (by decide)
  orbit_acyclic := by
    refine DirectedMultigraph.isAcyclic_orbitQuotient_of_walk_length_le_one _ ?_
      (fun _ _ h ↦ by cases h)
    intro u v p
    cases p with
    | nil => simp
    | cons q e =>
      cases q with
      | nil => simp [DirectedMultigraph.Walk.length_cons]
      | cons _ f =>
        have h1 : true = _ := f.2.2
        have h2 : false = _ := e.2.1
        exact absurd (h1.trans h2.symm) (by decide)

instance instNonemptyInfiniteParallelGraphNode : Nonempty infiniteParallelGraph.Node := ⟨false⟩

/-- `infiniteParallelGraph` has infinite channel type yet bounded causal depth `2`. -/
theorem infiniteParallelGraph_hasBoundedDepth :
    infiniteParallelGraph.HasBoundedDepth 2 := by
  intro u v p
  cases p with
  | nil => simp
  | cons q e =>
    cases q with
    | nil => simp
    | cons _ f =>
      have h1 : true = _ := f.2.2
      have h2 : false = _ := e.2.1
      exact absurd (h1.trans h2.symm) (by decide)

/-- A simple (no parallel edges) infinite-out-degree star graph (`none → some n` for all
`n : ℕ`). Violates local finiteness and bounded degree, yet has bounded causal depth `2`. -/
def infiniteStarGraph : AcyclicMultigraph.{0} where
  Node := Option ℕ
  Channel := ℕ
  src _ := none
  tgt n := some n
  acyclic := by
    intro u p
    cases p with
    | nil => rfl
    | cons q e =>
      cases q with
      | nil =>
        have h1 : (none : Option ℕ) = u := e.2.1
        have h2 : some e.1 = u := e.2.2
        exact absurd (h1.trans h2.symm) (Option.some_ne_none e.1).symm
      | cons _ f =>
        have h1 : some f.1 = _ := f.2.2
        have h2 : (none : Option ℕ) = _ := e.2.1
        exact absurd (h1.trans h2.symm) (Option.some_ne_none f.1)
  orbit_acyclic := by
    refine DirectedMultigraph.isAcyclic_orbitQuotient_of_walk_length_le_one _ ?_
      (fun _ e₂ h ↦ Option.some_ne_none e₂ h.symm)
    intro u v p
    cases p with
    | nil => simp
    | cons q e =>
      cases q with
      | nil => simp [DirectedMultigraph.Walk.length_cons]
      | cons _ f =>
        have h1 : some f.1 = _ := f.2.2
        have h2 : (none : Option ℕ) = _ := e.2.1
        exact absurd (h1.trans h2.symm) (Option.some_ne_none f.1)

instance instNonemptyInfiniteStarGraphNode : Nonempty infiniteStarGraph.Node := ⟨none⟩

/-- `infiniteStarGraph` has bounded causal depth `2` despite infinite node set and infinite
out-degree at `none`. -/
theorem infiniteStarGraph_hasBoundedDepth :
    infiniteStarGraph.HasBoundedDepth 2 := by
  intro u v p
  cases p with
  | nil => simp
  | cons q e =>
    cases q with
    | nil => simp
    | cons _ f =>
      have h1 : some f.1 = _ := f.2.2
      have h2 : (none : Option ℕ) = _ := e.2.1
      exact absurd (h1.trans h2.symm) (Option.some_ne_none f.1)

end InfiniteExamples

end AcyclicMultigraph

theorem AcyclicMultigraph.hasBoundedDepth_op_iff (G : AcyclicMultigraph.{u}) (d : ℕ) :
    G.op.HasBoundedDepth d ↔ G.HasBoundedDepth d := by
  constructor
  · intro h u v p
    have hp := h v u p.reverse
    simpa [DirectedMultigraph.Walk.length_reverse] using hp
  · intro h u v p
    have hp := h v u p.reverse
    simpa [DirectedMultigraph.Walk.length_reverse] using hp

namespace BoundedSystem

/-- A `BoundedSystem` has bounded causal depth `d`. -/
def HasBoundedDepth (B : BoundedSystem.{u}) (d : ℕ) : Prop :=
  Quotient.liftOn B.toSystem (fun G : AcyclicMultigraph.{u} ↦ G.HasBoundedDepth d)
    (fun _ _ ⟨φ⟩ ↦ propext <| by
      rcases φ with φ | φ
      · exact AcyclicMultigraph.hasBoundedDepth_iff_of_iso φ d
      · exact (AcyclicMultigraph.hasBoundedDepth_iff_of_iso φ d).trans
          (AcyclicMultigraph.hasBoundedDepth_op_iff _ d))

@[simp]
theorem hasBoundedDepth_ofGraph (G : AcyclicMultigraph.{u}) [Nonempty G.Node] (d : ℕ) :
    (BoundedSystem.ofGraph G).HasBoundedDepth d ↔ G.HasBoundedDepth d :=
  Iff.rfl

/-- A `BoundedSystem` is well-founded in at least one causal direction (reversal-invariant under
`G ↦ G.op`). -/
def HasWellFoundedDirection (B : BoundedSystem.{u}) : Prop :=
  Quotient.liftOn B.toSystem
    (fun G : AcyclicMultigraph.{u} ↦ G.HasWellFoundedPast ∨ G.op.HasWellFoundedPast)
    (fun G₁ G₂ ⟨φ⟩ ↦ propext <| by
      rcases φ with φ | φ
      · exact or_congr (AcyclicMultigraph.hasWellFoundedPast_iff_of_iso φ)
          (AcyclicMultigraph.hasWellFoundedPast_iff_of_iso φ.op)
      · exact (or_congr (AcyclicMultigraph.hasWellFoundedPast_iff_of_iso φ)
          (AcyclicMultigraph.hasWellFoundedPast_iff_of_iso φ.op)).trans or_comm)

@[simp]
theorem hasWellFoundedDirection_ofGraph (G : AcyclicMultigraph.{u}) [Nonempty G.Node] :
    (BoundedSystem.ofGraph G).HasWellFoundedDirection ↔
      (G.HasWellFoundedPast ∨ G.op.HasWellFoundedPast) :=
  Iff.rfl

/-- Every bounded-depth `BoundedSystem` is well-founded in both causal directions. -/
theorem hasWellFoundedDirection_of_hasBoundedDepth {B : BoundedSystem.{u}} {d : ℕ}
    (hd : B.HasBoundedDepth d) : B.HasWellFoundedDirection := by
  rcases B with ⟨S, _⟩
  induction S using Quotient.ind with
  | _ G => exact Or.inl (G.hasWellFoundedPast_of_hasBoundedDepth hd)

end BoundedSystem

namespace DirectedMultigraph

section TotalWalk

variable (G : DirectedMultigraph.{u})

/-- Concatenate two walks `p : G.Walk u v` and `q : G.Walk w x` given an equality `v = w`. -/
def Walk.compOfEq {G : DirectedMultigraph.{u}} {u v w x : G.Node}
    (p : G.Walk u v) (h : v = w) (q : G.Walk w x) : G.Walk u x := by
  subst h
  exact p.comp q

@[simp]
theorem Walk.compOfEq_rfl {G : DirectedMultigraph.{u}} {u v x : G.Node}
    (p : G.Walk u v) (q : G.Walk v x) :
    p.compOfEq rfl q = p.comp q :=
  rfl

@[simp]
theorem Walk.length_compOfEq {G : DirectedMultigraph.{u}} {u v w x : G.Node}
    (p : G.Walk u v) (h : v = w) (q : G.Walk w x) :
    (p.compOfEq h q).length = p.length + q.length := by
  subst h
  simp

theorem Walk.compOfEq_assoc {G : DirectedMultigraph.{u}} {u v w₁ x y₁ z : G.Node}
    (p : G.Walk u v) (h₁ : v = w₁) (q : G.Walk w₁ x) (h₂ : x = y₁) (r : G.Walk y₁ z) :
    (p.compOfEq h₁ q).compOfEq h₂ r = p.compOfEq h₁ (q.compOfEq h₂ r) := by
  subst h₁
  subst h₂
  exact Walk.comp_assoc p q r

/-- Bundled directed walk `⟨(u, v), p⟩` of `G` with endpoints `(u, v)`. -/
abbrev TotalWalk : Type u :=
  Σ p : G.Node × G.Node, G.Walk p.1 p.2

/-- Total walk corresponding to the length-0 walk at `u`. -/
def totalWalkNil (u : G.Node) : G.TotalWalk :=
  ⟨(u, u), .nil⟩

/-- Total walk corresponding to a single channel `e : G.Channel`. -/
def totalWalkOfChannel (e : G.Channel) : G.TotalWalk :=
  ⟨(G.src e, G.tgt e), Walk.ofChannel ⟨e, rfl, rfl⟩⟩

theorem Iso.mapWalk_comp {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂)
    {u v w : G₁.Node} (p : G₁.Walk u v) (q : G₁.Walk v w) :
    φ.mapWalk (p.comp q) = (φ.mapWalk p).comp (φ.mapWalk q) := by
  induction q with
  | nil => rfl
  | cons r e ih => simp [Iso.mapWalk, ih]

theorem Iso.mapWalk_compOfEq {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂)
    {u v w x : G₁.Node} (p : G₁.Walk u v) (h : v = w) (q : G₁.Walk w x) :
    φ.mapWalk (p.compOfEq h q) =
      (φ.mapWalk p).compOfEq (congrArg φ.nodeEquiv h) (φ.mapWalk q) := by
  subst h
  exact φ.mapWalk_comp p q

private theorem totalWalk_nil_eq {G : DirectedMultigraph.{u}} {u₁ u₂ : G.Node} (hu : u₁ = u₂) :
    (⟨(u₁, u₁), .nil⟩ : G.TotalWalk) = ⟨(u₂, u₂), .nil⟩ := by
  subst hu
  rfl

private theorem totalWalk_cons_eq {G : DirectedMultigraph.{u}}
    {u₁ u₂ v₁ v₂ w₁ w₂ : G.Node}
    {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂}
    {e₁ : G.ChannelBetween v₁ w₁} {e₂ : G.ChannelBetween v₂ w₂}
    (hp : (⟨(u₁, v₁), p₁⟩ : G.TotalWalk) = ⟨(u₂, v₂), p₂⟩)
    (hw : w₁ = w₂) (he : e₁.1 = e₂.1) :
    (⟨(u₁, w₁), p₁.cons e₁⟩ : G.TotalWalk) = ⟨(u₂, w₂), p₂.cons e₂⟩ := by
  have hfst : (u₁, v₁) = (u₂, v₂) := congrArg Sigma.fst hp
  have hu : u₁ = u₂ := congrArg Prod.fst hfst
  have hv : v₁ = v₂ := congrArg Prod.snd hfst
  subst hu
  subst hv
  subst hw
  have hp' : p₁ = p₂ := eq_of_heq (Sigma.mk.inj hp).2
  have he' : e₁ = e₂ := Subtype.ext he
  subst hp'
  subst he'
  rfl

theorem Iso.symm_mapWalk_mapWalk {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂)
    {u v : G₁.Node} (p : G₁.Walk u v) :
    (⟨(φ.symm.nodeEquiv (φ.nodeEquiv u), φ.symm.nodeEquiv (φ.nodeEquiv v)),
      φ.symm.mapWalk (φ.mapWalk p)⟩ : G₁.TotalWalk) = ⟨(u, v), p⟩ := by
  induction p with
  | nil =>
    exact totalWalk_nil_eq (φ.nodeEquiv.symm_apply_apply u)
  | @cons b c q e ih =>
    exact totalWalk_cons_eq ih (φ.nodeEquiv.symm_apply_apply c)
      (φ.channelEquiv.symm_apply_apply e.1)

/-- Bijection on `TotalWalk` induced by a multigraph isomorphism `φ : G₁ ≅ G₂`. -/
def Iso.totalWalkEquiv {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂) :
    G₁.TotalWalk ≃ G₂.TotalWalk where
  toFun w := ⟨(φ.nodeEquiv w.1.1, φ.nodeEquiv w.1.2), φ.mapWalk w.2⟩
  invFun w := ⟨(φ.symm.nodeEquiv w.1.1, φ.symm.nodeEquiv w.1.2), φ.symm.mapWalk w.2⟩
  left_inv := fun ⟨(_, _), p⟩ ↦ φ.symm_mapWalk_mapWalk p
  right_inv := fun ⟨(_, _), p⟩ ↦ φ.symm.symm_mapWalk_mapWalk p

end TotalWalk

end DirectedMultigraph

/-- The quiver path algebra `PathAlgebra R G := G.TotalWalk →₀ R` of an arbitrary directed
multigraph `G` over a ring `R`. Multiplication is bilinear extension of directed walk
concatenation. -/
def PathAlgebra (R : Type v) [Zero R] (G : DirectedMultigraph.{u}) : Type (max u v) :=
  G.TotalWalk →₀ R

namespace PathAlgebra

section AlgebraStructure

variable {R : Type v} {G : DirectedMultigraph.{u}}

/-- Underlying finitely supported function `G.TotalWalk →₀ R`. -/
def toFinsupp [Zero R] (x : PathAlgebra R G) : G.TotalWalk →₀ R := x

/-- Construct an element of `PathAlgebra R G` from a finitely supported function on walks. -/
def ofFinsupp [Zero R] (x : G.TotalWalk →₀ R) : PathAlgebra R G := x

@[simp]
theorem toFinsupp_ofFinsupp [Zero R] (x : G.TotalWalk →₀ R) :
    toFinsupp (ofFinsupp x) = x :=
  rfl

@[simp]
theorem ofFinsupp_toFinsupp [Zero R] (x : PathAlgebra R G) :
    ofFinsupp (toFinsupp x) = x :=
  rfl

@[ext]
theorem ext [Zero R] {x y : PathAlgebra R G} (h : ∀ w, x.toFinsupp w = y.toFinsupp w) :
    x = y :=
  Finsupp.ext h

instance instZero [Zero R] : Zero (PathAlgebra R G) :=
  inferInstanceAs (Zero (G.TotalWalk →₀ R))

@[simp]
theorem toFinsupp_zero [Zero R] : (0 : PathAlgebra R G).toFinsupp = 0 :=
  rfl

noncomputable instance instAddCommGroup [AddCommGroup R] : AddCommGroup (PathAlgebra R G) :=
  inferInstanceAs (AddCommGroup (G.TotalWalk →₀ R))

@[simp]
theorem toFinsupp_add [AddCommGroup R] (x y : PathAlgebra R G) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp :=
  rfl

@[simp]
theorem toFinsupp_neg [AddCommGroup R] (x : PathAlgebra R G) :
    (-x).toFinsupp = -x.toFinsupp :=
  rfl

@[simp]
theorem toFinsupp_sub [AddCommGroup R] (x y : PathAlgebra R G) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp :=
  rfl

noncomputable instance instModule [Ring R] : Module R (PathAlgebra R G) :=
  inferInstanceAs (Module R (G.TotalWalk →₀ R))

@[simp]
theorem toFinsupp_smul [Ring R] (c : R) (x : PathAlgebra R G) :
    (c • x).toFinsupp = c • x.toFinsupp :=
  rfl

/-- Elementary single-walk term `r • w` in `PathAlgebra R G`. -/
noncomputable def single [Zero R] (w : G.TotalWalk) (r : R) : PathAlgebra R G :=
  Finsupp.single w r

@[simp]
theorem toFinsupp_single [Zero R] (w : G.TotalWalk) (r : R) :
    (single (G := G) w r).toFinsupp = Finsupp.single w r :=
  rfl

@[simp]
theorem single_zero [Zero R] (w : G.TotalWalk) : single (G := G) w (0 : R) = 0 :=
  Finsupp.single_zero w

@[simp]
theorem single_add [AddCommGroup R] (w : G.TotalWalk) (r₁ r₂ : R) :
    single (G := G) w (r₁ + r₂) = single w r₁ + single w r₂ :=
  Finsupp.single_add w r₁ r₂

@[simp]
theorem smul_single [Ring R] (c : R) (w : G.TotalWalk) (r : R) :
    c • single (G := G) w r = single w (c * r) :=
  Finsupp.smul_single c w r

/-- Basis element corresponding to a directed walk `p : G.Walk u v`. -/
noncomputable def walkBasis (R : Type v) [Ring R] (G : DirectedMultigraph.{u})
    {u v : G.Node} (p : G.Walk u v) : PathAlgebra R G :=
  single ⟨(u, v), p⟩ (1 : R)

/-- Orthogonal idempotent `e_u` associated to a node `u : G.Node` (the length-0 walk at `u`). -/
noncomputable def nodeIdem (R : Type v) [Ring R] (G : DirectedMultigraph.{u})
    (u : G.Node) : PathAlgebra R G :=
  walkBasis R G (.nil : G.Walk u u)

/-- Generator `a_e` associated to a single directed channel `e : G.Channel`. -/
noncomputable def channelGen (R : Type v) [Ring R] (G : DirectedMultigraph.{u})
    (e : G.Channel) : PathAlgebra R G :=
  single (G.totalWalkOfChannel e) (1 : R)

/-- Product of two elementary walk terms by endpoint-matching walk concatenation. -/
noncomputable def mulTerm [Ring R] (w₁ w₂ : G.TotalWalk) (r₁ r₂ : R) : PathAlgebra R G :=
  letI := Classical.decEq G.Node
  if h : w₁.1.2 = w₂.1.1 then
    single ⟨(w₁.1.1, w₂.1.2), w₁.2.compOfEq h w₂.2⟩ (r₁ * r₂)
  else
    0

theorem mulTerm_zero_left [Ring R] (w₁ w₂ : G.TotalWalk) (r₂ : R) :
    mulTerm w₁ w₂ (0 : R) r₂ = 0 := by
  unfold mulTerm
  split_ifs <;> simp

theorem mulTerm_zero_right [Ring R] (w₁ w₂ : G.TotalWalk) (r₁ : R) :
    mulTerm w₁ w₂ r₁ (0 : R) = 0 := by
  unfold mulTerm
  split_ifs <;> simp

theorem mulTerm_add_left [Ring R] (w₁ w₂ : G.TotalWalk) (r₁ r₁' r₂ : R) :
    mulTerm w₁ w₂ (r₁ + r₁') r₂ = mulTerm w₁ w₂ r₁ r₂ + mulTerm w₁ w₂ r₁' r₂ := by
  unfold mulTerm
  split_ifs <;> simp [add_mul]

theorem mulTerm_add_right [Ring R] (w₁ w₂ : G.TotalWalk) (r₁ r₂ r₂' : R) :
    mulTerm w₁ w₂ r₁ (r₂ + r₂') = mulTerm w₁ w₂ r₁ r₂ + mulTerm w₁ w₂ r₁ r₂' := by
  unfold mulTerm
  split_ifs <;> simp [mul_add]

theorem mulTerm_smul_left [CommRing R] (c : R) (w₁ w₂ : G.TotalWalk) (r₁ r₂ : R) :
    mulTerm w₁ w₂ (c * r₁) r₂ = c • mulTerm w₁ w₂ r₁ r₂ := by
  unfold mulTerm
  split_ifs <;> simp [mul_assoc]

theorem mulTerm_smul_right [CommRing R] (c : R) (w₁ w₂ : G.TotalWalk) (r₁ r₂ : R) :
    mulTerm w₁ w₂ r₁ (c * r₂) = c • mulTerm w₁ w₂ r₁ r₂ := by
  unfold mulTerm
  split_ifs
  · rw [smul_single, mul_left_comm]
  · simp

noncomputable instance instMul [Ring R] : Mul (PathAlgebra R G) where
  mul x y := x.toFinsupp.sum fun w₁ r₁ ↦ y.toFinsupp.sum fun w₂ r₂ ↦ mulTerm w₁ w₂ r₁ r₂

theorem mul_def [Ring R] (x y : PathAlgebra R G) :
    x * y = x.toFinsupp.sum fun w₁ r₁ ↦ y.toFinsupp.sum fun w₂ r₂ ↦ mulTerm w₁ w₂ r₁ r₂ :=
  rfl

@[simp]
theorem single_mul_single [Ring R] (w₁ w₂ : G.TotalWalk) (r₁ r₂ : R) :
    single w₁ r₁ * single w₂ r₂ = mulTerm w₁ w₂ r₁ r₂ := by
  rw [mul_def, toFinsupp_single, toFinsupp_single]
  rw [Finsupp.sum_single_index]
  · exact Finsupp.sum_single_index (mulTerm_zero_right w₁ w₂ r₁)
  · exact Finset.sum_eq_zero fun w₂ _ ↦ mulTerm_zero_left w₁ w₂ _

theorem zero_mul_aux [Ring R] (y : PathAlgebra R G) : (0 : PathAlgebra R G) * y = 0 := by
  rw [mul_def, toFinsupp_zero]
  exact Finsupp.sum_zero_index

theorem mul_zero_aux [Ring R] (x : PathAlgebra R G) : x * (0 : PathAlgebra R G) = 0 := by
  rw [mul_def, toFinsupp_zero]
  exact Finset.sum_eq_zero fun _ _ ↦ Finsupp.sum_zero_index

theorem add_mul_aux [Ring R] (x₁ x₂ y : PathAlgebra R G) :
    (x₁ + x₂) * y = x₁ * y + x₂ * y := by
  rw [mul_def, mul_def, mul_def, toFinsupp_add]
  exact Finsupp.sum_add_index'
    (fun w₁ ↦ Finset.sum_eq_zero fun w₂ _ ↦ mulTerm_zero_left w₁ w₂ _)
    (fun w₁ r₁ r₁' ↦ by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun w₂ _ ↦ mulTerm_add_left w₁ w₂ r₁ r₁' _)

theorem mul_add_aux [Ring R] (x y₁ y₂ : PathAlgebra R G) :
    x * (y₁ + y₂) = x * y₁ + x * y₂ := by
  rw [mul_def, mul_def, mul_def, toFinsupp_add, ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun w₁ _ ↦
    Finsupp.sum_add_index'
      (fun w₂ ↦ mulTerm_zero_right w₁ w₂ _)
      (fun w₂ r₂ r₂' ↦ mulTerm_add_right w₁ w₂ _ r₂ r₂')

/-- Linear induction principle on `PathAlgebra R G` via elementary single-walk terms. -/
theorem induction_linear [AddCommGroup R] {P : PathAlgebra R G → Prop}
    (x : PathAlgebra R G) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsingle : ∀ w r, P (single w r)) : P x :=
  Finsupp.induction_linear x h0 hadd hsingle

theorem mul_assoc_aux [Ring R] (x y z : PathAlgebra R G) :
    x * y * z = x * (y * z) := by
  induction x using induction_linear with
  | h0 => simp [zero_mul_aux]
  | hadd a b iha ihb => simp [add_mul_aux, iha, ihb]
  | hsingle w₁ r₁ =>
    induction y using induction_linear with
    | h0 => simp [zero_mul_aux, mul_zero_aux]
    | hadd a b iha ihb => simp [add_mul_aux, mul_add_aux, iha, ihb]
    | hsingle w₂ r₂ =>
      induction z using induction_linear with
      | h0 => simp [mul_zero_aux]
      | hadd a b iha ihb =>
        rw [mul_add_aux, mul_add_aux, mul_add_aux, iha, ihb]
      | hsingle w₃ r₃ =>
        rw [single_mul_single, single_mul_single]
        unfold mulTerm
        by_cases h₁₂ : w₁.1.2 = w₂.1.1
        · by_cases h₂₃ : w₂.1.2 = w₃.1.1
          · simp only [h₁₂, h₂₃, dite_true, single_mul_single]
            unfold mulTerm
            simp only [h₁₂, h₂₃, dite_true, DirectedMultigraph.Walk.compOfEq_assoc, mul_assoc]
          · simp only [h₁₂, h₂₃, dite_true, dite_false, single_mul_single, mul_zero_aux]
            unfold mulTerm
            simp only [h₂₃, dite_false]
        · by_cases h₂₃ : w₂.1.2 = w₃.1.1
          · simp only [h₁₂, h₂₃, dite_true, dite_false, single_mul_single, zero_mul_aux]
            unfold mulTerm
            simp only [h₁₂, dite_false]
          · simp only [h₁₂, h₂₃, dite_false, zero_mul_aux, mul_zero_aux]

noncomputable instance instNonUnitalRing [Ring R] : NonUnitalRing (PathAlgebra R G) :=
  { instAddCommGroup with
    left_distrib := mul_add_aux
    right_distrib := add_mul_aux
    zero_mul := zero_mul_aux
    mul_zero := mul_zero_aux
    mul_assoc := mul_assoc_aux }

noncomputable instance instIsScalarTower [CommRing R] :
    IsScalarTower R (PathAlgebra R G) (PathAlgebra R G) where
  smul_assoc c x y := by
    change (c • x) * y = c • (x * y)
    induction x using induction_linear with
    | h0 => simp
    | hadd a b iha ihb => rw [smul_add, add_mul, add_mul, smul_add, iha, ihb]
    | hsingle w₁ r₁ =>
      induction y using induction_linear with
      | h0 => simp
      | hadd a b iha ihb => rw [mul_add, mul_add, smul_add, iha, ihb]
      | hsingle w₂ r₂ =>
        rw [smul_single, single_mul_single, single_mul_single, mulTerm_smul_left]

noncomputable instance instSMulCommClass [CommRing R] :
    SMulCommClass R (PathAlgebra R G) (PathAlgebra R G) where
  smul_comm c x y := by
    change c • (x * y) = x * (c • y)
    induction x using induction_linear with
    | h0 => simp
    | hadd a b iha ihb => rw [add_mul, add_mul, smul_add, iha, ihb]
    | hsingle w₁ r₁ =>
      induction y using induction_linear with
      | h0 => simp
      | hadd a b iha ihb => rw [smul_add, mul_add, mul_add, smul_add, iha, ihb]
      | hsingle w₂ r₂ =>
        rw [smul_single, single_mul_single, single_mul_single, mulTerm_smul_right]

@[simp]
theorem nodeIdem_mul_nodeIdem_self [Ring R] (u : G.Node) :
    nodeIdem R G u * nodeIdem R G u = nodeIdem R G u := by
  simp [nodeIdem, walkBasis, mulTerm]

theorem nodeIdem_mul_nodeIdem_of_ne [Ring R] {u v : G.Node} (h : u ≠ v) :
    nodeIdem R G u * nodeIdem R G v = 0 := by
  simp [nodeIdem, walkBasis, mulTerm, h]

theorem nodeIdem_mul_single [Ring R] (u : G.Node) (w : G.TotalWalk) (r : R) :
    nodeIdem R G u * single w r =
      letI := Classical.decEq G.Node
      if u = w.1.1 then single w r else 0 := by
  rw [nodeIdem, walkBasis, single_mul_single]
  unfold mulTerm
  rcases w with ⟨⟨a, b⟩, p⟩
  dsimp only
  split_ifs with h
  · subst h
    simp
  · rfl

theorem single_mul_nodeIdem [Ring R] (w : G.TotalWalk) (r : R) (v : G.Node) :
    single w r * nodeIdem R G v =
      letI := Classical.decEq G.Node
      if w.1.2 = v then single w r else 0 := by
  rw [nodeIdem, walkBasis, single_mul_single]
  unfold mulTerm
  rcases w with ⟨⟨a, b⟩, p⟩
  dsimp only
  split_ifs with h
  · subst h
    simp
  · rfl

@[simp]
theorem nodeIdem_mul_channelGen_src [Ring R] (e : G.Channel) :
    nodeIdem R G (G.src e) * channelGen R G e = channelGen R G e := by
  rw [channelGen, nodeIdem_mul_single]
  simp [DirectedMultigraph.totalWalkOfChannel]

@[simp]
theorem channelGen_mul_nodeIdem_tgt [Ring R] (e : G.Channel) :
    channelGen R G e * nodeIdem R G (G.tgt e) = channelGen R G e := by
  rw [channelGen, single_mul_nodeIdem]
  simp [DirectedMultigraph.totalWalkOfChannel]

/-- Every walk in `(x * y).support` is a concatenation of a walk `w₁ ∈ x.support` and a composable
walk `w₂ ∈ y.support`. -/
theorem exists_mem_support_of_mem_support_mul [Ring R] {x y : PathAlgebra R G}
    {w : G.TotalWalk} (hw : w ∈ (x * y).toFinsupp.support) :
    ∃ w₁ ∈ x.toFinsupp.support, ∃ w₂ ∈ y.toFinsupp.support,
      ∃ h : w₁.1.2 = w₂.1.1,
        w = ⟨(w₁.1.1, w₂.1.2), w₁.2.compOfEq h w₂.2⟩ := by
  classical
  rw [mul_def] at hw
  have h1 := Finsupp.support_sum hw
  rw [Finset.mem_biUnion] at h1
  rcases h1 with ⟨w₁, hw₁, hw'⟩
  have h2 := Finsupp.support_sum hw'
  rw [Finset.mem_biUnion] at h2
  rcases h2 with ⟨w₂, hw₂, hw''⟩
  unfold mulTerm at hw''
  split_ifs at hw'' with h
  · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hw'')
    exact ⟨w₁, hw₁, w₂, hw₂, h, heq⟩
  · exfalso
    exact Finsupp.notMem_support_iff.mpr rfl hw''

/-- Preserves walks starting at `u` and kills all others. -/
theorem toFinsupp_nodeIdem_mul [Ring R] (u : G.Node) (x : PathAlgebra R G) (w : G.TotalWalk) :
    (nodeIdem R G u * x).toFinsupp w =
      letI := Classical.decEq G.Node
      if u = w.1.1 then x.toFinsupp w else 0 := by
  classical
  induction x using induction_linear with
  | h0 => simp
  | hadd a b iha ihb =>
    rw [mul_add, toFinsupp_add, toFinsupp_add, Finsupp.add_apply, Finsupp.add_apply, iha, ihb]
    split_ifs <;> simp
  | hsingle w' r =>
    rw [nodeIdem_mul_single]
    by_cases h1 : u = w'.1.1
    · simp only [h1, ite_true, toFinsupp_single]
      by_cases hw : w' = w
      · subst hw
        simp
      · simp [hw]
    · simp only [h1, ite_false, toFinsupp_zero, Finsupp.zero_apply, toFinsupp_single]
      by_cases h2 : u = w.1.1
      · have hne : w' ≠ w := fun heq ↦ h1 (heq ▸ h2)
        simp [h2, hne]
      · simp [h2]

/-- Preserves walks ending at `v` and kills all others. -/
theorem toFinsupp_mul_nodeIdem [Ring R] (x : PathAlgebra R G) (v : G.Node) (w : G.TotalWalk) :
    (x * nodeIdem R G v).toFinsupp w =
      letI := Classical.decEq G.Node
      if w.1.2 = v then x.toFinsupp w else 0 := by
  classical
  induction x using induction_linear with
  | h0 => simp
  | hadd a b iha ihb =>
    rw [add_mul, toFinsupp_add, toFinsupp_add, Finsupp.add_apply, Finsupp.add_apply, iha, ihb]
    split_ifs <;> simp
  | hsingle w' r =>
    rw [single_mul_nodeIdem]
    by_cases h1 : w'.1.2 = v
    · simp only [h1, ite_true, toFinsupp_single]
      by_cases hw : w' = w
      · subst hw
        simp [h1]
      · simp [hw]
    · simp only [h1, ite_false, toFinsupp_zero, Finsupp.zero_apply, toFinsupp_single]
      by_cases h2 : w.1.2 = v
      · have hne : w' ≠ w := fun heq ↦ h1 (heq ▸ h2)
        simp [h2, hne]
      · simp [h2]

end AlgebraStructure

section Functoriality

variable {R : Type v} {G₁ G₂ : DirectedMultigraph.{u}}

/-- Underlying map on `PathAlgebra` induced by a multigraph isomorphism `φ : G₁ ≅ G₂`. -/
noncomputable def mapIso [AddCommGroup R] (φ : DirectedMultigraph.Iso G₁ G₂)
    (x : PathAlgebra R G₁) : PathAlgebra R G₂ :=
  ofFinsupp (Finsupp.mapDomain φ.totalWalkEquiv x.toFinsupp)

@[simp]
theorem mapIso_zero [AddCommGroup R] (φ : DirectedMultigraph.Iso G₁ G₂) :
    mapIso φ (0 : PathAlgebra R G₁) = 0 :=
  Finsupp.mapDomain_zero (f := φ.totalWalkEquiv)

@[simp]
theorem mapIso_add [AddCommGroup R] (φ : DirectedMultigraph.Iso G₁ G₂)
    (x y : PathAlgebra R G₁) :
    mapIso φ (x + y) = mapIso φ x + mapIso φ y :=
  Finsupp.mapDomain_add

@[simp]
theorem mapIso_single [AddCommGroup R] (φ : DirectedMultigraph.Iso G₁ G₂)
    (w : G₁.TotalWalk) (r : R) :
    mapIso φ (single w r) = single (φ.totalWalkEquiv w) r :=
  Finsupp.mapDomain_single

/-- Functorial ring isomorphism `PathAlgebra R G₁ ≃+* PathAlgebra R G₂` induced by any
multigraph isomorphism `φ : G₁ ≅ G₂`. -/
noncomputable def equivOfIso [Ring R] (φ : DirectedMultigraph.Iso G₁ G₂) :
    PathAlgebra R G₁ ≃+* PathAlgebra R G₂ where
  toFun := mapIso φ
  invFun := mapIso φ.symm
  left_inv x := by
    ext w
    change (Finsupp.mapDomain φ.symm.totalWalkEquiv
      (Finsupp.mapDomain φ.totalWalkEquiv x.toFinsupp)) w = x.toFinsupp w
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (⇑φ.symm.totalWalkEquiv ∘ ⇑φ.totalWalkEquiv) = id := by
      funext ⟨⟨u, v⟩, p⟩
      exact φ.symm_mapWalk_mapWalk p
    rw [hcomp, Finsupp.mapDomain_id]
  right_inv y := by
    ext w
    change (Finsupp.mapDomain φ.totalWalkEquiv
      (Finsupp.mapDomain φ.symm.totalWalkEquiv y.toFinsupp)) w = y.toFinsupp w
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (⇑φ.totalWalkEquiv ∘ ⇑φ.symm.totalWalkEquiv) = id := by
      funext ⟨⟨u, v⟩, p⟩
      exact φ.symm.symm_mapWalk_mapWalk p
    rw [hcomp, Finsupp.mapDomain_id]
  map_add' := mapIso_add φ
  map_mul' x y := by
    induction x using induction_linear with
    | h0 => simp
    | hadd a b iha ihb =>
      rw [add_mul, mapIso_add, iha, ihb, mapIso_add, add_mul]
    | hsingle w₁ r₁ =>
      induction y using induction_linear with
      | h0 => simp
      | hadd a b iha ihb =>
        rw [mul_add, mapIso_add, iha, ihb, mapIso_add, mul_add]
      | hsingle w₂ r₂ =>
        rw [single_mul_single, mapIso_single, mapIso_single, single_mul_single]
        unfold mulTerm
        by_cases h₁ : w₁.1.2 = w₂.1.1
        · have h₂ : (φ.totalWalkEquiv w₁).1.2 = (φ.totalWalkEquiv w₂).1.1 :=
            congrArg φ.nodeEquiv h₁
          simp only [h₁, h₂, dite_true, mapIso_single]
          congr 1
          exact Sigma.ext rfl (by simp [DirectedMultigraph.Iso.totalWalkEquiv,
            DirectedMultigraph.Iso.mapWalk_compOfEq])
        · have h₂ : (φ.totalWalkEquiv w₁).1.2 ≠ (φ.totalWalkEquiv w₂).1.1 :=
            fun heq ↦ h₁ (φ.nodeEquiv.injective heq)
          simp only [h₁, h₂, dite_false, mapIso_zero]

@[simp]
theorem equivOfIso_single [Ring R] (φ : DirectedMultigraph.Iso G₁ G₂)
    (w : G₁.TotalWalk) (r : R) :
    equivOfIso φ (single w r) = single (φ.totalWalkEquiv w) r :=
  mapIso_single φ w r

@[simp]
theorem equivOfIso_nodeIdem [Ring R] (φ : DirectedMultigraph.Iso G₁ G₂) (u : G₁.Node) :
    equivOfIso φ (nodeIdem R G₁ u) = nodeIdem R G₂ (φ.nodeEquiv u) :=
  equivOfIso_single φ _ _

theorem equivOfIso_smul [CommRing R] (φ : DirectedMultigraph.Iso G₁ G₂)
    (c : R) (x : PathAlgebra R G₁) :
    equivOfIso φ (c • x) = c • equivOfIso φ x :=
  Finsupp.mapDomain_smul c x.toFinsupp

end Functoriality

section LocalUnitsAndUnitality

variable {R : Type v} {G : DirectedMultigraph.{u}}

/-- The local unit `e_S = ∑_{u ∈ S} e_u` supported on a finite region `S : Finset G.Node`. -/
noncomputable def localUnit (R : Type v) [Ring R] (G : DirectedMultigraph.{u})
    (S : Finset G.Node) : PathAlgebra R G :=
  ∑ u ∈ S, nodeIdem R G u

/-- Finite set of all source and target nodes appearing in the support of `x : PathAlgebra R G`. -/
noncomputable def walkSupportNodes [Zero R] (x : PathAlgebra R G) : Finset G.Node :=
  letI := Classical.decEq G.Node
  x.toFinsupp.support.biUnion fun w ↦ {w.1.1, w.1.2}

theorem src_mem_walkSupportNodes [Zero R] {x : PathAlgebra R G} {w : G.TotalWalk}
    (hw : w ∈ x.toFinsupp.support) : w.1.1 ∈ walkSupportNodes x := by
  classical
  rw [walkSupportNodes, Finset.mem_biUnion]
  exact ⟨w, hw, by simp⟩

theorem tgt_mem_walkSupportNodes [Zero R] {x : PathAlgebra R G} {w : G.TotalWalk}
    (hw : w ∈ x.toFinsupp.support) : w.1.2 ∈ walkSupportNodes x := by
  classical
  rw [walkSupportNodes, Finset.mem_biUnion]
  exact ⟨w, hw, by simp⟩

/-- If `S` contains all source nodes of walks in `x.support`, then `e_S` acts as a left unit on
`x`. -/
theorem localUnit_mul_of_src_subset [Ring R] {S : Finset G.Node} {x : PathAlgebra R G}
    (hS : ∀ w ∈ x.toFinsupp.support, w.1.1 ∈ S) :
    localUnit R G S * x = x := by
  classical
  ext w
  rw [localUnit, Finset.sum_mul]
  change (∑ u ∈ S, (nodeIdem R G u * x).toFinsupp) w = x.toFinsupp w
  rw [Finset.sum_apply']
  simp_rw [toFinsupp_nodeIdem_mul]
  by_cases hw : w.1.1 ∈ S
  · rw [Finset.sum_eq_single w.1.1]
    · simp
    · intro u _ hu
      simp [hu]
    · intro hnot
      exact (hnot hw).elim
  · have h0 : x.toFinsupp w = 0 := by
      by_contra hne
      exact hw (hS w (Finsupp.mem_support_iff.mpr hne))
    rw [h0]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hne : u ≠ w.1.1 := fun heq ↦ hw (heq ▸ hu)
    simp [hne]

/-- If `S` contains all target nodes of walks in `x.support`, then `e_S` acts as a right unit on
`x`. -/
theorem mul_localUnit_of_tgt_subset [Ring R] {S : Finset G.Node} {x : PathAlgebra R G}
    (hS : ∀ w ∈ x.toFinsupp.support, w.1.2 ∈ S) :
    x * localUnit R G S = x := by
  classical
  ext w
  rw [localUnit, Finset.mul_sum]
  change (∑ u ∈ S, (x * nodeIdem R G u).toFinsupp) w = x.toFinsupp w
  rw [Finset.sum_apply']
  simp_rw [toFinsupp_mul_nodeIdem]
  by_cases hw : w.1.2 ∈ S
  · rw [Finset.sum_eq_single w.1.2]
    · simp
    · intro u _ hu
      simp [hu.symm]
    · intro hnot
      exact (hnot hw).elim
  · have h0 : x.toFinsupp w = 0 := by
      by_contra hne
      exact hw (hS w (Finsupp.mem_support_iff.mpr hne))
    rw [h0]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hne : w.1.2 ≠ u := fun heq ↦ hw (heq ▸ hu)
    simp [hne]

/-- Every element `x : PathAlgebra R G` admits an explicit finite-region two-sided local unit
`e_{V_x}` (making `PathAlgebra R G` a locally unital algebra for arbitrary infinite `G`). -/
theorem localUnit_walkSupportNodes_mul [Ring R] (x : PathAlgebra R G) :
    localUnit R G (walkSupportNodes x) * x = x :=
  localUnit_mul_of_src_subset fun _ hw ↦ src_mem_walkSupportNodes hw

theorem mul_localUnit_walkSupportNodes [Ring R] (x : PathAlgebra R G) :
    x * localUnit R G (walkSupportNodes x) = x :=
  mul_localUnit_of_tgt_subset fun _ hw ↦ tgt_mem_walkSupportNodes hw

/-- Local units are idempotent: `e_S * e_S = e_S`. -/
@[simp]
theorem localUnit_mul_self [Ring R] (S : Finset G.Node) :
    localUnit R G S * localUnit R G S = localUnit R G S := by
  classical
  refine localUnit_mul_of_src_subset fun w hw ↦ ?_
  rw [localUnit] at hw
  have hmem : ∀ T : Finset G.Node,
      w ∈ (∑ u ∈ T, nodeIdem R G u).toFinsupp.support → w.1.1 ∈ T := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha, toFinsupp_add] at h
      rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h2
      · rw [nodeIdem, walkBasis, toFinsupp_single] at h1
        have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        subst heq
        exact Finset.mem_insert_self a s
      · exact Finset.mem_insert_of_mem (ih h2)
  exact hmem S hw

/-- Over any nontrivial ring `R`, the path algebra `PathAlgebra R G` admits a left multiplicative
identity (equivalently a two-sided identity) if and only if `Finite G.Node`. -/
theorem exists_left_one_iff_finite_node [Ring R] [Nontrivial R] :
    (∃ e : PathAlgebra R G, ∀ x : PathAlgebra R G, e * x = x) ↔ Finite G.Node := by
  constructor
  · rintro ⟨e, he⟩
    let S : Finset G.Node := walkSupportNodes e
    have hsurj : ∀ u : G.Node, u ∈ S := by
      intro u
      by_contra hu
      have hmul : e * nodeIdem R G u = 0 := by
        have hempty : (e * nodeIdem R G u).toFinsupp.support = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases exists_mem_support_of_mem_support_mul hw with ⟨w₁, hw₁, w₂, hw₂, hmatch, _⟩
          rw [nodeIdem, walkBasis, toFinsupp_single] at hw₂
          have hw₂_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hw₂)
          subst hw₂_eq
          dsimp only at hmatch
          have hmem : w₁.1.2 ∈ S := tgt_mem_walkSupportNodes hw₁
          exact hu (hmatch ▸ hmem)
        exact Finsupp.support_eq_empty.mp hempty
      have h1 : nodeIdem R G u = 0 := (he (nodeIdem R G u)).symm.trans hmul
      have hcoeff := congrArg (fun a : PathAlgebra R G ↦ a.toFinsupp (G.totalWalkNil u)) h1
      simp [nodeIdem, walkBasis, DirectedMultigraph.totalWalkNil] at hcoeff
    let _ : Fintype G.Node := ⟨S, hsurj⟩
    exact Finite.of_fintype G.Node
  · intro _
    let _ : Fintype G.Node := Fintype.ofFinite G.Node
    refine ⟨localUnit R G Finset.univ, fun x ↦ ?_⟩
    exact localUnit_mul_of_src_subset fun _ _ ↦ Finset.mem_univ _

/-- Over a finite node set (even with infinitely many parallel channels), `localUnit R G univ` is a
two-sided multiplicative identity. -/
theorem exists_two_sided_one_iff_finite_node [Ring R] [Nontrivial R] :
    (∃ e : PathAlgebra R G, ∀ x : PathAlgebra R G, e * x = x ∧ x * e = x) ↔
      Finite G.Node := by
  constructor
  · rintro ⟨e, he⟩
    exact exists_left_one_iff_finite_node.mp ⟨e, fun x ↦ (he x).1⟩
  · intro _
    let _ : Fintype G.Node := Fintype.ofFinite G.Node
    refine ⟨localUnit R G Finset.univ, fun x ↦
      ⟨localUnit_mul_of_src_subset fun _ _ ↦ Finset.mem_univ _,
       mul_localUnit_of_tgt_subset fun _ _ ↦ Finset.mem_univ _⟩⟩

end LocalUnitsAndUnitality

section PositiveIdealAndPropagator

variable {R : Type v}

/-- Positive integer powers `posPow x k = x^(k + 1)` in any non-unital ring. -/
def posPow [Mul R] (x : R) : ℕ → R
  | 0 => x
  | k + 1 => posPow x k * x

@[simp]
theorem posPow_zero [Mul R] (x : R) : posPow x 0 = x :=
  rfl

@[simp]
theorem posPow_succ [Mul R] (x : R) (k : ℕ) : posPow x (k + 1) = posPow x k * x :=
  rfl

theorem posPow_succ' [Semigroup R] (x : R) : ∀ k : ℕ, posPow x (k + 1) = x * posPow x k
  | 0 => rfl
  | k + 1 =>
    calc
      posPow x (k + 2) = posPow x (k + 1) * x := rfl
      _ = (x * posPow x k) * x := by rw [posPow_succ' x k]
      _ = x * (posPow x k * x) := mul_assoc _ _ _
      _ = x * posPow x (k + 1) := rfl

theorem map_posPow {A B : Type*} [Mul A] [Mul B] {F : Type*} [FunLike F A B]
    [MulHomClass F A B] (f : F) (x : A) :
    ∀ k : ℕ, f (posPow x k) = posPow (f x) k
  | 0 => rfl
  | k + 1 => by rw [posPow_succ, map_mul, map_posPow f x k, posPow_succ]

theorem inr_posPow {A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x : A) :
    ∀ k : ℕ, (Unitization.inr (posPow x k) : Unitization R A) =
      (Unitization.inr x : Unitization R A) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [posPow_succ, Unitization.inr_mul, inr_posPow x k, ← pow_succ]

/-- The positive-length path ideal `J₊(G)` consisting of all elements of `PathAlgebra R G` supported
strictly on walks of length `> 0`. -/
def posWalkIdeal (R : Type v) [Zero R] (G : DirectedMultigraph.{u}) : Set (PathAlgebra R G) :=
  { x | ∀ w ∈ x.toFinsupp.support, 0 < w.2.length }

theorem zero_mem_posWalkIdeal [Zero R] (G : DirectedMultigraph.{u}) :
    (0 : PathAlgebra R G) ∈ posWalkIdeal R G := by
  intro w hw
  simp at hw

theorem add_mem_posWalkIdeal [AddCommGroup R] {G : DirectedMultigraph.{u}}
    {x y : PathAlgebra R G} (hx : x ∈ posWalkIdeal R G) (hy : y ∈ posWalkIdeal R G) :
    x + y ∈ posWalkIdeal R G := by
  classical
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · exact hx w h
  · exact hy w h

theorem neg_mem_posWalkIdeal [AddCommGroup R] {G : DirectedMultigraph.{u}}
    {x : PathAlgebra R G} (hx : x ∈ posWalkIdeal R G) :
    -x ∈ posWalkIdeal R G := by
  intro w hw
  exact hx w (Finsupp.support_neg x.toFinsupp ▸ hw)

theorem sub_mem_posWalkIdeal [AddCommGroup R] {G : DirectedMultigraph.{u}}
    {x y : PathAlgebra R G} (hx : x ∈ posWalkIdeal R G) (hy : y ∈ posWalkIdeal R G) :
    x - y ∈ posWalkIdeal R G := by
  rw [sub_eq_add_neg]
  exact add_mem_posWalkIdeal hx (neg_mem_posWalkIdeal hy)

/-- `posWalkIdeal R G` is a left ideal of `PathAlgebra R G`. -/
theorem mul_mem_posWalkIdeal_right [Ring R] {G : DirectedMultigraph.{u}}
    (a : PathAlgebra R G) {x : PathAlgebra R G} (hx : x ∈ posWalkIdeal R G) :
    a * x ∈ posWalkIdeal R G := by
  intro w hw
  rcases exists_mem_support_of_mem_support_mul hw with ⟨w₁, _, w₂, hw₂, hmatch, rfl⟩
  have h2 := hx w₂ hw₂
  simp only [DirectedMultigraph.Walk.length_compOfEq]
  omega

/-- `posWalkIdeal R G` is a right ideal of `PathAlgebra R G`. -/
theorem mul_mem_posWalkIdeal_left [Ring R] {G : DirectedMultigraph.{u}}
    {x : PathAlgebra R G} (hx : x ∈ posWalkIdeal R G) (b : PathAlgebra R G) :
    x * b ∈ posWalkIdeal R G := by
  intro w hw
  rcases exists_mem_support_of_mem_support_mul hw with ⟨w₁, hw₁, w₂, _, hmatch, rfl⟩
  have h1 := hx w₁ hw₁
  simp only [DirectedMultigraph.Walk.length_compOfEq]
  omega

/-- Every single channel generator `a_e` belongs to `posWalkIdeal R G`. -/
theorem channelGen_mem_posWalkIdeal [Ring R] (G : DirectedMultigraph.{u}) (e : G.Channel) :
    channelGen R G e ∈ posWalkIdeal R G := by
  intro w hw
  rw [channelGen, toFinsupp_single] at hw
  have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst heq
  simp [DirectedMultigraph.totalWalkOfChannel]

/-- Acyclicity forces diagonal blocks of the positive-length ideal to vanish
(`e_u * x * e_u = 0` for every `x ∈ posWalkIdeal R G` and every node `u`). -/
theorem nodeIdem_mul_posWalk_mul_nodeIdem [Ring R] (G : AcyclicMultigraph.{u})
    (u : G.Node) {x : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph) :
    nodeIdem R G.toDirectedMultigraph u * x * nodeIdem R G.toDirectedMultigraph u = 0 := by
  classical
  ext w
  rw [toFinsupp_mul_nodeIdem, toFinsupp_nodeIdem_mul, toFinsupp_zero, Finsupp.zero_apply]
  by_cases h1 : w.1.2 = u
  · by_cases h2 : u = w.1.1
    · simp only [h1, h2, ite_true]
      by_contra hne
      have hw : w ∈ x.toFinsupp.support := Finsupp.mem_support_iff.mpr hne
      have hpos : 0 < w.2.length := hx w hw
      rcases w with ⟨⟨a, b⟩, p⟩
      dsimp only at h1 h2 hpos
      subst h1
      subst h2
      have h0 : p.length = 0 := G.acyclic _ p
      omega
    · simp [h1, h2]
  · simp [h1]

/-- Every walk in `(posPow x k).support` factors through a strictly causally increasing chain of
`k + 2` nodes inside the finite support set `walkSupportNodes x`. -/
private theorem exists_strictMono_chain_of_mem_support_posPow [Ring R]
    (G : AcyclicMultigraph.{u}) {x : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph) :
    ∀ (k : ℕ) {w : G.TotalWalk}, w ∈ (posPow x k).toFinsupp.support →
      ∃ f : Fin (k + 2) → G.Node,
        f 0 = w.1.1 ∧
        f (Fin.last (k + 1)) = w.1.2 ∧
        (∀ i, f i ∈ walkSupportNodes x) ∧
        StrictMono (fun i ↦ G.toCausalNode (f i))
  | 0, w, hw => by
    have hpos : 0 < w.2.length := hx w hw
    have hlt : G.toCausalNode w.1.1 < G.toCausalNode w.1.2 := G.causal_lt_of_pos_walk w.2 hpos
    refine ⟨![w.1.1, w.1.2], rfl, rfl, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact src_mem_walkSupportNodes hw
      · exact tgt_mem_walkSupportNodes hw
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  | k + 1, w, hw => by
    rw [posPow_succ] at hw
    rcases exists_mem_support_of_mem_support_mul hw with ⟨w₁, hw₁, w₂, hw₂, hmatch, rfl⟩
    obtain ⟨f₁, hf₁0, hf₁last, hf₁mem, hf₁mono⟩ :=
      exists_strictMono_chain_of_mem_support_posPow G hx k hw₁
    have h2pos : 0 < w₂.2.length := hx w₂ hw₂
    have h2lt : G.toCausalNode w₂.1.1 < G.toCausalNode w₂.1.2 :=
      G.causal_lt_of_pos_walk w₂.2 h2pos
    let f : Fin (k + 3) → G.Node := Fin.snoc (α := fun _ ↦ G.Node) f₁ w₂.1.2
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · change Fin.snoc (α := fun _ ↦ G.Node) f₁ w₂.1.2 (Fin.castSucc 0) = w₁.1.1
      rw [Fin.snoc_castSucc, hf₁0]
    · exact Fin.snoc_last (α := fun _ ↦ G.Node) w₂.1.2 f₁
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [f, tgt_mem_walkSupportNodes hw₂]
      · intro j
        simp [f, hf₁mem j]
    · intro i j
      refine Fin.lastCases ?_ ?_ j
      · refine Fin.lastCases ?_ ?_ i
        · intro hij
          exact (lt_irrefl _ hij).elim
        · intro i' _
          simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
          have hle : G.toCausalNode (f₁ i') ≤ G.toCausalNode (f₁ (Fin.last (k + 1))) :=
            hf₁mono.monotone (Fin.le_last i')
          rw [hf₁last, hmatch] at hle
          exact lt_of_le_of_lt hle h2lt
      · intro j'
        refine Fin.lastCases ?_ ?_ i
        · intro hij
          exact absurd hij (not_lt_of_ge (Fin.le_last _))
        · intro i' hij
          simp only [f, Fin.snoc_castSucc]
          exact hf₁mono (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- For any acyclic directed multigraph `G` and any finitely supported positive-length element
`x ∈ posWalkIdeal R G`, every power `posPow x k = x^(k + 1)` with
`(walkSupportNodes x).card < k + 2` vanishes identically. -/
theorem posPow_eq_zero_of_card_lt [Ring R] (G : AcyclicMultigraph.{u})
    {x : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph)
    {k : ℕ} (hk : (walkSupportNodes x).card < k + 2) :
    posPow x k = 0 := by
  by_contra hne
  have hsupp : (posPow x k).toFinsupp.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr hne
  rcases hsupp with ⟨w, hw⟩
  obtain ⟨f, _, _, hfmem, hfmono⟩ :=
    exists_strictMono_chain_of_mem_support_posPow G hx k hw
  have hinj : Function.Injective (fun i : Fin (k + 2) ↦ (⟨f i, hfmem i⟩ : walkSupportNodes x)) := by
    intro i j hij
    have heq : f i = f j := congrArg Subtype.val hij
    exact hfmono.injective (congrArg G.toCausalNode heq)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

/-- Concrete universal nilpotency bound (`posPow x (walkSupportNodes x).card = 0`, i.e.,
`x^(|V_x| + 1) = 0`, for every `x ∈ posWalkIdeal R G`). -/
theorem posPow_eq_zero_of_mem_posWalkIdeal [Ring R] (G : AcyclicMultigraph.{u})
    {x : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph) :
    posPow x (walkSupportNodes x).card = 0 :=
  posPow_eq_zero_of_card_lt G hx (by omega)

/-- In the minimal unitization `Unitization R (PathAlgebra R G)`, every positive-length
element `x ∈ posWalkIdeal R G` is unconditionally nilpotent (`IsNilpotent`). -/
theorem isNilpotent_inr_of_mem_posWalkIdeal [CommRing R] (G : AcyclicMultigraph.{u})
    {x : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph) :
    IsNilpotent (Unitization.inr x : Unitization R (PathAlgebra R G.toDirectedMultigraph)) := by
  refine ⟨(walkSupportNodes x).card + 1, ?_⟩
  rw [← inr_posPow, posPow_eq_zero_of_mem_posWalkIdeal G hx, Unitization.inr_zero]

/-- For any `x : PathAlgebra R G`, define `q(x) = ∑_{k=0}^{|V_x|} x^(k + 1)` (the finite
Neumann tail corresponding to `(1 - x)⁻¹ - 1`). For any `x ∈ posWalkIdeal R G` in an
arbitrary infinite acyclic multigraph `G`, this sum terminates exactly by local nilpotency. -/
noncomputable def retardedQuasiInv [Ring R] {G : DirectedMultigraph.{u}}
    (x : PathAlgebra R G) : PathAlgebra R G :=
  ∑ k ∈ Finset.range ((walkSupportNodes x).card + 1), posPow x k

/-- Truncating the Neumann tail above any nilpotency index `m` gives the exact Dyson / quasi-inverse
identities. -/
private theorem sum_posPow_sub_mul [Ring R] {G : DirectedMultigraph.{u}}
    (x : PathAlgebra R G) (m : ℕ) (hm : posPow x m = 0) :
    (∑ k ∈ Finset.range m, posPow x k) - x * (∑ k ∈ Finset.range m, posPow x k) = x ∧
    (∑ k ∈ Finset.range m, posPow x k) - (∑ k ∈ Finset.range m, posPow x k) * x = x := by
  cases m with
  | zero =>
    have hx0 : x = 0 := hm
    simp [hx0]
  | succ n =>
    have hleft : x * ∑ k ∈ Finset.range (n + 1), posPow x k =
        ∑ k ∈ Finset.range (n + 1), posPow x (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ (posPow_succ' x k).symm
    have hright : (∑ k ∈ Finset.range (n + 1), posPow x k) * x =
        ∑ k ∈ Finset.range (n + 1), posPow x (k + 1) := by
      rw [Finset.sum_mul]
      rfl
    have hshift : ∑ k ∈ Finset.range (n + 1), posPow x (k + 1) =
        (∑ k ∈ Finset.range (n + 1), posPow x k) - x := by
      have h1 := Finset.sum_range_succ' (fun k ↦ posPow x k) (n + 1)
      have h2 := Finset.sum_range_succ (fun k ↦ posPow x k) (n + 1)
      rw [hm, add_zero] at h2
      rw [h2] at h1
      rw [posPow_zero] at h1
      exact eq_sub_of_add_eq h1.symm
    constructor
    · rw [hleft, hshift, sub_sub_cancel]
    · rw [hright, hshift, sub_sub_cancel]

/-- For every `x ∈ posWalkIdeal R G` in an arbitrary infinite acyclic multigraph,
`q(x) - x * q(x) = x`. -/
theorem retardedQuasiInv_sub_mul [Ring R] (G : AcyclicMultigraph.{u})
    {x : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph) :
    retardedQuasiInv x - x * retardedQuasiInv x = x := by
  have hm : posPow x ((walkSupportNodes x).card + 1) = 0 :=
    posPow_eq_zero_of_card_lt G hx (by omega)
  exact (sum_posPow_sub_mul x _ hm).1

/-- For every `x ∈ posWalkIdeal R G` in an arbitrary infinite acyclic multigraph,
`q(x) - q(x) * x = x`. -/
theorem retardedQuasiInv_sub_mul_right [Ring R] (G : AcyclicMultigraph.{u})
    {x : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph) :
    retardedQuasiInv x - retardedQuasiInv x * x = x := by
  have hm : posPow x ((walkSupportNodes x).card + 1) = 0 :=
    posPow_eq_zero_of_card_lt G hx (by omega)
  exact (sum_posPow_sub_mul x _ hm).2

/-- The retarded quasi-inverse `q(x)` of a positive-length element stays in `posWalkIdeal`. -/
theorem retardedQuasiInv_mem_posWalkIdeal [Ring R] (G : AcyclicMultigraph.{u})
    {x : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph) :
    retardedQuasiInv x ∈ posWalkIdeal R G.toDirectedMultigraph := by
  have hmem : ∀ k : ℕ, posPow x k ∈ posWalkIdeal R G.toDirectedMultigraph := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => exact mul_mem_posWalkIdeal_left ih x
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range m, posPow x k) ∈
      posWalkIdeal R G.toDirectedMultigraph := by
    intro m
    induction m with
    | zero => simpa using zero_mem_posWalkIdeal (R := R) G.toDirectedMultigraph
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact add_mem_posWalkIdeal ih (hmem m)
  exact hsum ((walkSupportNodes x).card + 1)

/-- Any element `y` solving `y - x * y = x` equals `retardedQuasiInv x`. -/
theorem eq_retardedQuasiInv_of_dyson [Ring R] (G : AcyclicMultigraph.{u})
    {x y : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph)
    (hy : y - x * y = x) :
    y = retardedQuasiInv x := by
  have hq : retardedQuasiInv x - retardedQuasiInv x * x = x :=
    retardedQuasiInv_sub_mul_right G hx
  have h1 : retardedQuasiInv x * (y - x * y) = retardedQuasiInv x * x := by rw [hy]
  have h2 : (retardedQuasiInv x - retardedQuasiInv x * x) * y = x * y := by rw [hq]
  rw [mul_sub, ← mul_assoc] at h1
  rw [sub_mul] at h2
  calc
    y = x + x * y := eq_add_of_sub_eq hy
    _ = x + (retardedQuasiInv x * y - retardedQuasiInv x * x * y) := by rw [h2]
    _ = x + retardedQuasiInv x * x := by rw [h1]
    _ = retardedQuasiInv x := (eq_add_of_sub_eq hq).symm

/-- In `Unitization R (PathAlgebra R G)`, `1 - inr x` is unconditionally invertible with exact
two-sided inverse `1 + inr (q(x))`. -/
theorem one_sub_inr_mul_one_add_inr_retardedQuasiInv [CommRing R] (G : AcyclicMultigraph.{u})
    {x : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph) :
    (1 - (Unitization.inr x : Unitization R (PathAlgebra R G.toDirectedMultigraph))) *
      (1 + Unitization.inr (retardedQuasiInv x)) = 1 ∧
    (1 + (Unitization.inr (retardedQuasiInv x) :
        Unitization R (PathAlgebra R G.toDirectedMultigraph))) *
      (1 - Unitization.inr x) = 1 := by
  have hL : retardedQuasiInv x - x * retardedQuasiInv x = x := retardedQuasiInv_sub_mul G hx
  have hR : retardedQuasiInv x - retardedQuasiInv x * x = x :=
    retardedQuasiInv_sub_mul_right G hx
  let ix : Unitization R (PathAlgebra R G.toDirectedMultigraph) := Unitization.inr x
  let iq : Unitization R (PathAlgebra R G.toDirectedMultigraph) :=
    Unitization.inr (retardedQuasiInv x)
  change (1 - ix) * (1 + iq) = 1 ∧ (1 + iq) * (1 - ix) = 1
  have hixq : ix * iq = Unitization.inr (x * retardedQuasiInv x) :=
    (Unitization.inr_mul (R := R) x (retardedQuasiInv x)).symm
  have hiqx : iq * ix = Unitization.inr (retardedQuasiInv x * x) :=
    (Unitization.inr_mul (R := R) (retardedQuasiInv x) x).symm
  have hsubL : iq - ix * iq = ix := by
    rw [hixq, ← Unitization.inr_sub, hL]
  have hsubR : iq - iq * ix = ix := by
    rw [hiqx, ← Unitization.inr_sub, hR]
  constructor
  · calc
      (1 - ix) * (1 + iq) = 1 + (iq - ix * iq) - ix := by
        simp only [mul_add, sub_mul, one_mul, mul_one]
        abel
      _ = 1 := by rw [hsubL, add_sub_cancel_right]
  · calc
      (1 + iq) * (1 - ix) = 1 + (iq - iq * ix) - ix := by
        simp only [add_mul, mul_sub, one_mul, mul_one]
        abel
      _ = 1 := by rw [hsubR, add_sub_cancel_right]

/-- For any positive-length `x, y ∈ posWalkIdeal R G` in an arbitrary infinite acyclic multigraph,
`q(x) - q(y) = (x - y) + q(x) * (x - y) + (x - y) * q(y) + q(x) * (x - y) * q(y)`. -/
theorem retardedQuasiInv_sub_retardedQuasiInv [Ring R] (G : AcyclicMultigraph.{u})
    {x y : PathAlgebra R G.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G.toDirectedMultigraph)
    (hy : y ∈ posWalkIdeal R G.toDirectedMultigraph) :
    retardedQuasiInv x - retardedQuasiInv y =
      (x - y) + retardedQuasiInv x * (x - y) + (x - y) * retardedQuasiInv y +
        retardedQuasiInv x * (x - y) * retardedQuasiInv y := by
  have hqx : retardedQuasiInv x = x + retardedQuasiInv x * x :=
    eq_add_of_sub_eq (retardedQuasiInv_sub_mul_right G hx)
  have hqy : retardedQuasiInv y = y + y * retardedQuasiInv y :=
    eq_add_of_sub_eq (retardedQuasiInv_sub_mul G hy)
  have hleft : retardedQuasiInv x * retardedQuasiInv y -
      retardedQuasiInv x * y * retardedQuasiInv y = retardedQuasiInv x * y := by
    calc
      retardedQuasiInv x * retardedQuasiInv y - retardedQuasiInv x * y * retardedQuasiInv y
        = retardedQuasiInv x * (retardedQuasiInv y - y * retardedQuasiInv y) := by
          rw [mul_sub, mul_assoc]
      _ = retardedQuasiInv x * y := by rw [retardedQuasiInv_sub_mul G hy]
  have hright : retardedQuasiInv x * retardedQuasiInv y -
      retardedQuasiInv x * x * retardedQuasiInv y = x * retardedQuasiInv y := by
    calc
      retardedQuasiInv x * retardedQuasiInv y - retardedQuasiInv x * x * retardedQuasiInv y
        = (retardedQuasiInv x - retardedQuasiInv x * x) * retardedQuasiInv y := by
          rw [sub_mul]
      _ = x * retardedQuasiInv y := by rw [retardedQuasiInv_sub_mul_right G hx]
  have hdiff : x * retardedQuasiInv y - retardedQuasiInv x * y =
      retardedQuasiInv x * y * retardedQuasiInv y -
        retardedQuasiInv x * x * retardedQuasiInv y :=
    calc
      x * retardedQuasiInv y - retardedQuasiInv x * y
        = (retardedQuasiInv x * retardedQuasiInv y -
            retardedQuasiInv x * x * retardedQuasiInv y) -
          (retardedQuasiInv x * retardedQuasiInv y -
            retardedQuasiInv x * y * retardedQuasiInv y) :=
        congrArg₂ (· - ·) hright.symm hleft.symm
      _ = retardedQuasiInv x * y * retardedQuasiInv y -
            retardedQuasiInv x * x * retardedQuasiInv y := by abel
  symm
  calc
    (x - y) + retardedQuasiInv x * (x - y) + (x - y) * retardedQuasiInv y +
        retardedQuasiInv x * (x - y) * retardedQuasiInv y
      = (x + retardedQuasiInv x * x) - (y + y * retardedQuasiInv y) +
          (x * retardedQuasiInv y - retardedQuasiInv x * y) +
          (retardedQuasiInv x * x * retardedQuasiInv y -
            retardedQuasiInv x * y * retardedQuasiInv y) := by
        simp only [mul_sub, sub_mul]
        abel
    _ = retardedQuasiInv x - retardedQuasiInv y +
          (retardedQuasiInv x * y * retardedQuasiInv y -
            retardedQuasiInv x * x * retardedQuasiInv y) +
          (retardedQuasiInv x * x * retardedQuasiInv y -
            retardedQuasiInv x * y * retardedQuasiInv y) := by
        rw [← hqx, ← hqy, hdiff]
    _ = retardedQuasiInv x - retardedQuasiInv y := by abel

/-- Multigraph isomorphisms preserve `posWalkIdeal` and commute with `retardedQuasiInv`. -/
theorem equivOfIso_mem_posWalkIdeal [Ring R] {G₁ G₂ : DirectedMultigraph.{u}}
    (φ : DirectedMultigraph.Iso G₁ G₂) {x : PathAlgebra R G₁}
    (hx : x ∈ posWalkIdeal R G₁) :
    equivOfIso φ x ∈ posWalkIdeal R G₂ := by
  classical
  intro w hw
  have hsupp : w ∈ (Finsupp.mapDomain φ.totalWalkEquiv x.toFinsupp).support := hw
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hsupp) with ⟨w₁, hw₁, rfl⟩
  simpa [DirectedMultigraph.Iso.totalWalkEquiv] using hx w₁ hw₁

theorem equivOfIso_retardedQuasiInv [Ring R] {G₁ G₂ : AcyclicMultigraph.{u}}
    (φ : AcyclicMultigraph.Iso G₁ G₂) {x : PathAlgebra R G₁.toDirectedMultigraph}
    (hx : x ∈ posWalkIdeal R G₁.toDirectedMultigraph) :
    equivOfIso φ (retardedQuasiInv x) = retardedQuasiInv (equivOfIso φ x) := by
  refine eq_retardedQuasiInv_of_dyson G₂ (equivOfIso_mem_posWalkIdeal φ hx) ?_
  rw [← map_mul, ← map_sub, retardedQuasiInv_sub_mul G₁ hx]

end PositiveIdealAndPropagator

end PathAlgebra
