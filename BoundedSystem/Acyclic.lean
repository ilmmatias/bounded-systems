module

public import BoundedSystem.Multigraph
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Extension.Linear

/-!
This module formalizes Axiom 5 ("Directed edges must not form directed cycles") and derives its
immediate structural consequences:

* Equivalence between walk acyclicity, absence of non-trivial closed walks, and irreflexivity of the
  transitive closure `Relation.TransGen G.Adj`.
* Absence of self-loops (`src e ≠ tgt e`) and bidirectional 2-cycles.
* The canonical causal `PartialOrder` induced on `G.Node` by directed reachability.
* Existence of a topological node labeling `ℓ : Fin n ≃ G.Node` (via Szpilrajn's linear
  extension of the causal partial order), strict walk-length bound `p.length < Nat.card G.Node`,
  and existence of source and sink nodes in every finite non-empty acyclic multigraph.
-/

@[expose] public section

universe u

namespace DirectedMultigraph

/-- A directed multigraph is acyclic if every closed directed walk has length `0` (i.e., there are
no non-empty directed cycles). -/
def IsAcyclic (G : DirectedMultigraph.{u}) : Prop :=
  ∀ (u : G.Node) (p : G.Walk u u), p.length = 0

section AcyclicLemmas

variable {G : DirectedMultigraph.{u}}

theorem isAcyclic_iff_walk_eq_nil :
    G.IsAcyclic ↔ ∀ (u : G.Node) (p : G.Walk u u), p = Walk.nil :=
  ⟨fun h u p ↦ Walk.eq_nil_of_length_zero p (h u p),
   fun h u p ↦ by rw [h u p]; rfl⟩

theorem transGen_adj_iff_exists_pos_walk {u v : G.Node} :
    Relation.TransGen G.Adj u v ↔ ∃ p : G.Walk u v, 0 < p.length := by
  constructor
  · intro h
    induction h with
    | single hadj =>
      rcases hadj with ⟨e⟩
      exact ⟨Walk.ofChannel e, Nat.zero_lt_one⟩
    | tail _ hadj ih =>
      rcases ih with ⟨p, hp⟩
      rcases hadj with ⟨e⟩
      exact ⟨Walk.cons p e, Nat.zero_lt_succ p.length⟩
  · rintro ⟨p, hp⟩
    induction p with
    | nil => cases hp
    | @cons b c q e ih =>
      cases q with
      | nil => exact Relation.TransGen.single ⟨e⟩
      | cons r f =>
        exact Relation.TransGen.tail (ih (Nat.zero_lt_succ _)) ⟨e⟩

theorem isAcyclic_iff_irrefl_transGen :
    G.IsAcyclic ↔ ∀ u : G.Node, ¬ Relation.TransGen G.Adj u u := by
  rw [IsAcyclic]
  constructor
  · intro h u htr
    rcases transGen_adj_iff_exists_pos_walk.mp htr with ⟨p, hp⟩
    exact Nat.ne_of_gt hp (h u p)
  · intro h u p
    by_contra hne
    exact h u (transGen_adj_iff_exists_pos_walk.mpr ⟨p, Nat.pos_of_ne_zero hne⟩)

/-- Acyclicity forbids self-loops (`s(e) ≠ t(e)`). -/
theorem IsAcyclic.src_ne_tgt (h : G.IsAcyclic) (e : G.Channel) : G.src e ≠ G.tgt e := by
  intro heq
  have hc : G.ChannelBetween (G.src e) (G.src e) := ⟨e, rfl, heq.symm⟩
  have hlen := h (G.src e) (Walk.ofChannel hc)
  exact Nat.one_ne_zero hlen

/-- Acyclicity implies there are no channels from any node `u` to itself. -/
theorem IsAcyclic.isEmpty_channelBetween_self (h : G.IsAcyclic) (u : G.Node) :
    IsEmpty (G.ChannelBetween u u) :=
  ⟨fun e ↦ h.src_ne_tgt e.1 (e.2.1.trans e.2.2.symm)⟩

/-- Acyclicity forbids length-2 cycles between any pair of nodes. -/
theorem IsAcyclic.no_two_cycle (h : G.IsAcyclic) {u v : G.Node}
    (e : G.ChannelBetween u v) (f : G.ChannelBetween v u) : False := by
  have hlen := h u (Walk.cons (Walk.ofChannel e) f)
  simp only [Walk.length_cons, Walk.length_ofChannel] at hlen
  omega

theorem Iso.isAcyclic_iff {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂) :
    G₁.IsAcyclic ↔ G₂.IsAcyclic := by
  constructor
  · intro h₁ u₂ p₂
    simpa using h₁ (φ.symm.nodeEquiv u₂) (φ.symm.mapWalk p₂)
  · intro h₂ u₁ p₁
    simpa using h₂ (φ.nodeEquiv u₁) (φ.mapWalk p₁)

end AcyclicLemmas

end DirectedMultigraph

/-- An acyclic directed multigraph `G = (N, E, s, t)`, serving as a representative
of a system under Axioms 1–5. -/
structure AcyclicMultigraph : Type (u + 1) extends DirectedMultigraph.{u} where
  /-- Axiom 5: Directed channels do not form directed cycles. -/
  acyclic : toDirectedMultigraph.IsAcyclic

namespace AcyclicMultigraph

/-- An isomorphism between acyclic directed multigraphs is an isomorphism of their
underlying directed multigraphs. -/
abbrev Iso (G₁ G₂ : AcyclicMultigraph.{u}) : Type u :=
  DirectedMultigraph.Iso G₁.toDirectedMultigraph G₂.toDirectedMultigraph

/-- Equivalence relation of isomorphism on `AcyclicMultigraph`. -/
instance instSetoid : Setoid AcyclicMultigraph.{u} where
  r G₁ G₂ := Nonempty (Iso G₁ G₂)
  iseqv :=
    { refl := fun G ↦ ⟨DirectedMultigraph.Iso.refl G.toDirectedMultigraph⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

section CausalOrder

variable (G : AcyclicMultigraph.{u})

/-- Wrapper structure around `G.Node` equipped with the canonical causal reachability
partial order (`u ≤ v` iff there is a directed walk from `u` to `v` in `G`). -/
structure CausalNode : Type u where
  /-- Underlying node in `G.Node`. -/
  ofNode ::
  /-- Extract the underlying node in `G.Node`. -/
  node : G.Node

/-- Canonical bijection between `G.Node` and `G.CausalNode`. -/
def toCausalNode : G.Node ≃ G.CausalNode where
  toFun := CausalNode.ofNode
  invFun := CausalNode.node
  left_inv _ := rfl
  right_inv _ := rfl

instance instPartialOrderCausalNode : PartialOrder G.CausalNode where
  le u v := Nonempty (G.Walk u.node v.node)
  lt u v := Nonempty (G.Walk u.node v.node) ∧ ¬ Nonempty (G.Walk v.node u.node)
  le_refl _ := ⟨.nil⟩
  le_trans _ _ _ := fun ⟨p⟩ ⟨q⟩ ↦ ⟨p.comp q⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm u v := by
    rintro ⟨p⟩ ⟨q⟩
    have h0 : (p.comp q).length = 0 := G.acyclic u.node (p.comp q)
    have hp0 : p.length = 0 := by
      rw [DirectedMultigraph.Walk.length_comp] at h0
      omega
    cases u
    cases v
    congr
    exact DirectedMultigraph.Walk.eq_of_length_zero p hp0

/-- Any realized channel `u → v` induces a strict causal precedence `u < v`. -/
theorem causal_lt_of_channelBetween {u v : G.Node} (e : G.ChannelBetween u v) :
    G.toCausalNode u < G.toCausalNode v := by
  refine ⟨⟨.ofChannel e⟩, ?_⟩
  rintro ⟨q⟩
  dsimp [toCausalNode] at q
  have h0 := G.acyclic u ((DirectedMultigraph.Walk.ofChannel e).comp q)
  rw [DirectedMultigraph.Walk.length_comp, DirectedMultigraph.Walk.length_ofChannel] at h0
  omega

/-- Every node-finite acyclic multigraph of node cardinality `n` admits a temporary
labeling `ℓ : Fin n ≃ G.Node` such that every channel `ℓ i → ℓ j` satisfies `i < j`. -/
theorem exists_topological_labeling [Finite G.Node] {n : ℕ} (hn : Nat.card G.Node = n) :
    ∃ ℓ : Fin n ≃ G.Node, ∀ (i j : Fin n),
      Nonempty (G.ChannelBetween (ℓ i) (ℓ j)) → i < j := by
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
  refine ⟨ℓ, fun i j ⟨e⟩ ↦ ?_⟩
  have hlt : G.toCausalNode (ℓ i) < G.toCausalNode (ℓ j) := G.causal_lt_of_channelBetween e
  have hle : toLinearExtension (G.toCausalNode (ℓ i)) ≤
      toLinearExtension (G.toCausalNode (ℓ j)) :=
    toLinearExtension.monotone hlt.le
  have hne : toLinearExtension (G.toCausalNode (ℓ i)) ≠
      toLinearExtension (G.toCausalNode (ℓ j)) :=
    fun heq ↦ hlt.ne heq
  have hlin : isoFin i < isoFin j := lt_of_le_of_ne hle hne
  exact isoFin.lt_iff_lt.mp hlin

/-- Helper lemma bounding walk length along a topological labeling for an arbitrary target node. -/
private theorem index_add_walk_length_le_aux {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (hℓ : ∀ i j : Fin n, Nonempty (G.ChannelBetween (ℓ i) (ℓ j)) → i < j)
    {i : Fin n} {v : G.Node} (p : G.Walk (ℓ i) v) :
    (i : ℕ) + p.length ≤ (ℓ.symm v : ℕ) := by
  induction p with
  | nil =>
    simp
  | @cons b c q e ih =>
    obtain ⟨m, rfl⟩ := ℓ.surjective b
    obtain ⟨r, rfl⟩ := ℓ.surjective c
    have he : m < r := hℓ m r ⟨e⟩
    have hmr : (m : ℕ) + 1 ≤ (r : ℕ) := he
    simp only [DirectedMultigraph.Walk.length_cons, Equiv.symm_apply_apply] at ih ⊢
    omega

/-- Along a topological labeling `ℓ`, any directed walk `p` from `ℓ i` to `ℓ j` satisfies
`(i : ℕ) + p.length ≤ (j : ℕ)`. -/
theorem index_add_walk_length_le {n : ℕ} (ℓ : Fin n ≃ G.Node)
    (hℓ : ∀ i j : Fin n, Nonempty (G.ChannelBetween (ℓ i) (ℓ j)) → i < j)
    {i j : Fin n} (p : G.Walk (ℓ i) (ℓ j)) :
    (i : ℕ) + p.length ≤ (j : ℕ) := by
  simpa using G.index_add_walk_length_le_aux ℓ hℓ p

/-- In any node-finite acyclic multigraph, every directed walk has length strictly less than
`Nat.card G.Node`. -/
theorem walk_length_lt_card [Finite G.Node] {u v : G.Node} (p : G.Walk u v) :
    p.length < Nat.card G.Node := by
  obtain ⟨ℓ, hℓ⟩ := G.exists_topological_labeling (n := Nat.card G.Node) rfl
  obtain ⟨i, rfl⟩ := ℓ.surjective u
  obtain ⟨j, rfl⟩ := ℓ.surjective v
  have hbound := G.index_add_walk_length_le ℓ hℓ p
  have hj_lt : (j : ℕ) < Nat.card G.Node := j.isLt
  omega

/-- No directed walk of length `k ≥ Nat.card G.Node` exists in a node-finite acyclic multigraph. -/
theorem isEmpty_walkOfLength_of_ge [Finite G.Node] {k : ℕ} (hk : Nat.card G.Node ≤ k)
    (u v : G.Node) : IsEmpty (G.WalkOfLength k u v) :=
  ⟨fun ⟨p, hp⟩ ↦ by
    have hlt := G.walk_length_lt_card p
    omega⟩

/-- Every finite acyclic multigraph with at least one node possesses a causal source node
(a node with no incoming channels). -/
theorem exists_source [Finite G.Node] [Nonempty G.Node] :
    ∃ u : G.Node, ∀ v : G.Node, IsEmpty (G.ChannelBetween v u) := by
  have hpos : 0 < Nat.card G.Node := Nat.card_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨ℓ, hℓ⟩ := G.exists_topological_labeling hm
  refine ⟨ℓ 0, fun v ↦ ⟨fun e ↦ ?_⟩⟩
  obtain ⟨i, rfl⟩ := ℓ.surjective v
  have hlt : i < (0 : Fin (m + 1)) := hℓ i 0 ⟨e⟩
  exact Nat.not_lt_zero i.1 hlt

/-- Every finite acyclic multigraph with at least one node possesses a causal sink node
(a node with no outgoing channels). -/
theorem exists_sink [Finite G.Node] [Nonempty G.Node] :
    ∃ w : G.Node, ∀ v : G.Node, IsEmpty (G.ChannelBetween w v) := by
  have hpos : 0 < Nat.card G.Node := Nat.card_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨ℓ, hℓ⟩ := G.exists_topological_labeling hm
  refine ⟨ℓ (Fin.last m), fun v ↦ ⟨fun e ↦ ?_⟩⟩
  obtain ⟨j, rfl⟩ := ℓ.surjective v
  have hlt : Fin.last m < j := hℓ (Fin.last m) j ⟨e⟩
  have hle : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
  exact Nat.not_lt.mpr hle hlt

end CausalOrder

end AcyclicMultigraph
