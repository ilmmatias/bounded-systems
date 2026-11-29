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
* Existence of a topological node labeling `ℓ : Fin n ≃ G.Node` (via Szpilrajn's linear extension of
  the causal partial order), strict walk-length bound `p.length < Nat.card G.Node`, and existence of
  source and sink nodes in every finite non-empty acyclic multigraph.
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

theorem isAcyclic_op_iff (G : DirectedMultigraph.{u}) : G.op.IsAcyclic ↔ G.IsAcyclic := by
  constructor
  · intro hop u p
    have h := hop u p.reverse
    simpa [Walk.length_reverse] using h
  · intro h u p
    have h' := h u p.reverse
    simpa [Walk.length_reverse] using h'

end AcyclicLemmas

section OrbitQuotientAcyclicityHelpers

variable (G : DirectedMultigraph.{u})

/-- Orbit-quotient acyclicity is invariant under multigraph isomorphism. -/
theorem isAcyclic_orbitQuotient_iff_of_iso {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂) :
    G₁.orbitQuotient.IsAcyclic ↔ G₂.orbitQuotient.IsAcyclic := by
  have hdir : ∀ {A B : DirectedMultigraph.{u}} (ψ : Iso A B),
      A.orbitQuotient.IsAcyclic → B.orbitQuotient.IsAcyclic := by
    intro A B ψ hA x q
    induction x using Quotient.ind with
    | _ v =>
      obtain ⟨w, p, hw, hlen⟩ := B.orbitQuotient_liftWalk q rfl
      obtain ⟨α, hα⟩ := Quotient.exact hw
      let p' : A.Walk (ψ.symm.nodeEquiv v) (ψ.symm.nodeEquiv w) := ψ.symm.mapWalk p
      obtain ⟨r, hr⟩ := A.orbitQuotient_mapWalk p'
      let α' : Iso A A := ψ.trans (α.trans ψ.symm)
      have hα' : α'.nodeEquiv (ψ.symm.nodeEquiv w) = ψ.symm.nodeEquiv v := by
        simp [α', Iso.trans, Iso.symm, hα]
      have hmk : Quotient.mk A.autOrbitSetoid (ψ.symm.nodeEquiv w) =
          Quotient.mk A.autOrbitSetoid (ψ.symm.nodeEquiv v) :=
        @Quotient.sound _ A.autOrbitSetoid _ _ ⟨α', hα'⟩
      let r' : A.orbitQuotient.Walk (Quotient.mk A.autOrbitSetoid (ψ.symm.nodeEquiv v))
          (Quotient.mk A.autOrbitSetoid (ψ.symm.nodeEquiv v)) := hmk ▸ r
      have h0 : r'.length = 0 := hA _ r'
      have hlen_eq : r'.length = r.length := by
        have haux : ∀ {y : A.orbitQuotient.Node}
            (h : y = Quotient.mk A.autOrbitSetoid (ψ.symm.nodeEquiv v))
            (s : A.orbitQuotient.Walk (Quotient.mk A.autOrbitSetoid (ψ.symm.nodeEquiv v)) y),
            (h ▸ s : A.orbitQuotient.Walk (Quotient.mk A.autOrbitSetoid (ψ.symm.nodeEquiv v))
              (Quotient.mk A.autOrbitSetoid (ψ.symm.nodeEquiv v))).length = s.length := by
          intro y h s
          subst h
          rfl
        exact haux hmk r
      have hp' : p'.length = p.length := ψ.symm.length_mapWalk p
      omega
  exact ⟨hdir φ, hdir φ.symm⟩

/-- Orbit-quotient acyclicity is strictly invariant under global reversal `G ↦ G.op`. -/
theorem isAcyclic_orbitQuotient_op_iff :
    G.op.orbitQuotient.IsAcyclic ↔ G.orbitQuotient.IsAcyclic := by
  have hdir : ∀ {A : DirectedMultigraph.{u}},
      A.orbitQuotient.IsAcyclic → A.op.orbitQuotient.IsAcyclic := by
    intro A hA x q
    induction x using Quotient.ind with
    | _ u =>
      obtain ⟨v, p, hv, hlen⟩ := A.op.orbitQuotient_liftWalk q rfl
      obtain ⟨φ, hφ⟩ := Quotient.exact hv
      let p' : A.Walk v u := p.reverse
      obtain ⟨r, hr⟩ := A.orbitQuotient_mapWalk p'
      have hmk : Quotient.mk A.autOrbitSetoid u = Quotient.mk A.autOrbitSetoid v :=
        (@Quotient.sound _ A.autOrbitSetoid _ _ ⟨φ.op, hφ⟩).symm
      let r' : A.orbitQuotient.Walk (Quotient.mk A.autOrbitSetoid v)
          (Quotient.mk A.autOrbitSetoid v) := hmk ▸ r
      have h0 : r'.length = 0 := hA _ r'
      have hlen_eq : r'.length = r.length := by
        have haux : ∀ {y : A.orbitQuotient.Node}
            (h : y = Quotient.mk A.autOrbitSetoid v)
            (s : A.orbitQuotient.Walk (Quotient.mk A.autOrbitSetoid v) y),
            (h ▸ s : A.orbitQuotient.Walk (Quotient.mk A.autOrbitSetoid v)
              (Quotient.mk A.autOrbitSetoid v)).length = s.length := by
          intro y h s
          subst h
          rfl
        exact haux hmk r
      have hp' : p'.length = p.length := Walk.length_reverse p
      omega
  exact ⟨fun hop ↦ hdir hop, hdir⟩

/-- Any directed multigraph in which every walk has length at most `1` and no node is both a source
and a target has an acyclic orbit quotient `G / Aut(G)`. -/
theorem isAcyclic_orbitQuotient_of_walk_length_le_one
    (h : ∀ u v (p : G.Walk u v), p.length ≤ 1)
    (hsrc : ∀ e₁ e₂ : G.Channel, G.src e₁ ≠ G.tgt e₂) :
    G.orbitQuotient.IsAcyclic := by
  intro x q
  induction x using Quotient.ind with
  | _ u =>
    obtain ⟨v, p, hv, hlen⟩ := G.orbitQuotient_liftWalk q rfl
    obtain ⟨φ, hφ⟩ := Quotient.exact hv
    rw [← hlen]
    cases p with
    | nil => rfl
    | cons p₀ e =>
      have hp0 : p₀.length = 0 := by
        have hle := h u v (p₀.cons e)
        rw [Walk.length_cons] at hle
        omega
      cases p₀ with
      | nil =>
        have hsu : G.src e.1 = u := e.2.1
        have htv : G.tgt e.1 = v := e.2.2
        have hbad : G.src (φ.symm.channelEquiv e.1) = G.tgt e.1 := by
          calc
            G.src (φ.symm.channelEquiv e.1) = φ.symm.nodeEquiv (G.src e.1) := φ.symm.src_comm e.1
            _ = φ.symm.nodeEquiv u := congrArg φ.symm.nodeEquiv hsu
            _ = φ.symm.nodeEquiv (φ.nodeEquiv v) := congrArg φ.symm.nodeEquiv hφ.symm
            _ = v := φ.nodeEquiv.symm_apply_apply v
            _ = G.tgt e.1 := htv.symm
        exact (hsrc (φ.symm.channelEquiv e.1) e.1 hbad).elim
      | cons _ _ =>
        simp [Walk.length_cons] at hp0

private theorem walk_iter_of_shift_eq (φ : Iso G G) {u : G.Node}
    (p : G.Walk u (φ.nodeEquiv u)) :
    ∀ k : ℕ, ∃ q : G.Walk u (φ.nodeEquiv^[k] u), q.length = k * p.length
  | 0 => ⟨.nil, by simp⟩
  | k + 1 => by
    obtain ⟨q, hq⟩ := walk_iter_of_shift_eq φ p k
    rw [Function.iterate_succ_apply']
    refine ⟨p.comp (φ.mapWalk q), ?_⟩
    rw [Walk.length_comp, φ.length_mapWalk, hq, Nat.succ_mul, Nat.add_comm]

/-- Every node-finite acyclic directed multigraph automatically has an acyclic orbit quotient
`G / Aut(G)`. -/
theorem isAcyclic_orbitQuotient_of_isAcyclic_finite [Finite G.Node] (hacyc : G.IsAcyclic) :
    G.orbitQuotient.IsAcyclic := by
  intro x q
  induction x using Quotient.ind with
  | _ u =>
    obtain ⟨v, p, hv, hlen⟩ := G.orbitQuotient_liftWalk q rfl
    obtain ⟨φ, hφ⟩ := Quotient.exact hv.symm
    rw [← hlen]
    by_contra hne0
    have hpos : 0 < p.length := Nat.pos_of_ne_zero hne0
    have hp' : ∃ p' : G.Walk u (φ.nodeEquiv u), p'.length = p.length := by
      subst hφ
      exact ⟨p, rfl⟩
    obtain ⟨p', hp'len⟩ := hp'
    let _ := Fintype.ofFinite G.Node
    have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card G.Node + 1) ↦
        φ.nodeEquiv^[k.1] u) := by
      intro hinj
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin] at hle
      omega
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
    have hne : a.1 ≠ b.1 := fun h ↦ hab_ne (Fin.ext h)
    have hex : ∃ d : ℕ, 0 < d ∧ φ.nodeEquiv^[d] u = u := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨b.1 - a.1, Nat.sub_pos_of_lt hlt, ?_⟩
        have heq : φ.nodeEquiv^[a.1] (φ.nodeEquiv^[b.1 - a.1] u) = φ.nodeEquiv^[a.1] u := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt), hab_eq]
        exact (φ.nodeEquiv.injective.iterate a.1) heq
      · refine ⟨a.1 - b.1, Nat.sub_pos_of_lt hgt, ?_⟩
        have heq : φ.nodeEquiv^[b.1] (φ.nodeEquiv^[a.1 - b.1] u) = φ.nodeEquiv^[b.1] u := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hgt), hab_eq.symm]
        exact (φ.nodeEquiv.injective.iterate b.1) heq
    obtain ⟨d, hd_pos, hd_eq⟩ := hex
    obtain ⟨r, hr⟩ := G.walk_iter_of_shift_eq φ p' d
    have hr0 : r.length = 0 := by
      have haux : ∀ {w : G.Node} (hw : w = u) (s : G.Walk u w), s.length = 0 := by
        intro w hw s
        subst hw
        exact hacyc _ s
      exact haux hd_eq r
    have hmul : 0 < d * p'.length := Nat.mul_pos hd_pos (by omega)
    omega


end OrbitQuotientAcyclicityHelpers

end DirectedMultigraph

/-- An acyclic directed multigraph `G = (N, E, s, t)`, serving as a representative of a system under
Axioms 1–5. -/
structure AcyclicMultigraph : Type (u + 1) extends DirectedMultigraph.{u} where
  /-- Axiom 5: Directed channels do not form directed cycles. -/
  acyclic : toDirectedMultigraph.IsAcyclic
  /-- Axioms 3 and 5 combined: the `Aut(G)`-reduced orbit quotient `G / Aut(G)` is acyclic. -/
  orbit_acyclic : toDirectedMultigraph.orbitQuotient.IsAcyclic

namespace AcyclicMultigraph

/-- An isomorphism between acyclic directed multigraphs is an isomorphism of their underlying
directed multigraphs. -/
abbrev Iso (G₁ G₂ : AcyclicMultigraph.{u}) : Type u :=
  DirectedMultigraph.Iso G₁.toDirectedMultigraph G₂.toDirectedMultigraph

/-- Reversed acyclic multigraph `G.op` obtained by swapping `src` and `tgt`. -/
abbrev op (G : AcyclicMultigraph.{u}) : AcyclicMultigraph.{u} where
  toDirectedMultigraph := G.toDirectedMultigraph.op
  acyclic := G.toDirectedMultigraph.isAcyclic_op_iff.mpr G.acyclic
  orbit_acyclic := G.toDirectedMultigraph.isAcyclic_orbitQuotient_op_iff.mpr G.orbit_acyclic

@[simp]
theorem op_op (G : AcyclicMultigraph.{u}) : G.op.op = G := rfl

/-- Reversal-equivariant (`S_n × ℤ₂`) isomorphism between acyclic directed multigraphs. -/
abbrev SymIso (G₁ G₂ : AcyclicMultigraph.{u}) : Type u :=
  DirectedMultigraph.SymIso G₁.toDirectedMultigraph G₂.toDirectedMultigraph

/-- Equivalence relation of reversal-equivariant (`S_n × ℤ₂`) isomorphism on `AcyclicMultigraph`.
-/
instance instSetoid : Setoid AcyclicMultigraph.{u} where
  r G₁ G₂ := Nonempty (SymIso G₁ G₂)
  iseqv :=
    { refl := fun G ↦ ⟨DirectedMultigraph.SymIso.refl G.toDirectedMultigraph⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

section CausalOrder

variable (G : AcyclicMultigraph.{u})

/-- Wrapper structure around `G.Node` equipped with the canonical causal reachability partial order
(`u ≤ v` iff there is a directed walk from `u` to `v` in `G`). -/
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

/-- Every node-finite acyclic multigraph of node cardinality `n` admits a temporary labeling
`ℓ : Fin n ≃ G.Node` such that every channel `ℓ i → ℓ j` satisfies `i < j`. -/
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

/-- Bounding walk length along a topological labeling for an arbitrary target node. -/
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

section OrbitQuotientAcyclicity

variable (G : AcyclicMultigraph.{u})

/-- `G` admits no causal-shifting automorphism mapping a node into its own strict causal future. -/
def HasNoCausalShift : Prop :=
  ∀ (φ : Iso G G) (u : G.Node), ¬ (G.toCausalNode u < G.toCausalNode (φ.nodeEquiv u))

/-- The orbit quotient `G / Aut(G)` is acyclic if and only if `G` admits no causal-shifting
automorphism `u < φ u`. -/
theorem isAcyclic_orbitQuotient_iff_hasNoCausalShift :
    G.orbitQuotient.IsAcyclic ↔ G.HasNoCausalShift := by
  constructor
  · intro hacyc φ u hlt
    have hle : G.toCausalNode u ≤ G.toCausalNode (φ.nodeEquiv u) := hlt.le
    obtain ⟨p⟩ := hle
    dsimp [toCausalNode] at p
    have hne : u ≠ φ.nodeEquiv u := fun heq ↦ ne_of_lt hlt (congrArg G.toCausalNode heq)
    have hpos : 0 < p.length := by
      have haux : ∀ {v : G.Node} (r : G.Walk u v), u ≠ v → 0 < r.length := by
        intro v r hne'
        cases r with
        | nil => exact (hne' rfl).elim
        | cons _ _ => simp [DirectedMultigraph.Walk.length_cons]
      exact haux p hne
    obtain ⟨q, hq⟩ := G.orbitQuotient_mapWalk p
    have hmk : Quotient.mk G.autOrbitSetoid (φ.nodeEquiv u) =
        Quotient.mk G.autOrbitSetoid u :=
      (@Quotient.sound _ G.autOrbitSetoid _ _ ⟨φ, rfl⟩).symm
    let q' : G.orbitQuotient.Walk (Quotient.mk G.autOrbitSetoid u)
        (Quotient.mk G.autOrbitSetoid u) := hmk ▸ q
    have h0 : q'.length = 0 := hacyc _ q'
    have hlen_eq : q'.length = q.length := by
      have haux : ∀ {y : G.orbitQuotient.Node}
          (h : y = Quotient.mk G.autOrbitSetoid u)
          (r : G.orbitQuotient.Walk (Quotient.mk G.autOrbitSetoid u) y),
          (h ▸ r : G.orbitQuotient.Walk (Quotient.mk G.autOrbitSetoid u)
            (Quotient.mk G.autOrbitSetoid u)).length = r.length := by
        intro y h r
        subst h
        rfl
      exact haux hmk q
    omega
  · intro hno x q
    induction x using Quotient.ind with
    | _ u =>
      obtain ⟨v, p, hv, hlen⟩ := G.orbitQuotient_liftWalk q rfl
      obtain ⟨φ, hφ⟩ := Quotient.exact hv.symm
      rw [← hlen]
      by_contra hne0
      have hpos : 0 < p.length := Nat.pos_of_ne_zero hne0
      have hne : u ≠ v := by
        intro heq
        subst heq
        have h0 := G.acyclic u p
        omega
      have hle : G.toCausalNode u ≤ G.toCausalNode (φ.nodeEquiv u) := by
        rw [hφ]
        exact ⟨p⟩
      have hlt : G.toCausalNode u < G.toCausalNode (φ.nodeEquiv u) :=
        lt_of_le_of_ne hle (fun heq ↦ hne (by rw [← hφ]; exact G.toCausalNode.injective heq))
      exact hno φ u hlt

/-- `HasNoCausalShift` is invariant under multigraph isomorphism. -/
theorem hasNoCausalShift_iff_of_iso {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂) :
    G₁.HasNoCausalShift ↔ G₂.HasNoCausalShift := by
  have hdir : ∀ {A B : AcyclicMultigraph.{u}} (ψ : Iso A B),
      A.HasNoCausalShift → B.HasNoCausalShift := by
    intro A B ψ hA α v hlt
    let α' : Iso A A := ψ.trans (α.trans ψ.symm)
    obtain ⟨p⟩ := hlt.le
    dsimp [toCausalNode] at p
    have hle : A.toCausalNode (ψ.symm.nodeEquiv v) ≤
        A.toCausalNode (α'.nodeEquiv (ψ.symm.nodeEquiv v)) := by
      have hα' : α'.nodeEquiv (ψ.symm.nodeEquiv v) = ψ.symm.nodeEquiv (α.nodeEquiv v) := by
        simp [α', DirectedMultigraph.Iso.trans, DirectedMultigraph.Iso.symm]
      rw [hα']
      exact ⟨ψ.symm.mapWalk p⟩
    have hlt' : A.toCausalNode (ψ.symm.nodeEquiv v) <
        A.toCausalNode (α'.nodeEquiv (ψ.symm.nodeEquiv v)) := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have h1 := congrArg ψ.nodeEquiv (A.toCausalNode.injective heq)
      simp only [α', DirectedMultigraph.Iso.trans, DirectedMultigraph.Iso.symm,
        Equiv.trans_apply, Equiv.apply_symm_apply] at h1
      exact ne_of_lt hlt (congrArg B.toCausalNode h1)
    exact hA α' (ψ.symm.nodeEquiv v) hlt'
  exact ⟨hdir φ, hdir φ.symm⟩

/-- `HasNoCausalShift` is strictly invariant under global reversal `G ↦ G.op`. -/
theorem hasNoCausalShift_op_iff : G.op.HasNoCausalShift ↔ G.HasNoCausalShift := by
  have hdir : ∀ {A : AcyclicMultigraph.{u}}, A.HasNoCausalShift → A.op.HasNoCausalShift := by
    intro A hA φ u hlt
    obtain ⟨p⟩ := hlt.le
    dsimp [toCausalNode] at p
    have hne : u ≠ φ.nodeEquiv u := fun heq ↦ ne_of_lt hlt (congrArg A.op.toCausalNode heq)
    let ψ : Iso A A := φ.symm.op
    have hle : A.toCausalNode (φ.nodeEquiv u) ≤ A.toCausalNode u := ⟨p.reverse⟩
    have hlt' :
        A.toCausalNode (φ.nodeEquiv u) < A.toCausalNode (ψ.nodeEquiv (φ.nodeEquiv u)) := by
      have hψu : ψ.nodeEquiv (φ.nodeEquiv u) = u := by
        change φ.nodeEquiv.symm (φ.nodeEquiv u) = u
        exact φ.nodeEquiv.symm_apply_apply u
      rw [hψu]
      exact lt_of_le_of_ne hle (fun heq ↦ hne (A.toCausalNode.injective heq).symm)
    exact hA ψ (φ.nodeEquiv u) hlt'
  exact ⟨fun hop ↦ hdir hop, hdir⟩

/-- Every acyclic multigraph unconditionally admits no causal-shifting automorphism. -/
theorem hasNoCausalShift : G.HasNoCausalShift :=
  G.isAcyclic_orbitQuotient_iff_hasNoCausalShift.mp G.orbit_acyclic

end OrbitQuotientAcyclicity

end AcyclicMultigraph
