module

public import BoundedSystem.Acyclic

/-!
This module formalizes the isomorphism class `B = [(N, E, s, t)]_≅` and Axiom 2
("A bounded system is distinguished from the null system by the presence of nodes"):

* `System`: The type `Quotient AcyclicMultigraph.instSetoid` of isomorphism classes
  `[(N, E, s, t)]_≅` of acyclic directed multigraphs.
* `System.null`: The unique isomorphism class with an empty node set (which also forces
  an empty channel set by Axiom 1).
* `System.ne_null_iff_hasNodes`: A `System` is distinct from `System.null` if and only if
  its representatives have a non-empty node set (`Nonempty G.Node`).
* `BoundedSystem`: A `System` possessing nodes (`HasNodes`), i.e., a non-null isomorphism
  class `B = [(N, E, s, t)]_≅` satisfying all five axioms.
-/

@[expose] public section

universe u

namespace AcyclicMultigraph

/-- The empty acyclic directed multigraph `(∅, ∅, !, !)`, representing the null system. -/
def empty : AcyclicMultigraph.{u} where
  Node := PEmpty.{u + 1}
  Channel := PEmpty.{u + 1}
  src := PEmpty.elim
  tgt := PEmpty.elim
  acyclic u := PEmpty.elim u
  orbit_acyclic x := Quotient.inductionOn x fun u _ ↦ PEmpty.elim u

instance instIsEmptyNodeEmpty : IsEmpty empty.{u}.Node :=
  inferInstanceAs (IsEmpty PEmpty)

instance instIsEmptyChannelEmpty : IsEmpty empty.{u}.Channel :=
  inferInstanceAs (IsEmpty PEmpty)

/-- Axiom 1 consequence: if the node type is empty, the channel type is necessarily empty. -/
theorem isEmpty_channel_of_isEmpty_node (G : DirectedMultigraph.{u}) [IsEmpty G.Node] :
    IsEmpty G.Channel :=
  ⟨fun e ↦ isEmptyElim (G.src e)⟩

/-- Any acyclic multigraph with an empty node type is canonically isomorphic to `empty`. -/
def isoEmpty (G : AcyclicMultigraph.{u}) [IsEmpty G.Node] : Iso G empty :=
  let _ : IsEmpty G.Channel := isEmpty_channel_of_isEmpty_node G.toDirectedMultigraph
  DirectedMultigraph.edgelessIsoOfNodeEquiv (Equiv.equivOfIsEmpty G.Node empty.Node)

end AcyclicMultigraph

/-- An isomorphism class `[(N, E, s, t)]_≅` of acyclic directed multigraphs (including the unique
node-free `System.null`). -/
abbrev System : Type (u + 1) :=
  Quotient AcyclicMultigraph.instSetoid.{u}

namespace System

/-- Quotient projection `G ↦ [G]_≅` sending an acyclic multigraph to its isomorphism class. -/
def mk (G : AcyclicMultigraph.{u}) : System.{u} :=
  Quotient.mk AcyclicMultigraph.instSetoid G

/-- The null system `[(∅, ∅, !, !)]_≅` containing no nodes and no channels. -/
def null : System.{u} :=
  mk AcyclicMultigraph.empty

/-- Isomorphism-invariant predicate asserting the presence of at least one node. -/
def HasNodes (S : System.{u}) : Prop :=
  Quotient.liftOn S (fun G : AcyclicMultigraph.{u} ↦ Nonempty G.Node)
    (fun _ _ ⟨φ⟩ ↦ propext φ.nodeEquiv.nonempty_congr)

@[simp]
theorem hasNodes_mk (G : AcyclicMultigraph.{u}) : (mk G).HasNodes ↔ Nonempty G.Node :=
  Iff.rfl

@[simp]
theorem not_hasNodes_null : ¬ null.{u}.HasNodes := by
  rw [null, hasNodes_mk]
  exact not_nonempty_iff.mpr inferInstance

/-- A `System` equals `System.null` if and only if it has no nodes. -/
theorem eq_null_iff_not_hasNodes (S : System.{u}) : S = null ↔ ¬ S.HasNodes := by
  induction S using Quotient.ind with
  | _ G =>
    change mk G = null ↔ ¬ (mk G).HasNodes
    rw [hasNodes_mk, not_nonempty_iff]
    constructor
    · intro h
      have ⟨φ⟩ : Nonempty (AcyclicMultigraph.SymIso G AcyclicMultigraph.empty) :=
        Quotient.exact h
      exact ⟨fun u ↦ PEmpty.elim (φ.nodeEquiv u)⟩
    · intro _
      exact Quotient.sound ⟨Sum.inl G.isoEmpty⟩

/-- An isomorphism class `[(N, E, s, t)]_≅` is distinguished from `System.null` if and only if nodes
are present (`HasNodes`). -/
theorem ne_null_iff_hasNodes (S : System.{u}) : S ≠ null ↔ S.HasNodes := by
  rw [Ne, eq_null_iff_not_hasNodes, Classical.not_not]

/-- Isomorphism-invariant finiteness predicate (`Finite G.Node ∧ Finite G.Channel`). -/
def IsFinite (S : System.{u}) : Prop :=
  Quotient.liftOn S (fun G : AcyclicMultigraph.{u} ↦ G.IsFinite)
    (fun _ _ ⟨φ⟩ ↦ propext φ.isFinite_iff)

@[simp]
theorem isFinite_mk (G : AcyclicMultigraph.{u}) : (mk G).IsFinite ↔ G.IsFinite :=
  Iff.rfl

/-- Isomorphism-invariant node cardinality `Nat.card N`. -/
noncomputable def nodeCard (S : System.{u}) : ℕ :=
  Quotient.liftOn S (fun G : AcyclicMultigraph.{u} ↦ Nat.card G.Node)
    (fun _ _ ⟨φ⟩ ↦ Nat.card_congr φ.nodeEquiv)

@[simp]
theorem nodeCard_mk (G : AcyclicMultigraph.{u}) : (mk G).nodeCard = Nat.card G.Node :=
  rfl

/-- Isomorphism-invariant channel cardinality `Nat.card E`. -/
noncomputable def channelCard (S : System.{u}) : ℕ :=
  Quotient.liftOn S (fun G : AcyclicMultigraph.{u} ↦ Nat.card G.Channel)
    (fun _ _ ⟨φ⟩ ↦ Nat.card_congr φ.channelEquiv)

@[simp]
theorem channelCard_mk (G : AcyclicMultigraph.{u}) :
    (mk G).channelCard = Nat.card G.Channel :=
  rfl

@[simp]
theorem nodeCard_null : null.{u}.nodeCard = 0 := by
  rw [null, nodeCard_mk]
  exact Nat.card_of_isEmpty

@[simp]
theorem channelCard_null : null.{u}.channelCard = 0 := by
  rw [null, channelCard_mk]
  exact Nat.card_of_isEmpty

end System

/-- A Bounded System `B = [(N, E, s, t)]_≅` satisfying Axioms 1–5: an isomorphism class of closed,
unlabeled, acyclic directed multigraphs distinguished from the null system by the presence of
nodes. -/
structure BoundedSystem : Type (u + 1) where
  /-- The underlying isomorphism class `[(N, E, s, t)]_≅`. -/
  toSystem : System.{u}
  /-- Axiom 2: Presence of nodes distinguishing `B` from `System.null`. -/
  hasNodes : toSystem.HasNodes

namespace BoundedSystem

instance instCoeSystem : Coe BoundedSystem.{u} System.{u} where
  coe := toSystem

@[ext]
theorem ext {B₁ B₂ : BoundedSystem.{u}} (h : B₁.toSystem = B₂.toSystem) : B₁ = B₂ := by
  cases B₁
  cases B₂
  congr

/-- Construct the bounded system `[G]_≅` represented by an acyclic directed multigraph `G`
with `Nonempty G.Node`. -/
def ofGraph (G : AcyclicMultigraph.{u}) [h : Nonempty G.Node] : BoundedSystem.{u} where
  toSystem := System.mk G
  hasNodes := h

/-- Every bounded system is distinct from the null system. -/
theorem toSystem_ne_null (B : BoundedSystem.{u}) : B.toSystem ≠ System.null :=
  (System.ne_null_iff_hasNodes B.toSystem).mpr B.hasNodes

/-- Canonical equivalence between `BoundedSystem` and `{ S : System // S ≠ System.null }`. -/
def equivNeNull : BoundedSystem.{u} ≃ { S : System.{u} // S ≠ System.null } where
  toFun B := ⟨B.toSystem, B.toSystem_ne_null⟩
  invFun S := ⟨S.1, (System.ne_null_iff_hasNodes S.1).mp S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two node-nonempty acyclic multigraphs determine the same `BoundedSystem` if and only if they are
isomorphic. -/
theorem ofGraph_eq_ofGraph_iff (G₁ G₂ : AcyclicMultigraph.{u})
    [Nonempty G₁.Node] [Nonempty G₂.Node] :
    ofGraph G₁ = ofGraph G₂ ↔ Nonempty (AcyclicMultigraph.SymIso G₁ G₂) := by
  constructor
  · intro h
    have hsys : System.mk G₁ = System.mk G₂ := congrArg toSystem h
    exact Quotient.exact hsys
  · intro h
    ext
    exact Quotient.sound h

/-- Global edge reversal `G ↦ G.op` is pure gauge in `BoundedSystem`. -/
theorem ofGraph_op_eq (G : AcyclicMultigraph.{u}) [Nonempty G.Node] :
    ofGraph G.op = ofGraph G :=
  (ofGraph_eq_ofGraph_iff G.op G).mpr
    ⟨Sum.inr (DirectedMultigraph.Iso.refl G.toDirectedMultigraph.op)⟩

/-- Finiteness predicate for a bounded system. -/
def IsFinite (B : BoundedSystem.{u}) : Prop :=
  B.toSystem.IsFinite

/-- Number of nodes `|N|` of a bounded system. -/
noncomputable def nodeCard (B : BoundedSystem.{u}) : ℕ :=
  B.toSystem.nodeCard

/-- Number of realized channels `|E|` of a bounded system. -/
noncomputable def channelCard (B : BoundedSystem.{u}) : ℕ :=
  B.toSystem.channelCard

/-- Every finite bounded system has strictly positive node count `0 < |N|`. -/
theorem nodeCard_pos (B : BoundedSystem.{u}) (hfin : B.IsFinite) : 0 < B.nodeCard := by
  rcases B with ⟨S, hNodes⟩
  induction S using Quotient.ind with
  | _ G =>
    have : Nonempty G.Node := hNodes
    have : Finite G.Node := hfin.1
    exact Nat.card_pos

/-- Reversal-invariant (`S_n × ℤ₂`) orbit-quotient acyclicity predicate on `BoundedSystem`. -/
def HasOrbitAcyclicity (B : BoundedSystem.{u}) : Prop :=
  Quotient.liftOn B.toSystem (fun G : AcyclicMultigraph.{u} ↦ G.HasNoCausalShift)
    (fun _ _ ⟨φ⟩ ↦ propext <| by
      rcases φ with φ | φ
      · exact AcyclicMultigraph.hasNoCausalShift_iff_of_iso φ
      · exact (AcyclicMultigraph.hasNoCausalShift_iff_of_iso φ).trans
          (AcyclicMultigraph.hasNoCausalShift_op_iff _))

@[simp]
theorem hasOrbitAcyclicity_ofGraph (G : AcyclicMultigraph.{u}) [Nonempty G.Node] :
    (BoundedSystem.ofGraph G).HasOrbitAcyclicity ↔ G.HasNoCausalShift :=
  Iff.rfl

/-- Every bounded system unconditionally satisfies orbit-quotient acyclicity. -/
theorem hasOrbitAcyclicity (B : BoundedSystem.{u}) : B.HasOrbitAcyclicity := by
  rcases B with ⟨S, _⟩
  induction S using Quotient.ind with
  | _ G => exact G.hasNoCausalShift

end BoundedSystem
